import Canon.Lemmas.FurtherTheory.InfinityCat.ModuleForgetConservative
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.JoinFamiliesModulesFibre

/-!
# Lowering modules in a join-semilattice

For a partial order with finite joins and `f : A ⟶ B` an edge of algebras, the map that sends every
module over `B` to `A`, as a module over itself, has a homotopy over `f` to the inclusion of the
modules over `B`.  Its components are coCartesian over the algebras if `B` is the greatest element.

## Main definitions and results

* `InfinityCat.FurtherTheory.LoweredModules.map`: the map, with `moduleValue_map`.
* `InfinityCat.FurtherTheory.LoweredModules.homotopy`: the homotopy, with its ends.
* `InfinityCat.FurtherTheory.LoweredModules.isCoCartesianEdge_homotopy`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat.FurtherTheory.LoweredModules

open ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]
  {A B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

omit [OrderBot L] in
/-- The families all of whose members are `b`, in place of families of elements above `x`. -/
def lowered (x b : L) : JoinFam (Set.Ici x) ⥤ ModFam L where
  obj Z := ⟨b, ⟨Z.card, fun _ => b⟩, fun _ => le_rfl⟩
  map g := ⟨⟨g.1, fun _ _ _ => le_rfl⟩, le_rfl⟩

omit [OrderBot L] in
/-- The morphisms from the lowered families. -/
def ofLowered (x b : L) (h : b ≤ x) : lowered x b ⟶ withBase x x le_rfl where
  app Z := ⟨⟨some, fun _ c _ => h.trans (Z.mem c).2⟩, h⟩
  naturality Z W g := Subtype.ext (Subtype.ext (funext fun a => by
    change (g.1 a).bind some = g.1 a
    exact Option.bind_fun_some _))

omit [OrderBot L] in
/-- Lowering fixes the pointed sets. -/
theorem whiskerRight_ofLowered (x b : L) (h : b ≤ x) :
    Functor.whiskerRight (ofLowered x b h) (index L) = 𝟙 (withBase x x le_rfl ⋙ index L) := by
  ext Z
  rfl

/-- Algebras increase along edges. -/
theorem algebraValue_le (f : Edge A B) : algebraValue A ≤ algebraValue B := by
  have h := algebraValue_mono (yonedaEquiv.symm f.edge) (show (0 : Fin 2) ≤ 1 by decide)
  rwa [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_one, f.src_eq, f.tgt_eq] at h

/-- There is an edge between two algebras if the first is below the second. -/
theorem nonempty_edge {x y : L} (h : x ≤ y) : Nonempty (Edge (algebraOf x) (algebraOf y)) := by
  let P (z : L) : ModFam L := ⟨z, ⟨0, fun _ => z⟩, fun _ => le_rfl⟩
  let g : P x ⟶ P y := ⟨⟨some, fun _ _ _ => h⟩, h⟩
  let e : (nerve (ModFam L)) _⦋1⦌ := ComposableArrows.mk₁ g
  have key : ∀ (i : Fin 2) (z : L), vertexBase ((nerve (ModFam L)).δ i e) = z →
      (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}).δ i ((toAlgebras L).app _ e) =
        algebraOf z := fun i z hz => by
    refine algebraValue_injective ?_
    rw [← δ_naturality_apply, algebraValue_algebraOf]
    exact (algebraValue_toAlgebras _).trans hz
  exact ⟨Edge.mk _ (key 1 x rfl) (key 0 y rfl)⟩

variable (A B) in
/-- Every module over `B`, lowered to `A`. -/
noncomputable def map :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj (JoinFam.proj L) A) :=
  Subcomplex.lift (Subcomplex.lift ((moduleFamilies B ≫
      nerveMap (lowered (algebraValue B) (algebraValue A))) ≫ toModules L)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, toModules_toAlgebras]
        exact hom_ext_algebras fun t => by
          rw [const_app_vertex]
          exact algebraValue_toAlgebras _)))
    (range_le_fibre _ _ _ (by
      refine (Subcomplex.lift_ι_assoc _ _ (commutativeModules.toFinPointed _)).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg ((moduleFamilies B ≫
        nerveMap (lowered (algebraValue B) (algebraValue A))) ≫ ·) toModules_toFinPointed).trans ?_)
      exact modulePairs_index))

/-- The element of a lowered module is that of `A`. -/
theorem moduleValue_map
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) _⦋0⦌) :
    moduleValue ((map A B).app _ M) = algebraValue A := by
  have e : pairVertex ((map A B).app _ M).1.1 =
      (lowered (algebraValue B) (algebraValue A)).obj (nerveEquiv ((moduleFamilies B).app _ M)) :=
    pairVertex_toModules _
  rw [moduleValue, objectValue, e]
  refine dif_pos (lt_of_lt_of_eq Nat.one_pos ?_)
  rw [← card_pairVertex ((map A B).app _ M), e]

/-- The homotopy from the lowered modules. -/
noncomputable def homotopy (f : Edge A B) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⊗ Δ[1] ⟶
      fibre (commutativeModules.toFinPointed (JoinFam.proj L)) (NFin.pt 1) :=
  Subcomplex.lift (moduleFamilies B ▷ Δ[1] ≫
      nerveHomotopy (ofLowered (algebraValue B) (algebraValue A) (algebraValue_le f)) ≫ toModules L)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, Category.assoc, toModules_toFinPointed]
      refine (congrArg (moduleFamilies B ▷ Δ[1] ≫ ·) ((nerveHomotopy_comp_nerveMap_eq_whiskerRight
        _ (index L)).trans ((congrArg nerveHomotopy (whiskerRight_ofLowered _ _ _)).trans
          (nerveHomotopy_id _)))).trans ?_
      rw [whiskerRight_fst_assoc]
      exact (congrArg (fst _ Δ[1] ≫ ·) modulePairs_index).trans (comp_const _ _)))

/-- It lies over the edge of algebras. -/
theorem homotopy_toAlgebras (f : Edge A B) :
    homotopy f ≫ (fibre (commutativeModules.toFinPointed (JoinFam.proj L)) (NFin.pt 1)).ι ≫
        commutativeModules.toAlgebras (JoinFam.proj L) =
      snd _ _ ≫ yonedaEquiv.symm f.edge := by
  rw [homotopy, Subcomplex.lift_ι_assoc, Category.assoc, Category.assoc, toModules_toAlgebras]
  refine hom_ext_algebras fun t => ?_
  obtain ⟨k, i⟩ := t
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective i
  refine (algebraValue_toAlgebras _).trans ?_
  fin_cases i
  · exact congrArg algebraValue ((yonedaEquiv_symm_app_zero f.edge).trans f.src_eq).symm
  · exact congrArg algebraValue ((yonedaEquiv_symm_app_one f.edge).trans f.tgt_eq).symm

/-- It starts at the lowered modules. -/
theorem ι₀_homotopy (f : Edge A B) :
    ι₀ ≫ homotopy f ≫ (fibre (commutativeModules.toFinPointed (JoinFam.proj L)) (NFin.pt 1)).ι =
      map A B ≫ (underlying (commutativeModulesOver.proj (JoinFam.proj L) A)).ι ≫
        (commutativeModulesOver (JoinFam.proj L) A).ι := by
  rw [homotopy, Subcomplex.lift_ι, ← Category.assoc, ι₀_comp, Category.assoc,
    ι₀_nerveHomotopy_assoc, map, Subcomplex.lift_ι_assoc, Subcomplex.lift_ι, Category.assoc]

/-- It ends at the modules. -/
theorem ι₁_homotopy (f : Edge A B) :
    ι₁ ≫ homotopy f ≫ (fibre (commutativeModules.toFinPointed (JoinFam.proj L)) (NFin.pt 1)).ι =
      (underlying (commutativeModulesOver.proj (JoinFam.proj L) B)).ι ≫
        (commutativeModulesOver (JoinFam.proj L) B).ι := by
  rw [homotopy, Subcomplex.lift_ι, ← Category.assoc, ι₁_comp, Category.assoc,
    ι₁_nerveHomotopy_assoc, ← Category.assoc, moduleFamilies_withBase, modulePairs_toModules]

/-- If `B` is the greatest element, then its components are coCartesian over the algebras. -/
theorem isCoCartesianEdge_homotopy (f : Edge A B) (hB : ∀ y, y ≤ algebraValue B)
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) _⦋0⦌) :
    IsCoCartesianEdge (commutativeModules.pointToAlgebras (JoinFam.proj L))
      (SSet.yonedaEquiv (lift (const M) (𝟙 Δ[1]) ≫ homotopy f)) := by
  let w := nerveEquiv ((moduleFamilies B).app _ M)
  have hw : (moduleFamilies B).app _ M = nerveEquiv.symm w := (nerveEquiv.symm_apply_apply _).symm
  refine IsCoCartesianEdge.of_isPullback
    (_root_.FurtherTheory.isPullback_fibre_toAlgebras (JoinFam.proj L)) ?_
  rw [← SSet.yonedaEquiv_comp, Category.assoc, homotopy, Subcomplex.lift_ι,
    lift_whiskerRight_assoc, const_comp, hw, ← Category.assoc, SSet.yonedaEquiv_comp,
    component_nerveHomotopy]
  exact isCoCartesianEdge_proj _ fun b => le_sup_of_le_left (hB _)

end InfinityCat.FurtherTheory.LoweredModules
