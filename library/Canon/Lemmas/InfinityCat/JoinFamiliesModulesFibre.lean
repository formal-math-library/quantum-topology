import Canon.Lemmas.InfinityCat.JoinFamiliesModulesEdges
import Canon.Lemmas.InfinityCat.Cylinder
import Canon.Lemmas.InfinityCat.CylinderNerve
import Mathlib.Order.Interval.Set.Basic

/-!
# Modules over one element, extension and restriction of scalars

For a partial order with finite joins the modules over the algebra of `x` are the elements above
`x`.  Along `x ≤ x'` transport joins with `x'` and restriction includes the elements above `x'`
in those above `x`.

## Main definitions and results

* `InfinityCat.ModFam.moduleValue`: the element of a module, and `InfinityCat.ModFam.moduleAt`.
* `InfinityCat.ModFam.transportMap`, `InfinityCat.ModFam.restrictionMap`: the two maps.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite
open ChainFactorization.JoinFam

namespace InfinityCat

namespace ModFam

variable {L : Type u} [SemilatticeSup L] [OrderBot L]

omit [OrderBot L] in
/-- Pairs with equal elements and families are equal. -/
theorem eq_of_base_of_fam {P Q : ModFam L} (h : P.base = Q.base) (h' : P.fam = Q.fam) : P = Q := by
  obtain ⟨_, _, _⟩ := P
  obtain ⟨_, _, _⟩ := Q
  obtain rfl := h
  obtain rfl := h'
  rfl

/-- The pair of a vertex of `Mod(C)^⊗`. -/
noncomputable def pairVertex (X : (commutativeModules (JoinFam.proj L)) _⦋0⦌) : ModFam L :=
  nerveEquiv ((modulesIso L).inv.app _ X)

/-- The pair of a vertex gives back the vertex. -/
theorem toModules_pairVertex (X : (commutativeModules (JoinFam.proj L)) _⦋0⦌) :
    (toModules L).app (op ⦋0⦌) (nerveEquiv.symm (pairVertex X)) = X := by
  have h : ((modulesIso L).inv ≫ (modulesIso L).hom).app (op ⦋0⦌) X = X := by
    rw [(modulesIso L).inv_hom_id]
    rfl
  refine Eq.trans ?_ h
  exact congrArg ((toModules L).app (op ⦋0⦌))
    (nerveEquiv.symm_apply_apply ((modulesIso L).inv.app (op ⦋0⦌) X))

/-- The element of the algebra of a vertex. -/
theorem base_pairVertex (X : (commutativeModules (JoinFam.proj L)) _⦋0⦌) :
    (pairVertex X).base =
      algebraValue ((commutativeModules.toAlgebras (JoinFam.proj L)).app _ X) := by
  conv_rhs => rw [← toModules_pairVertex X]
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (pairVertex X)))
    (toModules_toAlgebras (L := L))
  exact ((congrArg algebraValue h).trans (algebraValue_toAlgebras _)).symm

/-- The pointed set of a vertex. -/
theorem index_pairVertex (X : (commutativeModules (JoinFam.proj L)) _⦋0⦌) :
    nerveEquiv.symm ((index L).obj (pairVertex X)) =
      (commutativeModules.toFinPointed (JoinFam.proj L)).app _ X := by
  conv_rhs => rw [← toModules_pairVertex X]
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (pairVertex X)))
    (toModules_toFinPointed (L := L))
  exact (h.trans (nerveMap_app_mk₀ (index L) (pairVertex X))).symm

/-- The forgetful map takes a pair to its family. -/
theorem toModules_forget :
    toModules L ≫ commutativeModules.forget (JoinFam.proj L) = nerveMap (family L) := by
  refine hom_ext ?_ fun w => ?_
  · refine Eq.trans ?_ toModules_toFinPointed
    rw [Category.assoc]
    refine congrArg (toModules L ≫ ·) ?_
    ext n x
    exact congrArg (fun φ => φ.app n (commutativeModules.diagonalPoint x))
      (CommutativeModuleSimplex.map_proj (q := JoinFam.proj L) x)
  · exact ComposableArrows.ext₀ (forget_moduleSimplex_obj (n := ⦋0⦌) w 0)

variable {A B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌}

/-- An object of the fibre over an algebra has its element as base. -/
theorem base_pairVertex_over (X : (commutativeModulesOver (JoinFam.proj L) A : SSet.{u}) _⦋0⦌) :
    (pairVertex X.1).base = algebraValue A :=
  (base_pairVertex X.1).trans (congrArg algebraValue ((vertex_mem_fibre_iff _ _ _).1 X.2))

/-- An object over `⟨n⟩` has `n` members. -/
theorem card_pairVertex {n : ℕ}
    (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) A) (NFin.pt n) : SSet.{u}) _⦋0⦌) :
    (pairVertex X.1.1).fam.card = n :=
  congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.left.card)
    ((index_pairVertex X.1.1).trans ((vertex_mem_fibre_iff _ _ _).1 X.2))

/-- The member at `i` of an object over `⟨n⟩`. -/
noncomputable def objectValue {n : ℕ}
    (X : (fibre (commutativeModulesOver.proj (JoinFam.proj L) A) (NFin.pt n) : SSet.{u}) _⦋0⦌)
    (i : ℕ) : L :=
  memOr (pairVertex X.1.1).fam ⊥ i

/-- The element of a module. -/
noncomputable def moduleValue
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌) : L :=
  objectValue M 0

/-- The family underlying a module is its element. -/
theorem fam_pairVertex
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌) :
    (pairVertex M.1.1).fam = ⟨1, fun _ => moduleValue M⟩ :=
  ext_memOr (card_pairVertex M) rfl ⊥ fun j => by
    obtain rfl : j = 0 := Subsingleton.elim _ _
    have e : memOr (⟨1, fun _ => moduleValue M⟩ : JoinFam L) ⊥ 0 = moduleValue M :=
      dif_pos Nat.one_pos
    exact e.symm

/-- The underlying object of a module is the one-member family of its element. -/
theorem forget_module
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌) :
    (commutativeModules.forget (JoinFam.proj L)).app _ M.1.1 =
      ComposableArrows.mk₀ (⟨1, fun _ => moduleValue M⟩ : JoinFam L) := by
  conv_lhs => rw [← toModules_pairVertex M.1.1]
  refine (congrArg (fun φ => φ.app (op ⦋0⦌) (nerveEquiv.symm (pairVertex M.1.1)))
    toModules_forget).trans ((nerveMap_app_mk₀ (family L) _).trans ?_)
  exact congrArg ComposableArrows.mk₀ (fam_pairVertex M)

/-- The algebra is below every module over it. -/
theorem le_moduleValue
    (M : (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌) :
    algebraValue A ≤ moduleValue M := by
  have h : 0 < (pairVertex M.1.1).fam.card := lt_of_lt_of_eq Nat.one_pos (card_pairVertex M).symm
  have e : moduleValue M = (pairVertex M.1.1).fam.mem ⟨0, h⟩ := dif_pos h
  exact le_of_le_of_eq (le_of_eq_of_le (base_pairVertex_over M.1).symm
    ((pairVertex M.1.1).base_le ⟨0, h⟩)) e.symm

/-- Modules over one algebra with the same element are equal. -/
theorem moduleValue_injective :
    Function.Injective (moduleValue (L := L) (A := A)) := fun M N h => by
  refine Subtype.ext (Subtype.ext ?_)
  rw [← toModules_pairVertex M.1.1, ← toModules_pairVertex N.1.1]
  refine congrArg (fun P => (toModules L).app (op ⦋0⦌) (nerveEquiv.symm P)) ?_
  exact eq_of_base_of_fam ((base_pairVertex_over M.1).trans (base_pairVertex_over N.1).symm)
    ((fam_pairVertex M).trans ((congrArg (fun y => (⟨1, fun _ => y⟩ : JoinFam L)) h).trans
      (fam_pairVertex N).symm))

/-- A pair lies over the algebra of its element. -/
theorem toModules_mem_over (w : (nerve (ModFam L)) _⦋0⦌) (hw : vertexBase w = algebraValue A) :
    (toModules L).app (op ⦋0⦌) w ∈ (commutativeModulesOver (JoinFam.proj L) A).obj (op ⦋0⦌) := by
  refine (vertex_mem_fibre_iff _ _ _).2 ?_
  have h := congrArg (fun φ => φ.app (op ⦋0⦌) w) (toModules_toAlgebras (L := L))
  exact h.trans (algebraValue_injective ((algebraValue_toAlgebras w).trans hw))

/-- The pair of an element above the element of an algebra. -/
noncomputable def pairAt (A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌)
    (y : L) (h : algebraValue A ≤ y) : (nerve (ModFam L)) _⦋0⦌ :=
  nerveEquiv.symm ⟨algebraValue A, ⟨1, fun _ => y⟩, fun _ => h⟩

/-- The pair of an element lies over `⟨1⟩`. -/
theorem pairAt_mem_underlying (y : L) (h : algebraValue A ≤ y) :
    (commutativeModulesOver.proj (JoinFam.proj L) A).app (op ⦋0⦌)
      ⟨(toModules L).app (op ⦋0⦌) (pairAt A y h), toModules_mem_over _ rfl⟩ = NFin.pt 1 := by
  have h' := congrArg (fun φ => φ.app (op ⦋0⦌) (pairAt A y h)) (toModules_toFinPointed (L := L))
  exact h'.trans (ComposableArrows.ext₀ rfl)

/-- The module of an element above the element of the algebra. -/
noncomputable def moduleAt (A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌)
    (y : L) (h : algebraValue A ≤ y) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) A) : SSet.{u}) _⦋0⦌ :=
  ⟨⟨(toModules L).app (op ⦋0⦌) (pairAt A y h), toModules_mem_over _ rfl⟩,
    (vertex_mem_fibre_iff _ _ _).2 (pairAt_mem_underlying y h)⟩

/-- A pair is the pair of its module. -/
theorem pairVertex_toModules (w : (nerve (ModFam L)) _⦋0⦌) :
    pairVertex ((toModules L).app (op ⦋0⦌) w) = nerveEquiv w :=
  congrArg nerveEquiv (ConcreteCategory.congr_hom
    (NatTrans.congr_app (modulesIso L).hom_inv_id (op ⦋0⦌)) w)

/-- The element of the module of an element. -/
theorem moduleValue_moduleAt (y : L) (h : algebraValue A ≤ y) :
    moduleValue (moduleAt A y h) = y := by
  rw [moduleValue, objectValue,
    show pairVertex (moduleAt A y h).1.1 = _ from pairVertex_toModules (pairAt A y h)]
  exact dif_pos Nat.one_pos

/-! ### Transport -/

omit [OrderBot L] in
/-- Joining the element and the members of a pair with `x'`. -/
def pushBase (x' : L) : ModFam L ⥤ ModFam L where
  obj M := ⟨M.base ⊔ x', ⟨M.fam.card, fun a => M.fam.mem a ⊔ x'⟩,
    fun a => sup_le_sup_right (M.base_le a) x'⟩
  map g := ⟨⟨g.1.1, fun a b h => sup_le_sup_right (g.1.2 a b h) x'⟩, sup_le_sup_right g.2 x'⟩

omit [OrderBot L] in
/-- The morphisms from pairs to their joins with `x'`. -/
def toPushBase (x' : L) : 𝟭 (ModFam L) ⟶ pushBase x' where
  app M := ⟨⟨some, fun a b h => le_of_le_of_eq le_sup_left
    (congrArg (fun c => M.fam.mem c ⊔ x') (Option.some.inj h))⟩, le_sup_left⟩
  naturality M N g := Subtype.ext (Subtype.ext (funext fun a => by
    change (g.1.1 a).bind some = g.1.1 a
    exact Option.bind_fun_some _))

/-- The inclusion of the pairs over an algebra. -/
noncomputable def overPairs (A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    (commutativeModulesOver (JoinFam.proj L) A : SSet.{u}) ⟶ nerve (ModFam L) :=
  (commutativeModulesOver (JoinFam.proj L) A).ι ≫ (modulesIso L).inv

/-- The pairs of a fibre give back its inclusion. -/
@[reassoc]
theorem overPairs_toModules :
    overPairs A ≫ toModules L = (commutativeModulesOver (JoinFam.proj L) A).ι := by
  change ((commutativeModulesOver (JoinFam.proj L) A).ι ≫ (modulesIso L).inv) ≫
    (modulesIso L).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

omit [OrderBot L] in
/-- The transformation to the joins fixes the pointed sets. -/
theorem whiskerRight_toPushBase (x' : L) :
    Functor.whiskerRight (toPushBase x') (index L) = 𝟙 (index L) := by
  ext M
  rfl

/-- The homotopy from the fibre over an algebra to the joins with `x'`. -/
noncomputable def transportHomotopy
    (A : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) (x' : L) :
    (commutativeModulesOver (JoinFam.proj L) A : SSet.{u}) ⊗ Δ[1] ⟶
      commutativeModules (JoinFam.proj L) :=
  overPairs A ▷ Δ[1] ≫ nerveHomotopy (toPushBase x') ≫ toModules L

/-- The joins with the element of `B` land over `B`, for an edge from `A` to `B`. -/
theorem pushBase_toAlgebras (f : Edge A B) :
    (overPairs A ≫ nerveMap (pushBase (algebraValue B))) ≫ toAlgebras L = SSet.const B := by
  refine hom_ext_algebras fun t => ?_
  rw [const_app_vertex]
  refine (algebraValue_toAlgebras _).trans (sup_eq_right.2 ?_)
  have hle := algebraValue_mono (yonedaEquiv.symm f.edge) (show (0 : Fin 2) ≤ 1 by decide)
  rw [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_one, f.src_eq, f.tgt_eq] at hle
  exact le_of_eq_of_le (base_pairVertex_over t) hle

/-- Transport along an edge of algebras: joining with the element of the target. -/
noncomputable def transportMap (f : Edge A B) :
    (commutativeModulesOver (JoinFam.proj L) A : SSet.{u}) ⟶
      commutativeModulesOver (JoinFam.proj L) B :=
  Subcomplex.lift ((overPairs A ≫ nerveMap (pushBase (algebraValue B))) ≫ toModules L)
    (range_le_fibre _ _ _ (by
      rw [Category.assoc, toModules_toAlgebras]
      exact pushBase_toAlgebras f))

/-! ### Restriction -/

omit [SemilatticeSup L] [OrderBot L] in
/-- The member of a one-member family. -/
theorem memOr_point [Preorder L] [Bot L] (y : L) :
    memOr (⟨1, fun _ => y⟩ : JoinFam L) ⊥ 0 = y :=
  dif_pos Nat.one_pos


omit [OrderBot L] in
/-- Families of elements above `x'` as pairs with element `b ≤ x'`. -/
def withBase (x' b : L) (h : b ≤ x') : JoinFam (Set.Ici x') ⥤ ModFam L where
  obj Z := ⟨b, ⟨Z.card, fun a => (Z.mem a : L)⟩, fun a => h.trans (Z.mem a).2⟩
  map g := ⟨⟨g.1, g.2⟩, le_rfl⟩

omit [OrderBot L] in
/-- Increasing the element of a family of elements above `x'` to `x'`. -/
def withBaseHom (x' b : L) (h : b ≤ x') : withBase x' b h ⟶ withBase x' x' le_rfl where
  app Z := ⟨⟨some, fun _ _ hc => le_of_eq (congrArg (fun d => (Z.mem d : L))
    (Option.some.inj hc))⟩, h⟩
  naturality Z W g := Subtype.ext (Subtype.ext (funext fun a => by
    change (g.1 a).bind some = g.1 a
    exact Option.bind_fun_some _))

omit [OrderBot L] in
/-- Increasing the element fixes the families. -/
theorem whiskerRight_withBaseHom (x' b : L) (h : b ≤ x') :
    Functor.whiskerRight (withBaseHom x' b h) (family L) = 𝟙 (withBase x' x' le_rfl ⋙ family L) := by
  ext Z
  rfl

omit [OrderBot L] in
/-- Increasing the element fixes the pointed sets. -/
theorem whiskerRight_withBaseHom_index (x' b : L) (h : b ≤ x') :
    Functor.whiskerRight (withBaseHom x' b h) (index L) = 𝟙 (withBase x' x' le_rfl ⋙ index L) := by
  ext Z
  rfl

/-- The inclusion of the modules over an algebra in `Mod(C)^⊗`. -/
noncomputable abbrev moduleIncl
    (B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶
      commutativeModules (JoinFam.proj L) :=
  (underlying (commutativeModulesOver.proj (JoinFam.proj L) B)).ι ≫
    (commutativeModulesOver (JoinFam.proj L) B).ι

/-- The pairs of modules. -/
noncomputable def modulePairs
    (B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶ nerve (ModFam L) :=
  moduleIncl B ≫ (modulesIso L).inv

/-- The pairs of modules give back the inclusion. -/
theorem modulePairs_toModules : modulePairs B ≫ toModules L = moduleIncl B := by
  change (moduleIncl B ≫ (modulesIso L).inv) ≫ (modulesIso L).hom = _
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The pointed sets of the pairs of modules. -/
theorem modulePairs_index :
    modulePairs B ≫ nerveMap (index L) = SSet.const (NFin.pt 1) := by
  refine ((congrArg (modulePairs B ≫ ·) toModules_toFinPointed.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ commutativeModules.toFinPointed (JoinFam.proj L)) modulePairs_toModules).trans
        (Category.assoc _ _ _)))).trans ?_
  exact fibre_ι_comp (commutativeModulesOver.proj (JoinFam.proj L) B) _

/-- The elements of modules over `B`, as families of elements above the element of `B`. -/
noncomputable def moduleFamilies
    (B : (operadAlgebras (𝟙 NFin.{u}) (JoinFam.proj L) : SSet.{u}) _⦋0⦌) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶
      nerve (JoinFam (Set.Ici (algebraValue B))) :=
  liftMap (modulePairs B ≫ nerveMap (index L))
    (fun v j => ⟨algebraValue B ⊔ memOr (pairVertex v.1.1).fam ⊥ j, le_sup_left⟩)
    fun {Δ} p i j φ a b hab => by
      let P : ComposableArrows (ModFam L) Δ.unop.len := (modulePairs B).app Δ p
      have hv : ∀ i, pairVertex ((underlying (commutativeModulesOver.proj (JoinFam.proj L) B) :
          SSet.{u}).map (SimplexCategory.const ⦋0⦌ Δ.unop i).op p).1.1 = P.obj i := fun i =>
        (congrArg nerveEquiv (NatTrans.naturality_apply (modulePairs B)
          (SimplexCategory.const ⦋0⦌ Δ.unop i).op p) :)
      change (algebraValue B ⊔ memOr (pairVertex _).fam ⊥ a : L) ≤
        algebraValue B ⊔ memOr (pairVertex _).fam ⊥ b
      rw [hv i, hv j]
      exact sup_le_sup_left (memOr_le_of_index (P ⋙ family L) _ rfl ⊥ φ a b hab) _

/-- The families of elements give back the pairs of modules. -/
theorem moduleFamilies_withBase :
    moduleFamilies B ≫ nerveMap (withBase (algebraValue B) (algebraValue B) le_rfl) =
      modulePairs B := by
  refine ChainFactorization.NerveOver.hom_ext (index L) ?_ fun v => ?_
  · rw [Category.assoc]
    rfl
  · refine ComposableArrows.ext₀ (eq_of_base_of_fam (base_pairVertex_over v.1).symm ?_)
    change (⟨_, _⟩ : JoinFam L) = (pairVertex v.1.1).fam
    rw [fam_pairVertex v]
    refine ext_memOr ?_ rfl ⊥ fun j => ?_
    · exact congrArg (fun y : ComposableArrows FinPtd.{u} 0 => y.left.card)
        ((congrArg (fun φ => φ.app (op ⦋0⦌) v) modulePairs_index).trans (const_app_vertex _ _))
    · obtain rfl : j = 0 := Subsingleton.elim _ _
      refine (dif_pos ?_).trans ((?_ : _ = moduleValue v).trans (memOr_point (moduleValue v)).symm)
      · exact lt_of_lt_of_eq Nat.one_pos (congrArg (fun y : ComposableArrows FinPtd.{u} 0 =>
          y.left.card) ((congrArg (fun φ => φ.app (op ⦋0⦌) v) modulePairs_index).trans
            (const_app_vertex _ _))).symm
      · have key : ∀ i, (vertexValues (fun (w : (underlying
            (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) _⦋0⦌) (j : ℕ) =>
              (⟨algebraValue B ⊔ memOr (pairVertex w.1.1).fam ⊥ j, le_sup_left⟩ :
                Set.Ici (algebraValue B))) v 0 i : L) =
            algebraValue B ⊔ memOr (pairVertex v.1.1).fam ⊥ i := fun i => by
          unfold vertexValues
          have h0 : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := Subsingleton.elim _ _
          simp only [unop_op, h0, op_id, Functor.map_id_apply]
        exact (key _).trans (sup_eq_right.2 (le_moduleValue v))

/-- Restriction along an edge of algebras: the inclusion of the elements above the target. -/
noncomputable def restrictionPairs (f : Edge A B) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶ nerve (ModFam L) :=
  moduleFamilies B ≫ nerveMap (withBase (algebraValue B) (algebraValue A) (by
    have hle := algebraValue_mono (yonedaEquiv.symm f.edge) (show (0 : Fin 2) ≤ 1 by decide)
    rwa [yonedaEquiv_symm_app_zero, yonedaEquiv_symm_app_one, f.src_eq, f.tgt_eq] at hle))

/-- The restricted pairs lie over the source. -/
theorem restrictionPairs_toAlgebras (f : Edge A B) :
    restrictionPairs f ≫ toAlgebras L = SSet.const A :=
  hom_ext_algebras fun t => by
    rw [const_app_vertex]
    exact algebraValue_toAlgebras _

/-- Restriction along an edge of algebras. -/
noncomputable def restrictionMap (f : Edge A B) :
    (underlying (commutativeModulesOver.proj (JoinFam.proj L) B) : SSet.{u}) ⟶
      underlying (commutativeModulesOver.proj (JoinFam.proj L) A) :=
  Subcomplex.lift (Subcomplex.lift (restrictionPairs f ≫ toModules L)
      (range_le_fibre _ _ _ (by
        rw [Category.assoc, toModules_toAlgebras]
        exact restrictionPairs_toAlgebras f)))
    (range_le_fibre _ _ _ (by
      refine (Subcomplex.lift_ι_assoc _ _ (commutativeModules.toFinPointed _)).trans ?_
      refine (Category.assoc _ _ _).trans ((congrArg (restrictionPairs f ≫ ·)
        toModules_toFinPointed).trans ?_)
      exact modulePairs_index))

end ModFam

end InfinityCat
