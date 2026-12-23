import Canon.Lemmas.InfinityCat.CoherentCoproduct
import Canon.Lemmas.InfinityCat.CoherentRelative
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation

/-!
# Simplicial functors that preserve strict coproducts preserve colimits of discrete diagrams

The colimit cocone that a strict coproduct gives in a coherent nerve is the family of edges of
its inclusions.  So a simplicial functor carrying a strict coproduct to a strict coproduct gives a
map of coherent nerves that preserves the colimit of the family.

## Main results

* `CoherentNerve.Coproduct.nerveMap_restrict_const`: the cocone is the family of edges.
* `CoherentNerve.hasPreservedColimit_coproduct`: the theorem.
-/

universe w v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet InfinityCat InfinityCat.altSlice Limits

namespace CoherentNerve

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- The values of the map of an edge on chains are constant. -/
theorem edgeCylinder_sigma {X Y : C} (g : X ⟶ Y) {L : SSet.{max u v}} (τ : L ⟶ Δ[1])
    {d : SimplexCategoryᵒᵖ} (x : L.obj d) (a b : ULift.{v} (Fin (d.unop.len + 1)))
    {d' : SimplexCategoryᵒᵖ} (w : (Chains a b).obj d') :
    let E := (τ ≫ SSet.yonedaEquiv.symm ((ofNerve C).app _ (ComposableArrows.mk₁ g))).app d x
    (⟨E.obj ⟨a⟩, E.obj ⟨b⟩, (E.map ⟨a⟩ ⟨b⟩).app d' w⟩ : Σ A B : C, (sHom A B).obj d') =
      ⟨(ComposableArrows.mk₁ g).obj (thr τ x a), (ComposableArrows.mk₁ g).obj (thr τ x b),
        constSimplex ((ComposableArrows.mk₁ g).map (homOfLE
          ((thr τ x).monotone (SimplicialThickening.Path.le (w.obj 0))))) d'⟩ := by
  intro E
  have hE : E = (ofNerve C).app d
      ((nerve C).map (stdSimplex.objEquiv (τ.app d x)).op (ComposableArrows.mk₁ g)) :=
    (NatTrans.naturality_apply (ofNerve C) _ _).symm
  rw [hE]
  rfl

namespace Coproduct

variable {J : Type (max u v)} {m : J → C} {m' : C} (inc : ∀ j, m j ⟶ m')

/-- The cocone of a strict coproduct at the member `j` is the edge of its inclusion. -/
theorem nerveMap_restrict_const (j : J)
    (h₀ : ι₀ ≫ (SSet.const (vertexOf m') :
        ((Δ[0] : SSet.{max u v}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ SimplicialNerve C) =
      fst _ (Δ[0] : SSet.{max u v}) ≫ SSet.const (vertexOf m')) :
    (restrict inc j).nerveMap (isConstantAtZero_one h₀) =
      snd _ _ ≫ SSet.yonedaEquiv.symm ((ofNerve C).app _ (ComposableArrows.mk₁ (inc j))) := by
  refine (restrict inc j).nerveMap_eq _ _ (fun d x hx => ?_) (fun d x hx => ?_) ?_
  · refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
    refine (edgeCylinder_sigma (inc j) _ x a b w).trans
      (Eq.trans ?_ (vertexOf_sigma _ _ _ (Chains.push _ w)).symm)
    generalize (thr (snd _ Δ[1]) x).monotone (SimplicialThickening.Path.le (w.obj 0)) = hab
    revert hab
    rw [hx a, hx b]
    intro hab
    rw [Subsingleton.elim (homOfLE hab) (𝟙 _), CategoryTheory.Functor.map_id, constSimplex_id]
    rfl
  · refine enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d' w => ?_
    refine (vertexOf_sigma m' _ _ (Chains.push _ w)).trans
      (Eq.trans ?_ (edgeCylinder_sigma (inc j) _ x a b w).symm)
    generalize (thr (snd _ Δ[1]) x).monotone (SimplicialThickening.Path.le (w.obj 0)) = hab
    revert hab
    rw [hx a, hx b]
    intro hab
    rw [Subsingleton.elim (homOfLE hab) (𝟙 _), CategoryTheory.Functor.map_id, constSimplex_id]
    rfl
  · intro d x a b ha hb d' w
    let s := ((isConstantAtZero_one h₀).isBottomed x).leg ha hb w PUnit.unit
    have hs : (⟨m', _, s⟩ : Σ A B : C, (sHom A B).obj d') = ⟨m', m', sId m' d'⟩ :=
      (mk_sCast _ _ _).trans (vertexOf_sigma m' _ _ (Chains.push _ w))
    refine Eq.trans ?_ (edgeCylinder_sigma (inc j) _ x a b w).symm
    refine ((restrict inc j).sigma_map_eq rfl (fun _ => s) (fun _ => sId m' d')
      fun _ => hs).trans ?_
    show (⟨m j, m', sComp (constSimplex (inc j) d') (sId m' d')⟩ : Σ A B : C, (sHom A B).obj d') = _
    rw [sComp_id]
    generalize (thr (snd _ Δ[1]) x).monotone (SimplicialThickening.Path.le (w.obj 0)) = hab
    revert hab
    rw [ha, hb]
    intro hab
    rfl

/-- A family of edges into one vertex is at most one cocone on the discrete diagram. -/
theorem eq_of_restrictTo_eq {J : Type w} {S : SSet.{w}} (j₀ : J)
    {p : (∐ fun _ : J => (Δ[0] : SSet.{w})) ⟶ S} {c c' : (altSlice p) _⦋0⦌}
    (h : ∀ j, (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{w})) j) rfl).app _ c =
      (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{w})) j) rfl).app _ c') : c = c' := by
  let E : J → SSet.{w} := fun _ => Δ[0]
  refine SSet.yonedaEquiv.symm.injective
    (altSlice.glue_ext (coproductIsCoproduct E) p _ _ ?_ fun ⟨j⟩ => ?_)
  · have e := congrArg (fun z => SSet.yonedaEquiv.symm ((altSlice.forget _).app _ z)) (h j₀)
    simp only [← NatTrans.comp_app_apply, restrictTo_forget, ← SSet.yonedaEquiv_symm_comp] at e
    exact e
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    exact congrArg SSet.yonedaEquiv.symm (h j)

end Coproduct

variable [Quasicategory (SimplicialNerve C)]

open Coproduct in
/-- A strict coproduct gives a colimit whose cocone is the family of edges of its inclusions. -/
theorem exists_isStronglyInitial_coproduct_edges {J : Type (max u v)} (j₀ : J) {m : J → C}
    {m' : C} (inc : ∀ j, m j ⟶ m')
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)
    (p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C)
    (hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p =
      SSet.const (vertexOf (m j))) :
    ∃ c : (altSlice p) _⦋0⦌, IsStronglyInitial c ∧ ∀ j, ∃ h₀ h₁,
      (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) (hp j)).app _ c =
        altSlice.coconeVertexOf (snd (Δ[0] : SSet.{max u v}) Δ[1] ≫
          SSet.yonedaEquiv.symm ((ofNerve C).app _ (ComposableArrows.mk₁ (inc j))))
          (vertexOf m') h₀ h₁ := by
  obtain ⟨φ, _, -, hφ⟩ := exists_isIso_coproduct j₀ inc hinc p hp
  let one : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C := SSet.const (vertexOf m')
  have g₀ : ι₀ ≫ (SSet.const (vertexOf m') :
      ((Δ[0] : SSet.{max u v}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ SimplicialNerve C) = fst _ Δ[0] ≫ one :=
    (comp_const _ _).trans (comp_const _ _).symm
  have g₁ : ι₁ ≫ (SSet.const (vertexOf m') :
      ((Δ[0] : SSet.{max u v}) ⊗ Δ[0]) ⊗ Δ[1] ⟶ SimplicialNerve C) =
      snd _ _ ≫ SSet.const (vertexOf m') :=
    (comp_const _ _).trans (comp_const _ _).symm
  let f := altSlice.lift (p := one) _ _ g₀ g₁
  have hid : SSet.yonedaEquiv f = altSlice.coconeVertexOf (p := one) (SSet.const (vertexOf m'))
      (vertexOf m') (comp_const _ _) (comp_const _ _) := by
    refine altSlice.obj_ext ?_ ?_
    · exact (comp_const _ _).trans (comp_const _ _).symm
    · exact comp_const _ _
  refine ⟨φ.app _ (SSet.yonedaEquiv f), (isStronglyInitial_app_iff_of_isIso φ _).2
    (hid ▸ HomInitial.isStronglyInitial_identity (vertexOf m')), fun j => ?_⟩
  have e := congrArg SSet.yonedaEquiv (hφ j _ _ g₀ g₁)
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at e
  have hj := nerveMap_restrict_const inc j g₀
  refine ⟨?_, ?_, e.trans ?_⟩
  rotate_left 2
  · refine altSlice.obj_ext ?_ ?_
    · simp only [hj]
      rfl
    · exact comp_const _ _
  · have := congrArg (fun φ => CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ φ)
      (ι₀_nerveMap (restrict inc j) (isConstantAtZero_one g₀))
    simp only [hj] at this
    simpa using this
  · have := congrArg (fun φ => CartesianMonoidalCategory.lift (𝟙 _) (𝟙 _) ≫ φ)
      (ι₁_nerveMap (restrict inc j) (isConstantAtZero_one g₀) g₁)
    simp only [hj] at this
    simpa using this

variable {C' : Type u} [Category.{v} C'] [SimplicialCategory C']
  [Quasicategory (SimplicialNerve C')] (G : EnrichedFunctor SSet.{v} C C')

open Coproduct in
/-- A functor that takes the inclusions of a strict coproduct to those of a strict coproduct
preserves the colimit of the family. -/
private theorem hasPreservedColimit_of_inclusions {J : Type (max u v)} (j₀ : J) {m : J → C}
    {m' : C} {n : J → C'} {n' : C'} {inc : ∀ j, m j ⟶ m'} {inc' : ∀ j, n j ⟶ n'}
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)
    (hinc' : ∀ (y : C') (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom n' y).obj d) j => sComp (constSimplex (inc' j) d) x)
    {F : SimplicialNerve C ⟶ SimplicialNerve C'} (hF : F.app _ (vertexOf m') = vertexOf n')
    (hFinc : ∀ j, F.app (op ⦋1⦌) ((ofNerve C).app (op ⦋1⦌) (ComposableArrows.mk₁ (inc j))) =
      (ofNerve C').app (op ⦋1⦌) (ComposableArrows.mk₁ (inc' j)))
    {p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C}
    (hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p = SSet.const (vertexOf (m j)))
    (hq : ∀ j, (SSet.const (vertexOf (m j)) : (Δ[0] : SSet.{max u v}) ⟶ _) ≫ F =
      SSet.const (vertexOf (n j))) :
    HasPreservedColimit F p := by
  obtain ⟨c, hc, hce⟩ := exists_isStronglyInitial_coproduct_edges j₀ inc hinc p hp
  suffices h : ∀ q (hpF : p ≫ F = q), IsStronglyInitial ((postcomp F hpF).app _ c) from
    ⟨c, hc, h _ rfl⟩
  intro q hpF
  have hp' : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ q =
      SSet.const (vertexOf (n j)) := fun j => by rw [← hpF, reassoc_of% (hp j), hq]
  obtain ⟨c', hc', hce'⟩ := exists_isStronglyInitial_coproduct_edges j₀ inc' hinc' q hp'
  suffices h : (postcomp F hpF).app _ c = c' from h ▸ hc'
  refine eq_of_restrictTo_eq j₀ fun j => ?_
  obtain ⟨a₀, a₁, ha⟩ := hce j
  obtain ⟨b₀, b₁, hb⟩ := hce' j
  have key : (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) (hp' j)).app _
      ((postcomp F hpF).app _ c) =
      (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) (hp' j)).app _ c' := by
    have e : restrictTo _ (hp j) ≫ postcomp F (hq j) = postcomp F hpF ≫ restrictTo _ (hp' j) :=
      restrictTo_postcomp F _ (hp j) hpF (hq j)
    rw [← NatTrans.comp_app_apply, ← e, NatTrans.comp_app_apply, ha, hb]
    refine altSlice.obj_ext ((Category.assoc _ _ _).trans ?_) ?_
    · congr 1
      rw [Category.assoc, SSet.yonedaEquiv_symm_comp, hFinc]
    · exact (const_comp _ _).trans (congrArg SSet.const hF)
  have back : ∀ {r : (Δ[0] : SSet.{max u v}) ⟶ SimplicialNerve C'}
      (h : (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) ≫ q = r)
      (x y : (altSlice q) _⦋0⦌), (restrictTo _ h).app _ x = (restrictTo _ h).app _ y →
        (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) rfl).app _ x =
          (restrictTo (Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j) rfl).app _ y := by
    rintro r rfl x y e
    exact e
  exact back (hp' j) _ _ key

open Coproduct in
/-- **A simplicial functor carrying a strict coproduct to a strict coproduct preserves the colimit
of the family.** -/
theorem hasPreservedColimit_coproduct {J : Type (max u v)} {m : J → C} {m' : C}
    (inc : ∀ j, m j ⟶ m')
    (hinc : ∀ (y : C) (d : SimplexCategoryᵒᵖ),
      Function.Bijective fun (x : (sHom m' y).obj d) j => sComp (constSimplex (inc j) d) x)
    (hinc' : ∀ (y : C') (d : SimplexCategoryᵒᵖ), Function.Bijective fun
      (x : (sHom (G.obj m') y).obj d) j =>
        sComp (constSimplex ((underlying G).map (inc j)) d) x)
    (p : (∐ fun _ : J => (Δ[0] : SSet.{max u v})) ⟶ SimplicialNerve C)
    (hp : ∀ j, Sigma.ι (fun _ : J => (Δ[0] : SSet.{max u v})) j ≫ p =
      SSet.const (vertexOf (m j))) :
    HasPreservedColimit (mapOfEnriched G) p := by
  have hvert : ∀ x : C, (mapOfEnriched G).app _ (vertexOf x) = vertexOf (G.obj x) := fun x =>
    enrichedFunctor_ext_of_sigma fun ⟨a⟩ ⟨b⟩ d w => by
      refine Eq.trans (congrArg (fun s : Σ A B : C, (sHom A B).obj d =>
        (⟨G.obj s.1, G.obj s.2.1, (G.map _ _).app d s.2.2⟩ : Σ A B : C', (sHom A B).obj d))
        (vertexOf_sigma x a b w)) ?_
      refine Eq.trans ?_ (vertexOf_sigma (G.obj x) a b w).symm
      exact congrArg (fun z => (⟨_, _, z⟩ : Σ A B : C', (sHom A B).obj d))
        (congrArg (fun φ => φ.app d PUnit.unit) (G.map_id x))
  rcases isEmpty_or_nonempty J with hem | ⟨⟨j₀⟩⟩
  · obtain ⟨c, hc⟩ := exists_isStronglyInitial_coproduct inc hinc p hp
    have : IsEmpty ((∐ fun _ : J => (Δ[0] : SSet.{max u v})) _⦋0⦌) :=
      ⟨fun y => hem.elim (Cofan.inj_jointly_surjective_of_isColimit
        (isColimitCofanMkObjOfIsColimit ((evaluation _ _).obj _) _ _ (coproductIsCoproduct _))
        y).choose⟩
    have hi : IsStronglyInitial ((mapOfEnriched G).app _ (vertexOf m')) := by
      rw [hvert]
      exact isStronglyInitial_of_initial (G.obj m') (fun y d =>
        { default := Function.surjInv (hinc' y d).2 isEmptyElim
          uniq := fun x => (hinc' y d).1 (funext isEmptyElim) }) _ rfl
    exact FiniteColimit.exists_of_isEmpty (mapOfEnriched G)
      (isStronglyInitial_of_initial m' (fun y d =>
        { default := Function.surjInv (hinc y d).2 isEmptyElim
          uniq := fun x => (hinc y d).1 (funext isEmptyElim) }) _ rfl) hi p
  refine hasPreservedColimit_of_inclusions j₀ hinc hinc' (hvert m') (fun j => ?_) hp
    fun j => (const_comp _ _).trans (congrArg SSet.const (hvert (m j)))
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (ofNerve_comp_mapOfEnriched G) (op ⦋1⦌))
    (ComposableArrows.mk₁ (inc j))).trans (congrArg ((ofNerve C').app _) ?_)
  exact ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm

end CoherentNerve
