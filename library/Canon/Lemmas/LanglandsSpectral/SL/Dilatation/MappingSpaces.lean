import Canon.Lemmas.DerivedGeometry.AnimatedDG.ResolutionComparison
import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.Postnikov.MappingFibration
import Canon.Lemmas.LanglandsSpectral.SL.Dilatation.Algebra

/-!
# Mapping spaces in the dilatation

For a cell extension `E` of a connective `R` and a surjection `f : S ⟶ T` with a linear section,
the maps out of `E` into `S` map by a Kan fibration to the compatible pairs of maps out of `R` into
`S` and out of `E` into `T`.  The universal property of the dilatation holds on every simplex of
maps.

## Main results

* `LanglandsSpectral.Dilatation.fibration_mapsCorner`: the fibration.
* `LanglandsSpectral.Dilatation.existsUnique_lift_forms`: the universal property on simplices.
-/

universe u

open CategoryTheory Limits Opposite Simplicial SimplicialCategory HomotopicalAlgebra
  DerivedGeometry CommDGAlgCat
open SSet.modelCategoryQuillen

noncomputable section

namespace LanglandsSpectral.Dilatation

variable {k : Type u} [CommRing k] [Algebra ℚ k]

omit [Algebra ℚ k] in
/-- A map of semifree algebras as a constant simplex of maps, on the underlying maps. -/
theorem mapsUnderFormsEquiv_constSimplex {X Y : (semifreeAlgebras k).Obj} (f : X.1 ⟶ Y.1)
    (d : SimplexCategoryᵒᵖ) :
    mapsUnderFormsEquiv X.1 Y.1 d (CoherentNerve.constSimplex (homOfMap f) d) =
      f ≫ constants Y.1 d := by
  refine (mapsUnderFormsEquiv_map _ _).trans ?_
  rw [mapsUnderFormsEquiv_homOfMap, Category.assoc, constants_map]

section Corner

variable {R S T : CommDGAlgCat.{u} k} (E : CellExtension R) (f : S ⟶ T)

/-- The map to the compatible pairs. -/
def mapsCorner : (mapsUnderForms E.total S : SSet.{u}) ⟶
    pullback (mapsPostcomp R f) (mapsPrecomp T E.incl) :=
  pullback.lift (mapsPrecomp S E.incl) (mapsPostcomp E.total f) (by
    ext d φ
    apply (mapsUnderFormsEquiv R T d).injective
    refine (mapsUnderFormsEquiv_postcomp f d _).trans (Eq.trans ?_
      (mapsUnderFormsEquiv_mapsPrecomp T E.incl d _).symm)
    exact (congrArg (· ≫ _) (mapsUnderFormsEquiv_mapsPrecomp S E.incl d φ)).trans
      ((Category.assoc _ _ _).trans (congrArg (E.incl ≫ ·)
        (mapsUnderFormsEquiv_postcomp f d φ).symm)))

/-- **The map to the compatible pairs is a Kan fibration.** -/
theorem fibration_mapsCorner (hneg : ∀ m : ℤ, m < 0 → ∀ a ∈ R.obj.deg m, a = 0)
    {h : zeroCycles S} {s : T.obj.carrier →ₗ[k] S.obj.carrier}
    {D : S.obj.carrier →ₗ[k] S.obj.carrier} (H : IsSplitQuotient f h s D) :
    Fibration (mapsCorner E f) := by
  refine SSet.fibration_of_horn_lifting _ fun n v x hx b hb => ?_
  let φ : R ⟶ (tensorForms S).obj (op ⦋n + 1⦌) :=
    mapsUnderFormsEquiv R S _ (SSet.yonedaEquiv (b ≫ pullback.fst _ _))
  let t : E.total ⟶ (tensorForms T).obj (op ⦋n + 1⦌) :=
    mapsUnderFormsEquiv E.total T _ (SSet.yonedaEquiv (b ≫ pullback.snd _ _))
  let g (j : Fin (n + 2)) (hj : j ≠ v) : E.total ⟶ (tensorForms S).obj (op ⦋n⦌) :=
    mapsUnderFormsEquiv E.total S _ (SSet.yonedaEquiv (x j hj))
  have hg (j : Fin (n + 2)) (hj : j ≠ v) :
      E.incl ≫ g j hj = φ ≫ (tensorForms S).map (SimplexCategory.δ j).op := by
    have e := congrArg (fun y => mapsUnderFormsEquiv R S _ (SSet.yonedaEquiv
      (y ≫ pullback.fst _ _))) (hb j hj)
    simp only [Category.assoc, mapsCorner, pullback.lift_fst] at e
    rw [SSet.yonedaEquiv_comp, mapsUnderFormsEquiv_mapsPrecomp,
      SSet.stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ] at e
    exact e.trans (mapsUnderFormsEquiv_map ..)
  have hgt (j : Fin (n + 2)) (hj : j ≠ v) : g j hj ≫ (tensorFormsHom f).app _ =
      t ≫ (tensorForms T).map (SimplexCategory.δ j).op := by
    have e := congrArg (fun y => mapsUnderFormsEquiv E.total T _ (SSet.yonedaEquiv
      (y ≫ pullback.snd _ _))) (hb j hj)
    simp only [Category.assoc, mapsCorner, pullback.lift_snd] at e
    rw [SSet.yonedaEquiv_comp, mapsUnderFormsEquiv_postcomp,
      SSet.stdSimplex.yonedaEquiv_δ_comp, SimplicialObject.δ] at e
    exact e.trans (mapsUnderFormsEquiv_map ..)
  have hRt : φ ≫ (tensorFormsHom f).app _ = E.incl ≫ t := by
    have e := congrArg (fun y => mapsUnderFormsEquiv R T _ (SSet.yonedaEquiv y))
      (congrArg (b ≫ ·) (pullback.condition (f := mapsPostcomp R f) (g := mapsPrecomp T E.incl)))
    simp only [← Category.assoc, SSet.yonedaEquiv_comp] at e
    exact (mapsUnderFormsEquiv_postcomp f _ _).symm.trans
      (e.trans (mapsUnderFormsEquiv_mapsPrecomp ..))
  let C : Option {j // j ≠ v} → CommDGAlgCat.{u} k := fun o =>
    o.elim ((tensorForms T).obj (op ⦋n + 1⦌)) fun _ => (tensorForms S).obj (op ⦋n⦌)
  let p : ∀ o, (tensorForms S).obj (op ⦋n + 1⦌) ⟶ C o := fun o =>
    match o with
    | none => (tensorFormsHom f).app _
    | some j => (tensorForms S).map (SimplexCategory.δ j.1).op
  let F : ∀ o, E.total ⟶ C o := fun o =>
    match o with
    | none => t
    | some j => g j.1 j.2
  obtain ⟨G, hG₁, hG₂⟩ := CellExtension.exists_lift E φ hneg p F
    (fun o => by
      cases o with
      | none => exact hRt.symm
      | some j => exact hg j.1 j.2)
    (fun i => by
      let y : Fin (n + 2) → formsPart S (E.degree i : ℤ) _⦋n⦌ := fun j =>
        if hj : j ≠ v then
          ⟨(g j hj).hom.toAlgHom (E.gen i), (g j hj).hom.map_mem (E.gen_mem i)⟩
        else 0
      have hyj (j : Fin (n + 2)) (hj : j ≠ v) : y j =
          ⟨(g j hj).hom.toAlgHom (E.gen i), (g j hj).hom.map_mem (E.gen_mem i)⟩ := dif_pos hj
      have hy : IsHorn v y := by
        cases n with
        | zero => trivial
        | succ m =>
          intro a c hac hc ha
          have e := congrArg SSet.yonedaEquiv
            (hx a.castSucc c.succ ha hc (Fin.castSucc_lt_succ_iff.2 hac))
          rw [SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp] at e
          simp only [Fin.pred_succ, Fin.castPred_castSucc] at e
          have e' := congrArg (mapsUnderFormsEquiv E.total S (op ⦋m⦌)) e
          simp only [SimplicialObject.δ] at e'
          rw [hyj _ ha, hyj _ hc]
          exact Subtype.ext (congrArg
            (fun t : E.total ⟶ (tensorForms S).obj (op ⦋m⦌) => t.hom.toAlgHom (E.gen i))
            ((mapsUnderFormsEquiv_map ..).symm.trans
              (e'.trans (mapsUnderFormsEquiv_map ..)))).symm
      obtain ⟨z, hz, hfz, hjz⟩ := exists_horn_preimage f v (t.hom.map_mem (E.gen_mem i))
        ((H.tensor ((polynomialForms k).obj (op ⦋n + 1⦌))).surjective _) hy fun j hj => by
          rw [hyj j hj]
          exact congrArg (fun F : E.total ⟶ _ => F.hom.toAlgHom (E.gen i)) (hgt j hj)
      refine ⟨z, hz, fun o => ?_⟩
      cases o with
      | none => exact hfz
      | some j => exact (hjz j.1 j.2).trans (congrArg Subtype.val (hyj j.1 j.2)))
    fun m z hz hz₀ hdz => by
      obtain ⟨c, hc, hfc, hjc, hdc⟩ := exists_horn_kernel_primitive_maps f v hz (hz₀ none)
        (fun j hj => hz₀ (some ⟨j, hj⟩)) hdz
      refine ⟨c, hc, fun o => ?_, hdc⟩
      cases o with
      | none => exact hfc
      | some j => exact hjc j.1 j.2
  refine ⟨SSet.yonedaEquiv.symm ((mapsUnderFormsEquiv E.total S _).symm G), fun j hj =>
    SSet.yonedaEquiv.injective ?_, pullback.hom_ext (SSet.yonedaEquiv.injective ?_)
      (SSet.yonedaEquiv.injective ?_)⟩
  · rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv E.total S (op ⦋n⦌)).injective
    rw [SimplicialObject.δ, mapsUnderFormsEquiv_map, Equiv.apply_symm_apply]
    exact hG₂ (some ⟨j, hj⟩)
  · rw [Category.assoc, mapsCorner, pullback.lift_fst, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv R S _).injective
    rw [mapsUnderFormsEquiv_mapsPrecomp, Equiv.apply_symm_apply]
    exact hG₁
  · rw [Category.assoc, mapsCorner, pullback.lift_snd, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    apply (mapsUnderFormsEquiv E.total T _).injective
    rw [mapsUnderFormsEquiv_postcomp, Equiv.apply_symm_apply]
    exact hG₂ none

end Corner

section Simplices

variable {R B C S S' : CommDGAlgCat.{u} k} {q : B ⟶ C} {h : zeroCycles B}
  {s : C.obj.carrier →ₗ[k] B.obj.carrier} {D : B.obj.carrier →ₗ[k] B.obj.carrier}
  (H : IsSplitQuotient q h s D) (E : CellExtension R) {ι : R ⟶ B} {β : E.total ⟶ C}
  (hβ : E.incl ≫ β = ι ≫ q) {qS : S ⟶ S'} {hS : zeroCycles S}
  {sS : S'.obj.carrier →ₗ[k] S.obj.carrier} {DS : S.obj.carrier →ₗ[k] S.obj.carrier}
  (HS : IsSplitQuotient qS hS sS DS) {v : B ⟶ S} (hv : v.hom.toAlgHom h.1 = hS.1) {w : C ⟶ S'}
  (hvw : v ≫ qS = q ≫ w) (d : SimplexCategoryᵒᵖ)

include hvw in
omit [Algebra ℚ k] in
theorem constants_comp_eq :
    (v ≫ constants S d) ≫ (tensorFormsHom qS).app d = q ≫ w ≫ constants S' d := by
  rw [Category.assoc, constants_tensorFormsHom, reassoc_of% hvw]

include HS hv hvw in
/-- **The universal property of the dilatation on simplices of maps.** -/
theorem existsUnique_lift_forms (ψ : E.total ⟶ (tensorForms S).obj d)
    (h₀ : E.incl ≫ ψ = ι ≫ v ≫ constants S d)
    (h₁ : ψ ≫ (tensorFormsHom qS).app d = β ≫ w ≫ constants S' d) :
    ∃! G : (cells H E hβ).total ⟶ (tensorForms S).obj d,
      (cells H E hβ).incl ≫ G = v ≫ constants S d ∧ fromCells H E hβ ≫ G = ψ :=
  existsUnique_lift H E hβ (HS.tensor ((polynomialForms k).obj d))
    (v := v ≫ constants S d) (congrArg (constants S d).hom.toAlgHom hv)
    (constants_comp_eq hvw d) ψ h₀ h₁

include HS hv hvw in
/-- Simplices of maps out of the dilatation agree with `β` in the quotient. -/
theorem fromCells_comp_quotient_forms (G : (cells H E hβ).total ⟶ (tensorForms S).obj d)
    (hG : (cells H E hβ).incl ≫ G = v ≫ constants S d) :
    fromCells H E hβ ≫ G ≫ (tensorFormsHom qS).app d = β ≫ w ≫ constants S' d :=
  fromCells_comp_quotient H E hβ (HS.tensor ((polynomialForms k).obj d))
    (v := v ≫ constants S d) (congrArg (constants S d).hom.toAlgHom hv)
    (constants_comp_eq hvw d) G hG

end Simplices

end LanglandsSpectral.Dilatation
