import Canon.Lemmas.InfinityCat.OverSliceColimit
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Colimits in the pullback of a fat slice

For a map `F : C ⟶ D` of quasicategories and a diagram `t : Y ⟶ D`, let `E` be a pullback of
the projection `D // t ⟶ D` along `F`.  A cocone in `E` over a colimit cocone of `C` that `F`
carries to a colimit cocone is a colimit cocone, and such a cocone lies over every such colimit.
For `Y` a point and `F` preserving colimits this is the way in which the comma category `F / d`
inherits the colimits of `C`.

## Main results

* `InfinityCat.IsColimitCocone.of_isPullback`: such cocones are colimit cocones.
* `InfinityCat.exists_isColimitCocone_of_isPullback`: colimits lift.
* `InfinityCat.hasColimitsOfShape_of_isPullback`: the pullback has the colimits of `C` that `F`
  preserves.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C D E K Y : SSet.{u}} [Quasicategory D] {F : C ⟶ D} {t : Y ⟶ D} {a : E ⟶ C}
  {b : E ⟶ altSliceOver t}

/-- A cocone in the pullback of a fat slice over a colimit cocone that `F` carries to a colimit
cocone is a colimit cocone. -/
theorem IsColimitCocone.of_isPullback (sq : IsPullback a b F (altSliceOver.forget t))
    {h : K ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌} (hx : ι₁ ≫ h = SSet.const x)
    (hh : IsColimitCocone (h ≫ a) (a.app _ x))
    (hF : IsColimitCocone ((h ≫ a) ≫ F) (F.app _ (a.app _ x))) : IsColimitCocone h x := by
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf h x rfl hx).2 fun n σ hσ ↦ ?_
  obtain ⟨G, g, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  have hv := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (h ≫ a) (a.app _ x)
    (Category.assoc _ _ _).symm (ι₁_comp_comp_eq_const _ hx)).1 hh
  rw [← altSlice.postcomp_app_coconeVertexOf a h x rfl hx] at hv
  let pa := altSlice.postcomp (p := ι₀ ≫ h) a rfl
  obtain ⟨uC, huC⟩ := hv n (altSlice.lift G g hG₀ hG₁ ≫ pa) (congrArg (pa.app _) hσ)
  obtain ⟨U, v, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq uC
  rw [altSlice.comp_lift, altSlice.lift_postcomp] at huC
  obtain ⟨hUG, hvg⟩ := altSlice.eq_of_lift_eq huC
  let p : K ⟶ altSliceOver t := (ι₀ ≫ h) ≫ b
  let pb := altSlice.postcomp (p := ι₀ ≫ h) b (rfl : _ = p)
  let pf := altSlice.postcomp (p := p) (altSliceOver.forget t) rfl
  have hp : ((ι₀ ≫ h) ≫ a) ≫ F = p ≫ altSliceOver.forget t := by
    simp only [p, Category.assoc, sq.w]
  let u := altSlice.lift U v hU₀ hU₁ ≫ altSlice.postcomp F hp
  have hu : ∂Δ[n + 1].ι ≫ u = (altSlice.lift G g hG₀ hG₁ ≫ pb) ≫ pf := by
    simp only [u, pb, pf]
    rw [← Category.assoc, altSlice.comp_lift, altSlice.lift_postcomp, altSlice.lift_postcomp,
      altSlice.lift_postcomp]
    congr 1 <;> simp only [hUG, hvg, Category.assoc, sq.w]
  have hx' : IsStronglyInitial (pf.app _ (pb.app _ (altSlice.coconeVertexOf h x rfl hx))) := by
    rw [altSlice.postcomp_app_coconeVertexOf b h x rfl hx,
      altSlice.postcomp_app_coconeVertexOf (altSliceOver.forget t) (h ≫ b) (b.app _ x)
        (Category.assoc _ _ _).symm (ι₁_comp_comp_eq_const _ hx)]
    refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf _ _ _ _).1 ?_
    rw [Category.assoc, ← sq.w, ← Category.assoc]
    convert hF using 1
    exact congrArg (fun φ : E ⟶ D ↦ φ.app _ x) sq.w.symm
  obtain ⟨τ, hτ, hτu⟩ := altSliceOver.exists_lift_altSlice p (altSlice.lift G g hG₀ hG₁ ≫ pb) u
    hu hx' fun m z hz ↦ by
      have hz0 : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m⦌ 0).op z =
          (boundaryVertex n 0).1 := by
        refine stdSimplex.ext _ _ fun j ↦ ?_
        have h0 : (0 : Fin (n + 2)) ∈ Set.range z := by
          by_contra h0
          exact hz ((mem_boundary_iff_notMem_range z).2 ⟨0, h0⟩)
        obtain ⟨i, hi⟩ := h0
        exact le_antisymm
          (((stdSimplex.objEquiv z).toOrderHom.monotone (Fin.zero_le i)).trans_eq hi)
          (Fin.zero_le _)
      rw [hz0]
      exact (congrArg (fun f ↦ f.app _ (boundaryVertex n 0)) hu).trans
        (congrArg (fun s ↦ pf.app _ (pb.app _ s)) hσ)
  obtain ⟨T, w, hT₀, hT₁, rfl⟩ := altSlice.exists_lift_eq τ
  simp only [pb, altSlice.comp_lift, altSlice.lift_postcomp] at hτ
  obtain ⟨hTG, hwg⟩ := altSlice.eq_of_lift_eq hτ
  simp only [u, altSlice.lift_postcomp] at hτu
  obtain ⟨hTU, hwv⟩ := altSlice.eq_of_lift_eq hτu
  refine ⟨altSlice.lift (sq.lift U T hTU.symm) (sq.lift v w hwv.symm) ?_ ?_, ?_⟩
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hU₀]; simp only [Category.assoc]
    · rw [Category.assoc, sq.lift_snd, hT₀]; simp only [p, Category.assoc]
  · refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hU₁, Category.assoc, sq.lift_fst]
    · rw [Category.assoc, sq.lift_snd, hT₁, Category.assoc, sq.lift_snd]
  · rw [altSlice.comp_lift]
    congr 1
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, hUG]
      · rw [Category.assoc, sq.lift_snd, hTG]
    · refine sq.hom_ext ?_ ?_
      · rw [Category.assoc, sq.lift_fst, hvg]
      · rw [Category.assoc, sq.lift_snd, hwg]

/-- A colimit that `F` preserves, of a diagram that lifts to the pullback of a fat slice, lifts
to a colimit in it. -/
theorem exists_isColimitCocone_of_isPullback (sq : IsPullback a b F (altSliceOver.forget t))
    (p : K ⟶ E) {h₀ : K ⊗ Δ[1] ⟶ C} {x₀ : C _⦋0⦌} (hp₀ : ι₀ ≫ h₀ = p ≫ a)
    (hh₀ : IsColimitCocone h₀ x₀) (hF : IsColimitCocone (h₀ ≫ F) (F.app _ x₀)) :
    ∃ (h : K ⊗ Δ[1] ⟶ E) (x : E _⦋0⦌),
      ι₀ ≫ h = p ∧ IsColimitCocone h x ∧ h ≫ a = h₀ ∧ a.app _ x = x₀ := by
  obtain ⟨k, y, hk, hky, hkf, hyf⟩ := altSliceOver.exists_isColimitCocone (p ≫ b)
    (h₀ := h₀ ≫ F) (x₀ := F.app _ x₀) (by
      rw [← Category.assoc, hp₀, Category.assoc, Category.assoc, sq.w]) hF
  obtain ⟨hy, -⟩ := id hky
  obtain ⟨hx₀, -⟩ := id hh₀
  let xm : Δ[0] ⟶ E := sq.lift (SSet.yonedaEquiv.symm x₀) (SSet.yonedaEquiv.symm y) (by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply, hyf])
  have e₁ : a.app _ (SSet.yonedaEquiv xm) = x₀ := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_fst, Equiv.apply_symm_apply]
  have e₂ : b.app _ (SSet.yonedaEquiv xm) = y := by
    rw [← SSet.yonedaEquiv_comp, sq.lift_snd, Equiv.apply_symm_apply]
  let h := sq.lift h₀ k hkf.symm
  have hx : ι₁ ≫ h = SSet.const (SSet.yonedaEquiv xm) := by
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, sq.lift_fst, hx₀, const_comp, e₁]
    · rw [Category.assoc, sq.lift_snd, hy, const_comp, e₂]
  refine ⟨h, _, sq.hom_ext ?_ ?_, IsColimitCocone.of_isPullback sq hx ?_ ?_, sq.lift_fst _ _ _, e₁⟩
  · rw [Category.assoc, sq.lift_fst, hp₀]
  · rw [Category.assoc, sq.lift_snd, hk]
  · rw [sq.lift_fst, e₁]; exact hh₀
  · rw [sq.lift_fst, e₁]; exact hF

/-- The pullback of a fat slice along a map that preserves colimits of a shape has the colimits
of that shape of the source of the map. -/
theorem hasColimitsOfShape_of_isPullback (sq : IsPullback a b F (altSliceOver.forget t))
    (hC : HasColimitsOfShape K C) (hF : PreservesColimitsOfShape K F) :
    HasColimitsOfShape K E := by
  intro p
  obtain ⟨h₀, x₀, hp₀, hh₀⟩ := hC (p ≫ a)
  have key := exists_isColimitCocone_of_isPullback sq p hp₀ hh₀ (hF h₀ x₀ hh₀)
  obtain ⟨h, x, hp, hh, -, -⟩ := key
  exact ⟨h, x, hp, hh⟩

end InfinityCat
