import Canon.Lemmas.Jacobi.Invariance.Variation
import Canon.Published3.ProperLink.Isotopy

/-!
# Smooth families of closed curves in space

A smooth family of embedded closed curves of period `2π` in three-space is a smooth isotopy of links
that have one circle and no arcs.

## Main definitions

* `Published3.Links.Jacobi.curveFamilyEquiv`: the bijection.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Published3.Links.Jacobi

open _root_.Jacobi.Convergence (Space)
open _root_.Jacobi.Invariance (CurveFamily)

/-- The differential of a curve in space vanishes exactly when its derivative does. -/
theorem mfderiv_eq_zero_iff {f : ℝ → Space} {t : ℝ} :
    mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Space) f t = 0 ↔ deriv f t = 0 := by
  rw [mfderiv_eq_fderiv]
  exact ⟨fun h => fderiv_apply_one_eq_deriv.symm.trans (DFunLike.congr_fun h 1),
    fun h => ContinuousLinearMap.ext_ring (fderiv_apply_one_eq_deriv.trans h)⟩

/-- The curves of a family, as links with one circle and no arcs. -/
def link (Γ : CurveFamily) (u : ℝ) :
    Clasper.Link 𝓘(ℝ, Space) Space (a := 0) (fun e => e.1.elim0) 1 where
  toFun _ := Γ.curve u
  contMDiff' _ := (Γ.contDiff_curve u).contMDiff
  periodic' _ := Γ.periodic u
  mfderiv_ne_zero' _ t h := Γ.immersion u t (mfderiv_eq_zero_iff.1 h)
  injective' i j s t h := ⟨Subsingleton.elim i j, Γ.embedded u s t h⟩
  arc i := i.elim0
  arc_zero' i := i.elim0
  arc_one' i := i.elim0
  arc_contMDiff' i := i.elim0
  arc_mfderiv_ne_zero' i := i.elim0
  arc_injective' i := i.elim0
  arc_ne_circle' i := i.elim0
  arc_mem_boundary_iff' i := i.elim0
  arc_transverse' i := i.elim0
  circle_mem_interior' _ _ := BoundarylessManifold.isInteriorPoint

/-- **Smooth families of closed curves** in space are smooth isotopies of links with one circle and
no arcs. -/
def curveFamilyEquiv : CurveFamily ≃
    {F : ℝ → Clasper.Link 𝓘(ℝ, Space) Space (a := 0) (fun e => e.1.elim0) 1 //
      ProperLink.IsIsotopy F} where
  toFun Γ := ⟨link Γ, fun i => i.elim0, fun _ => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact Γ.smooth.contMDiff⟩
  invFun F :=
    { curve := fun u => (F.1 u).toFun 0
      smooth := by
        have h := F.2.contMDiff_circle 0
        rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
        exact h.contDiff
      periodic := fun u => (F.1 u).periodic 0
      immersion := fun u t h => (F.1 u).mfderiv_ne_zero 0 t (mfderiv_eq_zero_iff.2 h)
      embedded := fun u s t h => ((F.1 u).injective h).2 }
  left_inv _ := rfl
  right_inv F := Subtype.ext <| funext fun u => Clasper.Link.ext (fun i => i.elim0) fun j s => by
    rw [Subsingleton.elim j 0]
    rfl

end Published3.Links.Jacobi
