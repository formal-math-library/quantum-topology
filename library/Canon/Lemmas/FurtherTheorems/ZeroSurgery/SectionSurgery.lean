/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold3.CircleFlow
import Canon.Lemmas.FurtherProofs.ContactClass.BoundaryTwist.SharedSurgery

/-!
# Surgery on a section of a fibration over the circle

A closed curve in a three-manifold that crosses every fibre of a fibration over the circle once is
the dual knot of the binding of an open book: two dual surgeries on the curve give a manifold with
an open book, and the surgery on its binding framed by the pages is the fibration.

## Main results

* `FurtherTheorems.ZeroSurgery.isOpenBook_of_isPageFramed`: the angle of a tube about a knot that is
  regular elsewhere is an open book.
* `FurtherTheorems.ZeroSurgery.exists_bindingSurgery`: a fibration with a section is a surgery on the
  binding of an open book.
-/

open Set FloerAnalysis HeegaardFloer Knot.Tube Manifold3 FurtherProofs.ContactClass
open scoped Manifold ContDiff

noncomputable section

namespace FurtherTheorems.ZeroSurgery

/-- **The open book of a regular angle.**  A map to the circle off a knot that is the angle of a
positive tube and has no critical point is the angle of an open book. -/
theorem isOpenBook_of_isPageFramed {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} {n : ℕ} {K : Knot.Link (𝓡 3) M n} {T : Knot.Tube K}
    (hT : T.PreservesOrientation o) {ρ : M → ℂ}
    (hρ : ∀ x ∉ ⋃ i, range (K i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0) (hρT : IsPageFramed K ρ T) :
    IsSupportingOpenBook.IsOpenBook o K ρ := by
  obtain ⟨H, hH, hadd, ⟨-, h0, hK, hturn⟩, -⟩ := FarFloer.Contact.exists_pageTurn hρ hρT
  have hinv : ∀ t x, x ∉ ⋃ i, range (K i) → H t x ∉ ⋃ i, range (K i) := fun t x hx h => hx <| by
    have h' := hK (-t) _ h
    change H (-t) (H t x) = H t x at h'
    rw [← hadd, neg_add_cancel] at h'
    exact ((h0 x).symm.trans h') ▸ h
  refine ⟨hρ, ⟨fun x => ⟨ρ x, mem_sphere_zero_iff_norm.2 (hρ x x.2).2.1⟩, fun _ => rfl, ?_⟩,
    T, hT, hρT⟩
  refine isFiberBundle_of_flow _ (Continuous.subtype_mk ?_ _)
    (fun t x => ⟨H t x, hinv t x x.2⟩) ?_ (fun x => Subtype.ext (h0 x))
    (fun s t x => Subtype.ext (hadd s t x).symm)
    fun s x => Subtype.ext (hturn s x x.2)
  · exact continuous_iff_continuousAt.2 fun x =>
      (hρ x x.2).1.continuousAt.comp continuous_subtype_val.continuousAt
  · exact (hH.continuous.comp (continuous_fst.prodMk
      (continuous_subtype_val.comp continuous_snd))).subtype_mk _

/-- **Surgery on a section.**  A submersion `q` of a three-manifold to the circle, with a positive
tube on which it is minus the longitude, is the fibration of a surgery on the binding of an open
book. -/
theorem exists_bindingSurgery {N : BasedThreeManifold} {J : Knot.Link (𝓡 3) N.carrier 1}
    {T : Knot.Tube J} (hT : T.PreservesOrientation N.orientation)
    (hb : N.basepoint ∉ T.closedTube) {q : N.carrier → ℂ} (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ q)
    (h₁ : ∀ x, ‖q x‖ = 1) (hd : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℂ) q x ≠ 0)
    (hqT : ∀ t w, q (T 0 (t, w)) = Complex.exp (-(t : ℂ) * Complex.I)) :
    ∃ (X : BasedThreeManifold) (K : Knot.Link (𝓡 3) X.carrier 1) (ρ : X.carrier → ℂ)
      (S : BindingSurgery X K ρ), IsSupportingOpenBook.IsOpenBook X.orientation K ρ ∧
        (⟨S.result, S.fibration⟩ : Σ Y : BasedThreeManifold, Y.carrier → ℂ) = ⟨N, q⟩ := by
  have hcore : ∀ {Y : BasedThreeManifold} {L : Knot.Link (𝓡 3) Y.carrier 1} (S : Knot.Tube L),
      Y.basepoint ∉ S.closedTube → Y.basepoint ∉ range (L 0) := by
    rintro Y L S hS ⟨t, ht⟩
    exact hS (S.mem_closedTube_iff_one.2 ⟨(t, 0), by simp, (S.core 0 t).trans ht⟩)
  obtain ⟨X₀, ⟨D₀⟩⟩ := exists_dualTube T hT (hcore T hb)
  have hb₀ := D₀.basepoint_notMem hb
  obtain ⟨X, ⟨D₁⟩⟩ := exists_dualTube D₀.tube D₀.preservesOrientation (hcore _ hb₀)
  let D := D₀.last hT D₁
  let ρ : X.carrier → ℂ := fun x => q (D₀.toBase (D₁.toBase x))
  have hD : ∀ y, ρ (D.toBase y) = q y := fun y =>
    congrArg q ((D₁.toBase.trans D₀.toBase).apply_symm_apply y)
  have hρT : IsPageFramed D₁.knot ρ D₁.tube := fun i t w hw => by
    have h := D.toBase_dualPolarMap (dualTurn.symm (t, Complex.log w))
    rw [dualTurn.apply_symm_apply, dualPolarMap_log (p := (t, w)) hw] at h
    rw [Subsingleton.elim i 0, ← h, hD]
    refine (hqT _ _).trans ?_
    change Complex.exp (-((-(Complex.log w).im : ℝ) : ℂ) * Complex.I) = _
    rw [eq_div_iff (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw)), Complex.log_im,
      Complex.ofReal_neg, neg_neg, mul_comm, Complex.norm_mul_exp_arg_mul_I]
  have hρ : ∀ x ∉ ⋃ i, range (D₁.knot i), ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x ∧ ‖ρ x‖ = 1 ∧
      mfderiv (𝓡 3) 𝓘(ℝ, ℂ) ρ x ≠ 0 := fun x hx => by
    have hx₁ : x ∉ range (D₁.knot 0) := fun h => hx (mem_iUnion.2 ⟨0, h⟩)
    have hl : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (D₀.toBase ∘ D₁.toBase) x :=
      IsLocalDiffeomorphAt.comp _ _ (D₁.isLocalDiffeomorphAt_toBase hx₁)
        (D₀.isLocalDiffeomorphAt_toBase fun h => hx₁ ((D₁.toBase_mem_core_iff x).1 h))
    refine ⟨(hq _).comp x hl.contMDiffAt, h₁ _, fun h0 => hd (D₀.toBase (D₁.toBase x)) ?_⟩
    change mfderiv (𝓡 3) 𝓘(ℝ, ℂ) (q ∘ (D₀.toBase ∘ D₁.toBase)) x = 0 at h0
    rw [mfderiv_comp x ((hq _).mdifferentiableAt (by simp)) (hl.mdifferentiableAt (by simp))] at h0
    ext v
    obtain ⟨u, rfl⟩ := (hl.mfderivToContinuousLinearEquiv (by simp)).surjective v
    exact congrArg (fun A => A u) h0
  have hB : IsSupportingOpenBook.IsOpenBook X.orientation D₁.knot ρ :=
    isOpenBook_of_isPageFramed D₁.preservesOrientation hρ hρT
  obtain ⟨u⟩ := nonempty_crossField D hB hρT
  refine ⟨X, D₁.knot, ρ, dualSurgery D hB D₁.preservesOrientation hρT (D₁.basepoint_notMem hb₀) u,
    hB, ?_⟩
  have key : dualAngle D ρ = q := funext fun y => by
    by_cases hy : y ∈ range (J 0)
    · obtain ⟨t, rfl⟩ := hy
      rw [← T.core 0 t, hqT]
      exact dualAngle_apply D hρT (t, 0)
    · exact (dualAngle_of_notMem D hy).trans (hD y)
  exact congrArg (Sigma.mk N) key

end FurtherTheorems.ZeroSurgery

end
