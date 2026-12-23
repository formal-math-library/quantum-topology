/-
Discs in the cotangent bundle of the sphere depend on the almost complex structure there alone.
-/
import Canon.Lemmas.KnotContact.SphereDisc.Disc

/-!
# Structures with the same values on the cotangent bundle of the sphere

Two fields of linear maps that agree on the tangent vectors of the cotangent bundle of the sphere
have the same discs there, and the same linearised equations.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace
open Complex (I)

noncomputable section

namespace KnotContact

open Compactness

variable {j j' : Phase → Phase →L[ℝ] Phase}

theorem fderiv_orientedLine_eq_self {l v : Phase} (hl : l ∈ cotangentSphere)
    (hv : v ∈ lineTangent l) : fderiv ℝ orientedLine l v = v := by
  have hx : l.2 ≠ 0 := norm_ne_zero_iff.1 (hl.1 ▸ one_ne_zero)
  have h0 := orientedLine_eq_self hl
  have h1 : direction l = l.2 := congrArg Prod.snd h0
  have h2 : level l = 0 := by rw [level, h1, real_inner_comm, hl.2]
  have h3 : contactLift l v + heightVector l (⟪l.2, v.1⟫ * I) = v := by
    rw [contactLift_apply, h0, hl.1, h2, heightVector_apply, h1]
    refine Prod.ext ?_ ?_ <;> simp [scaleFibre, reebFlow, lineVector_apply]
  conv_lhs => rw [← h3]
  rw [map_add, fderiv_orientedLine_contactLift hx (h0.symm ▸ hv),
    fderiv_orientedLine_heightVector hx, add_zero]

/-- The linearised equations at a map to the cotangent bundle of the sphere are the same. -/
theorem linearisedAlong_eq_of_eqOn (hj : ContDiffOn ℝ ∞ j {l | l.2 ≠ 0})
    (hj' : ContDiffOn ℝ ∞ j' {l | l.2 ≠ 0})
    (h : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, j l v = j' l v) {k : ℕ} {x : Fin k → ℝ}
    {u V : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (puncturedHalf x))
    (hul : ∀ z ∈ puncturedHalf x, u z ∈ cotangentSphere)
    (hV : ContDiffOn ℝ ∞ V (puncturedHalf x))
    (hVl : ∀ z ∈ puncturedHalf x, V z ∈ lineTangent (u z)) {z : ℂ} (hz : z ∈ puncturedHalf x) :
    linearisedAlong j u V z = linearisedAlong j' u V z := by
  have h0 : (u z).2 ≠ 0 := norm_ne_zero_iff.1 ((hul z hz).1 ▸ one_ne_zero)
  have ho : ∀ᶠ y : Phase in 𝓝 (u z), y.2 ≠ 0 :=
    (isOpen_ne_fun continuous_snd continuous_const).mem_nhds h0
  have hP := (contDiffAt_orientedLine h0).differentiableAt (by simp)
  have hdP : DifferentiableAt ℝ (fderiv ℝ orientedLine) (u z) :=
    ((contDiffAt_orientedLine h0).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
  have hu' := differentiableWithinAt_half hu hz
  have hV' := differentiableWithinAt_half hV hz
  have hl := orientedLine_eq_self (hul z hz)
  set b := fderivWithin ℝ u upperHalf z I
  have hbu : fderiv ℝ orientedLine (u z) b = b :=
    fderiv_orientedLine_eq_self (hul z hz) (fderivWithin_mem_lineTangent hu hul hz I)
  have key {j : Phase → Phase →L[ℝ] Phase} (hj : ContDiffOn ℝ ∞ j {l | l.2 ≠ 0}) : HasFDerivAt
      (fun y => j (orientedLine y) (fderiv ℝ orientedLine y b)) _ (u z) :=
    HasFDerivAt.clm_apply (HasFDerivAt.comp (g := j) (u z) (((hj.contDiffAt
      (hl.symm ▸ ho)).differentiableAt (by simp)).hasFDerivAt) hP.hasFDerivAt)
        (hdP.hasFDerivAt.clm_apply (hasFDerivAt_const b _))
  have h1 := congrArg (· (V z)) ((key hj).unique ((key hj').congr_of_eventuallyEq (ho.mono
    fun y hy => h _ (orientedLine_mem_cotangentSphere hy) _ (fderiv_orientedLine_mem hy b))))
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, zero_apply,
    map_zero, zero_add, hl, hbu, fderiv_orientedLine_eq_self (hul z hz) (hVl z hz)] at h1
  have h2 : HasFDerivWithinAt (fun z => fderiv ℝ orientedLine (u z) (V z)) _ upperHalf z :=
    (HasFDerivAt.comp_hasFDerivWithinAt (g := fderiv ℝ orientedLine) z hdP.hasFDerivAt
      hu'.hasFDerivWithinAt).clm_apply hV'.hasFDerivWithinAt
  have h3 := DFunLike.congr_fun (h2.fderivWithin (uniqueDiffOn_upperHalf z hz.1)) I
  rw [(eventuallyEq_of_mem (puncturedHalf_mem_nhdsWithin hz) fun z hz =>
    fderiv_orientedLine_eq_self (hul z hz) (hVl z hz)).fderivWithin_eq
      (fderiv_orientedLine_eq_self (hul z hz) (hVl z hz))] at h3
  have h4 (j : Phase → Phase →L[ℝ] Phase) : j (u z) (fderivWithin ℝ V upperHalf z I) =
      j (u z) (fderiv ℝ orientedLine (u z) (fderivWithin ℝ V upperHalf z I)) +
        j (u z) (fderiv ℝ (fderiv ℝ orientedLine) (u z) (V z) b) := by
    rw [← map_add, ← sub_eq_zero.1 (formCurl_fderiv_orientedLine h0 b (V z))]
    exact congrArg _ h3
  have h5 := fderiv_orientedLine_mem h0 (fderivWithin ℝ V upperHalf z I)
  rw [hl] at h5
  rw [linearisedAlong, linearisedAlong, h4 j, h4 j', h _ (hul z hz) _ h5, add_assoc, add_assoc,
    add_assoc, add_assoc, h1]

/-- A map to the cotangent bundle of the sphere is regular for both fields or for none. -/
theorem isSphereRegular_congr (hj : ContDiffOn ℝ ∞ j {l | l.2 ≠ 0})
    (hj' : ContDiffOn ℝ ∞ j' {l | l.2 ≠ 0})
    (h : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, j l v = j' l v) {S : ℝ → Submodule ℝ Phase}
    {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase} (hu : ContDiffOn ℝ ∞ u (puncturedHalf x))
    (hul : ∀ z ∈ puncturedHalf x, u z ∈ cotangentSphere) :
    IsSphereRegular S j x u ↔ IsSphereRegular S j' x u :=
  forall₂_congr fun f _ => exists_congr fun V => and_congr_right fun hV =>
    forall₂_congr fun z hz => by
      rw [linearisedAlong_eq_of_eqOn hj hj' h hu hul hV.contDiffOn hV.mem hz]

/-- The discs for both fields are the same. -/
theorem IsSphereDisc.congr {Λ : Set Phase} {k : ℕ} {x : Fin k → ℝ} {u : ℂ → Phase}
    {lift : ℝ → Phase} {b : Option (Fin k) → Phase} {ℓ : Option (Fin k) → ℝ}
    (D : IsSphereDisc Λ j x u lift b ℓ)
    (h : ∀ l ∈ cotangentSphere, ∀ v ∈ lineTangent l, j l v = j' l v) :
    IsSphereDisc Λ j' x u lift b ℓ where
  __ := D
  holomorphic z hz := by
    rw [← h _ (D.mem z hz) _ (fderivWithin_mem_lineTangent D.contDiffOn D.mem hz I)]
    exact D.holomorphic z hz

end KnotContact

end
