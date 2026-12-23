/-
Pushes of a new point in an embedded plane.
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.CutInduces
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.FootPush
import Mathlib.Analysis.Complex.CoveringMap

/-!
# Pushes in an embedded plane

A loop in a plane less a point is homotopic to a number of turns about the point. If the plane is
embedded in a surface, it is turned about the point by maps that rest far out. They push any other
point of the plane along the loop, and end in a map that is the identity near a given compact part
of the plane.

## Main results

* `FurtherProofs.FloerNaturality.Cut.exists_isFootPush_of_plane`.
-/

noncomputable section

open Set Filter Metric Topology Canon
open scoped Manifold ContDiff unitInterval Real
open Homeomorph (fixing)

namespace FurtherProofs.FloerNaturality

/-- The plane is turned about the origin by maps that rest off a disc. -/
theorem exists_turn_plane (L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) (c : ℝ) {R : ℝ} (hR : 0 < R) :
    ∃ k l : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => k p.1 p.2) ∧
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => l p.1 p.2) ∧
      (∀ s z, k s (l s z) = z) ∧ (∀ s z, l s (k s z) = z) ∧ (∀ z, k 0 z = z) ∧
      (∀ s, ∀ z ∉ closedBall (0 : EuclideanSpace ℝ (Fin 2)) (R + 1), k s z = z) ∧
      ∀ s z, ‖z‖ ≤ R → k s z = L (Complex.exp ((s * c : ℝ) * Complex.I) * L.symm z) := by
  obtain ⟨χ, hχ, hχ0, hχ1⟩ : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧ (∀ x ≤ R ^ 2, χ x = 1) ∧
      ∀ x ≥ (R + 1) ^ 2, χ x = 0 := by
    have hRR : R ^ 2 < (R + 1) ^ 2 := by nlinarith
    exact ⟨fun x => 1 - MonotoneInterpolation.switch (R ^ 2) ((R + 1) ^ 2) x,
      contDiff_const.sub (MonotoneInterpolation.contDiff_switch _ _),
      fun x hx => by simp [MonotoneInterpolation.switch_of_le hRR hx],
      fun x hx => by simp [MonotoneInterpolation.switch_of_ge hRR hx]⟩
  obtain ⟨k, hk⟩ : ∃ k : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ∀ s z,
      k s z = L (Complex.exp ((s * (c * χ (‖z‖ ^ 2)) : ℝ) * Complex.I) * L.symm z) :=
    ⟨_, fun _ _ => rfl⟩
  have hn : ∀ s z, ‖k s z‖ = ‖z‖ := fun s z => by
    rw [hk, L.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, L.symm.norm_map]
  have hadd : ∀ s t z, k s (k t z) = k (s + t) z := fun s t z => by
    rw [hk s, hn, hk t, L.symm_apply_apply, hk, ← mul_assoc, ← Complex.exp_add, ← add_mul,
      ← Complex.ofReal_add, ← add_mul]
  have h0 : ∀ z, k 0 z = z := fun z => by
    rw [hk, zero_mul, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul, L.apply_symm_apply]
  have hs : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => k p.1 p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.1 * (c * χ (‖p.2‖ ^ 2)) :=
      contDiff_fst.mul (contDiff_const.mul (hχ.comp (contDiff_snd.norm_sq ℝ)))
    simp only [hk]
    exact L.contDiff.comp ((((Complex.ofRealCLM.contDiff.comp h1).mul contDiff_const).cexp).mul
      (L.symm.contDiff.comp contDiff_snd))
  refine ⟨k, fun s => k (-s), hs, hs.comp (contDiff_fst.neg.prodMk contDiff_snd),
    fun s z => by simp [hadd, h0], fun s z => by simp [hadd, h0], h0,
    fun s z hz => ?_, fun s z hz => ?_⟩
  · rw [mem_closedBall_zero_iff, not_le] at hz
    rw [← h0 z, hadd, add_zero, hk, hk, hχ1 _ (by nlinarith), mul_zero, mul_zero, mul_zero]
  · rw [hk, hχ0 _ (by nlinarith [norm_nonneg z]), mul_one]

open BasedSurface

/-- **Pushes in an embedded plane.** A loop of the second new point in a plane less the first new
point is run through by a push that is the identity near a compact part of the plane. -/
theorem Cut.exists_isFootPush_of_plane {F : BasedSurface} {K : Cut F}
    {T : EuclideanSpace ℝ (Fin 2) → K.base} (hT : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ T)
    (hi : Function.Injective T) (hw : K.base.point ∉ range T) {A : Set K.base} (hA : IsCompact A)
    (hAT : A ⊆ range T) (h₁ : K.cap.disc₁ 0 ∈ A) (h₂ : K.cap.disc₂ 0 ∈ A)
    {u : Path (K.cap.disc₂ 0 : K.base) (K.cap.disc₂ 0)}
    (hu : ∀ t, u t ∈ range T \ {K.cap.disc₁ 0}) :
    ∃ h : Diffeo K.base K.base, K.IsFootPush u h ∧ ∀ x ∈ A, ∀ᶠ y in 𝓝 x, h y = y := by
  obtain ⟨L⟩ : Nonempty (ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) :=
    ⟨Complex.orthonormalBasisOneI.repr⟩
  obtain ⟨c, hc⟩ := hAT h₁
  -- the plane with the first new point as its origin
  let τ : EuclideanSpace ℝ (Fin 2) ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ EuclideanSpace ℝ (Fin 2) :=
    ⟨Equiv.addLeft c, (contDiff_const.add contDiff_id).contMDiff,
      (contDiff_const.add contDiff_id).contMDiff⟩
  set q : EuclideanSpace ℝ (Fin 2) → K.base := fun z => T (c + z)
  have hqi : Function.Injective q := hi.comp (add_right_injective c)
  have hqd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ q := fun z =>
    (τ.isLocalDiffeomorph z).comp _ _ (hT _)
  have hq0 : q 0 = K.cap.disc₁ 0 := (congrArg T (add_zero c)).trans hc
  have hqT : range q = range T := τ.surjective.range_comp T
  have hqo : IsOpenEmbedding q := .of_continuous_injective_isOpenMap hqd.contMDiff.continuous hqi
    hqd.isLocalHomeomorph.isOpenMap
  -- the loop in the plane, and its logarithm
  choose v hv using fun t => (hqT ▸ (hu t).1 : u t ∈ range q)
  have hvc : Continuous v :=
    hqo.isInducing.continuous_iff.2 (u.continuous.congr fun t => (hv t).symm)
  have hv0 : ∀ t, L.symm (v t) ≠ 0 := fun t h => (hu t).2 (by
    rw [map_eq_zero_iff _ L.symm.injective] at h
    exact (hv t).symm.trans (h ▸ hq0))
  obtain ⟨l, hl, -⟩ := Complex.isCoveringMap_exp.exists_path_lifts
    ⟨fun t => ⟨L.symm (v t), hv0 t⟩, (L.symm.continuous.comp hvc).subtype_mk _⟩
    (Complex.log (L.symm (v 0))) (Subtype.ext (Complex.exp_log (hv0 0)).symm)
  replace hl : ∀ t, Complex.exp (l t) = L.symm (v t) := fun t =>
    congrArg Subtype.val (congrFun hl t)
  have hl' : ∀ t, L (Complex.exp (l t)) = v t := fun t => by rw [hl, L.apply_symm_apply]
  have hv2 : q (v 0) = K.cap.disc₂ 0 := (hv 0).trans u.source
  have hv1 : v 1 = v 0 := hqi ((hv 1).trans (u.target.trans hv2.symm))
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (L.injective ((hl' 1).trans (hv1.trans (hl' 0).symm)))
  -- the turns
  obtain ⟨R, hR, hAR⟩ := ((hqo.isInducing.isCompact_preimage_iff (hqT ▸ hAT)).2
    hA).isBounded.subset_ball_lt 0 0
  obtain ⟨k, k', hk, hk', hkk', hk'k, hk0, hkR, hkt⟩ := exists_turn_plane L (2 * π * n) hR
  have hsm : ∀ {f : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)},
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f p.1 p.2) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 2) ∞
        fun p : ℝ × EuclideanSpace ℝ (Fin 2) => f p.1 p.2 := fun hf => by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞR⟩ := Manifold.exists_diffeomorph_family_implant
    hqi hqd (isCompact_closedBall 0 (R + 1)) (hsm hk) (hsm hk') hkk' hk'k hk0 hkR
  have hΞc : Continuous fun p : ℝ × K.base => Ξ p.1 p.2 := hΞ.continuous
  have hnear : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, Ξ 1 y = y := fun x hx => by
    obtain ⟨z, rfl⟩ := (hqT ▸ hAT) hx
    rw [← hqo.map_nhds_eq, eventually_map]
    filter_upwards [isOpen_ball.mem_nhds (hAR hx)] with y hy
    rw [hΞq, hkt 1 y (mem_ball_zero_iff.1 hy).le, one_mul,
      show (((2 * π * n : ℝ) : ℂ) * Complex.I) = n * (2 * π * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I, one_mul, L.apply_symm_apply]
  have hΞw : ∀ s, Ξ s K.base.point = K.base.point := fun s =>
    hΞR s _ fun ⟨z, _, hz⟩ => hw (hqT ▸ ⟨z, hz⟩)
  have hv2R : ‖v 0‖ ≤ R := (mem_ball_zero_iff.1 (hAR (show q (v 0) ∈ A from hv2 ▸ h₂))).le
  obtain ⟨h, hh⟩ := BasedSurface.exists_diffeo (F := K.base) (F' := K.base) (Ξ 1) (hΞw 1)
    ((preservesOrientationAt_id _).congr (hnear _ h₁))
  have hh' : ∀ y, h y = Ξ 1 y := fun y =>
    congrArg (fun Ψ : K.base ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ K.base => Ψ y) hh
  have hnear' : ∀ x ∈ A, ∀ᶠ y in 𝓝 x, h y = y := fun x hx => by simpa only [hh'] using hnear x hx
  -- the homotopy from the turns to the loop
  have hH : Continuous fun z : I × I => q (L (Complex.exp ((1 - (z.1 : ℝ) : ℂ) *
      (l 0 + (z.2 : ℝ) * (n * (2 * π * Complex.I))) + (z.1 : ℝ) * l z.2))) := by
    refine hqo.continuous.comp (L.continuous.comp (Complex.continuous_exp.comp ?_))
    fun_prop
  have hτ : ∀ t : I, Ξ t (K.cap.disc₂ 0) =
      q (L (Complex.exp (l 0 + (t : ℝ) * (n * (2 * π * Complex.I))))) := fun t => by
    rw [← hv2, hΞq, hkt _ _ hv2R, add_comm, Complex.exp_add, hl]
    congr 4
    push_cast
    ring
  refine ⟨h, ⟨fun z hz => hnear' z (by rcases hz with rfl | rfl <;> assumption),
    fun t => (Ξ t).toHomeomorph, ⟨⟨fun t => Ξ t (K.cap.disc₂ 0), ?_⟩, ?_, ?_⟩,
    ⟨⟨⟨_, hH⟩, fun t => ?_, fun t => ?_⟩, fun t x hx => ?_⟩, ?_, ?_, ?_, fun y => (hh' y).symm,
    fun t => rfl, fun z => ?_⟩, hnear'⟩
  · exact hΞc.comp (continuous_subtype_val.prodMk continuous_const)
  · exact hΞ0 _
  · exact (hnear _ h₂).self_of_nhds
  · exact (congrArg (fun c => q (L (Complex.exp c))) (by simp)).trans (hτ t).symm
  · simp [hl', hv]
  · refine (congrArg (fun c => q (L (Complex.exp c))) ?_).trans (hτ x).symm
    rcases hx with rfl | rfl
    · simp only [Icc.coe_zero, Complex.ofReal_zero]
      ring
    · simp only [Icc.coe_one, Complex.ofReal_one, hn]
      ring
  · exact hΞc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro t y hy
    by_cases hyw : y = K.base.point
    · exact hyw ▸ hΞw t
    · obtain rfl : y = K.cap.disc₁ 0 := not_not.1 fun h => hy ⟨hyw, h⟩
      show Ξ t _ = _
      rw [← hq0, hΞq, hkt _ _ (by simpa using hR.le), map_zero, mul_zero, map_zero]
  · exact Homeomorph.ext hΞ0
  · refine ⟨fun h => hw (hqT ▸ ⟨_, h⟩), fun h => ?_⟩
    exact Complex.exp_ne_zero _ ((map_eq_zero_iff _ L.injective).1 (hqi (h.trans hq0.symm)))

end FurtherProofs.FloerNaturality

end
