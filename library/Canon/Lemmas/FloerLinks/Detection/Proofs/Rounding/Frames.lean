/-
A crossed rounding carried to a cut with a sign that grows along tangents.
-/
import Canon.Lemmas.FloerLinks.Detection.Proofs.Rounding.Comparison
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Crossed roundings with a monotone sign

The suture function of a rounded cut divided by the gauge is `T - H * im / G`, where `H` is the
height of the piece, `T` its suture function and `G` the gauge.  It decreases along a direction of
growing height and increases along one of growing gauge, both measured by the sign of `im`, so it
is monotone across the corners between old and new faces; elsewhere a tangent along which it
grows is asked for directly.  Hence a crossed rounding is carried to the cut with this sign.

## Main results

* `FloerLinks.Detection.HasFrame`
* `FloerLinks.Detection.exists_carriesSide_of_frames`
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FloerLinks.Detection

open Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- Among the allowed vectors at the point: one along the height and one along the gauge, both
keeping the suture function and not lowering `u`, one of which moves `u` on its zeros, or one that
keeps `u` and raises the suture function of the cut over the gauge, with at zeros inside a partner
making the pair with the height of the cut positive. -/
def HasFrame (P : Piece N) (φ : N → ℂ) (δ : ℝ) (u : N → ℝ)
    (V : (x : N) → Submodule ℝ (TangentSpace (𝓡 3) x)) (x : N) : Prop :=
  ((φ x).im ≠ 0 ∧ ∃ X ∈ V x, ∃ Z ∈ V x,
      (0 ≤ mvfderiv (𝓡 3) u x X ∧ 0 < mvfderiv (𝓡 3) P.height x X ∧
        mvfderiv (𝓡 3) (Piece.cutGauge φ) x X = 0 ∧ mvfderiv (𝓡 3) P.sign x X = 0) ∧
      (0 ≤ mvfderiv (𝓡 3) u x Z ∧ 0 < mvfderiv (𝓡 3) (Piece.cutGauge φ) x Z ∧
        mvfderiv (𝓡 3) P.height x Z = 0 ∧ mvfderiv (𝓡 3) P.sign x Z = 0) ∧
      (u x = 0 → 0 < mvfderiv (𝓡 3) u x Z ∨ (0 < mvfderiv (𝓡 3) u x X ∧ 0 < P.height x))) ∨
    ∃ W ∈ V x, mvfderiv (𝓡 3) u x W = 0 ∧
      0 < Piece.cutGauge φ x * mvfderiv (𝓡 3) (P.cutSign φ) x W -
        P.cutSign φ x * mvfderiv (𝓡 3) (Piece.cutGauge φ) x W ∧
      (0 < P.height x → P.cutSign φ x = 0 → ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧
        0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x v * mvfderiv (𝓡 3) (P.cutSign φ) x W -
          mvfderiv (𝓡 3) (P.cutHeight φ δ) x W * mvfderiv (𝓡 3) (P.cutSign φ) x v)

/-- The gauge kept away from zero below a bound. -/
def boundedGauge (g₀ : ℝ) (φ : N → ℂ) (x : N) : ℝ :=
  Piece.cutGauge φ x + g₀ * (1 - Real.smoothTransition (2 * Piece.cutGauge φ x / g₀ - 1))

/-- The suture function of the cut divided by the gauge. -/
def scaledSign (g₀ : ℝ) (P : Piece N) (φ : N → ℂ) (x : N) : ℝ :=
  P.cutSign φ x * (boundedGauge g₀ φ x)⁻¹

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- The kept gauge is positive. -/
theorem boundedGauge_pos {g₀ : ℝ} (hg : 0 < g₀) (φ : N → ℂ) (x : N) :
    0 < boundedGauge g₀ φ x := by
  have h0 : 0 ≤ Piece.cutGauge φ x := Complex.normSq_nonneg _
  have h1 := Real.smoothTransition.le_one (2 * Piece.cutGauge φ x / g₀ - 1)
  rcases h0.eq_or_lt with h | h
  · rw [boundedGauge, ← h, Real.smoothTransition.zero_of_nonpos (by simp)]
    linarith
  · rw [boundedGauge]
    linarith [mul_nonneg hg.le (sub_nonneg.2 h1)]

omit [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] in
/-- From the bound the kept gauge is the gauge. -/
theorem boundedGauge_of_le {g₀ : ℝ} (hg : 0 < g₀) {φ : N → ℂ} {x : N}
    (h : g₀ ≤ Piece.cutGauge φ x) : boundedGauge g₀ φ x = Piece.cutGauge φ x := by
  rw [boundedGauge, Real.smoothTransition.one_of_one_le, sub_self, mul_zero, add_zero]
  rw [le_sub_iff_add_le, le_div_iff₀ hg]
  linarith

variable [IsManifold (𝓡 3) ∞ N]

omit [IsManifold (𝓡 3) ∞ N] in
/-- A function that does not vanish along a tangent of a regular zero is transversal to the zeros
there. -/
theorem surjective_prod_of_tangent {u T : N → ℝ} {x : N} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T) (hreg : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    {w : TangentSpace (𝓡 3) x} (hw : mvfderiv (𝓡 3) u x w = 0)
    (hTw : mvfderiv (𝓡 3) T x w ≠ 0) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, T z)) x) := by
  refine (Canon.surjective_mfderiv_pair_iff ((hu x).mdifferentiableAt (by simp))
    ((hT x).mdifferentiableAt (by simp))).2 ?_
  obtain ⟨v, hv⟩ : ∃ v, mvfderiv (𝓡 3) u x v ≠ 0 := by
    by_contra! h
    exact hreg (ContinuousLinearMap.ext fun v => h v)
  intro a b
  exact exists_eq_of_det_ne_zero (p := (mvfderiv (𝓡 3) u x).toLinearMap)
    (q := (mvfderiv (𝓡 3) T x).toLinearMap) (X := v) (Z := w)
    (by show mvfderiv (𝓡 3) u x v * mvfderiv (𝓡 3) T x w -
            mvfderiv (𝓡 3) u x w * mvfderiv (𝓡 3) T x v ≠ 0
        rw [hw, zero_mul, sub_zero]; exact mul_ne_zero hv hTw) a b

variable [T2Space N] [CompactSpace N]

/-- A crossed rounding with frames at the points of `M`, which contain the zeros of the suture
function, is carried to the cut with the scaled suture function, which is transversal to its edge
and grows along an allowed tangent at each point of `M` there, and inner points stay in their
components of the open piece off the sheet. -/
theorem exists_carriesSide_of_frames {P : Piece N} {φ : N → ℂ} {δ g₀ : ℝ} {u : N → ℝ}
    (hφ : P.IsSheet φ) (hδ : P.IsAdmissibleWidth φ δ) (hg₀ : 0 < g₀)
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hnonneg : ∀ x, 0 ≤ u x → 0 ≤ P.height x ∧ g₀ < Piece.cutGauge φ x)
    (hpos : ∀ x, 0 < u x → 0 < P.height x)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hraise : ∀ x, 0 < P.height x → 0 < Piece.cutGauge φ x → u x * P.cutHeight φ δ x ≤ 0 →
      ∃ v, 0 ≤ mvfderiv (𝓡 3) u x v ∧ 0 < mvfderiv (𝓡 3) (P.cutHeight φ δ) x v)
    {V : (x : N) → Submodule ℝ (TangentSpace (𝓡 3) x)} {M : Set N}
    (hzero : ∀ x, P.cutSign φ x = 0 → (u x = 0 ∨ (0 < P.height x ∧ 0 < Piece.cutGauge φ x ∧
      u x * P.cutHeight φ δ x ≤ 0)) → x ∈ M)
    (hframe : ∀ x ∈ M, (u x = 0 ∨ (0 < P.height x ∧ 0 < Piece.cutGauge φ x ∧
      u x * P.cutHeight φ δ x ≤ 0)) → HasFrame P φ δ u V x) :
    ∃ E : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N,
      CarriesSide E u (scaledSign g₀ P φ) (P.cutHeight φ δ) (P.cutSign φ) ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (scaledSign g₀ P φ) ∧
      (∀ x, 0 < u x →
        E x ∈ connectedComponentIn {y | 0 < P.height y ∧ 0 < Piece.cutGauge φ y} x) ∧
      (∀ x, u x = 0 → scaledSign g₀ P φ x = 0 →
        Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (u z, scaledSign g₀ P φ z)) x)) ∧
      ∀ x ∈ M, u x = 0 → ∃ w ∈ V x, mvfderiv (𝓡 3) u x w = 0 ∧
        0 < mvfderiv (𝓡 3) (scaledSign g₀ P φ) x w := by
  set G := Piece.cutGauge φ
  set S := P.cutSign φ
  set Sc := scaledSign g₀ P φ
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := Piece.contMDiff_cutGauge hφ.contMDiff
  have hS : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ S := Piece.contMDiff_cutSign hφ.contMDiff
  have hY : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hC : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ z).re :=
    Complex.reCLM.contDiff.contMDiff.comp hφ.contMDiff
  have hHs := P.isCompactSide.contMDiff
  have hscale : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (boundedGauge g₀ φ z)⁻¹ := by
    have h1 : ContDiff ℝ ∞ fun t : ℝ =>
        t + g₀ * (1 - Real.smoothTransition (2 * t / g₀ - 1)) :=
      contDiff_id.add (contDiff_const.mul (contDiff_const.sub (Real.smoothTransition.contDiff.comp
        (((contDiff_const.mul contDiff_id).div_const g₀).sub contDiff_const))))
    exact (h1.contMDiff.comp hG).inv₀ fun z => (boundedGauge_pos hg₀ φ z).ne'
  have hSc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Sc := hS.mul hscale
  have hd : ∀ {f : N → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f → ∀ x,
      HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) f x (mvfderiv (𝓡 3) f x) := fun hf x =>
    ((hf x).mdifferentiableAt (by simp)).hasMFDerivAt
  have hdS : ∀ x v, mvfderiv (𝓡 3) S x v =
      (G x * mvfderiv (𝓡 3) P.sign x v + P.sign x * mvfderiv (𝓡 3) G x v) -
        (P.height x * mvfderiv (𝓡 3) (fun z => (φ z).im) x v +
          (φ x).im * mvfderiv (𝓡 3) P.height x v) := fun x v =>
    congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      (((hd hG x).mul (hd P.contMDiff_sign x)).sub ((hd hHs x).mul (hd hY x))).mfderiv
  -- the scaled sign on the gauge above the bound
  have hdSc : ∀ x, g₀ < G x → ∀ v,
      G x * mvfderiv (𝓡 3) Sc x v + Sc x * mvfderiv (𝓡 3) G x v = mvfderiv (𝓡 3) S x v := by
    intro x hx v
    have he : (fun z => G z * Sc z) =ᶠ[𝓝 x] S := by
      filter_upwards [(isOpen_lt continuous_const hG.continuous).mem_nhds hx] with z hz
      simp only [Sc, scaledSign, boundedGauge_of_le hg₀ (le_of_lt hz)]
      show G z * (S z * (G z)⁻¹) = S z
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ (hg₀.trans hz).ne', mul_one]
    have h := congrArg (fun D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => D v)
      (hasMFDerivAt_unique ((hd hG x).mul (hd hSc x)) ((hd hS x).congr_of_eventuallyEq he))
    exact h
  have htangent : ∀ x ∈ M, u x = 0 → ∃ w ∈ V x, mvfderiv (𝓡 3) u x w = 0 ∧
      0 < mvfderiv (𝓡 3) Sc x w := by
    intro x hxM hux
    obtain ⟨hH, hgx⟩ := hnonneg x hux.ge
    have hGx : 0 < G x := hg₀.trans hgx
    have hScx : G x * Sc x = S x := by
      simp only [Sc, scaledSign, boundedGauge_of_le hg₀ hgx.le]
      show G x * (S x * (G x)⁻¹) = S x
      rw [mul_comm, mul_assoc, inv_mul_cancel₀ hGx.ne', mul_one]
    rcases hframe x hxM (.inl hux) with
      ⟨hy, X, hX, Z, hZ, ⟨hXu, hXH, hXG, hXT⟩, ⟨hZu, hZG, hZH, hZT⟩, hstrict⟩ |
      ⟨W, hW, hWu, hWS, -⟩
    · set y := (φ x).im
      set uX := mvfderiv (𝓡 3) u x X
      set uZ := mvfderiv (𝓡 3) u x Z
      refine ⟨y • (uX • Z - uZ • X), Submodule.smul_mem _ _ (Submodule.sub_mem _
        (Submodule.smul_mem _ _ hZ) (Submodule.smul_mem _ _ hX)), ?_, ?_⟩
      · rw [map_smul, map_sub, map_smul, map_smul]
        simp only [smul_eq_mul, uX, uZ]
        ring
      have hX' := hdSc x hgx X
      have hZ' := hdSc x hgx Z
      rw [hdS, hXG, hXT] at hX'
      rw [hdS, hZH, hZT] at hZ'
      set gZ := mvfderiv (𝓡 3) G x Z
      set hx := mvfderiv (𝓡 3) P.height x X
      set yX := mvfderiv (𝓡 3) (fun z => (φ z).im) x X
      set yZ := mvfderiv (𝓡 3) (fun z => (φ z).im) x Z
      set sX := mvfderiv (𝓡 3) Sc x X
      set sZ := mvfderiv (𝓡 3) Sc x Z
      obtain ⟨hyX, hkey⟩ : P.height x * yX = 0 ∧
          0 ≤ P.height x * (y * (y * gZ - G x * yZ)) ∧
          (0 < P.height x → 0 < y * (y * gZ - G x * yZ)) := by
        rcases hH.eq_or_lt with h | h
        · simp [← h]
        obtain ⟨hcd, hone, hg2⟩ := circle_identities hφ h
        have hyX : yX = 0 := by
          obtain ⟨h1, h2⟩ := hcd X
          rw [hXG] at h2
          rw [show mvfderiv (𝓡 3) (fun z => (φ z).re) x X = 0 by linarith, mul_zero,
            zero_add] at h1
          exact (mul_eq_zero.1 h1).resolve_left hy
        have hk := im_mul_sub_pos hone hg2 (hcd Z).1 (hcd Z).2 hZG hy
        exact ⟨by rw [hyX, mul_zero], mul_nonneg h.le hk.le, fun _ => hk⟩
      rw [map_smul, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
      refine pos_of_mul_pos_right (a := G x * G x) ?_ (mul_self_nonneg _)
      have hSdef : S x = G x * P.sign x - P.height x * y := rfl
      have hval : G x * G x * (y * (uX * sZ - uZ * sX)) =
          uX * (P.height x * (y * (y * gZ - G x * yZ))) + uZ * (G x * (y * y) * hx) := by
        linear_combination (y * uX * G x) * hZ' - (y * uZ * G x) * hX' -
          (y * uX * gZ) * hScx - (y * uX * gZ) * hSdef + (y * uZ * G x) * hyX
      rw [hval]
      have h2 : 0 ≤ uZ * (G x * (y * y) * hx) :=
        mul_nonneg hZu (mul_nonneg (mul_nonneg hGx.le (mul_self_nonneg _)) hXH.le)
      rcases hstrict hux with h | ⟨h, hHp⟩
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hXu hkey.1)
          (mul_pos h (mul_pos (mul_pos hGx (mul_self_pos.2 hy)) hXH))
      · exact add_pos_of_pos_of_nonneg (mul_pos h (mul_pos hHp (hkey.2 hHp))) h2
    · refine ⟨W, hW, hWu, ?_⟩
      have h := hdSc x hgx W
      refine pos_of_mul_pos_right (a := G x * G x) ?_ (mul_self_nonneg _)
      have : G x * G x * mvfderiv (𝓡 3) Sc x W =
          G x * mvfderiv (𝓡 3) S x W - S x * mvfderiv (𝓡 3) G x W := by
        linear_combination G x * h - mvfderiv (𝓡 3) G x W * hScx
      rw [this]
      exact hWS
  have hsigns : ∀ x, u x = 0 → (0 < Sc x ↔ 0 < S x) ∧ (Sc x = 0 ↔ S x = 0) := fun x _ => by
    have h := inv_pos.2 (boundedGauge_pos hg₀ φ x)
    exact ⟨mul_pos_iff_of_pos_right h, mul_eq_zero_iff_right h.ne'⟩
  have hscut : ∀ x, u x = 0 → S x = 0 → ∃ w, mvfderiv (𝓡 3) u x w = 0 ∧
      mvfderiv (𝓡 3) S x w ≠ 0 ∧ mvfderiv (𝓡 3) Sc x w ≠ 0 := fun x hx hs => by
    obtain ⟨w, -, hw, hw'⟩ := htangent x (hzero x hs (.inl hx)) hx
    have h := hdSc x (hnonneg x hx.ge).2 w
    rw [show Sc x = 0 from (hsigns x hx).2.2 hs, zero_mul, add_zero] at h
    exact ⟨w, hw, h ▸ mul_ne_zero (hg₀.trans (hnonneg x hx.ge).2).ne' hw'.ne', hw'.ne'⟩
  obtain ⟨E, hE, hstay⟩ := exists_carriesSide_of_comparison hφ hδ hu
    (fun x hx => ⟨hpos x hx, hg₀.trans (hnonneg x hx.le).2⟩) hu0
    (fun x hx hs => by
      obtain ⟨w, hw, hw', -⟩ := hscut x hx hs
      exact surjective_prod_of_tangent hu hS (hu0 x hx) hw hw')
    hraise fun x hH hGx hm hs => by
      rcases hframe x (hzero x hs (.inr ⟨hH, hGx, hm⟩)) (.inr ⟨hH, hGx, hm⟩) with
        ⟨hy, X, -, Z, -, hX, hZ, -⟩ | ⟨W, -, hWu, hWS, hWv⟩
      · exact .inl ⟨hy, ⟨X, hX⟩, Z, hZ⟩
      · obtain ⟨v, hv, hdet⟩ := hWv hH hs
        change 0 < G x * mvfderiv (𝓡 3) S x W - S x * mvfderiv (𝓡 3) G x W at hWS
        rw [show S x = 0 from hs, zero_mul, sub_zero] at hWS
        exact .inr ⟨v, W, hv, hWu, pos_of_mul_pos_right hWS hGx.le, hdet⟩
  refine ⟨E, fun x => ⟨(hE x).1, (hE x).2.1, fun hx =>
    ⟨((hE x).2.2 hx).1.trans (hsigns x hx).1.symm, ((hE x).2.2 hx).2.trans (hsigns x hx).2.symm⟩⟩,
    hSc, hstay, fun x hx hs => ?_, htangent⟩
  obtain ⟨w, hw, -, hw'⟩ := hscut x hx ((hsigns x hx).2.1 hs)
  exact surjective_prod_of_tangent hu hSc (hu0 x hx) hw hw'

end FloerLinks.Detection
