/-
Existence of turns of a sheet that cross it without discs.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GeneralTurn
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FreeTurn

/-!
# Existence of free turns

Two sheets that differ by a turn which vanishes on the edge are moved apart there by a small angle.
Then the second is compressed along discs of the first until the crossing has none.

## Main results

* `FurtherTheorems.ZeroSurgery.isSheet_of_eqOn_edge`
* `FurtherTheorems.ZeroSurgery.nonempty_homeomorph_of_isSheetPath`
-/

noncomputable section

open Set Metric Function Filter Topology
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

open Canon Canon.Sutured Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {P : Piece N} {φ ψ : N → ℂ}

omit [T2Space N] [SigmaCompactSpace N] in
/-- A map that has its values on the circle, that is regular inside the piece and that agrees on the
edge with a sheet is one. -/
theorem isSheet_of_eqOn_edge (hψ : P.IsSheet ψ) (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ)
    (hn : ∀ x ∈ P.side, ‖φ x‖ = 1) (h : EqOn φ ψ P.edge) (hreg : ∀ x, 0 < P.height x → φ x = 1 →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (φ y).im) x ≠ 0) : P.IsSheet φ := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have him : ∀ {χ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ → ∀ x,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (χ y).im) x := fun hχ x =>
    ((Complex.imCLM.contDiff.contMDiff.comp hχ) x).mdifferentiableAt hd0
  have hs := fun x => (P.contMDiff_sign x).mdifferentiableAt hd0
  have hedge : ∀ x, φ =ᶠ[𝓝[P.edge] x] ψ := fun x => eventually_mem_nhdsWithin.mono fun y hy => h hy
  have htr : ∀ x, P.height x = 0 → φ x = 1 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, (φ y).im)) x) := fun x hx h1 =>
    (surjective_mfderiv_congr_edge hx (him hφ x) (him hψ.contMDiff x)
      ((hedge x).fun_comp Complex.im)).2 (hψ.transverse x hx (h hx ▸ h1))
  refine ⟨hφ, hn, fun x hx h1 => ?_, htr, fun x hx h0 h1 => ?_, fun x hx => ?_⟩
  · rcases hx.eq_or_lt with h0 | h0
    · exact mfderiv_ne_zero_of_surjective_pair ((P.isCompactSide.contMDiff x).mdifferentiableAt hd0)
        (him hφ x) (htr x h0.symm h1)
    · exact hreg x h0 h1
  · exact (surjective_mfderiv_congr_edge hx ((hs x).prodMk_space (him hφ x))
      ((hs x).prodMk_space (him hψ.contMDiff x))
      ((hedge x).mono fun y hy => congrArg (fun z : ℂ => (P.sign y, z.im)) hy)).2
      (hψ.transverse_sutures x hx h0 (h hx ▸ h1))
  · rw [h (P.filled_subset hx).1]
    exact hψ.ne_one_of_filled x hx

/-- The sheets at the two ends of a path of sheets are homeomorphic. -/
theorem nonempty_homeomorph_of_isSheetPath {Φ : ℝ → N → ℂ} (h : P.IsSheetPath Φ) :
    Nonempty (P.sheet (Φ 0) ≃ₜ P.sheet (Φ 1)) := by
  obtain ⟨r, -, -, -, -, hr⟩ := h.isSheetFamily.exists_endMotion isOpen_univ (subset_univ _)
  obtain ⟨-, hr, -⟩ := hr 1 ⟨zero_le_one, le_rfl⟩
  simp only [Real.smoothTransition.one, Real.smoothTransition.zero] at hr
  exact ⟨(r 1).toHomeomorph.subtype fun x => (hr x).symm⟩

/-- A sheet that agrees on the edge with another crosses it transversally after a small turn. -/
private theorem exists_isTransversePair (hφ : P.IsSheet φ) (hψ : P.IsSheet ψ)
    (he : EqOn ψ φ P.edge) {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∃ c ∈ Ioo 0 c₀, c < 1 / 4 ∧ P.IsTransversePair φ (turnedMap ψ c) ∧
      Nonempty (P.sheet ψ ≃ₜ P.sheet (turnedMap ψ c)) := by
  obtain ⟨c₁, hc₁, hc4, hturn⟩ := hψ.exists_turnedMap
  obtain ⟨c, ⟨hc, hlt⟩, hcross⟩ := hφ.exists_crossing_turnedMap hψ (lt_min hc₀ hc₁)
    ((min_le_right _ _).trans hc4)
  obtain ⟨hcc₀, hcc₁⟩ := lt_min_iff.1 hlt
  obtain ⟨hT, e⟩ := hturn c (by rwa [abs_of_pos hc])
  refine ⟨c, ⟨hc, hcc₀⟩, hcc₁.trans_le hc4, ⟨hφ, hT, fun x hx => hcross x hx.1 hx.2.2,
    fun x ⟨hx, hx'⟩ => absurd (turnedMap_eq_one_iff.1 hx'.2) ?_⟩, e⟩
  rw [he hx.1, hx.2, eq_comm, Circle.coe_eq_one, Circle.exp_eq_one]
  rintro ⟨n, hn⟩
  have hcn : c = n := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h0 : (0 : ℝ) < n := hcn ▸ hc
  have h1 : (n : ℝ) < 1 := by linarith
  norm_cast at h0 h1
  omega

/-- A sheet is compressed until no disc of another off the edge has its rim in it. -/
private theorem exists_compressed (hN : IsOrientableManifold 3 N)
    (hB : Chartwise.SpheresBoundBalls {x | 0 < P.height x}) (hp : P.IsTransversePair φ ψ)
    (hfree : SphereFree (P.sheet ψ)) {w : N → ℝ} (hw : ContinuousOn w P.side)
    (heq : ∀ x ∈ P.side, ψ x = φ x * (Circle.exp (2 * π * w x) : ℂ)) :
    ∃ (ψ' : N → ℂ) (w' : N → ℝ), P.IsTransversePair φ ψ' ∧ SphereFree (P.sheet ψ') ∧
      eulerCharacteristic ↥(P.sheet ψ) ≤ eulerCharacteristic ↥(P.sheet ψ') ∧
      ContinuousOn w' P.side ∧ EqOn w' w P.edge ∧
      (∀ x ∈ P.side, ψ' x = φ x * (Circle.exp (2 * π * w' x) : ℂ)) ∧
      ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        MapsTo D (closedBall 0 1) {x | 0 < P.height x} → ∃ z ∈ sphere (0 : ℂ) 1, ψ' (D z) ≠ 1 := by
  induction hn : crossings P ψ φ using Nat.strong_induction_on generalizing ψ w with
  | h n ih =>
    by_cases hall : ∀ D : ℂ → N, IsDiscMap D → MapsTo D (closedBall 0 1) (P.sheet φ) →
        MapsTo D (closedBall 0 1) {x | 0 < P.height x} → ∃ z ∈ sphere (0 : ℂ) 1, ψ (D z) ≠ 1
    · exact ⟨ψ, w, hp, hfree, le_rfl, hw, fun _ _ => rfl, heq, hall⟩
    push Not at hall
    obtain ⟨D, hD, hDφ, hDP, hDψ⟩ := hall
    obtain ⟨ψ', d, hp', hfree', hχ, hlt, -, hd0, hd, hd'⟩ :=
      hp.symm.exists_compressed_of_crossing hN hB hfree hD hDP hDφ fun z hz =>
        ⟨(hDφ (sphere_subset_closedBall hz)).1, hDψ z hz⟩
    obtain ⟨ψ₁, w₁, h1, h2, h3, h4, h5, h6⟩ := ih _ (hn ▸ hlt) hp'.symm hfree'
      (w := fun x => w x + d x) (hw.add hd) (fun x hx => by
        rw [hd' x hx, heq x hx, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
        ring_nf) rfl
    exact ⟨ψ₁, w₁, h1, h2, hχ.trans h3, h4, fun x hx => by simp [h5 hx, hd0 hx], h6⟩

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- Where a sheet is crossed by a turn of it, the turning function is transversal to it. -/
private theorem surjective_of_turn (hφ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ) {u : N → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {x : N} (hx : φ x = 1) (hx' : Sutured.turn φ u x = 1)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ)
      (fun y => ((φ y).im, (Sutured.turn φ u y).im)) x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => ((φ y).im, u y)) x) := by
  have hd0 : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hud := (hu x).mdifferentiableAt hd0
  have him : ∀ {χ : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ χ →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (χ y).im) x := fun hχ =>
    ((Complex.imCLM.contDiff.contMDiff.comp hχ) x).mdifferentiableAt hd0
  have key : ∀ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) (fun y => (Sutured.turn φ u y).im) x v =
      mvfderiv (𝓡 3) (fun y => (φ y).im) x v + 2 * π * mvfderiv (𝓡 3) u x v := fun v => by
    have hθ : mvfderiv (𝓡 3) (fun y => 2 * π * u y) x v = 2 * π * mvfderiv (𝓡 3) u x v := by
      rw [mvfderiv_fun_mul (f := fun _ : N => 2 * π) mdifferentiableAt_const hud, mvfderiv_const]
      simp
    refine (mfderiv_im_mul_exp hφ (contMDiff_const.mul hu) (θ := fun y => 2 * π * u y)
      (by simp [hx]) hx' v).trans ?_
    rw [← hθ, mvfderiv_im_eq ((hφ x).mdifferentiableAt hd0), hx]
    simp only [Complex.one_re, Complex.one_im, one_mul, zero_mul, sub_zero]
    rfl
  rintro ⟨a, b⟩
  obtain ⟨v, hv⟩ := h ((a, a + 2 * π * b) : ℝ × ℝ)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1
    ((mfderiv_pair_apply (him hφ) (him (contMDiff_turn hφ hu)) v).symm.trans hv)
  refine ⟨v, (mfderiv_pair_apply (him hφ) hud v).trans (Prod.ext h1 ?_)⟩
  have h3 := (key v).symm.trans h2
  rw [show mvfderiv (𝓡 3) (fun y => (φ y).im) x v = a from h1] at h3
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (add_left_cancel h3)

end FurtherTheorems.ZeroSurgery

end
