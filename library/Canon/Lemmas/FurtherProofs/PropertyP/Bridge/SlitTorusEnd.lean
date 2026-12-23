/-
The ring with slits has a torus end.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.RefilledRing
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.SlitTubes
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.CircleAction
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.Reframe
import Canon.Lemmas.FurtherProofs.PropertyP.Pieces.SlitTorus

/-!
# The torus end of the ring with slits

If the covering of the ring without two strands is cut along discs across the strands and glued
again so that the strands are exchanged there, it has one more end, the half cylinder over a
three-torus.  For this the frame is changed near the edges of the discs.

## Main results

* `FurtherProofs.PropertyP.IsRingMap.reframe`: the frame may be changed there.
* `FurtherProofs.PropertyP.RingHole.IsHalfBraid.exists_torusEnd`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold TopologicalSpace Complex

noncomputable section

namespace FurtherProofs.PropertyP

/-- The frame may be changed off the two parts. -/
theorem IsRingMap.reframe {P₀ P W : Piece (Fin 2 → ℤˣ) pairTwist} {b₀ : P₀ → ℂ × ℂ}
    {b : P → ℂ × ℂ} {w : W → ℍ[ℝ]} {O : Opens W} {hO : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ O, g • x ∈ O}
    {μ : W → P₀} {l : P → W}
    (h : IsRingMap b₀ b w O hO μ l) {e : Fin 4 → (x : W) → TangentSpace (𝓡 4) x}
    (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (ht : IsTwist e pairTwist)
    (h₀ : ∀ x ∈ O, ∀ i, e i x = W.frame i x) (h₁ : ∀ x i, e i (l x) = W.frame i (l x)) :
    IsRingMap (W := W.reframe he ht) b₀ b w O hO μ l where
  isPartOn :=
    { isOpen := h.isPartOn.isOpen
      smul_mem := h.isPartOn.smul_mem
      injOn := h.isPartOn.injOn
      contMDiffOn := h.isPartOn.contMDiffOn
      map_smul := h.isPartOn.map_smul
      exists_matrix := fun {x} hx => by
        obtain ⟨A, hA, hA'⟩ := h.isPartOn.exists_matrix hx
        exact ⟨A, hA, fun i => (congrArg _ (h₀ x hx i)).trans (hA' i)⟩ }
  isPart :=
    { injective := h.isPart.injective
      contMDiff := h.isPart.contMDiff
      map_smul := h.isPart.map_smul
      exists_matrix := fun x => by
        obtain ⟨A, hA, hA'⟩ := h.isPart.exists_matrix x
        exact ⟨A, hA, fun i => (hA' i).trans (Finset.sum_congr rfl fun j _ =>
          congrArg (A i j • ·) (h₁ x j).symm)⟩ }
  exists_turn_old := by
    obtain ⟨T, hT, hT'⟩ := h.exists_turn_old
    exact ⟨{ T with }, fun i (x : O) => (congrArg _ (h₀ x x.2 i)).trans (hT i x), hT'⟩
  exists_turn_new := by
    obtain ⟨T, hT, hT'⟩ := h.exists_turn_new
    exact ⟨T, fun i x => (hT i x).trans (Finset.sum_congr rfl fun j _ =>
      congrArg (T.matrix x i j • ·) (h₁ x j).symm), hT'⟩
  mem := h.mem
  apply_eq := h.apply_eq

namespace RingHole

variable {F F₀ : RingHole} {m : ℕ} {a : ℝ → ℂ} {φ : ℝ → ℝ} {ε c₀ c R₀ R r : ℝ}

section

variable (h : F.IsHalfBraid F₀ a φ ε c₀ c R₀ R) (hr : IsSlitRadius a c₀ R₀ r)
include h hr

/-- The function is small only near the edges of the slits. -/
theorem IsHalfBraid.mem_slitPart {x : F.piece m} (hx : ‖F.slit m r ε R₀ R x‖ < r) :
    x ∈ F.slitPart m r R₀ := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hx)
  have h2 := (Complex.abs_im_le_norm _).trans_lt hx
  have h3 : |ringLog (F.base m x)| < r := by
    rcases h.sign_eq with rfl | rfl <;> simpa [slit] using h2
  have hr1 : r < 1 := by
    have h4 := h.sq_add_sq_le
    nlinarith [hr.lt, h.length_lt, h.length_pos, sq_nonneg R]
  have h4 : 0 ≤ discCut R₀ R (F.base m x) := Real.smoothTransition.nonneg _
  have h5 : discCut R₀ R (F.base m x) ≤ 1 := Real.smoothTransition.le_one _
  have h6 : -r < discCut R₀ R (F.base m x) * (r - ‖F (F.base m x)‖ + 1) - 1 := h1.1
  have h7 : 0 < r - ‖F (F.base m x)‖ + 1 := by
    by_contra! h7
    linarith [mul_nonpos_of_nonneg_of_nonpos h4 h7]
  have h8 : ‖F (F.base m x)‖ < 2 * r := by nlinarith
  have h9 : ‖(F.base m x).2‖ < R := by
    by_contra! h9
    rw [discCut_of_ge h.radius_pos h.radius_lt h9] at h6
    linarith
  exact ⟨by linarith [hr.pos], h.norm_snd_lt hr (base_mem x).1.1 (by linarith [hr.lt, hr.pos]) h9
    (by linarith [hr.pos]), h8⟩

/-- The half turn respects the slits. -/
theorem IsHalfBraid.slit_turn {T : F.piece m → F.piece m} (hT : F.IsTurnOn m T (F.slitPart m r R₀))
    {x : F.piece m} (hx : x ∈ F.slitPart m r R₀) : T x ∈ F.slitPart m r R₀ ∧
      F.slit m r ε R₀ R (T x) = F.slit m r ε R₀ R x := by
  have h1 := (hT x hx).1
  have h2 : F (F.base m (T x)) = F (F.base m x) := by
    have h3 := hx.1.trans (hr.lt.trans h.length_lt)
    have h4 := hx.2.1.trans h.radius_lt
    have h5 : F.base m x ∈ F.part := base_mem x
    rw [h1, h.new_eq (q := ((F.base m x).1, -(F.base m x).2)) h5.1.1 h3 ((norm_neg _).trans_lt h4),
      h.new_eq h5.1.1 h3 h4, neg_sq]
    rfl
  constructor
  · show |ringLog (F.base m (T x))| < 2 * r ∧ ‖(F.base m (T x)).2‖ < R₀ ∧
      ‖F (F.base m (T x))‖ < 2 * r
    rw [h2, h1, norm_neg]
    exact hx
  · rw [h1] at h2
    simp only [slit, discCut, h1, h2, norm_neg, ringLog]

/-- **The torus end of the covering with slits**, after a change of the frame around the end.  The
rotations of the ring translate one coordinate of the end. -/
theorem IsHalfBraid.exists_torusEnd {T : F.piece m → F.piece m} {χ : F.piece m → ℝ}
    {W : Piece (Fin 2 → ℤˣ) pairTwist} {l k : F.piece m → W}
    (hT : F.IsTurnOn m T (F.slitPart m r R₀)) (hχ : ∀ x ∈ F.slitPart m r R₀, χ x = 1)
    (hW : Piece.IsSlitSum unitI T (F.slit m r ε R₀ R) χ (F.slitPart m r R₀) l k) :
    ∃ (e : Fin 4 → (x : W) → TangentSpace (𝓡 4) x)
      (he : IsLocalFrameOn (𝓡 4) (EuclideanSpace ℝ (Fin 4)) ∞ e univ) (_ : IsTwist e pairTwist)
      (Φ : TorusEnd e (Fin 2 → ℤˣ)) (t : W → ℝ), IsTorusTime t (fun _ : Fin 1 => Φ) ∧
      (∀ x, 0 < t x → leftCommutator he (fun _ => unitI) x = 0) ∧
      (∀ x, -F.slit m r ε R₀ R x ∈ slitPlane → r / 2 ≤ ‖F.slit m r ε R₀ R x‖ →
        t (l x) ≤ 0 ∧ ∀ i, e i (l x) = W.frame i (l x)) ∧
      (∀ x ∈ F.slitPart m r R₀, F.slit m r ε R₀ R x ∈ slitPlane → r / 2 ≤ ‖F.slit m r ε R₀ R x‖ →
        t (k x) ≤ 0 ∧ ∀ i, e i (k x) = W.frame i (k x)) ∧
      (∀ s, ∃ b > 0, ∀ x, ‖F.slit m r ε R₀ R x‖ < b →
        (-F.slit m r ε R₀ R x ∈ slitPlane → s < t (l x)) ∧
          (F.slit m r ε R₀ R x ∈ slitPlane → s < t (k x))) ∧
      ∀ (Θ : ℝ → W → W) (Θ' : ℝ → F.piece m → F.piece m) (ζ : W → ℂ),
        (∀ s, F.IsRotation m s (Θ' s)) →
        (∀ x, -F.slit m r ε R₀ R x ∈ slitPlane → (∀ s, Θ s (l x) = l (Θ' s x)) ∧
          (F.base m x).1 = ‖(F.base m x).1‖ * ζ (l x)) →
        (∀ x ∈ F.slitPart m r R₀, F.slit m r ε R₀ R x ∈ slitPlane →
          (∀ s, Θ s (k x) = k (Θ' s x)) ∧ (F.base m x).1 = ‖(F.base m x).1‖ * ζ (k x)) →
        Φ.IsCircleEnd Θ ζ (1 / 2) := by
  have h0 := half_pos hr.pos
  have h1 : r / 2 ≤ r := half_le_self hr.pos.le
  obtain ⟨A, Ψ, hΨ, hangle, hturn⟩ := h.exists_isZeroTube hr hT h0 h1
  obtain ⟨e, he, ht, Φ, t, h2, hΦ, hlen, h3, h4, h5, h6⟩ := hW.exists_torusEnd h0 hΨ
    (fun x => h.slit_turn hr hT) hχ fun x hx => h.mem_slitPart hr (hx.trans_le h1)
  refine ⟨e, he, ht, Φ, t, h2, h3, h4, h5, h6, fun Θ Θ' ζ hΘ hl hk => ⟨1, 1 / 2, ?_,
    fun s t y ht => ?_, ?_⟩⟩
  · rw [hlen, mul_one, abs_of_pos one_half_pos]
  · have h7 := hΨ.map_slitTube h0 (ρ := Θ s) (fun x hx => (hl x hx).1 s)
      (fun x hx hx' => (hk x hx hx').1 s) (v := ![0, s / 2, 0]) rfl
      (fun b u z hz => (hturn s _ (hΘ s) b u z hz).trans (congrArg (fun v => Ψ b (v, z))
        (funext fun i => by fin_cases i <;> rfl))) (t := t + 2) (by linarith) y
    rw [hΦ, hΦ, h7]
    congr 2
    ext i
    fin_cases i <;> simp [div_eq_mul_inv]
  · have h7 {t y} (ht : 0 < t) : ζ (Φ.toFun (t, y)) = exp (4 * Real.pi * y 1 * I) := by
      have h8 {x : F.piece m} {w : ℂ} (hw : (F.base m x).1 = ‖(F.base m x).1‖ * w) :
          w = (F.base m x).1 / ‖(F.base m x).1‖ := by
        rw [eq_div_iff (ofReal_ne_zero.2 (norm_ne_zero_iff.2 (base_mem x).1.1)), mul_comm]
        exact hw.symm
      obtain ⟨b, hb⟩ := hΨ.exists_slitTube_eq h0 (f := ζ) (fun x hx => h8 (hl x hx).2)
        (fun x hx hx' => h8 (hk x hx hx').2) (p := (t + 2, y)) (show 0 < t + 2 by linarith)
      rw [hΦ, hb]
      exact (h8 (hangle b _ (norm_slitSquare h0 (show 0 < t + 2 by linarith)))).symm
    intro t t' y y' ht ht' hy
    rw [h7 ht, h7 ht', hy]

end

end RingHole

end FurtherProofs.PropertyP
