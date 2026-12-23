import Canon.Lemmas.Surface.NormalCurve
import Mathlib.Algebra.Order.Star.Real
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.MeasureTheory.Integral.DivergenceTheorem
import Mathlib.RingTheory.Etale.Weakly
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Have
import Mathlib.Topology.Algebra.Order.Floor
import Mathlib.Topology.Sheaves.Presheaf

/-!
# Loops through one gap in a wall

Let `G` map a rectangle of the plane into a space, its points off the real axis into the range of
an embedded plane `j`.  A loop that lies in this plane except for a short piece crossing the axis
inside the rectangle from below to above is freely homotopic to a standard loop: a vertical
segment of the rectangle closed up by a straight segment of the plane.  So all such loops are
freely homotopic, wherever they cross.

## Main results

* `FurtherProofs.DInvariant.Surface.loopHomotopic_gapLoop`: the homotopy to the standard loop.
-/

noncomputable section

open Set Filter Topology Function

namespace FurtherProofs.DInvariant.Surface

open _root_.Surface

variable {X : Type*} [TopologicalSpace X]

/-- Two loops made of two continuous pieces which deform with matching ends are freely
homotopic. -/
theorem loopHomotopic_of_pieces {η : ℝ} (hη : 0 < η) (hη1 : 2 * η < 1) {A B : ℝ × ℝ → X}
    (hA : Continuous A) (hB : Continuous B) (hmid : ∀ u, A (u, 2 * η) = B (u, 2 * η))
    (hend : ∀ u, B (u, 1) = A (u, 0)) {γ γ' : ℝ → X}
    (hγ : ∀ t, γ t = if Int.fract (t + η) ≤ 2 * η then A (0, Int.fract (t + η))
      else B (0, Int.fract (t + η)))
    (hγ' : ∀ t, γ' t = if Int.fract (t + η) ≤ 2 * η then A (1, Int.fract (t + η))
      else B (1, Int.fract (t + η))) : LoopHomotopic γ γ' := by
  let f : ℝ × ℝ → ℝ → X := fun p τ => if τ ≤ 2 * η then A (p.1, τ) else B (p.1, τ)
  have hf : Continuous (uncurry f) := by
    refine Continuous.if_le (hA.comp (by fun_prop)) (hB.comp (by fun_prop)) continuous_snd
      continuous_const fun q hq => ?_
    show A (q.1.1, q.2) = B (q.1.1, q.2)
    rw [hq, hmid]
  have hper : ∀ p, f p 0 = f p 1 := fun p => by
    simp only [f, if_pos (by linarith : (0 : ℝ) ≤ 2 * η), if_neg (not_le.2 hη1), hend]
  refine ⟨fun p => f p (Int.fract (p.2 + η)),
    hf.continuousOn.comp_fract (by fun_prop) hper, fun t => (hγ t).symm, fun t => (hγ' t).symm,
    fun u t => ?_⟩
  simp only [f]
  rw [show t + 1 + η = t + η + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast]

variable {j : ℂ → X}

/-- The vertical segment through `x` of half height `e`, closed up in the plane `j` by a straight
segment. -/
def gapLoop (G : ℂ → X) (j : ℂ → X) (hj : IsOpenEmbedding j) (x e η : ℝ) (t : ℝ) : X :=
  let τ := Int.fract (t + η)
  let s := (τ - 2 * η) / (1 - 2 * η)
  if τ ≤ 2 * η then G ⟨x, e * (τ - η) / η⟩
  else j ((1 - s : ℝ) * (hj.toOpenPartialHomeomorph j).symm (G ⟨x, e⟩) +
    (s : ℝ) * (hj.toOpenPartialHomeomorph j).symm (G ⟨x, -e⟩))

/-- **Loops through one gap.**  A loop which lies in the plane except for a short piece crossing
the axis upwards inside the rectangle is freely homotopic to the standard loop through any point
of the gap. -/
theorem loopHomotopic_gapLoop (hj : IsOpenEmbedding j) {G : ℂ → X} (hG : Continuous G)
    {lo hi e η x : ℝ} (he : 0 < e) (hη : 0 < η) (hη1 : 2 * η < 1) (hx : x ∈ Ioo lo hi)
    (hoff : ∀ z : ℂ, z.re ∈ Ioo lo hi → |z.im| ≤ e → z.im ≠ 0 → G z ∈ range j)
    {γ : ℝ → X} (hγ : Continuous γ) (hp : Periodic γ 1)
    (hrest : ∀ t ∈ Icc η (1 - η), γ t ∈ range j) {z : ℝ → ℂ}
    (hz : ContinuousOn z (Icc (-η) η)) (hzγ : ∀ t ∈ Icc (-η) η, G (z t) = γ t)
    (hzre : ∀ t ∈ Icc (-η) η, (z t).re ∈ Ioo lo hi) (hzim : ∀ t ∈ Icc (-η) η, |(z t).im| ≤ e)
    (hpos : 0 < (z η).im) (hneg : (z (-η)).im < 0) :
    LoopHomotopic γ (gapLoop G j hj x e η) := by
  set J := hj.toOpenPartialHomeomorph j
  have hJ : ∀ y ∈ range j, j (J.symm y) = y := fun y hy =>
    IsOpenEmbedding.toOpenPartialHomeomorph_right_inv j hj hy
  have hJc : ContinuousOn J.symm (range j) := by
    simpa [J] using J.symm.continuousOn
  let cl : ℝ → ℝ := fun u => projIcc 0 1 zero_le_one u
  have hcl : Continuous cl := continuous_subtype_val.comp continuous_projIcc
  have hcl0 : cl 0 = 0 := by simp [cl, projIcc_left]
  have hcl1 : cl 1 = 1 := by simp [cl, projIcc_right]
  have hclm : ∀ u, cl u ∈ Icc (0 : ℝ) 1 := fun u => (projIcc 0 1 zero_le_one u).2
  have hηle : -η ≤ η := by linarith
  let zE : ℝ → ℂ := IccExtend hηle (fun t : Icc (-η) η => z t)
  have hzE : Continuous zE := continuous_IccExtend_iff.2 hz.domRestrict
  have hzE' : ∀ t ∈ Icc (-η) η, zE t = z t := fun t ht => IccExtend_of_mem hηle _ ht
  let W : ℝ × ℝ → ℂ := fun p => (1 - cl p.1 : ℝ) * zE (p.2 - η) +
    (cl p.1 : ℝ) * ⟨x, e * (p.2 - η) / η⟩
  have hW : Continuous W := by
    simp only [W, Complex.mk_eq_add_mul_I]
    fun_prop
  -- the ends of the moving piece are in the plane
  have hends : ∀ u, W (u, 2 * η) = (1 - cl u : ℝ) * z η + (cl u : ℝ) * ⟨x, e⟩ ∧
      W (u, 0) = (1 - cl u : ℝ) * z (-η) + (cl u : ℝ) * ⟨x, -e⟩ := fun u => by
    constructor
    · simp only [W, show 2 * η - η = η by ring, hzE' η (right_mem_Icc.2 hηle),
        mul_div_cancel_right₀ e hη.ne']
    · simp only [W, zero_sub, hzE' (-η) (left_mem_Icc.2 hηle),
        show e * -η / η = -e by field_simp]
  have hmem : ∀ u, G (W (u, 2 * η)) ∈ range j ∧ G (W (u, 0)) ∈ range j := fun u => by
    obtain ⟨h1, h2⟩ := hclm u
    have key : ∀ w : ℂ, w.re ∈ Ioo lo hi → ∀ b : ℝ, |w.im| ≤ e → |b| ≤ e →
        ((1 - cl u : ℝ) * w + (cl u : ℝ) * ⟨x, b⟩ : ℂ).re ∈ Ioo lo hi ∧
          |((1 - cl u : ℝ) * w + (cl u : ℝ) * ⟨x, b⟩ : ℂ).im| ≤ e := by
      intro w hw b hwe hbe
      refine ⟨?_, ?_⟩
      · simpa using (convex_Ioo lo hi) hw hx (sub_nonneg.2 h2) h1 (sub_add_cancel 1 (cl u))
      · have := (convex_Icc (-e) e) (abs_le.1 hwe) (abs_le.1 hbe) (sub_nonneg.2 h2) h1
          (sub_add_cancel 1 (cl u))
        rw [abs_le]
        simpa using this
    have hee : |e| ≤ e := le_of_eq (abs_of_pos he)
    rw [(hends u).1, (hends u).2]
    constructor
    · obtain ⟨k1, k2⟩ := key _ (hzre η (right_mem_Icc.2 hηle)) e
        (hzim η (right_mem_Icc.2 hηle)) hee
      refine hoff _ k1 k2 (ne_of_gt ?_)
      simp only [Complex.add_im, Complex.im_ofReal_mul]
      rcases h1.eq_or_lt with h | h
      · rw [← h]; linarith
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith) hpos.le) (mul_pos h he)
    · obtain ⟨k1, k2⟩ := key _ (hzre (-η) (left_mem_Icc.2 hηle)) (-e)
        (hzim (-η) (left_mem_Icc.2 hηle)) (by rwa [abs_neg])
      refine hoff _ k1 k2 (ne_of_lt ?_)
      simp only [Complex.add_im, Complex.im_ofReal_mul]
      rcases h1.eq_or_lt with h | h
      · rw [← h]; linarith
      · exact add_neg_of_nonpos_of_neg (mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg.le)
          (mul_neg_of_pos_of_neg h (by linarith))
  let p : ℝ → ℂ := fun u => J.symm (G (W (u, 2 * η)))
  let q : ℝ → ℂ := fun u => J.symm (G (W (u, 0)))
  have hpc : Continuous p := hJc.comp_continuous (by fun_prop) fun u => (hmem u).1
  have hqc : Continuous q := hJc.comp_continuous (by fun_prop) fun u => (hmem u).2
  -- the long piece in the plane
  have h2η : 2 * η ≤ 1 := hη1.le
  have hτ : ∀ τ : Icc (2 * η) 1, γ ((τ : ℝ) - η) ∈ range j := fun τ =>
    hrest _ ⟨by linarith [τ.2.1], by linarith [τ.2.2]⟩
  let β : ℝ → ℂ := IccExtend h2η fun τ => J.symm (γ ((τ : ℝ) - η))
  have hβ : Continuous β := continuous_IccExtend_iff.2
    (hJc.comp_continuous (by fun_prop) hτ)
  have hβ' : ∀ τ ∈ Icc (2 * η) 1, β τ = J.symm (γ (τ - η)) := fun τ h => IccExtend_of_mem h2η _ h
  let L : ℝ × ℝ → ℂ := fun r => (1 - (r.2 - 2 * η) / (1 - 2 * η) : ℝ) * p r.1 +
    ((r.2 - 2 * η) / (1 - 2 * η) : ℝ) * q r.1
  have hne : (1 : ℝ) - 2 * η ≠ 0 := by linarith
  have hL0 : ∀ u, L (u, 2 * η) = p u := fun u => by simp [L]
  have hL1 : ∀ u, L (u, 1) = q u := fun u => by
    simp only [L, div_self hne, sub_self, Complex.ofReal_zero, Complex.ofReal_one, zero_mul,
      one_mul, zero_add]
  let B : ℝ × ℝ → X := fun r => j ((1 - cl r.1 : ℝ) * (β r.2 - L (0, r.2)) + L r)
  have hB : Continuous B := hj.continuous.comp (by simp only [L]; fun_prop)
  have hW0 : ∀ τ, W (0, τ) = zE (τ - η) := fun τ => by simp [W, hcl0]
  have hβ0 : β (2 * η) = p 0 ∧ β 1 = q 0 := by
    constructor
    · rw [hβ' _ ⟨le_rfl, h2η⟩]
      simp only [p, hW0, show 2 * η - η = η by ring, hzE' η (right_mem_Icc.2 hηle),
        hzγ η (right_mem_Icc.2 hηle)]
    · rw [hβ' _ ⟨h2η, le_rfl⟩]
      simp only [q, hW0, zero_sub, hzE' (-η) (left_mem_Icc.2 hηle),
        hzγ (-η) (left_mem_Icc.2 hηle)]
      rw [show (1 : ℝ) - η = -η + 1 by ring, hp]
  refine loopHomotopic_of_pieces hη hη1 (A := fun r => G (W r)) (B := B) (hG.comp hW) hB
    (fun u => ?_) (fun u => ?_) (fun t => ?_) fun t => ?_
  · simp only [B, hL0, hβ0.1, sub_self, mul_zero, zero_add, p, hJ _ (hmem u).1]
  · simp only [B, hL1, hβ0.2, sub_self, mul_zero, zero_add, q, hJ _ (hmem u).2]
  · have hγf : γ t = γ (Int.fract (t + η) - η) := by
      conv_lhs => rw [show t = Int.fract (t + η) - η + (⌊t + η⌋ : ℤ) * (1 : ℝ) by
        rw [mul_one, Int.fract]; ring]
      exact hp.int_mul _ _
    have h0 := Int.fract_nonneg (t + η)
    have h1 := (Int.fract_lt_one (t + η)).le
    split_ifs with h
    · rw [hW0, hzE' _ ⟨by linarith, by linarith⟩, hzγ _ ⟨by linarith, by linarith⟩, hγf]
    · simp only [B, hcl0, sub_zero, Complex.ofReal_one, one_mul, sub_add_cancel]
      rw [hβ' _ ⟨(not_le.1 h).le, h1⟩,
        hJ _ (hrest _ ⟨by linarith [not_le.1 h], by linarith⟩), hγf]
  · have hW1 : ∀ τ, W (1, τ) = ⟨x, e * (τ - η) / η⟩ := fun τ => by simp [W, hcl1]
    simp only [gapLoop]
    split_ifs with h
    · rw [hW1]
    · simp only [B, hcl1, sub_self, Complex.ofReal_zero, zero_mul, zero_add, L, p, q, hW1,
        show e * (2 * η - η) / η = e by field_simp; ring,
        show e * (0 - η) / η = -e by field_simp; ring]
      rfl

/-- In a chart in which a wall is the vertical axis, the two half discs lie on opposite sides. -/
theorem exists_sign_along (φ : ℝ × ℝ → X) (hφ : IsOpenEmbedding φ) {T : X → ℝ} {R : Set X}
    (hR : IsOpen R) (h0 : φ (0, 0) ∈ R) (hT : ContinuousOn T R)
    (hT0 : ∀ q, φ q ∈ R → (T (φ q) = 0 ↔ q.1 = 0))
    (hboth : ∀ O, IsOpen O → φ (0, 0) ∈ O → (∃ y ∈ O ∩ R, 0 < T y) ∧ ∃ y ∈ O ∩ R, T y < 0) :
    ∃ r > 0, ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, φ q ∈ R ∧
      (0 < q.1 → 0 < σ * T (φ q)) ∧ (q.1 < 0 → σ * T (φ q) < 0) := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 ((hR.preimage hφ.continuous).mem_nhds
    (show φ ((0, 0) : ℝ × ℝ) ∈ R from h0))
  rw [show ((0, 0) : ℝ × ℝ) = 0 from rfl] at hball
  set f : ℝ × ℝ → ℝ := fun q => T (φ q)
  have hf : ContinuousOn f (Metric.ball 0 r) := hT.comp hφ.continuous.continuousOn hball
  let Hp : Set (ℝ × ℝ) := Metric.ball 0 r ∩ {q | 0 < q.1}
  let Hn : Set (ℝ × ℝ) := Metric.ball 0 r ∩ {q | q.1 < 0}
  have hconn : IsPreconnected Hp ∧ IsPreconnected Hn :=
    ⟨((convex_ball _ _).inter ((convex_Ioi (0 : ℝ)).linear_preimage
      (LinearMap.fst ℝ ℝ ℝ))).isPreconnected,
     ((convex_ball _ _).inter ((convex_Iio (0 : ℝ)).linear_preimage
      (LinearMap.fst ℝ ℝ ℝ))).isPreconnected⟩
  have hconst : ∀ H : Set (ℝ × ℝ), IsPreconnected H → H ⊆ Metric.ball 0 r →
      (∀ q ∈ H, q.1 ≠ 0) → (∀ q ∈ H, 0 < f q) ∨ ∀ q ∈ H, f q < 0 := by
    intro H hH hsub hne
    by_contra hcon
    push Not at hcon
    obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hcon
    obtain ⟨q, hq, hq0⟩ := (hH.image f (hf.mono hsub)).ordConnected.out
      (mem_image_of_mem f ha) (mem_image_of_mem f hb) ⟨ha', hb'⟩
    exact hne q hq ((hT0 q (hball (hsub hq))).1 hq0)
  have hp' := hconst Hp hconn.1 inter_subset_left fun q hq => ne_of_gt hq.2
  have hn' := hconst Hn hconn.2 inter_subset_left fun q hq => ne_of_lt hq.2
  obtain ⟨⟨yp, ⟨⟨qp, hqp, rfl⟩, -⟩, hyp⟩, yn, ⟨⟨qn, hqn, rfl⟩, -⟩, hyn⟩ :=
    hboth _ (hφ.isOpenMap _ Metric.isOpen_ball)
      (mem_image_of_mem φ (Metric.mem_ball_self (x := (0 : ℝ × ℝ)) hr))
  have hsplit : ∀ q ∈ Metric.ball (0 : ℝ × ℝ) r, f q ≠ 0 → q ∈ Hp ∨ q ∈ Hn := fun q hq hne => by
    rcases lt_trichotomy q.1 0 with h | h | h
    · exact .inr ⟨hq, h⟩
    · exact absurd ((hT0 q (hball hq)).2 h) hne
    · exact .inl ⟨hq, h⟩
  have hpp := hsplit qp hqp (ne_of_gt hyp)
  have hnn := hsplit qn hqn (ne_of_lt hyn)
  rcases hp' with hp' | hp'
  · have hn'' : ∀ q ∈ Hn, f q < 0 := hn'.resolve_left fun h => by
      rcases hnn with h' | h'
      · exact absurd (hp' qn h') (not_lt.2 hyn.le)
      · exact absurd (h qn h') (not_lt.2 hyn.le)
    refine ⟨r, hr, 1, .inl rfl, fun q hq => ⟨hball hq, fun h => ?_, fun h => ?_⟩⟩
    · simpa using hp' q ⟨hq, h⟩
    · simpa using hn'' q ⟨hq, h⟩
  · have hn'' : ∀ q ∈ Hn, 0 < f q := hn'.resolve_right fun h => by
      rcases hpp with h' | h'
      · exact absurd (hp' qp h') (not_lt.2 hyp.le)
      · exact absurd (h qp h') (not_lt.2 hyp.le)
    refine ⟨r, hr, -1, .inr rfl, fun q hq => ⟨hball hq, fun h => ?_, fun h => ?_⟩⟩
    · simpa using hp' q ⟨hq, h⟩
    · simpa using hn'' q ⟨hq, h⟩

end FurtherProofs.DInvariant.Surface
