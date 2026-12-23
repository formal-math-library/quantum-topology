/-
Lifts and passages at the crossings of the upper curves of the twisted surgery triangle.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingRadius
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedPassages
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedQuadruple

/-!
# Closing up a domain of the twisted system

A map to the circle that is one on the lower circles has lifts on the planes of all bands, and
their values at the levels of the lower circles do not depend on the height.  Along a curve of
fractional slope the parameter of a strand or of a place determines a window and a number of
turns, and the lift there is the value of the band or of the gap less these turns.  On the
horizontal segment at the height `-3 / 5` from the radius of the longitude to a radius above all
slots lie one strand of each residue of both twisted curves and nothing else, so a domain changes
along it by the windows that its edges on the two curves pass.

## Main definitions

* `KnotFloer.SurgeryFormula.IsBandLifts`: the lifts on the planes of the bands.

## Main results

* `KnotFloer.SurgeryFormula.exists_isBandLifts`: they exist.
* `KnotFloer.SurgeryFormula.IsGapLift.place_eq`: the lift is constant along a place.
* `KnotFloer.SurgeryFormula.IsFractionalSystem.exists_strand_window`, `exists_gap_window`: the
  windows of parameters, and `IsFractionalLift.apply_strand`, `apply_gap`: the lifts there.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.horizontal_sum`: the change along the segment.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}

/-- *Band lifts*: arguments of the map of a frame on the planes of its bands, growing by one turn
around the meridian and by none around the other cores. -/
structure IsBandLifts (F : WindingFrame S (t + 1)) (M : Fin (t + 1) → ℝ × ℝ → ℝ) : Prop where
  continuous : ∀ j, Continuous (M j)
  lift : ∀ j p, Circle.exp (M j p) = F.map (F.band j p)
  period : ∀ j s θ, M j (s + 2 * π, θ) = M j (s, θ) + if j = F.μ then 2 * π else 0

/-- **Band lifts exist.** -/
theorem exists_isBandLifts [RiemannSurface S] (F : WindingFrame S (t + 1)) :
    ∃ M, IsBandLifts F M := by
  have h : ∀ j, ∃ M : ℝ × ℝ → ℝ, Continuous M ∧ (∀ p, Circle.exp (M p) = F.map (F.band j p)) ∧
      ∀ s θ, M (s + 2 * π, θ) = M (s, θ) + if j = F.μ then 2 * π else 0 := fun j => by
    obtain ⟨L, hL⟩ := exists_isCircleLift F.map (c := F.core j)
      (F.isSmoothEmbedding_core j).isEmbedding.continuous
    obtain ⟨M, h1, h2, -, h3⟩ := exists_bandLift F.map (F.isBand j).contMDiff.continuous
      (fun s θ => (F.isBand j).periodic s θ) hL.1 (fun s => by rw [hL.2, F.core_exp])
      (n := if j = F.μ then 1 else 0) fun s => by
        rw [F.degree_core j L hL s]
        split_ifs <;> simp
    exact ⟨M, h1, h2, fun s θ => by rw [h3]; split_ifs <;> simp⟩
  choose M h1 h2 h3 using h
  exact ⟨M, h1, h2, h3⟩

namespace IsBandLifts

variable {F : WindingFrame S (t + 1)} {M : Fin (t + 1) → ℝ × ℝ → ℝ} (hM : IsBandLifts F M)

include hM

/-- Whole turns around the meridian. -/
theorem add_int_mul (k : ℤ) (s θ : ℝ) :
    M F.μ (s + k * (2 * π), θ) = M F.μ (s, θ) + k * (2 * π) := by
  have hp : Periodic (fun z => M F.μ (z, θ) - z) (2 * π) := fun z => by
    simp only [hM.period, if_true]
    ring
  have := hp.int_mul k s
  linarith

/-- At a level of a lower circle the lift does not depend on the height. -/
theorem level_eq {j i : Fin (t + 1)} {s θ : ℝ} (hs : s ∈ F.level j i) (hθ : |θ| < 1) :
    M j (s, θ) = M j (s, 0) :=
  bandLift_eq_core (hM.continuous j) (hM.lift j) (fun u hu => by
    obtain ⟨w, hw⟩ := ((F.isRadial j).mem_iff i (s, u) hu).2 hs
    rw [← hw, F.map_lower]) hθ

/-- Off the meridian the lift is a function on the band. -/
theorem congr {j : Fin (t + 1)} (hj : j ≠ F.μ) {p p' : ℝ × ℝ} (hp : |p.2| < 1) (hp' : |p'.2| < 1)
    (h : F.band j p = F.band j p') : M j p = M j p' := by
  obtain ⟨h2, k, hk⟩ := (F.isBand j).injective p p' hp hp' h
  have hper : Periodic (fun z => M j (z, p'.2)) (2 * π) := fun z => by
    simp only [hM.period, if_neg hj, add_zero]
  obtain ⟨s, θ⟩ := p
  obtain ⟨s', θ'⟩ := p'
  simp only at h2 hk hper ⊢
  rw [h2, show s = s' + k * (2 * π) by linarith]
  exact hper.int_mul k s'

end IsBandLifts

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φ : Fin t → E3 → Y} {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}
  {M : Fin (t + 1) → ℝ × ℝ → ℝ} {R : ℝ × ℝ → ℝ}

/-- **The lift between the windows is constant along a place.** -/
theorem IsGapLift.place_eq {P : Type*} {c : P → Fin (t + 1)} {X : P → ℝ → ℝ}
    {M₀ : ℝ × ℝ → ℝ} (hR : IsGapLift T ι F a₀ δ₀ σ η M₀ R) (W : IsTubeFrame T φ ι F a₀ δ₀ σ)
    (hgap : IsFamilyGap T φ ι F σ η) (hX : IsGapPlaces T ι F a₀ δ₀ σ η c X) (p : P) {u : ℝ}
    (hu : |u| ≤ η / 2) : R (X p u, u) = R (X p 0, 0) := by
  have hη := hgap.pos
  have hone : ∀ v ∈ Icc (-(η / 2)) (η / 2), Circle.exp (R (X p v, v)) = Circle.exp 0 := by
    intro v hv
    have hv' : |v| ≤ η / 2 := abs_le.2 hv
    obtain ⟨y, hy⟩ := torusPoint_gapAngle_mem_range W hgap (c := F.s₀ + v)
      (by rw [add_sub_cancel_left]; linarith) (X p v)
    obtain ⟨w, hw⟩ := hX.lower p v y hv' hy
    rw [hR.lift _ _ y (hX.mem p v hv') hv' hy, ← hw, F.map_lower, Circle.exp_zero]
  have := sub_eq_sub_of_exp_eq (P := fun v => R (X p v, v)) (Q := fun _ => (0 : ℝ))
    isPreconnected_Icc (hR.continuous.comp_continuousOn
      ((hX.continuous p).prodMk continuousOn_id)) continuousOn_const hone
    (a := 0) (b := u) ⟨by linarith, by linarith⟩ (abs_le.1 hu)
  linarith

section Windows

variable [RiemannSurface S] (D : IsFractionalSystem T φ ι F a₀ δ₀ σ q N ε b η L γ)

include D

omit [RiemannSurface S] in
/-- **The window of the parameter of a strand**, seen from the height `-3 / 5`. -/
theorem IsFractionalSystem.exists_strand_window {j : ℤ} {θ : ℝ} (hlo : -(3 / 5) < θ)
    (hhi : θ ≤ 3 / 4) {y : ℝ} (hy : Circle.exp y = strandParam a₀ δ₀ q N j θ) :
    ∃ W l : ℤ, j = N * W + l * q ∧ (q : ℝ) * y = a₀ + W * (2 * π) - δ₀ * θ ∧
      ⌊((q : ℝ) * y - (a₀ + δ₀ * (3 / 5))) / (2 * π)⌋ = W - 1 := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hy
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hδ := D.frame.pos
  have hδ1 := D.frame.le_one
  have e : (q : ℝ) * y = a₀ + ((strandWindow q N j + k * q : ℤ) : ℝ) * (2 * π) - δ₀ * θ := by
    rw [hk]
    field_simp
    push_cast
    ring
  refine ⟨_, strandTurns q N j - N * k, ?_, e, ?_⟩
  · linear_combination -(strandWindow_spec D.strands.coprime j)
  · have hπ := Real.pi_gt_three
    rw [e, Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    push_cast
    constructor <;> nlinarith

omit [RiemannSurface S] in
/-- **The window of the parameter of a position between windows**, seen from the height
`-3 / 5`. -/
theorem IsFractionalSystem.exists_gap_window {r : Fin q} {x : ℝ} (hx : x ∈ gapInterval a₀ δ₀)
    {y : ℝ} (hy : Circle.exp y = gapParam q N r x) :
    ∃ W l : ℤ, ((r : ℕ) : ℤ) = N * W + l * q ∧ (q : ℝ) * y = x + W * (2 * π) ∧
      ⌊((q : ℝ) * y - (a₀ + δ₀ * (3 / 5))) / (2 * π)⌋ = W := by
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 hy
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hδ := D.frame.pos
  have e : (q : ℝ) * y = x + ((strandWindow q N (r : ℕ) + k * q : ℤ) : ℝ) * (2 * π) := by
    rw [hk]
    field_simp
    push_cast
    ring
  refine ⟨_, strandTurns q N (r : ℕ) - N * k, ?_, e, ?_⟩
  · linear_combination -(strandWindow_spec D.strands.coprime ((r : ℕ) : ℤ))
  · rw [e, Int.floor_eq_iff, le_div_iff₀ Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
    push_cast
    constructor <;> nlinarith [hx.1, hx.2]

variable {Hw : ℝ → ℝ} (hH : IsFractionalLift F a₀ δ₀ q N ε b L γ (M F.μ) R Hw)
  (hM : IsBandLifts F M)

include hH

omit [RiemannSurface S] in
/-- **The lift on a strand.** -/
theorem IsFractionalLift.apply_strand {j W l : ℤ} {θ y : ℝ} (hθ : |θ| ≤ 3 / 4)
    (hj : j = N * W + l * q) (hy : (q : ℝ) * y = a₀ + W * (2 * π) - δ₀ * θ) (hM : IsBandLifts F M) :
    Hw y = M F.μ (L j θ, θ) - l * (2 * π) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  rw [hj, D.strands.add_mul, hM.add_int_mul, add_sub_cancel_right, ← hH.window W θ hθ, ← hy,
    mul_div_cancel_left₀ _ hq]

omit [RiemannSurface S] in
/-- **The lift between the windows.** -/
theorem IsFractionalLift.apply_gap {r : Fin q} {W l : ℤ} {x y : ℝ} (hx : x ∈ gapInterval a₀ δ₀)
    (hr : ((r : ℕ) : ℤ) = N * W + l * q) (hy : (q : ℝ) * y = x + W * (2 * π)) :
    Hw y = R (x, b - F.s₀ + ε * (r : ℕ)) - l * (2 * π) := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hqz : (0 : ℤ) < q := by exact_mod_cast D.strands.pos
  obtain ⟨hd, hm⟩ := (Int.ediv_emod_unique hqz).2
    ⟨show ((r : ℕ) : ℤ) + q * (-l) = N * W by rw [hr]; ring, by omega, by exact_mod_cast r.2⟩
  have := hH.gap W x hx
  rw [hd, hm] at this
  push_cast at this
  rw [← mul_div_cancel_left₀ y hq, hy, this]
  ring

end Windows

variable [RiemannSurface S] {n : ℤ} {m a : ℕ} {c ψ : ℝ} {δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φ ι F a₀ δ₀ σ q n m a ε b c η ψ γ δ) {f : S → ℤ}

include D

omit [RiemannSurface S] in
/-- A strand of one of the two curves that is within a half turn above the radius of the longitude
at the height `-3 / 5` is one of a residue. -/
theorem residue_of_slot {d x : ℝ} (hd : d ∈ Icc c 0) {j : ℤ} (hx : x = b + d + slotLevel q ε j)
    (h1 : F.s₀ ≤ x) (h2 : x < F.s₀ + π) : ∃ r : Fin q, x = b + d + ε * (r : ℕ) := by
  obtain ⟨s1, s2⟩ := slotLevel_mem D.first.strands.pos D.width_pos j
  have hπ := Real.pi_pos
  have hlo : (-1 : ℝ) < (j / q : ℤ) := by nlinarith [D.lt_half, hd.2]
  have hhi : ((j / q : ℤ) : ℝ) < 1 := by nlinarith [D.radius_lt, hd.1]
  have hlo' : -1 < j / (q : ℤ) := by exact_mod_cast hlo
  have hhi' : j / (q : ℤ) < 1 := by exact_mod_cast hhi
  have hqz : (0 : ℤ) < q := by exact_mod_cast D.first.strands.pos
  have h0 : j / (q : ℤ) = 0 := by omega
  have e := Int.mul_ediv_add_emod j (q : ℤ)
  rw [h0, mul_zero, zero_add] at e
  have hj0 := Int.emod_nonneg j hqz.ne'
  have hjq := Int.emod_lt_of_pos j hqz
  refine ⟨⟨j.toNat, by omega⟩, ?_⟩
  rw [hx, slotLevel, h0, e]
  have : ((j.toNat : ℕ) : ℝ) = (j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by omega)
  simp [this]

omit [RiemannSurface S] in
/-- **The points of the families on the segment** are strands of residues. -/
theorem horizontal_cases {x : ℝ} (h1 : F.s₀ ≤ x) (h2 : x < F.s₀ + η) (h3 : x < F.s₀ + π)
    (h : F.band F.μ (x, -(3 / 5)) ∈ ⋃ i, circleSet (families F ψ γ δ i)) :
    ∃ r : Fin q, x = b + ε * (r : ℕ) ∨ x = b + c + ε * (r : ℕ) := by
  have hθ : |(-(3 / 5) : ℝ)| ≤ 3 / 4 := by norm_num
  have hθ1 : |(-(3 / 5) : ℝ)| < 1 := by norm_num
  obtain ⟨i, hi⟩ := mem_iUnion.1 h
  obtain ⟨k, u, hu⟩ := mem_iUnion.1 hi
  fin_cases i <;> simp only [families, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
    Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at hu
  · exfalso
    have := D.first.gap.level k x (((F.isRadial F.μ).mem_iff k (x, _) hθ1).1 ⟨u, hu⟩) 0
    rw [Int.cast_zero, zero_mul, add_zero, abs_of_nonneg (by linarith)] at this
    linarith
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [shiftedFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective hθ).1 ⟨u, hu⟩
      rw [turnLevel_of_le (by norm_num)] at hl
      obtain ⟨r, hr⟩ := D.residue_of_slot (d := 0) ⟨D.neg.le, le_rfl⟩ (x := x) (j := l)
        (by linarith) h1 h3
      exact ⟨r, Or.inl (by linarith)⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp ψ γ hk] at hu
      exact absurd (F.band_disjoint k F.μ _ _
        (((shiftHeight_spec ψ).2.2 s).trans_lt (by norm_num)) hθ1 hu) hk
  · rcases eq_or_ne k F.μ with rfl | hk
    · rw [fractionalFamily_self] at hu
      obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective hθ).1 ⟨u, hu⟩
      rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_of_le (by norm_num),
        sub_zero] at hl
      obtain ⟨r, hr⟩ := D.residue_of_slot (d := c) ⟨le_rfl, D.neg.le⟩ (x := x) (j := l) hl h1 h3
      exact ⟨r, Or.inr hr⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hk] at hu
      exact absurd (F.band_disjoint k F.μ _ _
        ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hθ1 hu) hk
  · exact (F.band_notMem_core (j := F.μ) (p := (x, -(3 / 5))) hθ1 (by norm_num)
      (mem_iUnion.2 ⟨k, u, hu⟩)).elim

omit [RiemannSurface S] in
/-- **The change along the segment**: from the radius of the longitude to a radius above the
slots a domain changes by the windows that its edges on the two curves pass. -/
theorem horizontal_sum (hf : ∀ u ∈ (⋃ i, circleSet (families F ψ γ δ i))ᶜ,
      ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F ψ γ δ i))ᶜ u, f v = f u)
    {top : ℝ} (h1 : b + ε * q ≤ top) (h2 : top < F.s₀ + η) (h3 : top < F.s₀ + π)
    {Jγ Jδ : Fin q → ℤ}
    (hγ : ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (b + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + ε * (r : ℕ) - τ, -(3 / 5))) = Jγ r)
    (hδ : ∀ r : Fin q, ∀ᶠ τ in 𝓝[>] 0, f (F.band F.μ (b + c + ε * (r : ℕ) + τ, -(3 / 5))) -
      f (F.band F.μ (b + c + ε * (r : ℕ) - τ, -(3 / 5))) = Jδ r) :
    f (F.band F.μ (top, -(3 / 5))) - f (F.band F.μ (F.s₀, -(3 / 5))) = ∑ r, Jγ r + ∑ r, Jδ r := by
  classical
  have hε := D.width_pos
  set e : Fin q ⊕ Fin q → ℝ :=
    Sum.elim (fun r => b + ε * (r : ℕ)) fun r => b + c + ε * (r : ℕ) with he
  have hr : ∀ r : Fin q, 0 ≤ ε * (r : ℕ) ∧ ε * (r : ℕ) < ε * q := fun r =>
    ⟨mul_nonneg hε.le (Nat.cast_nonneg _), mul_lt_mul_of_pos_left (by exact_mod_cast r.2) hε⟩
  have hsub : ∀ r r' : Fin q, ε * (r : ℕ) + c ≠ ε * (r' : ℕ) := fun r r' h => by
    have hlt : |((r : ℕ) : ℝ) - (r' : ℕ)| < 1 := by
      refine lt_of_mul_lt_mul_left ?_ hε.le
      rw [mul_one, ← abs_of_pos hε, ← abs_mul, abs_of_pos hε,
        show ε * (((r : ℕ) : ℝ) - (r' : ℕ)) = -c by linarith, abs_of_pos (neg_pos.2 D.neg)]
      exact D.neg_lt
    have : |((r : ℕ) : ℤ) - (r' : ℕ)| < 1 := by exact_mod_cast hlt
    rw [abs_lt] at this
    have : (r : ℕ) = (r' : ℕ) := by omega
    rw [this] at h
    linarith [D.neg]
  have hinj : Injective e := by
    rintro (r | r) (r' | r') h <;> simp only [he, Sum.elim_inl, Sum.elim_inr] at h
    · exact congrArg Sum.inl
        (Fin.ext (by exact_mod_cast mul_left_cancel₀ hε.ne' (add_left_cancel h)))
    · exact absurd (show ε * (r' : ℕ) + c = ε * (r : ℕ) by linarith) (hsub r' r)
    · exact absurd (show ε * (r : ℕ) + c = ε * (r' : ℕ) by linarith) (hsub r r')
    · exact congrArg Sum.inr
        (Fin.ext (by exact_mod_cast mul_left_cancel₀ hε.ne' (add_left_cancel h)))
  set J : ℝ → ℤ := Function.extend e (Sum.elim Jγ Jδ) 0 with hJ
  have hJe : ∀ z, J (e z) = Sum.elim Jγ Jδ z := fun z => hinj.extend_apply _ _ z
  have key := sub_eq_sum_jumps (f := fun x => f (F.band F.μ (x, -(3 / 5)))) (J := J)
    (Finset.univ.image e) (A := F.s₀) (B := top)
    (by linarith [D.radius_lt, D.neg, mul_nonneg hε.le (Nat.cast_nonneg (α := ℝ) q)]) ?_ ?_ ?_
  · rw [key, Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_sum_type]
    simp only [hJe, Sum.elim_inl, Sum.elim_inr]
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨r | r, rfl⟩ <;> simp only [he, Sum.elim_inl, Sum.elim_inr, mem_Ioo] <;>
      constructor <;> linarith [(hr r).1, (hr r).2, D.neg, D.radius_lt]
  · intro u v hu huv hv hne
    refine Plus.eq_of_isPreconnected hf ((isPreconnected_Icc (a := u) (b := v)).image
      (fun x => F.band F.μ (x, -(3 / 5))) (((F.isBand F.μ).contMDiff.continuous.comp
        (by fun_prop)).continuousOn)) ?_ ⟨u, left_mem_Icc.2 huv, rfl⟩
      ⟨v, right_mem_Icc.2 huv, rfl⟩ |>.symm
    rintro _ ⟨x, hx, rfl⟩ hC
    obtain ⟨r, hr' | hr'⟩ := D.horizontal_cases (by linarith [hx.1]) (by linarith [hx.2])
      (by linarith [hx.2]) hC
    · exact hne (e (.inl r)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (by simpa [he, ← hr'] using hx)
    · exact hne (e (.inr r)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        (by simpa [he, ← hr'] using hx)
  · simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rintro _ ⟨r | r, rfl⟩ <;> rw [hJe]
    exacts [hγ r, hδ r]

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
