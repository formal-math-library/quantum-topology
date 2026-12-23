/-
The upper families of the twisted surgery triangle and the position in which they are used.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.FractionalDiagram
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProfiles

/-!
# The upper families of the twisted surgery triangle

Beside the curve of slope `n / q` the first family has the waves `sin (s + φ) / 8` over the cores
of the tunnels, the second one the usual translates beside the curve of slope `(n + q m) / q`.  In
a twisted system the two curves have the profiles of `TwistedProfiles` with the slots above the
radius of the longitude and the phase `φ` is generic.  Then two common points of the curves are
crossings of strands inside the descent, the waves cross the translates steeply off the lower
circles, and the families cross each other and the cores transversally.

## Main definitions

* `KnotFloer.SurgeryFormula.shiftHeight`: the wave.
* `KnotFloer.SurgeryFormula.shiftedFamily`: the first family.
* `KnotFloer.SurgeryFormula.IsShiftPhase`: a generic phase.
* `KnotFloer.SurgeryFormula.IsTwistedSystem`: the position.

## Main results

* `KnotFloer.SurgeryFormula.exists_isShiftPhase`.
* `KnotFloer.SurgeryFormula.IsFractionalCurve.exists_strand_eq`: common points of two curves.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.first_second_cases`: those of the two families.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.isCurveFamily_first`, `crosses_lower_first`,
  `crosses_first_core`, `crosses_first_second`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FloerAnalysis.Surgery FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.Diag
  HeegaardFloer
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open FurtherProofs.RationalSurgery

/-- The wave of the first family over the core of a tunnel. -/
def shiftHeight (φ s : ℝ) : ℝ :=
  Real.sin (s + φ) / 8

/-- The wave is smooth, periodic and at most an eighth. -/
theorem shiftHeight_spec (φ : ℝ) : ContDiff ℝ ∞ (shiftHeight φ) ∧
    Periodic (shiftHeight φ) (2 * π) ∧ ∀ s, |shiftHeight φ s| ≤ 1 / 8 :=
  ⟨(Real.contDiff_sin.comp (contDiff_id.add contDiff_const)).div_const _,
    fun s => by
      rw [shiftHeight, shiftHeight, show s + 2 * π + φ = s + φ + 2 * π by ring,
        Real.sin_add_two_pi],
    fun s => by
      rw [shiftHeight, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) (by norm_num)⟩

/-- The derivative of the wave. -/
theorem deriv_shiftHeight (φ s : ℝ) : deriv (shiftHeight φ) s = Real.cos (s + φ) / 8 := by
  have h : HasDerivAt (shiftHeight φ) (Real.cos (s + φ) * 1 / 8) s :=
    (HasDerivAt.comp (h₂ := Real.sin) s (Real.hasDerivAt_sin (s + φ))
      ((hasDerivAt_id s).add_const φ)).div_const 8
  rw [h.deriv, mul_one]

/-- The wave crosses the usual translate and the axis steeply unless the phase is a whole half
turn. -/
theorem deriv_shiftHeight_ne {φ : ℝ} (hφ : Real.sin φ ≠ 0) {s : ℝ} :
    (shiftHeight φ s = 0 → deriv (shiftHeight φ) s ≠ 0) ∧
      (shiftHeight φ s = translateHeight s →
        deriv (shiftHeight φ) s ≠ deriv translateHeight s) := by
  have hsq := Real.sin_sq_add_cos_sq (s + φ)
  refine ⟨fun h hd => ?_, fun h hd => hφ ?_⟩
  · rw [deriv_shiftHeight] at hd
    rw [shiftHeight] at h
    have h1 : Real.sin (s + φ) = 0 := by linarith
    have h2 : Real.cos (s + φ) = 0 := by linarith
    rw [h1, h2] at hsq
    norm_num at hsq
  · rw [deriv_shiftHeight, show deriv translateHeight s = Real.cos s / 4 from
      ((Real.hasDerivAt_sin s).div_const 4).deriv] at hd
    rw [shiftHeight, translateHeight] at h
    have e := Real.sin_sub (s + φ) s
    rw [add_sub_cancel_left, show Real.sin (s + φ) = 2 * Real.sin s by linarith,
      show Real.cos (s + φ) = 2 * Real.cos s by linarith] at e
    linarith

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {t : ℕ}
  {F : WindingFrame S (t + 1)}

/-- The waves over the cores with the curve `γ` in place of the meridian. -/
def shiftedFamily (F : WindingFrame S (t + 1)) (φ : ℝ) (γ : Circle → S) :
    Fin (t + 1) → Circle → S :=
  update (fun j => graphCircle (F.band j) (shiftHeight φ)) F.μ γ

/-- The member at the meridian. -/
theorem shiftedFamily_self (φ : ℝ) (γ : Circle → S) : shiftedFamily F φ γ F.μ = γ :=
  update_self ..

/-- The other members are the waves. -/
theorem shiftedFamily_exp (φ : ℝ) (γ : Circle → S) {j : Fin (t + 1)} (hj : j ≠ F.μ) (s : ℝ) :
    shiftedFamily F φ γ j (Circle.exp s) = F.band j (s, shiftHeight φ s) := by
  rw [shiftedFamily, update_of_ne hj]
  exact Manifold.circleDescent_exp ((F.isBand j).periodic_graph (shiftHeight_spec φ).2.1) s

/-- *A generic phase*: an angle in the first quarter (so that the wave is no translate of the axis
or of the usual wave by half turns, and the crossings of the three alternate in one order) for
which the crossings of the wave with these two lie off the lower circles. -/
structure IsShiftPhase (F : WindingFrame S (t + 1)) (φ : ℝ) : Prop where
  mem : φ ∈ Ioo 0 (π / 2)
  zero_off : ∀ j i s, j ≠ F.μ → shiftHeight φ s = 0 → s ∉ F.level j i
  meet_off : ∀ j i s, j ≠ F.μ → shiftHeight φ s = translateHeight s → s ∉ F.level j i

/-- A generic phase is no half turn. -/
theorem IsShiftPhase.sin_ne {F : WindingFrame S (t + 1)} {φ : ℝ} (h : IsShiftPhase F φ) :
    Real.sin φ ≠ 0 :=
  (Real.sin_pos_of_pos_of_lt_pi h.mem.1 (h.mem.2.trans (half_lt_self Real.pi_pos))).ne'

/-- The levels of the lower circles are countable. -/
theorem countable_level (F : WindingFrame S (t + 1)) (j i : Fin (t + 1)) :
    (F.level j i).Countable := by
  have : DiscreteTopology (F.level j i) := discreteTopology_subtype_iff'.2 fun x hx => by
    obtain ⟨U, hUm, hU, hxU⟩ := _root_.mem_nhds_iff.1 ((F.isRadial j).discrete i x hx)
    exact ⟨U, hU, Subset.antisymm (fun y hy => hUm hy.1 hy.2)
      (singleton_subset_iff.2 ⟨hxU, hx⟩)⟩
  exact countable_coe_iff.1 (countable_of_Lindelof_of_discrete (X := F.level j i))

/-- The solutions of `sin (s + φ) = v` are countable. -/
theorem countable_setOf_sin_add_eq (s v : ℝ) : {φ | Real.sin (s + φ) = v}.Countable := by
  rcases {φ | Real.sin (s + φ) = v}.eq_empty_or_nonempty with h | ⟨φ₀, h₀⟩
  · rw [h]
    exact countable_empty
  refine Countable.mono ?_ ((countable_range fun k : ℤ => 2 * k * π + (s + φ₀) - s).union
    (countable_range fun k : ℤ => (2 * k + 1) * π - (s + φ₀) - s))
  intro φ hφ
  rcases Real.sin_eq_sin_iff.1 ((hφ : _ = v).trans (h₀ : _ = v).symm) with ⟨k, hk | hk⟩
  · exact Or.inl ⟨-k, by push_cast; linarith⟩
  · exact Or.inr ⟨k, by linarith⟩

/-- **Generic phases exist.** -/
theorem exists_isShiftPhase (F : WindingFrame S (t + 1)) : ∃ φ, IsShiftPhase F φ := by
  set bad : Set ℝ := ⋃ (j) (i), ⋃ s ∈ F.level j i,
    {φ | Real.sin (s + φ) = 0} ∪ {φ | Real.sin (s + φ) = 2 * Real.sin s}
  have hbad : bad.Countable :=
    countable_iUnion fun j => countable_iUnion fun i => (countable_level F j i).biUnion
      fun s _ => (countable_setOf_sin_add_eq s 0).union (countable_setOf_sin_add_eq s _)
  obtain ⟨φ, hI, hφ⟩ := (hbad.dense_compl ℝ).inter_open_nonempty _ isOpen_Ioo
    (nonempty_Ioo.2 (half_pos Real.pi_pos))
  simp only [bad, mem_compl_iff, mem_iUnion, mem_union, not_or, not_exists, mem_ofPred_eq]
    at hφ
  refine ⟨φ, hI, fun j i s _ h hs => (hφ j i s hs).1 ?_, fun j i s _ h hs =>
    (hφ j i s hs).2 ?_⟩
  · rw [shiftHeight] at h
    linarith
  · rw [shiftHeight, translateHeight] at h
    linarith

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {ι : S → Y} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ}

/-- **Common points of two fractional curves are common levels of strands.** -/
theorem IsFractionalCurve.exists_strand_eq {q q' : ℕ} {N N' : ℤ} {ε ε' b b' : ℝ}
    {L L' : ℤ → ℝ → ℝ} {γ δ : Circle → S} (hγ : IsFractionalCurve T ι a₀ δ₀ σ q N L γ)
    (hδ : IsFractionalCurve T ι a₀ δ₀ σ q' N' L' δ) (hL : IsBandStrands q N ε b L)
    (hL' : IsBandStrands q' N' ε' b' L') (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    {u v : Circle} (he : γ u = δ v) :
    ∃ (i j l : ℤ) (θ : ℝ), L i θ = L' j θ + l * (2 * π) ∧
      (|θ| ≤ 3 / 4 → γ u = F.band F.μ (L i θ, θ)) := by
  obtain ⟨y, rfl⟩ := Circle.exp_surjective u
  obtain ⟨y', rfl⟩ := Circle.exp_surjective v
  have hA := hL.isAngleStrands W hι
  have hA' := hL'.isAngleStrands W hι
  have e := congrArg ι he
  rw [hγ.apply_eq, hδ.apply_eq, (hA.isSlopeLevel W.pos W.le_one).torusLoop_exp,
    (hA'.isSlopeLevel W.pos W.le_one).torusLoop_exp] at e
  obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e
  set x := (q' : ℝ) * y'
  set w := windowIndex a₀ x
  set θ := -(x - a₀ - w * (2 * π)) / δ₀ with hθ
  have hx : stackedLevel N' a₀ δ₀ (angleStrands σ L') x = angleStrands σ L' (N' * w) θ := rfl
  have hx' : stackedLevel N a₀ δ₀ (angleStrands σ L) ((q : ℝ) * y) =
      angleStrands σ L (N * (w + k)) θ := by
    rw [hk, stackedLevel, windowIndex_add_int_mul, hθ]
    congr 1
    push_cast
    ring
  rw [hx, hx'] at hl
  have hmono : StrictMono fun s => heightCutoff (13 / 16) (7 / 8) θ * σ (s, clampedHeight θ) +
      (1 - heightCutoff (13 / 16) (7 / 8) θ) * s := fun s₁ s₂ hs => by
    have h1 := strictMono_angle W hι (abs_clampedHeight_lt θ) hs
    obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
    simp only at h1 ⊢
    rcases hw0.eq_or_lt with e | e
    · rw [← e]
      linarith
    · nlinarith [mul_pos e (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 hs).le]
  refine ⟨N * (w + k), N' * w, l, θ, hmono.injective ?_, fun hθ' => hι ?_⟩
  · simp only [angleStrands] at hl
    simp only [angle_add_int_mul W]
    linear_combination hl
  · rw [hγ.apply_eq, (hA.isSlopeLevel W.pos W.le_one).torusLoop_exp,
      W.level_band _ (hθ'.trans_lt (by norm_num)), hx', angleStrands_middle hθ']
    refine torusPoint_eq_iff.2 ⟨⟨w + k, ?_⟩, 0, by simp⟩
    rw [hk, hθ, mul_div_cancel₀ _ W.pos.ne']
    push_cast
    ring

variable [RiemannSurface S] {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}

/-- *A twisted system*: the two curves with their profiles as fractional systems, the translation
`c < 0` small, all slots in the gap above the radius of the longitude and a generic phase. -/
structure IsTwistedSystem (T : Knot.Tube K) (φT : Fin t → E3 → Y) (ι : S → Y)
    (F : WindingFrame S (t + 1)) (a₀ δ₀ : ℝ) (σ : ℝ × ℝ → ℝ) (q : ℕ) (n : ℤ) (m a : ℕ)
    (ε b c η φ : ℝ) (γ δ : Circle → S) : Prop where
  first : IsFractionalSystem T φT ι F a₀ δ₀ σ q n ε b η (fun j θ => b + turnLevel q n ε j θ) γ
  second : IsFractionalSystem T φT ι F a₀ δ₀ σ q (n + q * m) ε (b + c) η
    (twistLevel q n m a ε (b + c)) δ
  turns_lt : a < m
  slope_lt : |n| < q * m
  width_pos : 0 < ε
  width_le : ε * q ≤ 2 * π
  neg : c < 0
  neg_lt : -c < ε
  spread : -c + ε * q < π
  radius_lt : F.s₀ < b + c
  lt_gap : b + ε * q < F.s₀ + η
  lt_half : b + ε * q < F.s₀ + π
  phase : IsShiftPhase F φ
  preconnected : IsPreconnected (circleSet (shiftedFamily F φ γ))ᶜ

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

/-- The waves are embedded circles. -/
theorem isSmoothEmbedding_first (j : Fin (t + 1)) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (shiftedFamily F φ γ j) := by
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [shiftedFamily_self]
    exact D.first.curve.isSmoothEmbedding
  · rw [shiftedFamily, update_of_ne hj]
    exact (F.isBand j).isSmoothEmbedding_graph (shiftHeight_spec φ).1 (shiftHeight_spec φ).2.1
      fun s => ((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)

omit [RiemannSurface S] in
/-- The curve of the first family misses the middle halves of the other bands. -/
theorem band_ne_first {j : Fin (t + 1)} (hj : j ≠ F.μ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1 / 2)
    (u : Circle) : F.band j p ≠ γ u :=
  D.first.curve.band_ne D.first.strands D.first.frame D.first.injective D.first.gap D.first.slots
    hj (hp.trans (by norm_num)) u

/-- **The first family is a curve family.** -/
theorem isCurveFamily_first : CurveFamily.IsCurveFamily (shiftedFamily F φ γ) := by
  have hsm := fun s => ((shiftHeight_spec φ).2.2 s).trans (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2)
  have hmix : ∀ j, j ≠ F.μ →
      Disjoint (range (shiftedFamily F φ γ j)) (range (shiftedFamily F φ γ F.μ)) := by
    intro j hj
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [shiftedFamily_exp φ γ hj, shiftedFamily_self] at hv
    exact D.band_ne_first hj (hsm s) v hv.symm
  refine TorusChart.isCurveFamily D.isSmoothEmbedding_first fun i j hij => ?_
  rcases eq_or_ne i F.μ with rfl | hi
  · exact (hmix j (Ne.symm hij)).symm
  rcases eq_or_ne j F.μ with rfl | hj
  · exact hmix i hij
  refine disjoint_left.2 fun x hx hy => ?_
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, hv⟩ := hy
  obtain ⟨s, rfl⟩ := Circle.exp_surjective u
  obtain ⟨r, rfl⟩ := Circle.exp_surjective v
  rw [shiftedFamily_exp φ γ hi, shiftedFamily_exp φ γ hj] at hv
  exact hij (F.band_disjoint j i _ _ ((hsm r).trans_lt (by norm_num))
    ((hsm s).trans_lt (by norm_num)) hv).symm

/-- **The lower circles are transverse to the first family.** -/
theorem crosses_lower_first : CurveFamily.Crosses F.lower (shiftedFamily F φ γ) := by
  intro i j v u he
  rcases eq_or_ne j F.μ with rfl | hj
  · rw [shiftedFamily_self] at he ⊢
    obtain ⟨η', P, hle, hP⟩ := D.first.gap.exists_band
    exact D.first.curve.crosses_lower D.first.strands D.first.frame D.first.injective hP
      (fun j => (D.first.slots j).imp fun k hk => hk.trans_le hle) D.first.steep he
  · rw [shiftedFamily, update_of_ne hj] at he ⊢
    exact F.im_lower_graph_ne_zero j (shiftHeight_spec φ).1 (shiftHeight_spec φ).2.1
      (fun r => ((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num)) he

omit [RiemannSurface S] in
/-- The common points of the first family and the cores. -/
theorem first_core_cases {i j : Fin (t + 1)} {u v : Circle}
    (he : shiftedFamily F φ γ i u = F.core j v) :
    i = j ∧ ((i ≠ F.μ ∧ ∃ s, u = Circle.exp s ∧ shiftHeight φ s = 0 ∧
        F.core j v = F.band j (s, 0)) ∨
      i = F.μ ∧ ∃ l, F.core j v = F.band F.μ (b + turnLevel q n ε l 0, 0)) := by
  obtain ⟨r, hr, hc⟩ := F.exists_core_eq j v
  rw [hc] at he
  rcases eq_or_ne i F.μ with rfl | hi
  · rw [shiftedFamily_self] at he
    obtain rfl : j = F.μ := by
      by_contra hj
      exact D.band_ne_first hj (p := (r, 0)) (by simp) u he.symm
    obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
      D.first.injective (s := r) (θ := 0) (by norm_num)).1 ⟨u, he⟩
    exact ⟨rfl, Or.inr ⟨rfl, l, by rw [hc, hl]⟩⟩
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [shiftedFamily_exp φ γ hi] at he
    have hsm := ((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num : (1 / 8 : ℝ) < 1)
    obtain rfl := F.band_disjoint i j _ _ hsm (by simp) he
    obtain ⟨h2, -⟩ := (F.isBand i).injective (_, shiftHeight φ s) (r, 0) hsm (by simp) he
    simp only at h2
    exact ⟨rfl, Or.inl ⟨hi, s, rfl, h2, by rw [hc, ← he, h2]⟩⟩

/-- The first family is transverse to the cores. -/
theorem crosses_first_core : CurveFamily.Crosses (shiftedFamily F φ γ) F.core := by
  intro i j u v he
  rcases eq_or_ne i F.μ with rfl | hi
  · have h2 : fractionalFamily F γ F.μ u = F.core j v := by
      rw [fractionalFamily_self, ← shiftedFamily_self (F := F) φ γ]
      exact he
    have := D.first.curve.crosses_family_core D.first.strands D.first.frame D.first.injective
      D.first.gap D.first.slots F.μ j u v h2
    rwa [fractionalFamily_self, ← shiftedFamily_self (F := F) φ γ] at this
  · obtain ⟨rfl, ⟨-, s, rfl, hs, hc⟩ | ⟨hμ, -⟩⟩ := D.first_core_cases he
    · have hsm : ∀ r, |shiftHeight φ r| < 1 :=
        fun r => ((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num)
      obtain ⟨r, rfl, hc'⟩ := F.exists_core_eq i v
      obtain ⟨-, k, hk⟩ := (F.isBand i).injective (r, 0) (s, 0) (by simp) (by simp)
        (hc'.symm.trans hc)
      simp only at hk
      have hv : velocity (F.core i) (Circle.exp r) = bandDeriv (F.band i) (s, 0) (1, 0) := by
        have e := F.velocity_graph i (h := 0) contDiff_const (fun _ => rfl)
          (fun _ => abs_zero.trans_lt one_pos) r
        rw [show r = s + k * (2 * π) by linarith] at e ⊢
        have := (F.isBand i).bandDeriv_periodic_int k s 0
        simpa [WindingFrame.core, this] using e
      have hu : velocity (shiftedFamily F φ γ i) (Circle.exp s) =
          bandDeriv (F.band i) (s, 0) (1, deriv (shiftHeight φ) s) := by
        rw [shiftedFamily, update_of_ne hi,
          F.velocity_graph i (shiftHeight_spec φ).1 (shiftHeight_spec φ).2.1 hsm, hs]
      rw [hu, hv]
      exact (F.isBand i).im_conj_mul_ne_zero (by simp)
        (by simpa using (deriv_shiftHeight_ne D.phase.sin_ne).1 hs)
    · exact absurd hμ hi

omit [RiemannSurface S] in
/-- **The common points of the two families**: crossings of strands inside the descent and of the
waves with the translates. -/
theorem first_second_cases {i j : Fin (t + 1)} {u v : Circle}
    (he : shiftedFamily F φ γ i u = fractionalFamily F δ j v) :
    i = j ∧ ((i ≠ F.μ ∧ ∃ s, u = Circle.exp s ∧ v = Circle.exp s ∧
        shiftHeight φ s = translateHeight s) ∨
      i = F.μ ∧ ∃ (l l' : ℤ) (θ : ℝ), θ ∈ Ioo (-(1 / 2) : ℝ) (1 / 2) ∧
        twistLevel q n m a ε (b + c) l' θ = b + turnLevel q n ε l θ ∧
          shiftedFamily F φ γ i u = F.band F.μ (b + turnLevel q n ε l θ, θ)) := by
  rcases eq_or_ne i F.μ with rfl | hi
  · obtain rfl : j = F.μ := by
      by_contra hj
      obtain ⟨s, rfl⟩ := Circle.exp_surjective v
      rw [shiftedFamily_self, fractionalFamily_exp δ hj] at he
      exact D.band_ne_first hj ((translateHeight_spec.2.2 s).trans (by norm_num)) u he.symm
    rw [shiftedFamily_self, fractionalFamily_self] at he
    obtain ⟨l, l', k, θ, hθ, hband⟩ := D.first.curve.exists_strand_eq D.second.curve
      D.first.strands D.second.strands D.first.frame D.first.injective he
    have e : twistLevel q n m a ε (b + c) (l' + k * q) θ = b + turnLevel q n ε l θ := by
      rw [D.second.strands.add_mul]
      exact hθ.symm
    have hmem := ((twistLevel_eq_turnLevel_iff D.first.strands.pos D.width_pos D.width_le D.neg.ne
      (by rw [abs_of_neg D.neg]; exact D.neg_lt) l).1 e).1
    refine ⟨rfl, Or.inr ⟨rfl, l, _, θ, hmem, e, ?_⟩⟩
    rw [shiftedFamily_self]
    exact hband (abs_le.2 ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [shiftedFamily_exp φ γ hi] at he
    have hsm := ((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num : (1 / 8 : ℝ) < 1)
    rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at he
      exact absurd he (D.second.curve.band_ne D.second.strands D.second.frame D.second.injective
        D.second.gap D.second.slots hi (p := (s, shiftHeight φ s))
        (((shiftHeight_spec φ).2.2 s).trans (by norm_num)) v)
    obtain ⟨r, rfl⟩ := Circle.exp_surjective v
    rw [fractionalFamily_exp δ hj] at he
    have hsm' := (translateHeight_spec.2.2 r).trans_lt (by norm_num : (1 / 4 : ℝ) < 1)
    obtain rfl := F.band_disjoint i j _ _ hsm hsm' he
    obtain ⟨h2, k, hk⟩ := (F.isBand i).injective (s, shiftHeight φ s) (r, translateHeight r)
      hsm hsm' he
    simp only at h2 hk
    refine ⟨rfl, Or.inl ⟨hi, s, rfl, Circle.exp_eq_exp.2 ⟨-k, by push_cast; linarith⟩, ?_⟩⟩
    rw [h2, show r = s + (-k : ℤ) * (2 * π) by push_cast; linarith,
      translateHeight_spec.2.1.int_mul (-k) s]

/-- **The two upper families are transverse.** -/
theorem crosses_first_second :
    CurveFamily.Crosses (shiftedFamily F φ γ) (fractionalFamily F δ) := by
  intro i j u v he
  obtain ⟨rfl, ⟨hi, s, rfl, rfl, hs⟩ | ⟨rfl, l, l', θ, hθ, hlev, hpt⟩⟩ := D.first_second_cases he
  · have hsm : ∀ r, |shiftHeight φ r| < 1 :=
      fun r => ((shiftHeight_spec φ).2.2 r).trans_lt (by norm_num)
    have hsm' : ∀ r, |translateHeight r| < 1 :=
      fun r => (translateHeight_spec.2.2 r).trans_lt (by norm_num)
    rw [shiftedFamily, fractionalFamily, update_of_ne hi, update_of_ne hi,
      WindingFrame.longFamily, update_of_ne hi,
      F.velocity_graph i (shiftHeight_spec φ).1 (shiftHeight_spec φ).2.1 hsm,
      F.velocity_graph i translateHeight_spec.1 translateHeight_spec.2.1 hsm', hs]
    refine (F.isBand i).im_conj_mul_ne_zero (hsm' s) ?_
    simpa only [one_mul, mul_one] using sub_ne_zero.2 ((deriv_shiftHeight_ne D.phase.sin_ne).2
      hs).symm
  · rw [shiftedFamily_self, fractionalFamily_self] at he ⊢
    rw [shiftedFamily_self] at hpt
    have hθ' : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    have hθ'' : |θ| < 3 / 4 := abs_lt.2 ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
    obtain ⟨w, rfl, k, hk⟩ := D.first.curve.exists_window_of_eq D.first.strands D.first.frame
      D.first.injective hθ' hpt
    obtain ⟨w', rfl, k', hk'⟩ := D.second.curve.exists_window_of_eq D.second.strands D.second.frame
      D.second.injective hθ' (he.symm.trans hpt)
    have hne := deriv_twistLevel_ne_deriv_turnLevel D.first.strands.pos D.width_pos D.width_le
      D.turns_lt D.neg.ne (by rw [abs_of_neg D.neg]; exact D.neg_lt)
      (by rw [abs_of_neg D.neg]; exact D.spread) (n * w + k * q)
      (j := (n + q * m) * w' + k' * q) (θ := θ) (b := b) (by
        rw [D.second.strands.add_mul, turnLevel_add_mul D.first.strands.pos]
        linarith)
    have hL : ∀ x, b + turnLevel q n ε (n * w + k * q) x =
        b + turnLevel q n ε (n * w) x + k * (2 * π) := fun x => by
      rw [turnLevel_add_mul D.first.strands.pos]
      ring
    rw [funext fun x => D.second.strands.add_mul ((n + q * m) * w') k' x, deriv_add_const,
      funext hL, deriv_add_const] at hne
    rw [D.first.curve.velocity_exp_band D.first.strands D.first.frame D.first.injective w hθ'',
      D.second.curve.velocity_exp_band D.second.strands D.second.frame D.second.injective w' hθ'']
    have e1 : bandDeriv (F.band F.μ) (b + turnLevel q n ε (n * w) θ, θ) =
        bandDeriv (F.band F.μ) (b + turnLevel q n ε l θ, θ) := by
      rw [show b + turnLevel q n ε l θ = b + turnLevel q n ε (n * w) θ + k * (2 * π) from hk,
        (F.isBand F.μ).bandDeriv_periodic_int]
    have e2 : bandDeriv (F.band F.μ) (twistLevel q n m a ε (b + c) ((n + q * m) * w') θ, θ) =
        bandDeriv (F.band F.μ) (b + turnLevel q n ε l θ, θ) := by
      rw [hk', (F.isBand F.μ).bandDeriv_periodic_int]
    rw [e1, e2]
    refine (F.isBand F.μ).im_conj_mul_ne_zero (hθ''.trans (by norm_num)) ?_
    have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.first.strands.pos.ne'
    simpa [hq, D.first.frame.pos.ne', sub_eq_zero, mul_comm] using hne.symm

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
