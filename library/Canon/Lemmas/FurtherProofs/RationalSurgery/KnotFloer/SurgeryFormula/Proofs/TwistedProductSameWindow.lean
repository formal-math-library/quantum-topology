/-
The factor at the meridian between the corners of one window.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedProductRegions

/-!
# The factor at the meridian of one window

When the residue `k` is that of the window `w`, the radius of the first curve through the first
corner, the falling graph of the second curve there and the core cut off a triangle in the band of
the meridian.  Between the heights `0` and `cornerHeight` it winds round the band from the slot of
the window, so it meets the radius of the longitude above the core `m - a - 1` times and never
below it, and it is a factor at the meridian from `w` to `w`.

## Main results

* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_slot_residue`: the slot of a window.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.exists_meridianFactor_self`: the factor.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis
  FurtherProofs.RationalSurgery.FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer HeegaardFloer.CurveFamily
open FloerAnalysis.Isotopy (cutTriangle bandDeriv)
open FurtherProofs.RationalSurgery.FloerAnalysis.Isotopy (cutPeriods IsCutSides)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)}
  {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {n : ℤ} {m a : ℕ} {ε b c η φ : ℝ} {γ δ : Circle → S}
  {e : ℕ} {cs : Fin e → Circle → S} {Qs K' C : Set S} {circ : S → Fin (t + 1)} {lo hi : S → ℝ}
  {ch : S → OpenPartialHomeomorph (univ : Set S) ℂ} {qf : S → ZMod 4 → S} {z : Finset S} {p : S}
  {Rf : Set ℝ}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ)

include D

omit [RiemannSurface S] in
/-- The strand of the second curve through the first corner of the window `w` and the radius
there. -/
theorem cornerLevel_spec (w : ℤ) :
    let C := descentLevel q m a ε (b + c) (n * w + m * q)
    ContDiff ℝ 1 C ∧ Antitone C ∧ (∀ u, C u = b + slotLevel q ε (n * w) ↔ u = cornerHeight m a c) ∧
      deriv C (cornerHeight m a c) < 0 := by
  intro C
  obtain ⟨hh, hW⟩ := D.cornerHeight_spec
  have hq := D.first.strands.pos
  have hC : ∀ u, C u = b + slotLevel q ε (n * w) ↔ twistDescent m a u = m * (2 * π) + c :=
      fun u => by
    simp only [C, descentLevel, slotLevel_add_mul hq, Int.cast_natCast]
    constructor <;> intro h <;> linarith
  have hneg := D.neg
  have hsp := D.spread
  have hεq : 0 ≤ ε * q := mul_nonneg D.width_pos.le (Nat.cast_nonneg q)
  have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast D.turns_lt
  have hv : (m : ℝ) * (2 * π) + c ∈ Ioo 0 ((m : ℝ) * (2 * π)) :=
    ⟨by nlinarith [Real.pi_pos], by linarith⟩
  have hmid : π * (2 * a + 1) < m * (2 * π) + c := by nlinarith [Real.pi_pos]
  refine ⟨(contDiff_const.sub contDiff_twistDescent).of_le (by exact_mod_cast le_top),
    fun u u' h => ?_, fun u => ⟨fun h => ?_, ?_⟩, ?_⟩
  · simp only [C, descentLevel]
    linarith [monotone_twistDescent (m := m) D.turns_lt h]
  · have hu := (hC u).1 h
    refine (existsUnique_twistDescent D.turns_lt hv hmid.ne').unique
      ⟨⟨not_le.1 fun hle => ?_, not_le.1 fun hle => ?_⟩, hu⟩
      ⟨⟨by linarith [hh.1], hh.2⟩, hW⟩
    · rw [twistDescent_of_le hle] at hu
      linarith [hv.1]
    · rw [twistDescent_of_ge hle] at hu
      linarith [hv.2]
  · rintro rfl
    exact (hC _).2 hW
  · rw [show C = fun u => b + c + slotLevel q ε (n * w + m * q) - twistDescent m a u from rfl,
      deriv_const_sub]
    exact neg_neg_iff_pos.2 (deriv_twistDescent_pos D.turns_lt (Or.inr hh))

/-- The strand of the second curve through the first corner runs on the curve, and the radius
there on the first one. -/
theorem cornerLevel_runs (w : ℤ) {u : ℝ} (hu : |u| < 1 / 2) :
    let C := descentLevel q m a ε (b + c) (n * w + m * q)
    (∃ (x : Circle) (r : ℝ), r ≠ 0 ∧ γ x = F.band F.μ (b + slotLevel q ε (n * w), u) ∧
      velocity γ x = r * bandDeriv (F.band F.μ) (b + slotLevel q ε (n * w), u) (0, 1)) ∧
      ∃ (x : Circle) (r : ℝ), r ≠ 0 ∧ δ x = F.band F.μ (C u, u) ∧
        velocity δ x = r * bandDeriv (F.band F.μ) (C u, u) (deriv C u, 1) := by
  intro C
  have hu' : |u| < 3 / 4 := hu.trans (by norm_num)
  have hul : u < 5 / 8 := by linarith [(abs_lt.1 hu).2]
  have hne : -((q : ℝ) / δ₀) ≠ 0 :=
    neg_ne_zero.2 (div_ne_zero (by exact_mod_cast D.first.strands.pos.ne') D.first.frame.pos.ne')
  set x : Circle := Circle.exp ((a₀ + w * (2 * π) - δ₀ * u) / q)
  refine ⟨⟨x, _, hne, ?_, ?_⟩, x, _, hne, ?_, ?_⟩
  · rw [D.first.curve.apply_exp_band D.first.strands D.first.frame D.first.injective w hu'.le,
      turnLevel_of_le hul.le]
  · have hd : deriv (fun θ => b + turnLevel q n ε (n * w) θ) u = 0 := by
      have e : (fun θ => b + turnLevel q n ε (n * w) θ) =ᶠ[𝓝 u]
          fun _ => b + slotLevel q ε (n * w) := by
        filter_upwards [Iio_mem_nhds hul] with y hy
        rw [turnLevel_of_le hy.le]
      rw [e.deriv_eq, deriv_const]
    rw [D.first.curve.velocity_exp_band D.first.strands D.first.frame D.first.injective w hu',
      turnLevel_of_le hul.le, hd, ← Complex.real_smul, ← map_smul]
    simp
  all_goals
    have hlev : ∀ y : ℝ, y ≤ 5 / 8 → twistLevel q n m a ε (b + c) ((n + q * m) * w) y =
        C y + ((w - 1) * m : ℤ) * (2 * π) := fun y hy => by
      rw [show (n + q * m) * w = n * w + m * q + ((w - 1) * m) * q by ring,
        D.second.strands.add_mul, twistLevel_eq_descentLevel hy]
  · rw [D.second.curve.apply_exp_band D.second.strands D.second.frame D.second.injective w hu'.le,
      hlev u hul.le, (F.isBand F.μ).periodic_int]
  · have hd : deriv (twistLevel q n m a ε (b + c) ((n + q * m) * w)) u = deriv C u := by
      have e : twistLevel q n m a ε (b + c) ((n + q * m) * w) =ᶠ[𝓝 u]
          fun y => C y + ((w - 1) * m : ℤ) * (2 * π) := by
        filter_upwards [Iio_mem_nhds hul] with y hy
        exact hlev y hy.le
      rw [e.deriv_eq, deriv_add_const]
    rw [D.second.curve.velocity_exp_band D.second.strands D.second.frame D.second.injective w hu',
      hd, hlev u hul.le, (F.isBand F.μ).bandDeriv_periodic_int, ← Complex.real_smul, ← map_smul]
    simp

omit [RiemannSurface S] in
/-- In the band of the meridian below the height `1 / 2` the two curves are the radii and the
falling graphs, and the cores only the core. -/
theorem mem_band_cases {r : ℝ × ℝ} (hr : |r.2| ≤ 1 / 2) (w : ℤ) :
    let C := descentLevel q m a ε (b + c) (n * w + m * q)
    (F.band F.μ r ∈ circleSet (shiftedFamily F φ γ) → ∃ i, r.1 = b + slotLevel q ε i) ∧
      (F.band F.μ r ∈ circleSet (fractionalFamily F δ) →
        ∃ i, r.1 - C r.2 = slotLevel q ε i - slotLevel q ε (n * w + m * q)) ∧
      (F.band F.μ r ∈ circleSet F.core → r.2 = 0) := by
  intro C
  have hr' : |r.2| ≤ 3 / 4 := hr.trans (by norm_num)
  have h58 : r.2 ≤ 5 / 8 := by linarith [(abs_le.1 hr).2]
  have hμ : ∀ {j : Fin (t + 1)} {y : ℝ × ℝ}, |y.2| < 1 → F.band j y = F.band F.μ r → j = F.μ :=
    fun {j y} hy h => F.band_disjoint j F.μ y r hy (hr.trans_lt (by norm_num)) h
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> obtain ⟨j, u, hju⟩ := mem_iUnion.1 h
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [shiftedFamily_self] at hju
      obtain ⟨i, hi⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
        D.first.injective (s := r.1) hr').1 ⟨u, hju⟩
      exact ⟨i, by rw [hi, turnLevel_of_le h58]⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [shiftedFamily_exp φ γ hj] at hju
      exact absurd (hμ (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)) hju) hj
  · rcases eq_or_ne j F.μ with rfl | hj
    · rw [fractionalFamily_self] at hju
      obtain ⟨i, hi⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
        D.second.injective (s := r.1) hr').1 ⟨u, hju⟩
      refine ⟨i, ?_⟩
      rw [hi, twistLevel_eq_descentLevel h58]
      simp only [C, descentLevel]
      ring
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [fractionalFamily_exp δ hj] at hju
      exact absurd (hμ ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hju) hj
  · obtain ⟨s, -, hs⟩ := F.exists_core_eq j u
    obtain rfl := hμ (y := (s, (0 : ℝ))) (by simp) (hs.symm.trans hju)
    exact ((F.isBand F.μ).injective (s, 0) r (by simp) (hr.trans_lt (by norm_num))
      (hs.symm.trans hju)).1.symm

omit [RiemannSurface S] in
/-- The slot of a window is that of its residue. -/
theorem exists_slot_residue (k : Fin q) (v : ℤ)
    (hk : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + v * (2 * π)) / q)) :
    ∃ l : ℤ, slotLevel q ε (n * v) = ε * (k : ℕ) + l * (2 * π) := by
  obtain ⟨-, hγk, -⟩ := D.corner_apply ((k : ℕ) : ℤ)
  have hγw := D.first.apply_strandParam (n * v) (θ := 0) (by norm_num)
  rw [strandParam, mul_zero, sub_zero,
    ← D.first.exp_window_eq (n := v) (l := 0) (j := n * v) (by ring) a₀, ← hk, hγk,
    turnLevel_of_le (by norm_num),
    IsMiddleCluster.slotLevel_residue (by positivity) (by exact_mod_cast k.2),
    Int.cast_natCast] at hγw
  obtain ⟨-, l, hl⟩ := (F.isBand F.μ).injective _ _ (by norm_num) (by norm_num) hγw.symm
  exact ⟨l, by simp only at hl; linarith⟩

variable (Pf : IsFarPicture F cs Qs K' C circ lo hi ch qf z p Rf)

include Pf

/-- **The factor at the meridian of one window**: when the residue `k` is that of the window `w`,
there is a factor at the meridian from `w` to `w`. -/
theorem exists_meridianFactor_self (k : Fin q) (w : ℤ)
    (hk : strandParam a₀ δ₀ q n (k : ℕ) 0 = Circle.exp ((a₀ + w * (2 * π)) / q)) :
    ∃ Ψ, D.IsMeridianFactor p k w w Ψ := by
  classical
  set L : ℝ := b + slotLevel q ε (n * w) with hL
  set C : ℝ → ℝ := descentLevel q m a ε (b + c) (n * w + m * q) with hCdef
  set h₀ : ℝ := cornerHeight m a c
  obtain ⟨hh, -⟩ : h₀ ∈ Ioo (1 / 4 : ℝ) (1 / 2) ∧ _ := D.cornerHeight_spec
  obtain ⟨hC1, hanti, hθ, hd⟩ := D.cornerLevel_spec w
  have hq := D.first.strands.pos
  have h00 : h₀ ≠ 0 := by linarith [hh.1]
  have h01 : |h₀| < 1 := abs_lt.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩
  obtain ⟨l, hl'⟩ := D.exists_slot_residue k w hk
  have hl : L = b + ε * (k : ℕ) + l * (2 * π) := by rw [hL, hl', add_assoc]
  have hC0 : C 0 = b + c + ε * (k : ℕ) - π * (2 * a + 1) + ((l + m : ℤ) : ℝ) * (2 * π) := by
    simp only [hCdef, descentLevel, slotLevel_add_mul hq,
      twistDescent_middle (show (0 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) by norm_num)]
    push_cast
    linarith [hL, hl]
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : ℂ → ℝ × ℝ, Isotopy.IsLiftedTriangle (F.band F.μ) (cutTriangle C L h₀)
      {r | r.1 = L} {r | r.1 = C r.2} {r | r.2 = 0} Ψ (L, h₀) (C 0, 0) (L, 0) :=
    (F.isBand F.μ).exists_cutTriangle (F.isPositiveAt_band F.μ) (hC1.differentiable (by simp))
      hanti hθ hd h00 h01
  have hT : ∀ {r : ℝ × ℝ}, r ∈ cutPeriods C L h₀ → |r.2| ≤ 1 / 2 := fun hr =>
    (Isotopy.abs_snd_le_of_mem_cutPeriods hr).trans
      (abs_le.2 ⟨by linarith [hh.1], hh.2.le⟩)
  have hmap : ∀ {r : ℝ × ℝ}, r ∈ cutTriangle C L h₀ → r ∈ cutPeriods C L h₀ := fun hr =>
    ⟨0, by simpa using hr⟩
  have hsides : IsCutSides (F.band F.μ) C L h₀ (circleSet (shiftedFamily F φ γ))
      (circleSet (fractionalFamily F δ)) (circleSet F.core) := by
    refine ⟨fun s v hs hv hvP hvA x hx x' hx' => ?_, fun s v hs hv hvP hvB x hx x' hx' => ?_,
      fun r hr hrC => (D.mem_band_cases (hT hr) w).2.2 hrC⟩
    · exact eq_of_mem_countable hs (continuous_fst.comp_continuousOn hv)
        (countable_range fun i : ℤ => b + slotLevel q ε i) (fun y hy => by
          obtain ⟨i, hi⟩ := (D.mem_band_cases (hT (hvP y hy)) w).1 (hvA y hy)
          exact ⟨i, hi.symm⟩) hx hx'
    · exact eq_of_mem_countable hs (f := fun y => (v y).1 - C (v y).2)
        ((continuous_fst.comp_continuousOn hv).sub
          (hC1.continuous.comp_continuousOn (continuous_snd.comp_continuousOn hv)))
        (countable_range fun i : ℤ => slotLevel q ε i - slotLevel q ε (n * w + m * q))
        (fun y hy => by
          obtain ⟨i, hi⟩ := (D.mem_band_cases (hT (hvP y hy)) w).2.1 (hvB y hy)
          exact ⟨i, hi.symm⟩) hx hx'
  have hrun : ∀ u ∈ uIcc 0 h₀, |u| < 1 / 2 := fun u hu => by
    rw [uIcc_of_le (by linarith [hh.1])] at hu
    exact abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2, hh.2]⟩
  have hcm := F.isCurveFamily_core.contMDiff F.μ
  have hγm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => γ (Circle.exp x) := by
    simpa only [shiftedFamily_self] using D.isCurveFamily_first.contMDiff F.μ
  have hδm : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 fun x : ℝ => δ (Circle.exp x) := by
    simpa only [fractionalFamily_self] using
      (show IsCurveFamily (fractionalFamily F δ) from D.isCurveFamily 2).contMDiff F.μ
  have himg : ∀ z ∈ closedBall (0 : ℂ) 1, |(Ψ z).2| ≤ 1 / 2 := fun z hz =>
    hT (hmap (hΨ.bijOn.mapsTo hz))
  refine ⟨F.band F.μ ∘ Ψ, {
    factor := (F.isBand F.μ).isTriangleFactor_cut hC1 hanti hθ h00 h01 hΨ hsides
    turns := (F.isBand F.μ).hasFactorTurns_cut hC1 h01 hΨ (F.isPositiveAt_band F.μ) hd hγm hδm hcm
      (fun u hu => (D.cornerLevel_runs w (hrun u hu)).1)
      (fun u hu => (D.cornerLevel_runs w (hrun u hu)).2)
      (fun s _ => ⟨Circle.exp s, 1, one_ne_zero, F.core_exp _ _, by
        rw [(F.isBand F.μ).velocity_eq hcm ((hasDerivAt_id _).prodMk (hasDerivAt_const _ (0 : ℝ)))
          (Eventually.of_forall fun y => F.core_exp F.μ y)]
        simp⟩)
    apply_x := by rw [comp_apply, hΨ.apply_x]
    apply_y := by rw [comp_apply, hΨ.apply_y, hC0, (F.isBand F.μ).periodic_int]
    apply_v := by rw [comp_apply, hΨ.apply_v, hl, (F.isBand F.μ).periodic_int]
    misses := ?_
    base := fun ⟨z, hz, he⟩ => base_band_ne Pf F.μ (Ψ z) (himg z hz) he
    value₁ := ?_
    value₂ := ?_ }⟩
  · rintro j hj r hr ⟨z, hz, he⟩
    exact hj (F.band_disjoint F.μ j (Ψ z) r ((himg z hz).trans_lt (by norm_num))
      (hr.trans_lt (by norm_num)) he).symm
  · refine ⟨∅, fun z => iff_of_false (Finset.notMem_empty z) ?_, by simp, by simp [cornerValues]⟩
    rintro ⟨hz, he⟩
    obtain ⟨e2, -⟩ := (F.isBand F.μ).injective (Ψ z) (F.s₀, -(1 / 4))
      ((himg z hz).trans_lt (by norm_num)) (by norm_num) he
    have h := (hΨ.bijOn.mapsTo hz).1
    rw [uIcc_of_le (by linarith [hh.1]), e2] at h
    linarith [h.1]
  · -- the turns of the radius of the longitude above the core
    set g : ℤ → ℂ := fun P => invFunOn Ψ (closedBall 0 1) (F.s₀ + (P + l : ℤ) * (2 * π), 1 / 4)
    have hiff : ∀ P : ℤ, ((F.s₀ + (P + l : ℤ) * (2 * π), 1 / 4) : ℝ × ℝ) ∈ cutTriangle C L h₀ ↔
        P ∈ Finset.Icc (1 : ℤ) ((m : ℤ) - a - 1) := fun P => by
      have hπ := Real.pi_pos
      have ha : (a : ℝ) + 1 ≤ m := by exact_mod_cast D.turns_lt
      have hk' : ε * (k : ℕ) < ε * q :=
        mul_lt_mul_of_pos_left (by exact_mod_cast k.2) D.width_pos
      have hk0 : 0 ≤ ε * (k : ℕ) := mul_nonneg D.width_pos.le (Nat.cast_nonneg _)
      have h14 : C (1 / 4) = L + c + ((m : ℝ) - a) * (2 * π) - π := by
        simp only [hCdef, descentLevel, slotLevel_add_mul hq,
          twistDescent_middle (show (1 / 4 : ℝ) ∈ Icc (-(1 / 4) : ℝ) (1 / 4) by norm_num)]
        push_cast
        linarith [hL]
      have hrad := D.radius_lt
      have hneg := D.neg
      have hsp := D.spread
      have hhalf := D.lt_half
      have hLC : L ≤ C (1 / 4) := by
        rw [h14]
        nlinarith
      simp only [cutTriangle, mem_ofPred_eq, uIcc_of_le (show (0 : ℝ) ≤ h₀ by linarith [hh.1]),
        uIcc_of_le hLC, mem_Icc, Finset.mem_Icc, Int.cast_add]
      rw [h14, hl]
      constructor
      · rintro ⟨-, h1, h2⟩
        have h3 : ((0 : ℤ) : ℝ) < P := by push_cast; nlinarith
        have h4 : (P : ℝ) < (((m : ℤ) - a : ℤ) : ℝ) := by push_cast; nlinarith
        exact ⟨by exact_mod_cast h3, by have := (Int.cast_lt.1 h4); omega⟩
      · rintro ⟨h1, h2⟩
        have h3 : (1 : ℝ) ≤ P := by exact_mod_cast h1
        have h4 : (P : ℝ) ≤ (m : ℝ) - a - 1 := by exact_mod_cast h2
        exact ⟨⟨by norm_num, hh.1.le⟩, by nlinarith, by nlinarith⟩
    have hg : ∀ P ∈ Finset.Icc (1 : ℤ) ((m : ℤ) - a - 1), g P ∈ closedBall (0 : ℂ) 1 ∧
        Ψ (g P) = (F.s₀ + (P + l : ℤ) * (2 * π), 1 / 4) := fun P hP =>
      have hs := hΨ.bijOn.surjOn ((hiff P).2 hP)
      ⟨invFunOn_mem hs, invFunOn_eq hs⟩
    have hginj : InjOn g (Finset.Icc (1 : ℤ) ((m : ℤ) - a - 1) : Set ℤ) := fun P hP P' hP' h => by
      have := congrArg Prod.fst ((hg P hP).2.symm.trans ((congrArg Ψ h).trans (hg P' hP').2))
      simpa [Real.pi_ne_zero] using this
    refine ⟨(Finset.Icc (1 : ℤ) ((m : ℤ) - a - 1)).image g, fun x => ⟨?_, ?_⟩, fun x hx => ?_, ?_⟩
    · intro hx
      obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      exact ⟨(hg P hP).1, by rw [comp_apply, (hg P hP).2, (F.isBand F.μ).periodic_int]⟩
    · rintro ⟨hx, he⟩
      obtain ⟨e2, i, hi⟩ := (F.isBand F.μ).injective (Ψ x) (F.s₀, 1 / 4)
        ((himg x hx).trans_lt (by norm_num)) (by norm_num) he
      have he' : Ψ x = (F.s₀ + ((i - l) + l : ℤ) * (2 * π), 1 / 4) :=
        Prod.ext (by push_cast; simp only at hi; linarith) e2
      have hP := (hiff _).1 (he' ▸ hΨ.bijOn.mapsTo hx)
      exact Finset.mem_image.2 ⟨_, hP, hΨ.bijOn.injOn (hg _ hP).1 hx ((hg _ hP).2.trans he'.symm)⟩
    · obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨hz, he⟩ := hg P hP
      have hball : g P ∈ ball (0 : ℂ) 1 := by
        refine mem_ball_zero_iff.2 ((mem_closedBall_zero_iff.1 hz).lt_of_ne fun hn => ?_)
        have hseg := D.segment_notMem (x := 1 / 4) (by norm_num)
        simp only [mem_union, not_or] at hseg
        have hu : |(Ψ (g P)).2| < 1 / 2 := by rw [he]; norm_num
        rcases le_total 0 (g P).re with hre | hre
        · obtain ⟨x, -, -, hx, -⟩ := (D.cornerLevel_runs w hu).1
          refine hseg.1.2 (mem_iUnion.2 ⟨F.μ, x, ?_⟩)
          rw [shiftedFamily_self, hx, show (L, (Ψ (g P)).2) = Ψ (g P) from
            Prod.ext (hΨ.mem_a _ hn hre).symm rfl, he, (F.isBand F.μ).periodic_int]
        rcases le_total (g P).im 0 with him | him
        · obtain ⟨x, -, -, hx, -⟩ := (D.cornerLevel_runs w hu).2
          refine hseg.2 (mem_iUnion.2 ⟨F.μ, x, ?_⟩)
          rw [fractionalFamily_self, hx, show (C (Ψ (g P)).2, (Ψ (g P)).2) = Ψ (g P) from
            Prod.ext (hΨ.mem_b _ hn hre him).symm rfl, he, (F.isBand F.μ).periodic_int]
        · have := hΨ.mem_c _ hn hre him
          rw [mem_ofPred_eq, he] at this
          norm_num at this
      have := hΨ.deriv_ne_zero _ hball
      rwa [he, (F.isBand F.μ).periodic_int] at this
    · rw [Finset.card_image_of_injOn hginj, Int.card_Icc]
      have := D.turns_lt
      simp only [cornerValues, if_pos]
      omega

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
