/-
The regions between two steps from a crossing to the meridian's passages.
-/
import Canon.Lemmas.FloerAnalysis.HS.Proofs.StrandFrontier
import Canon.Lemmas.FloerAnalysis.HS.Proofs.UprightWedge
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.PairedStrands
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.StepSymm

/-!
# Regions between two curves of one slope

In the band of a pair of curves of one slope the first curve is the axis, the second a graph and
the core of the meridian consists of upright fibres.  So from a transverse crossing to a passage
of the meridian with no crossing between there is a triangle: all angles between the two curves.
Two steps of a bridge meet at the two sides of one wiggle, so from the first of these such a
triangle reaches every passage up to the next wiggle.  Passages in between cross it from side
to side, so off them and either curve each of its points reaches the other curve along a fibre.

## Main definitions

* `KnotFloer.SurgeryFormula.pairStrip`: the points between two curves.

## Main results

* `KnotFloer.SurgeryFormula.IsPairBand.exists_crossingRegion`: the triangle.
* `KnotFloer.SurgeryFormula.IsPairBand.reachesFrontier_strip`: off either curve and the cores it
  reaches its frontier.
* `KnotFloer.SurgeryFormula.band_mem_pairStrip_iff`: its points in the band of the meridian.
* `KnotFloer.SurgeryFormula.band_notMem_pairStrip`: it is out of the middles of the tunnels.
* `KnotFloer.SurgeryFormula.IsStepPair.exists_isPairedStrands`: consecutive steps are paired.
* `KnotFloer.SurgeryFormula.IsStepSystem.exists_crossingRegion`, `exists_crossingRegion_above`:
  the triangles of a bridge and of its last step.
* `KnotFloer.SurgeryFormula.band_mem_stepStrip_iff`: their points in the middle of the band.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery FloerAnalysis.HS HeegaardFloer
  HeegaardFloer.CurveFamily
open FloerAnalysis.Diag (level)
open FloerAnalysis.Isotopy (IsBand bandDeriv)

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

/-- A function with one zero on an interval, where it has non-zero slope, changes its sign. -/
theorem mul_neg_of_unique_zero {f : ℝ → ℝ} (hf : Continuous f) {l u c : ℝ} (hc : c ∈ Ioo l u)
    (h0 : f c = 0) (hd : deriv f c ≠ 0) (huniq : ∀ x ∈ Icc l u, f x = 0 → x = c) :
    f l * f u < 0 := by
  wlog hpos : 0 < deriv f c generalizing f with H
  · have := H (f := fun x => -f x) hf.neg (by simp [h0]) (by simpa [deriv.fun_neg] using hd)
      (fun x hx h => huniq x hx (by simpa using h))
      (by rw [deriv.fun_neg]; exact neg_pos.2 (lt_of_le_of_ne (not_lt.1 hpos) hd))
    simpa using this
  have key : ∀ s ∈ Ioo l u, s ≠ c → 0 < (s - c) * f s := fun s hs hsc =>
    mul_sub_pos_of_deriv_pos hf hc h0 hpos
      (fun x hx hne e => hne (huniq x (Ioo_subset_Icc_self hx) e)) hs hsc
  have hl : f l ≤ 0 := by
    refine le_of_tendsto (hf.continuousWithinAt (s := Ioi l) (x := l)) ?_
    filter_upwards [Ioo_mem_nhdsGT hc.1] with s hs
    by_contra h
    nlinarith [key s ⟨hs.1, hs.2.trans hc.2⟩ hs.2.ne, not_le.1 h, hs.2]
  have hu : 0 ≤ f u := by
    refine ge_of_tendsto (hf.continuousWithinAt (s := Iio u) (x := u)) ?_
    filter_upwards [Ioo_mem_nhdsLT hc.2] with s hs
    by_contra h
    nlinarith [key s ⟨hc.1.trans hs.1, hs.2⟩ hs.1.ne', not_le.1 h, hs.1]
  exact mul_neg_of_neg_of_pos
    (hl.lt_of_ne fun e => hc.1.ne (huniq l ⟨le_rfl, (hc.1.trans hc.2).le⟩ e))
    (hu.lt_of_ne fun e => hc.2.ne' (huniq u ⟨(hc.1.trans hc.2).le, le_rfl⟩ e.symm))

/-- A strictly monotone function keeps between-ness. -/
theorem mem_uIcc_iff_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) {a b x : ℝ} :
    f x ∈ uIcc (f a) (f b) ↔ x ∈ uIcc a b := by
  simp only [mem_uIcc, hf.le_iff_le]

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1} {t : ℕ}
  {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ} {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ}

/-- The points between the curves of `Λ` and `Λ'` over the angles from `x₀` to `x₁`. -/
def pairStrip (T : Knot.Tube K) (ι : S → Y) (Λ' Λ : ℝ → ℝ) (x₀ x₁ : ℝ) : Set S :=
  {z | ∃ x ∈ uIcc x₀ x₁, ∃ c ∈ uIcc (Λ x) (Λ' x), ι z = torusPoint T x c}

/-- A point at the angles of the band is in it. -/
theorem exists_band_eq (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) {z : S} {x c θ : ℝ}
    {m : ℤ} (hθ : |θ| < 1) (hx : x = a₀ + m * (2 * π) - δ₀ * θ) (hz : ι z = torusPoint T x c) :
    ∃ s, σ (s, θ) = c ∧ z = F.band F.μ (s, θ) := by
  obtain ⟨s, hs⟩ := exists_angle_eq W θ c
  refine ⟨s, hs, hι ?_⟩
  rw [hz, W.level_band _ hθ, hs]
  exact torusPoint_eq_iff.2 ⟨⟨m, by rw [hx]; simp only; ring⟩, 0, by simp⟩

/-- **The points of a strip in the band of the meridian.** -/
theorem band_mem_pairStrip_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) {A' A : ℤ → ℝ → ℝ}
    {x₀ x₁ s θ : ℝ} (hθ : |θ| < 1) :
    F.band F.μ (s, θ) ∈ pairStrip T ι (stackedLevel N a₀ δ₀ A') (stackedLevel N a₀ δ₀ A) x₀ x₁ ↔
      ∃ m l : ℤ, a₀ + m * (2 * π) - δ₀ * θ ∈ uIcc x₀ x₁ ∧
        σ (s, θ) + l * (2 * π) ∈ uIcc (A (N * m) θ) (A' (N * m) θ) := by
  have hval : ∀ (B : ℤ → ℝ → ℝ) (m : ℤ),
      stackedLevel N a₀ δ₀ B (a₀ + m * (2 * π) - δ₀ * θ) = B (N * m) θ := fun B m =>
    IsAngleStrands.stackedLevel_band W.pos W.le_one m hθ.le
  constructor
  · rintro ⟨x, hx, c, hc, e⟩
    rw [W.level_band _ hθ] at e
    obtain ⟨⟨k, hk⟩, l, hl⟩ := torusPoint_eq_iff.1 e
    obtain rfl : x = a₀ + ((-k : ℤ) : ℝ) * (2 * π) - δ₀ * θ := by push_cast; linarith
    rw [hval, hval] at hc
    refine ⟨-k, -l, hx, ?_⟩
    rw [show σ (s, θ) + ((-l : ℤ) : ℝ) * (2 * π) = c by push_cast; linarith]
    exact hc
  · rintro ⟨m, l, hx, hc⟩
    refine ⟨_, hx, σ (s, θ) + l * (2 * π), by rw [hval, hval]; exact hc, ?_⟩
    rw [W.level_band _ hθ]
    exact torusPoint_eq_iff.2 ⟨⟨-m, by push_cast; ring⟩, -l, by push_cast; ring⟩

/-- **A strip of paired strands is out of the bands of the tunnels** up to the height `3 / 4`. -/
theorem band_notMem_pairStrip {η g : ℝ} {A' A : ℤ → ℝ → ℝ}
    (P : IsPairedStrands q N F.s₀ η g A' A) (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    (hgap : IsFamilyGap T φT ι F σ η) {j : Fin (t + 1)} (hj : j ≠ F.μ) {p : ℝ × ℝ}
    (hp : |p.2| ≤ 3 / 4) (x₀ x₁ : ℝ) :
    F.band j p ∉
      pairStrip T ι (stackedLevel N a₀ δ₀ A') (stackedLevel N a₀ δ₀ A) x₀ x₁ := by
  rintro ⟨x, -, c, hc, e⟩
  by_cases hx : ∀ i : ℤ, δ₀ * (7 / 8) ≤ |x - a₀ - i * (2 * π)|
  · obtain ⟨k, hk⟩ := P.near_of_outside (μ := 0) (c := c) W.pos P.margin_pos hx
      (by rw [sub_zero, add_zero]; exact hc)
    refine hgap.band j hj p x (c - k * (2 * π)) hp hk (e.trans ?_)
    exact torusPoint_eq_iff.2 ⟨⟨0, by simp⟩, k, by ring⟩
  · push Not at hx
    obtain ⟨i, hi⟩ := hx
    have hθ : |-(x - a₀ - i * (2 * π)) / δ₀| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos W.pos, div_lt_one W.pos]
      linarith [W.pos]
    obtain ⟨s, -, hs⟩ := exists_band_eq W hι hθ (m := i)
      (by field_simp [W.pos.ne']; ring) e
    exact hj (F.band_disjoint j F.μ p _ (hp.trans_lt (by norm_num)) hθ hs)

section Band

variable {Λ' Λ : ℝ → ℝ} {μ R : ℝ} {G : ℝ × ℝ → S} (B : IsPairBand T ι q Λ' Λ μ R G)
  (hι : Injective ι)

include B hι

/-- The first curve is the axis. -/
theorem IsPairBand.apply_zero {γ : Circle → S} (h : IsSlopeLevel q N Λ)
    (hγ : ∀ u, ι (γ u) = torusLoop T q Λ u) (y : ℝ) : γ (Circle.exp y) = G (y, 0) :=
  hι (by rw [hγ, h.torusLoop_exp, B.apply_eq, pairAngle_zero B.width_pos])

/-- The second is the graph of the height. -/
theorem IsPairBand.apply_height {γ : Circle → S} (h : IsSlopeLevel q N Λ')
    (hγ : ∀ u, ι (γ u) = torusLoop T q Λ' u) (y : ℝ) :
    γ (Circle.exp y) = G (y, pairHeight q Λ' Λ μ R y) :=
  hι (by
    rw [hγ, h.torusLoop_exp, B.apply_eq, pairAngle_height B.width_pos B.scale_pos.ne'])

omit hι in
/-- The height has the sign of the difference of the curves. -/
theorem IsPairBand.height_pos_iff (y : ℝ) :
    0 < pairHeight q Λ' Λ μ R y ↔ Λ (q * y) < Λ' (q * y) := by
  rw [← (strictMono_pairAngle (q := q) (Λ' := Λ') (Λ := Λ) B.width_pos B.scale_pos y).lt_iff_lt]
  simp only [pairAngle_zero B.width_pos, pairAngle_height B.width_pos B.scale_pos.ne']

omit hι in
/-- It vanishes where they meet. -/
theorem IsPairBand.height_eq_zero_iff (y : ℝ) :
    pairHeight q Λ' Λ μ R y = 0 ↔ Λ' (q * y) = Λ (q * y) := by
  rw [← (strictMono_pairAngle (q := q) (Λ' := Λ') (Λ := Λ) B.width_pos B.scale_pos
    y).injective.eq_iff]
  simp only [pairAngle_zero B.width_pos, pairAngle_height B.width_pos B.scale_pos.ne']

/-- The points between the axis and the graph are the strip. -/
theorem IsPairBand.image_eq_pairStrip (hq : 0 < q) (y₀ y₁ : ℝ) :
    G '' {p | p.1 ∈ uIcc y₀ y₁ ∧ p.2 ∈ uIcc 0 (pairHeight q Λ' Λ μ R p.1)} =
      pairStrip T ι Λ' Λ (q * y₀) (q * y₁) := by
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hmono : ∀ x : ℝ, q * x ∈ uIcc ((q : ℝ) * y₀) (q * y₁) ↔ x ∈ uIcc y₀ y₁ := fun x =>
    mem_uIcc_iff_of_strictMono (f := fun x => (q : ℝ) * x) (fun a b hab => by nlinarith)
  ext z
  constructor
  · rintro ⟨p, ⟨hp1, hp2⟩, rfl⟩
    refine ⟨q * p.1, (hmono _).2 hp1, pairAngle q Λ' Λ μ R p, ?_, B.apply_eq p⟩
    have := (mem_uIcc_iff_of_strictMono (strictMono_pairAngle (q := q) (Λ' := Λ') (Λ := Λ)
      B.width_pos B.scale_pos p.1)).2 hp2
    rwa [pairAngle_zero B.width_pos, pairAngle_height B.width_pos B.scale_pos.ne'] at this
  · rintro ⟨x, hx, c, hc, e⟩
    obtain ⟨y, rfl⟩ : ∃ y, (q : ℝ) * y = x := ⟨x / q, mul_div_cancel₀ _ hq'.ne'⟩
    have hcont : Continuous fun u => pairAngle q Λ' Λ μ R (y, u) := by
      simp only [pairAngle]
      fun_prop
    obtain ⟨u, hu, rfl⟩ := intermediate_value_uIcc (a := (0 : ℝ))
      (b := pairHeight q Λ' Λ μ R y) hcont.continuousOn (show c ∈ uIcc _ _ by
        rwa [pairAngle_zero B.width_pos, pairAngle_height B.width_pos B.scale_pos.ne'])
    exact ⟨(y, u), ⟨(hmono _).1 hx, hu⟩, hι (by rw [B.apply_eq]; exact e.symm)⟩

/-- **The core of the meridian stands upright** over its passages. -/
theorem IsPairBand.isUprightStrand_core (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hq : 0 < q) (i : ℤ)
    {η r : ℝ} (hη : 0 < η) (hηδ : (q : ℝ) * η ≤ δ₀ / 2) (hr : 0 < r) :
    IsUprightStrand G F.core F.μ ((a₀ + i * (2 * π)) / q) η r := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpt : ∀ u, G ((a₀ + i * (2 * π)) / q, u) = F.band F.μ
      (pairAngle q Λ' Λ μ R ((a₀ + i * (2 * π)) / q, u), 0) := fun u => hι (by
    rw [B.apply_eq, W.level_band _ (by simp), W.angle_zero, mul_div_cancel₀ _ hq']
    exact torusPoint_eq_iff.2 ⟨⟨i, by simp⟩, 0, by simp⟩)
  refine ⟨hη, hr, fun u _ => ⟨Circle.exp (pairAngle q Λ' Λ μ R ((a₀ + i * (2 * π)) / q, u)),
    by rw [F.core_exp, hpt]⟩, fun p hp _ hmem => ?_, fun u _ w hw => ?_⟩
  · set θ := -((q : ℝ) * p.1 - a₀ - i * (2 * π)) / δ₀ with hθd
    have hθ : |θ| < 1 := by
      rw [hθd, abs_div, abs_neg, abs_of_pos W.pos, div_lt_one W.pos,
        show (q : ℝ) * p.1 - a₀ - i * (2 * π) = q * (p.1 - (a₀ + i * (2 * π)) / q) by
          field_simp; ring, abs_mul, Nat.abs_cast]
      nlinarith [mul_le_mul_of_nonneg_left hp.le (Nat.cast_nonneg (α := ℝ) q), W.pos]
    obtain ⟨s, -, hs⟩ := exists_band_eq W hι hθ (m := i)
      (by rw [hθd, mul_div_cancel₀ _ W.pos.ne']; ring) (B.apply_eq p)
    obtain ⟨j, v, hv⟩ := mem_iUnion.1 hmem
    obtain ⟨s', -, hs'⟩ := F.exists_core_eq j v
    rw [hs'] at hv
    obtain rfl := F.band_disjoint j F.μ (s', 0) (s, θ) (by simp) hθ (hv.trans hs)
    have h0 : (0 : ℝ) = θ :=
      ((F.isBand F.μ).injective (s', 0) (s, θ) (by simp) hθ (hv.trans hs)).1
    have : (q : ℝ) * p.1 = a₀ + i * (2 * π) := by
      rw [hθd, eq_div_iff W.pos.ne'] at h0
      linarith
    rw [← this, mul_div_cancel_left₀ _ hq']
  -- along the fibre the core moves with non-zero speed
  obtain ⟨s, rfl, hs⟩ := F.exists_core_eq F.μ w
  set x := a₀ + i * (2 * π) with hxd
  rw [hs, hpt] at hw
  obtain ⟨-, l, hl⟩ := (F.isBand F.μ).injective (s, 0) _ (by simp) (by simp) hw
  simp only [pairAngle, mul_div_cancel₀ _ hq'] at hl
  set D := Λ' x - Λ x
  set M := (Λ x + Λ' x) / 2
  set w₀ := pairWidth μ D
  have hw₀ : 0 < w₀ := pairWidth_pos B.width_pos D
  set f : ℝ → ℝ := fun z => (s + z - l * (2 * π) - M) / w₀ with hf
  have hf0 : f 0 = Real.arctan (R * u - pairTilt μ D) := by
    rw [hf, div_eq_iff hw₀.ne']
    linarith
  have hIoo : f 0 ∈ Ioo (-(π / 2)) (π / 2) :=
    hf0 ▸ ⟨Real.neg_pi_div_two_lt_arctan _, Real.arctan_lt_pi_div_two _⟩
  have hcos := Real.cos_pos_of_mem_Ioo hIoo
  refine ⟨fun z => (x / q, (Real.tan (f z) + pairTilt μ D) / R),
    1 / Real.cos (f 0) ^ 2 * (1 / w₀) / R, ?_, ?_, ?_, ?_⟩
  · exact (div_pos (mul_pos (div_pos one_pos (pow_pos hcos 2)) (one_div_pos.2 hw₀))
      B.scale_pos).ne'
  · have hfd : HasDerivAt f (1 / w₀) 0 :=
      ((((hasDerivAt_id' (0 : ℝ)).const_add s).sub_const _).sub_const _).div_const w₀
    exact (hasDerivAt_const 0 _).prodMk
      ((((Real.hasDerivAt_tan hcos.ne').comp 0 hfd).add_const _).div_const R)
  · refine Prod.ext rfl ?_
    simp only
    rw [hf0, Real.tan_arctan, sub_add_cancel, mul_div_cancel_left₀ _ B.scale_pos.ne']
  · have hc : Continuous f := by rw [hf]; fun_prop
    filter_upwards [hc.continuousAt.preimage_mem_nhds (Ioo_mem_nhds hIoo.1 hIoo.2)] with z hz
    simp only [comp_apply]
    rw [← Circle.exp_add, F.core_exp, hpt]
    conv_lhs => rw [show s + z = (M + w₀ * f z) + l * (2 * π) by
      rw [hf, mul_div_cancel₀ _ hw₀.ne']; ring, (F.isBand F.μ).periodic_int]
    congr 2
    simp only [pairAngle, mul_div_cancel₀ _ hq', mul_div_cancel₀ _ B.scale_pos.ne']
    change _ = M + w₀ * Real.arctan (Real.tan (f z) + pairTilt μ D - pairTilt μ D)
    rw [add_sub_cancel_right, Real.arctan_tan hz.1 hz.2]

/-- A point of the fibre over an angle is on the core of the meridian just at a passage. -/
theorem IsPairBand.mem_core_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (y u : ℝ) :
    G (y, u) ∈ range (F.core F.μ) ↔ ∃ i : ℤ, (q : ℝ) * y = a₀ + i * (2 * π) := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective w
    have e := congrArg ι hw
    rw [F.core_exp, B.apply_eq, W.level_band _ (by simp)] at e
    obtain ⟨⟨k, hk⟩, -⟩ := torusPoint_eq_iff.1 e
    exact ⟨-k, by push_cast; simp only at hk; linarith⟩
  · rintro ⟨i, hi⟩
    refine ⟨Circle.exp (pairAngle q Λ' Λ μ R (y, u)), hι ?_⟩
    rw [F.core_exp, B.apply_eq, W.level_band _ (by simp), W.angle_zero, hi]
    exact torusPoint_eq_iff.2 ⟨⟨-i, by simp⟩, 0, by simp⟩

/-- **A strip reaches its frontier** off the cores and either of its two curves, also where the
core of the meridian crosses it: along the fibre towards the other curve. -/
theorem IsPairBand.reachesFrontier_strip [RiemannSurface S] (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hq : 0 < q) (hΛ' : IsSlopeLevel q N Λ') (hΛ : IsSlopeLevel q N Λ) {γ γ' : Circle → S}
    (hγ : ∀ u, ι (γ u) = torusLoop T q Λ u) (hγ' : ∀ u, ι (γ' u) = torusLoop T q Λ' u)
    {x₀ x₁ : ℝ} {A E : Set S} {α : Circle → S} {Φ : S → ℂ} {Ψ : ℂ → S}
    {φ : OpenPartialHomeomorph S ℂ}
    (hreg : IsTranslateRegion A α γ γ' (pairStrip T ι Λ' Λ x₀ x₁) E Φ Ψ φ)
    {P : Set S} {δ : Circle → S} (hδ : δ = γ ∨ δ = γ')
    (hP : ∀ z ∈ pairStrip T ι Λ' Λ x₀ x₁, z ∈ P ↔ z ∈ range δ ∨ z ∈ range (F.core F.μ)) :
    ReachesFrontier P (pairStrip T ι Λ' Λ x₀ x₁) := by
  intro z hz hzP
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  set h := pairHeight q Λ' Λ μ R with hh
  have himg := B.image_eq_pairStrip hι hq (x₀ / q) (x₁ / q)
  rw [mul_div_cancel₀ _ hq', mul_div_cancel₀ _ hq'] at himg
  obtain ⟨⟨y, u⟩, ⟨hy, hu⟩, rfl⟩ := himg.symm ▸ hz
  simp only at hy hu
  have hsmall : ∀ w ∈ uIcc 0 (h y), |w| < 1 := fun w hw => by
    have h1 := abs_sub_left_of_mem_uIcc hw
    simp only [sub_zero] at h1
    exact h1.trans_lt ((B.abs_height_lt y).trans (by norm_num))
  have haxis := B.apply_zero hι hΛ hγ
  have hgraph := B.apply_height hι hΛ' hγ'
  -- the fibre meets each curve once
  have hon : ∀ w ∈ uIcc 0 (h y), (G (y, w) ∈ range γ → w = 0) ∧
      (G (y, w) ∈ range γ' → w = h y) := by
    intro w hw
    refine ⟨fun ⟨c, hc⟩ => ?_, fun ⟨c, hc⟩ => ?_⟩ <;>
      obtain ⟨s, rfl⟩ := Circle.exp_surjective c
    · rw [haxis] at hc
      exact (B.isBand.injective _ _ (by simp) (hsmall w hw) hc).1.symm
    · rw [hgraph] at hc
      obtain ⟨e2, k, hk⟩ := B.isBand.injective _ _ ((B.abs_height_lt s).trans (by norm_num))
        (hsmall w hw) hc
      simp only at e2 hk
      rw [← e2, show y = s + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; linarith]
      exact ((periodic_pairHeight hΛ' hΛ).int_mul (-k) s).symm
  have hmem : ∀ w ∈ uIcc 0 (h y), G (y, w) ∈ pairStrip T ι Λ' Λ x₀ x₁ := fun w hw =>
    himg.subset ⟨(y, w), ⟨hy, hw⟩, rfl⟩
  obtain ⟨hnδ, hnc⟩ := not_or.1 fun e => hzP ((hP _ hz).2 e)
  have hcore : ∀ w, G (y, w) ∉ range (F.core F.μ) := fun w e =>
    hnc ((B.mem_core_iff hι W y u).2 ((B.mem_core_iff hι W y w).1 e))
  -- towards the other curve
  obtain ⟨c, hc, hoff, hside⟩ : ∃ c ∈ uIcc 0 (h y), (∀ w ∈ uIcc u c, G (y, w) ∉ range δ) ∧
      G (y, c) ∈ range γ ∪ range γ' := by
    rcases hδ with rfl | rfl
    · refine ⟨h y, right_mem_uIcc, fun w hw e => hnδ ?_, Or.inr ⟨_, hgraph y⟩⟩
      have hw0 := (hon w (uIcc_subset_uIcc hu right_mem_uIcc hw)).1 e
      rw [hw0] at hw
      have hu0 : u = 0 := by
        rcases mem_uIcc.1 hu with h1 | h1 <;> rcases mem_uIcc.1 hw with h2 | h2 <;> linarith
      rw [hu0]
      exact ⟨_, haxis y⟩
    · refine ⟨0, left_mem_uIcc, fun w hw e => hnδ ?_, Or.inl ⟨_, haxis y⟩⟩
      have hwh := (hon w (uIcc_subset_uIcc hu left_mem_uIcc hw)).2 e
      rw [hwh] at hw
      have huh : u = h y := by
        rcases mem_uIcc.1 hu with h1 | h1 <;> rcases mem_uIcc.1 hw with h2 | h2 <;> linarith
      rw [huh]
      exact ⟨_, hgraph y⟩
  refine ⟨G (y, c), B.isBand.mem_component_vertical fun w hw e => ?_,
    hreg.region.notMem_interior (hreg.region.side_left _ (hmem c hc) hside).1⟩
  exact ((hP _ (hmem w (uIcc_subset_uIcc hu hc hw))).1 e).elim (hoff w hw) (hcore w)

end Band

variable [RiemannSurface S] [PreconnectedSpace S]

/-- **The triangle from a crossing to a passage of the meridian** with no crossing between: the
points between the two curves. -/
theorem IsPairBand.exists_crossingRegion {μ R : ℝ} {G : ℝ × ℝ → S} {A' A : ℤ → ℝ → ℝ}
    (B : IsPairBand T ι q (stackedLevel N a₀ δ₀ A') (stackedLevel N a₀ δ₀ A) μ R G)
    (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι) (hA' : IsAngleStrands q N A')
    (hA : IsAngleStrands q N A) {γ γ' : Circle → S}
    (hγs : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ)
    (hγs' : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ γ')
    (hγ : ∀ u, ι (γ u) = torusLoop T q (stackedLevel N a₀ δ₀ A) u)
    (hγ' : ∀ u, ι (γ' u) = torusLoop T q (stackedLevel N a₀ δ₀ A') u) {xc : ℝ}
    (hxc : stackedLevel N a₀ δ₀ A' xc = stackedLevel N a₀ δ₀ A xc)
    (htr : ((starRingEnd ℂ) (velocity γ (Circle.exp (xc / q))) *
      velocity γ' (Circle.exp (xc / q))).im ≠ 0) {i : ℤ}
    (hlen : |a₀ + i * (2 * π) - xc| < q * (2 * π))
    (hne : ∀ x ∈ uIcc xc (a₀ + i * (2 * π)), x ≠ xc →
      stackedLevel N a₀ δ₀ A' x ≠ stackedLevel N a₀ δ₀ A x)
    (hsign : 0 < (a₀ + i * (2 * π) - xc) * (A' (N * i) 0 - A (N * i) 0)) :
    ∃ (E : Set S) (Φ : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet F.core) (F.core F.μ) γ γ'
        (pairStrip T ι (stackedLevel N a₀ δ₀ A') (stackedLevel N a₀ δ₀ A) xc (a₀ + i * (2 * π)))
        E Φ Ψ φ ∧
      Ψ (-Complex.I) = F.band F.μ (A (N * i) 0, 0) ∧
      Ψ Complex.I = F.band F.μ (A' (N * i) 0, 0) ∧ Ψ (-1) = γ (Circle.exp (xc / q)) := by
  have hq : (0 : ℝ) < q := by exact_mod_cast hA.pos
  have hS' := hA'.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  have hS := hA.isSlopeLevel (a₀ := a₀) W.pos W.le_one
  have hval : ∀ C : ℤ → ℝ → ℝ, stackedLevel N a₀ δ₀ C (a₀ + i * (2 * π)) = C (N * i) 0 :=
    fun C => by
      have := IsAngleStrands.stackedLevel_band (A := C) (N := N) (a₀ := a₀) W.pos W.le_one i
        (θ := 0) (by simp)
      rwa [mul_zero, sub_zero] at this
  set Λ' := stackedLevel N a₀ δ₀ A' with hΛ'
  set Λ := stackedLevel N a₀ δ₀ A with hΛ
  set h := pairHeight q Λ' Λ μ R with hh
  set yc := xc / q with hyc
  set ys := (a₀ + i * (2 * π)) / q with hys
  have ec : (q : ℝ) * yc = xc := mul_div_cancel₀ _ hq.ne'
  have es : (q : ℝ) * ys = a₀ + i * (2 * π) := mul_div_cancel₀ _ hq.ne'
  have hhs : ContDiff ℝ ∞ h := contDiff_pairHeight B.width_pos hS'.contDiff hS.contDiff
  have hdiff : ∀ y, HasDerivAt h (deriv h y) y := fun y =>
    (hhs.differentiable (by simp) y).hasDerivAt
  have hzero : ∀ y, h y = 0 ↔ Λ' (q * y) = Λ (q * y) := B.height_eq_zero_iff
  have h0 : h yc = 0 := (hzero yc).2 (by rw [ec, hxc])
  have haxis := B.apply_zero hι hS hγ
  have hgraph := B.apply_height hι hS' hγ'
  -- the side of the graph
  have hsd : 0 < (ys - yc) * h ys := by
    have hval' : Λ' (q * ys) - Λ (q * ys) = A' (N * i) 0 - A (N * i) 0 := by
      rw [es, hΛ', hΛ, hval, hval]
    have hd : a₀ + i * (2 * π) - xc = q * (ys - yc) := by rw [mul_sub, es, ec]
    rw [hd, ← hval', mul_assoc] at hsign
    replace hsign := pos_of_mul_pos_right hsign hq.le
    rcases mul_pos_iff.1 hsign with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact mul_pos h1 ((B.height_pos_iff ys).2 (sub_pos.1 h2))
    · refine mul_pos_of_neg_of_neg h1 (lt_of_le_of_ne (not_lt.1 fun h3 => ?_) fun h3 => ?_)
      · linarith [(B.height_pos_iff ys).1 h3]
      · linarith [(hzero ys).1 h3]
  have hsne : ys ≠ yc := fun e => by rw [e, sub_self, zero_mul] at hsd; exact lt_irrefl _ hsd
  have hslope0 : deriv h yc ≠ 0 := fun hd => htr <| by
    have hv : velocity γ (Circle.exp yc) = bandDeriv G (yc, 0) (1, 0) :=
      B.isBand.velocity_eq ((hγs.contMDiff.comp contMDiff_circleExp).of_le (by simp))
        ((hasDerivAt_id' yc).prodMk (hasDerivAt_const yc 0))
        (Eventually.of_forall haxis)
    have hv' : velocity γ' (Circle.exp yc) = bandDeriv G (yc, h yc) (1, deriv h yc) :=
      B.isBand.velocity_eq ((hγs'.contMDiff.comp contMDiff_circleExp).of_le (by simp))
        ((hasDerivAt_id' yc).prodMk (hdiff yc)) (Eventually.of_forall hgraph)
    rw [hv, hv', h0, hd, Complex.mul_im, Complex.conj_re, Complex.conj_im]
    ring
  -- no zero a little beyond the interval
  obtain ⟨e, he, heb⟩ : ∃ e > 0, ∀ y, (|y - ys| < e → h y ≠ 0) ∧
      (|y - yc| < e → y ≠ yc → h y ≠ 0) := by
    have h1 : ∀ᶠ y in 𝓝 ys, h y ≠ 0 := hhs.continuous.continuousAt.eventually_ne
      fun e => by rw [e, mul_zero] at hsd; exact lt_irrefl _ hsd
    have h2 : ∀ᶠ y in 𝓝[≠] yc, h y ≠ 0 := (hdiff yc).eventually_ne hslope0
    obtain ⟨e₁, he₁, hb₁⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨e₂, he₂, hb₂⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1 h2)
    exact ⟨min e₁ e₂, lt_min he₁ he₂, fun y =>
      ⟨fun hy => hb₁ (by rw [Real.dist_eq]; exact hy.trans_le (min_le_left _ _)),
        fun hy hy' => hb₂ (by rw [Real.dist_eq]; exact hy.trans_le (min_le_right _ _)) hy'⟩⟩
  have hlen' : |ys - yc| < 2 * π := by
    rw [hys, hyc, ← sub_div, abs_div, abs_of_pos hq, div_lt_iff₀ hq]
    linarith
  set e' := min e ((2 * π - |ys - yc|) / 4) with he'd
  have he' : 0 < e' := lt_min he (by linarith)
  set η := min (e' / 2) (min (|ys - yc| / 2) (δ₀ / (2 * q))) with hηd
  have hη : 0 < η := lt_min (half_pos he') (lt_min (half_pos (abs_pos.2 (sub_ne_zero.2 hsne)))
    (div_pos W.pos (by linarith)))
  have hη1 : η ≤ e' / 2 := min_le_left _ _
  have hη2 : η ≤ |ys - yc| / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hηδ : (q : ℝ) * η ≤ δ₀ / 2 :=
    calc (q : ℝ) * η ≤ q * (δ₀ / (2 * q)) :=
          mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hq.le
      _ = δ₀ / 2 := by field_simp
  set lo := min yc ys - e' with hlo
  set hi := max yc ys + e' with hhi
  have hwidth : hi - lo < 2 * π := by
    have e1 : max yc ys - min yc ys = |ys - yc| := max_sub_min_eq_abs yc ys
    linarith [min_le_right e ((2 * π - |ys - yc|) / 4)]
  have hnz : ∀ y ∈ Ioo lo hi, y ≠ yc → h y ≠ 0 := fun y hy hyne => by
    by_cases hmem : y ∈ uIcc yc ys
    · intro hc
      have hqy : (q : ℝ) * y ∈ uIcc xc (a₀ + i * (2 * π)) := by
        rw [← ec, ← es]
        exact (mem_uIcc_iff_of_strictMono (f := fun x => (q : ℝ) * x)
          fun a b hab => by nlinarith).2 hmem
      exact hne _ hqy (fun e'' => hyne (mul_left_cancel₀ hq.ne' (e''.trans ec.symm)))
        ((hzero y).1 hc)
    · have hle := min_le_left e ((2 * π - |ys - yc|) / 4)
      rw [uIcc, mem_Icc, not_and_or, not_le, not_le] at hmem
      rcases hmem with hmem | hmem
      · rcases le_total yc ys with hcs | hcs
        · rw [min_eq_left hcs] at hmem
          have h1 : yc - e' < y := by have := hy.1; rwa [hlo, min_eq_left hcs] at this
          exact (heb y).2 (abs_lt.2 ⟨by linarith, by linarith⟩) hyne
        · rw [min_eq_right hcs] at hmem
          have h1 : ys - e' < y := by have := hy.1; rwa [hlo, min_eq_right hcs] at this
          exact (heb y).1 (abs_lt.2 ⟨by linarith, by linarith⟩)
      · rcases le_total yc ys with hcs | hcs
        · rw [max_eq_right hcs] at hmem
          have h1 : y < ys + e' := by have := hy.2; rwa [hhi, max_eq_right hcs] at this
          exact (heb y).1 (abs_lt.2 ⟨by linarith, by linarith⟩)
        · rw [max_eq_left hcs] at hmem
          have h1 : y < yc + e' := by have := hy.2; rwa [hhi, max_eq_left hcs] at this
          exact (heb y).2 (abs_lt.2 ⟨by linarith, by linarith⟩) hyne
  have hmid : yc ∈ Ioo lo hi :=
    ⟨by linarith [min_le_left yc ys], by linarith [le_max_left yc ys]⟩
  have hsmid : ys ∈ Ioo lo hi :=
    ⟨by linarith [min_le_right yc ys], by linarith [le_max_right yc ys]⟩
  have hslope : 0 < deriv h yc := by
    refine lt_of_le_of_ne (not_lt.1 fun hneg => ?_) hslope0.symm
    have := mul_sub_pos_of_deriv_pos (h := fun y => -h y) hhs.continuous.neg hmid
      (by simp [h0]) (by simpa [deriv.fun_neg] using hneg)
      (fun y hy hy' => neg_ne_zero.2 (hnz y hy hy')) hsmid hsne
    linarith [mul_neg (ys - yc) (h ys)]
  -- the window
  set L' := min yc ys - η with hL'
  set R' := max yc ys + η with hR'
  have hLR : ∀ y ∈ Icc L' R', y ∈ Ioo lo hi := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hG := B.isBand
  have hstrip : ∀ p ∈ Ioo lo hi ×ˢ Ioo (-1 : ℝ) 1, |p.2| < 1 := fun p hp => abs_lt.2 hp.2
  have hσ := B.isUprightStrand_core hι W hA.pos i hη hηδ (by norm_num : (0 : ℝ) < 3 / 4)
  have hareaPos : ∀ p : ℝ × ℝ, |p.2| < 1 → 0 < bandArea G (G p) p := fun p hp =>
    bandArea_pos_of_angle hG (fun p _ => B.apply_eq p) W hι hq
      (mul_pos (pairWidth_pos B.width_pos _) (mul_pos (one_div_pos.2 (by positivity)) B.scale_pos))
      (hasDerivAt_pairAngle (a₀ / (q : ℝ), 0)) hp
  have hys' : |h ys| < 3 / 4 := (B.abs_height_lt ys).trans (by norm_num)
  have hrunA : ∀ s, RunsAlong G γ (s, 0) (1, 0) := fun s =>
    runsAlong_of_graph (Eventually.of_forall haxis) (hasDerivAt_const s 0)
  obtain ⟨E, Φ, Ψ, φ, hreg, -, hm, hI, h1⟩ := exists_windowRegion_wedge (G := G) (ρ := 1)
    (fun p hp => hG.isLocalDiffeomorphAt p (hstrip p hp))
    (hG.injOn hstrip fun p hp p' hp' => abs_lt.2
      ⟨by linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2],
        by linarith [hp.1.1, hp.1.2, hp'.1.1, hp'.1.2]⟩)
    (fun p hp => hareaPos p (hstrip p hp)) (L := L') (R := R') (by linarith) (by linarith)
    F.isCurveFamily_core hσ.isStrand (by norm_num)
    (Icc_subset_Icc (by linarith [min_le_right yc ys]) (by linarith [le_max_right yc ys]))
    (θ := yc) ⟨by linarith [min_le_left yc ys], by linarith [le_max_left yc ys]⟩
    (by linarith [abs_pos.2 (sub_ne_zero.2 hsne)])
    (h := h) (hhs.of_le (by simp)) h0 hslope
    (fun s hs hne' => mul_sub_pos_of_deriv_pos hhs.continuous hmid h0 hslope hnz (hLR s hs) hne')
    (fun s _ => (B.abs_height_lt s).trans (by norm_num)) (fun s _ => by simp) (β := γ) (γ := γ')
    (fun s _ => hrunA s)
    (fun s _ => runsAlong_of_graph (Eventually.of_forall hgraph) (hdiff s))
    (fun p hp hpγ => by
      obtain ⟨u, hu⟩ := hpγ
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [haxis] at hu
      exact (hG.injective _ _ (by simp) (lt_trans (abs_lt.2 hp.2) (by norm_num)) hu).1.symm)
    (fun p hp hpγ => by
      obtain ⟨u, hu⟩ := hpγ
      obtain ⟨s, rfl⟩ := Circle.exp_surjective u
      rw [hgraph] at hu
      obtain ⟨e2, k, hk⟩ := hG.injective _ _ ((B.abs_height_lt s).trans (by norm_num))
        (lt_trans (abs_lt.2 hp.2) (by norm_num)) hu
      simp only at e2 hk
      rw [← e2, show p.1 = s + ((-k : ℤ) : ℝ) * (2 * π) by push_cast; linarith]
      exact ((periodic_pairHeight hS' hS).int_mul (-k) s).symm)
    (p₁ := (ys, h ys)) (by simpa [hys] using hη) hys'
    (hσ.mem _ (abs_lt.1 hys'))
    ⟨Circle.exp ys, hgraph ys⟩
  have hD : IsShapeData yc ys (fun _ => ys) h (Ioo (-(3 / 4)) (3 / 4)) := by
    have hsd' : 0 < (ys - yc) * (ys - yc) := mul_self_pos.2 (sub_ne_zero.2 hsne)
    refine
      { convex := convex_Ioo _ _
        zero_mem := by norm_num
        top_mem := abs_lt.1 hys'
        zero := h0
        corner := rfl
        diff_strand := fun _ _ => differentiableAt_const _
        side := fun _ _ => hsd'
        diff_graph := fun _ _ _ _ => (hdiff _).differentiableAt
        pos := fun _ _ P hP => ?_
        height_mem := fun _ _ P _ => abs_lt.1 ((B.abs_height_lt _).trans (by norm_num))
        flat := fun _ _ => by simp }
    have hmem : yc + P * (ys - yc) ∈ Ioo lo hi :=
      (convex_Ioo lo hi).add_smul_sub_mem hmid hsmid ⟨hP.1.le, hP.2⟩
    have hk := mul_sub_pos_of_deriv_pos hhs.continuous hmid h0 hslope hnz hmem
      fun e'' => mul_ne_zero hP.1.ne' (sub_ne_zero.2 hsne) (by linarith)
    rw [add_sub_cancel_left, mul_assoc] at hk
    exact pos_of_mul_pos_right hk hP.1.le
  have himg : G '' wedge yc ys (fun _ => ys) h =
      pairStrip T ι Λ' Λ xc (a₀ + i * (2 * π)) := by
    rw [hD.wedge_eq_of_upright, B.image_eq_pairStrip hι hA.pos, ec, es]
  have hvert : ∀ u, G (ys, u) = F.band F.μ (pairAngle q Λ' Λ μ R (ys, u), 0) := fun u => hι (by
    rw [B.apply_eq, W.level_band _ (by simp), W.angle_zero, es]
    exact torusPoint_eq_iff.2 ⟨⟨i, by simp⟩, 0, by simp⟩)
  simp only at hreg hm hI
  rw [himg] at hreg
  refine ⟨E, Φ, Ψ, φ, hreg, ?_, ?_, ?_⟩
  · rw [hm, hvert, pairAngle_zero B.width_pos, es, hΛ, hval]
  · rw [hI, hvert, pairAngle_height B.width_pos B.scale_pos.ne', es, hΛ', hval]
  · rw [h1, haxis]

section Steps

omit [RiemannSurface S] [PreconnectedSpace S]

/-- A function without zeros on an interval keeps its sign. -/
theorem neg_of_zero_free {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ}
    (hne : ∀ x ∈ uIcc a b, f x ≠ 0) (ha : f a < 0) : f b < 0 := by
  refine lt_of_not_ge fun hb => ?_
  obtain ⟨x, hx, hx0⟩ := intermediate_value_uIcc (a := a) (b := b) hf.continuousOn
    (show (0 : ℝ) ∈ uIcc (f a) (f b) from mem_uIcc.2 (Or.inl ⟨ha.le, hb⟩))
  exact hne x hx hx0

/-- The angles along two strands are in the order of their levels. -/
theorem angleStrands_lt (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    {L' L : ℤ → ℝ → ℝ} {i j : ℤ} {θ : ℝ} (h : L i θ < L' j θ) :
    angleStrands σ L i θ < angleStrands σ L' j θ := by
  have h1 := strictMono_angle W hι (abs_clampedHeight_lt θ) h
  obtain ⟨hw0, hw1⟩ := heightCutoff_mem (13 / 16) (7 / 8) θ
  simp only [angleStrands] at *
  rcases hw0.eq_or_lt with e | e
  · rw [← e]
    linarith
  · nlinarith [mul_pos e (sub_pos.2 h1), mul_nonneg (sub_nonneg.2 hw1) (sub_pos.2 h).le]

/-- Equal angles along two strands are at equal levels. -/
theorem eq_of_angleStrands_eq (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    {L' L : ℤ → ℝ → ℝ} {i j : ℤ} {θ : ℝ} (h : angleStrands σ L i θ = angleStrands σ L' j θ) :
    L i θ = L' j θ := by
  rcases lt_trichotomy (L i θ) (L' j θ) with h' | h' | h'
  · exact absurd h (angleStrands_lt W hι h').ne
  · exact h'
  · exact absurd h.symm (angleStrands_lt W hι h').ne

/-- The level of the middle of the band on a strip. -/
theorem band_mem_stepStrip_iff (W : IsTubeFrame T φT ι F a₀ δ₀ σ) (hι : Injective ι)
    {L' L : ℤ → ℝ → ℝ} {x₀ x₁ s θ : ℝ} (hθ : |θ| ≤ 3 / 4) :
    F.band F.μ (s, θ) ∈ pairStrip T ι (stackedLevel N a₀ δ₀ (angleStrands σ L'))
        (stackedLevel N a₀ δ₀ (angleStrands σ L)) x₀ x₁ ↔
      ∃ m l : ℤ, a₀ + m * (2 * π) - δ₀ * θ ∈ uIcc x₀ x₁ ∧
        s + l * (2 * π) ∈ uIcc (L (N * m) θ) (L' (N * m) θ) := by
  have h1 : |θ| < 1 := hθ.trans_lt (by norm_num)
  rw [band_mem_pairStrip_iff W h1]
  simp only [angleStrands_middle hθ, ← angle_add_int_mul W,
    mem_uIcc_iff_of_strictMono (strictMono_angle W hι h1)]

variable {r : ℤ} {ε b' b η l₁ h₁ l₂ h₂ : ℝ} {L' L : ℤ → ℝ → ℝ}

/-- **Two steps of a pair of shift zero are paired strands** when their bases differ by less than
a slot and their slots are near one lift of the longitude. -/
theorem IsStepPair.exists_isPairedStrands (hP : IsStepPair q 0 r L' L l₁ h₁ l₂ h₂)
    (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hbb : |b' - b| < ε) (W : IsTubeFrame T φT ι F a₀ δ₀ σ)
    (hι : Injective ι)
    (hout : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b' + slotLevel q ε j - k * (2 * π) - F.s₀| < η) :
    ∃ g, IsPairedStrands q N F.s₀ η g (angleStrands σ L) (angleStrands σ L') := by
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hbb
  -- strands of different indices do not meet, so they are in the order of the indices
  have hord : ∀ θ i, L i θ < L' (i + 1) θ ∧ L' i θ < L (i + 1) θ := fun θ i => by
    have hs := slotLevel_add_le hL.pos hε hεq (lt_add_one i)
    have hc : ∀ {f g : ℝ → ℝ}, Continuous f → Continuous g → (∀ x, f x ≠ g x) →
        f (-1) < g (-1) → f θ < g θ := fun {f g} hf hg hne h => sub_neg.1
      (neg_of_zero_free (f := fun x => f x - g x) (hf.sub hg)
        (fun x _ => sub_ne_zero.2 (hne x)) (sub_neg.2 h))
    constructor
    · refine hc (hL.contDiff _).continuous (hL'.contDiff _).continuous (fun x e => ?_) ?_
      · have := (hP.meet i (i + 1) x e.symm).1
        omega
      · rw [hL.left i _ (by norm_num), hL'.left (i + 1) _ (by norm_num)]
        linarith
    · refine hc (hL'.contDiff _).continuous (hL.contDiff _).continuous (fun x e => ?_) ?_
      · have := (hP.meet (i + 1) i x e).1
        omega
      · rw [hL'.left i _ (by norm_num), hL.left (i + 1) _ (by norm_num)]
        linarith
  have hA := hL.isAngleStrands W hι
  have hA' := hL'.isAngleStrands W hι
  refine KnotFloer.SurgeryFormula.exists_isPairedStrands hA hA' (fun θ i => max_lt
    (lt_min (hA'.strictMono θ (lt_add_one i)) (angleStrands_lt W hι (hord θ i).2))
    (lt_min (angleStrands_lt W hι (hord θ i).1) (hA.strictMono θ (lt_add_one i)))) fun j => ?_
  have e : ∀ {b₁ : ℝ} {L₁ : ℤ → ℝ → ℝ}, IsBandStrands q N ε b₁ L₁ →
      angleStrands σ L₁ j (-1) = b₁ + slotLevel q ε j := fun h => by
    rw [angleStrands, heightCutoff_of_ge (by norm_num) (show (7 / 8 : ℝ) ≤ |-1| by norm_num),
      h.left j (-1) (by norm_num)]
    ring
  obtain ⟨k, hk, hk'⟩ := hout j
  exact ⟨k, by rwa [e hL'], by rwa [e hL]⟩

/-- A pair of shift zero may be read in either order. -/
theorem IsStepPair.symm_zero (hP : IsStepPair q 0 r L' L l₁ h₁ l₂ h₂) :
    IsStepPair q 0 r L L' l₁ h₁ l₂ h₂ := by
  simpa using hP.symm

/-- **Past the second crossing** the step of the lower base is below. -/
theorem IsStepPair.lt_of_ge (hP : IsStepPair q 0 r L' L l₁ h₁ l₂ h₂)
    (hL' : IsBandStrands q N ε b' L') (hL : IsBandStrands q N ε b L) (hb : b' < b)
    (hle : h₁ ≤ l₂) (i : ℤ) {θ : ℝ} (hθ : h₂ ≤ θ) : L' i θ < L i θ := by
  set f : ℝ → ℝ := fun x => L' i x - L i x with hf
  have hfc : Continuous f := (hL'.contDiff i).continuous.sub (hL.contDiff i).continuous
  have hmeet : ∀ {x}, f x = 0 → (q : ℤ) ∣ i - r ∧ x ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂ := fun {x} h =>
    (hP.meet i i x (sub_eq_zero.1 h)).2
  have hleft : ∀ x ≤ -(3 / 4 : ℝ), f x < 0 := fun x hx => by
    simp only [hf, hL'.left i x hx, hL.left i x hx]
    linarith
  suffices f θ < 0 from sub_neg.1 this
  by_cases hr : (q : ℤ) ∣ i - r
  swap
  · exact neg_of_zero_free hfc (fun x _ h => hr (hmeet h).1) (hleft _ le_rfl)
  obtain ⟨θ₁, ⟨m₁, e₁⟩, u₁⟩ := hP.existsUnique_first i hr
  obtain ⟨θ₂, ⟨m₂, e₂⟩, u₂⟩ := hP.existsUnique_second i hr
  rw [add_zero] at e₁ e₂
  simp only [add_zero] at u₁ u₂
  have hd : ∀ x, L' i x = L i x → deriv f x ≠ 0 := fun x e => by
    rw [hf, deriv_fun_sub ((hL'.contDiff i).differentiable (by simp) x)
      ((hL.contDiff i).differentiable (by simp) x)]
    exact sub_ne_zero.2 (hP.deriv_ne i i x e)
  have h1 : f l₁ < 0 := neg_of_zero_free hfc (a := min l₁ (-(3 / 4))) (fun x hx h => by
    rw [uIcc_of_le (min_le_left _ _)] at hx
    rcases (hmeet h).2 with h' | h' <;> linarith [hx.2, h'.1, m₁.1, m₁.2])
    (hleft _ (min_le_right _ _))
  have h2 : 0 < f h₁ := by
    refine pos_of_mul_neg_right (mul_neg_of_unique_zero hfc m₁ (sub_eq_zero.2 e₁) (hd _ e₁)
      fun x hx h => ?_) h1.le
    rcases (hmeet h).2 with h' | h'
    · exact u₁ x ⟨h', sub_eq_zero.1 h⟩
    · linarith [hx.2, h'.1]
  have h3 : 0 < f l₂ := neg_lt_zero.1 (neg_of_zero_free (f := fun x => -f x) hfc.neg
    (a := h₁) (fun x hx h => by
      rw [uIcc_of_le hle] at hx
      rcases (hmeet (neg_eq_zero.1 h)).2 with h' | h' <;> linarith [hx.1, hx.2, h'.1, h'.2])
    (neg_neg_of_pos h2))
  have h4 : f h₂ < 0 := by
    refine neg_of_mul_neg_right (mul_neg_of_unique_zero hfc m₂ (sub_eq_zero.2 e₂) (hd _ e₂)
      fun x hx h => ?_) h3.le
    rcases (hmeet h).2 with h' | h'
    · linarith [hx.1, h'.2]
    · exact u₂ x ⟨h', sub_eq_zero.1 h⟩
  exact neg_of_zero_free hfc (fun x hx h => by
    rw [uIcc_of_le hθ] at hx
    rcases (hmeet h).2 with h' | h' <;> linarith [hx.1, h'.2, m₂.1, m₂.2]) h4

end Steps

section Bridge

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φT : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [PreconnectedSpace S]
  {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X} {F : WindingFrame S (t + 1)} {ε b' b η : ℝ}
  {L' L : ℤ → ℝ → ℝ} {v' v : ℝ × ℝ} {γ' γ : Circle → S} {r : ℤ} {l₁ h₁ l₂ h₂ : ℝ}

omit [T2Space X] in
/-- **The triangle from one crossing of two steps to a passage** with no crossing between, on
the side where the order of the steps is that of a graph rising through the axis of the first.  It
reaches its frontier off the cores with either family of waves. -/
theorem IsStepSystem.exists_crossingRegion_of_passage
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hbb : |b' - b| < ε)
    (hout : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b' + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    {n₀ : ℤ} {θc : ℝ} (hθc : θc ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂)
    (he : L' (N * n₀) θc = L (N * n₀) θc) {i : ℤ}
    (hlen : |a₀ + i * (2 * π) - (a₀ + n₀ * (2 * π) - δ₀ * θc)| < q * (2 * π))
    (honly : ∀ (m : ℤ) (θ : ℝ), (q : ℤ) ∣ N * m - r → θ ∈ Ioo l₁ h₁ ∪ Ioo l₂ h₂ →
      L' (N * m) θ = L (N * m) θ →
      a₀ + m * (2 * π) - δ₀ * θ ∈ uIcc (a₀ + n₀ * (2 * π) - δ₀ * θc) (a₀ + i * (2 * π)) →
      a₀ + m * (2 * π) - δ₀ * θ = a₀ + n₀ * (2 * π) - δ₀ * θc)
    (hsign : 0 < (a₀ + i * (2 * π) - (a₀ + n₀ * (2 * π) - δ₀ * θc)) *
      (L (N * i) 0 - L' (N * i) 0)) :
    ∃ (E : Set S) (Φ' : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet F.core) (F.core F.μ) γ' γ
        (pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
          (stackedLevel N a₀ δ₀ (angleStrands σ L'))
          (a₀ + n₀ * (2 * π) - δ₀ * θc) (a₀ + i * (2 * π))) E Φ' Ψ φ ∧
      Ψ (-Complex.I) = F.band F.μ (L' (N * i) 0, 0) ∧
      Ψ Complex.I = F.band F.μ (L (N * i) 0, 0) ∧
      Ψ (-1) = F.band F.μ (L (N * n₀) θc, θc) ∧
      (∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → F.band j p ∉
        pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
          (stackedLevel N a₀ δ₀ (angleStrands σ L'))
          (a₀ + n₀ * (2 * π) - δ₀ * θc) (a₀ + i * (2 * π))) ∧
      ∀ u δ, (u = v' ∧ δ = γ' ∨ u = v ∧ δ = γ) →
        ReachesFrontier (circleSet (waveFamily F u δ) ∪ circleSet F.core)
          (pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
            (stackedLevel N a₀ δ₀ (angleStrands σ L'))
            (a₀ + n₀ * (2 * π) - δ₀ * θc) (a₀ + i * (2 * π))) := by
  have W := D.upper.frame
  have hι := D.upper.injective
  have hL' := D.upper.strands
  have hL := D.lower.strands
  obtain ⟨g, P⟩ := D.pair.exists_isPairedStrands hL' hL hε hεq hbb W hι hout
  obtain ⟨μ, R, G, -, B⟩ := P.exists_isPairBand h hφ W D.upper.gap.toIsSlotGap
  have hz := (D.zone θc hθc).2
  have hδ := W.pos
  set xc := a₀ + n₀ * (2 * π) - δ₀ * θc with hxc
  have hu' : γ' (Circle.exp (xc / q)) = F.band F.μ (L (N * n₀) θc, θc) := by
    rw [hxc, D.upper.curve.apply_exp_band hL' W hι n₀ hz.le, he]
  have hu : γ (Circle.exp (xc / q)) = F.band F.μ (L (N * n₀) θc, θc) := by
    rw [hxc, D.lower.curve.apply_exp_band hL W hι n₀ hz.le]
  have hne : ∀ x ∈ uIcc xc (a₀ + i * (2 * π)), x ≠ xc →
      stackedLevel N a₀ δ₀ (angleStrands σ L) x ≠
        stackedLevel N a₀ δ₀ (angleStrands σ L') x := by
    intro x hx hxne e
    set m := windowIndex a₀ x with hm
    set θ := -(x - a₀ - m * (2 * π)) / δ₀ with hθd
    have hlev : L' (N * m) θ = L (N * m) θ := (eq_of_angleStrands_eq W hι e).symm
    obtain ⟨-, hres, hzone⟩ := D.pair.meet _ _ θ hlev
    have hxθ : x = a₀ + m * (2 * π) - δ₀ * θ := by
      rw [hθd, mul_div_cancel₀ _ hδ.ne']
      ring
    rw [hxθ] at hx hxne
    exact hxne (honly m θ hres hzone hlev hx)
  have hmid : ∀ L₁ : ℤ → ℝ → ℝ, angleStrands σ L₁ (N * i) 0 = L₁ (N * i) 0 := fun L₁ => by
    rw [angleStrands_middle (by norm_num), W.angle_zero]
  obtain ⟨E, Φ', Ψ, φ, hreg, hmI, hI, h1⟩ := B.exists_crossingRegion W hι
    (hL.isAngleStrands W hι) (hL'.isAngleStrands W hι) D.upper.curve.isSmoothEmbedding
    D.lower.curve.isSmoothEmbedding D.upper.curve.apply_eq D.lower.curve.apply_eq (xc := xc)
    (by
      rw [hxc, IsAngleStrands.stackedLevel_band hδ W.le_one n₀ (hz.le.trans (by norm_num)),
        IsAngleStrands.stackedLevel_band hδ W.le_one n₀ (hz.le.trans (by norm_num)),
        angleStrands_middle hz.le, angleStrands_middle hz.le, he])
    (D.curves_crosses (hu'.trans hu.symm)) hlen hne (by rw [hmid, hmid]; exact hsign)
  refine ⟨E, Φ', Ψ, φ, hreg, ?_, ?_, h1.trans hu', fun j hj p hp =>
    band_notMem_pairStrip P W hι D.upper.gap hj hp _ _, fun u δ hδ => ?_⟩
  · rw [hmI, hmid]
  · rw [hI, hmid]
  refine B.reachesFrontier_strip hι W hL.pos
    ((hL.isAngleStrands W hι).isSlopeLevel W.pos W.le_one)
    ((hL'.isAngleStrands W hι).isSlopeLevel W.pos W.le_one)
    D.upper.curve.apply_eq D.lower.curve.apply_eq hreg (hδ.imp And.right And.right) fun z hz => ?_
  have hsize : |u.1| + |u.2| ≤ 1 / 4 := by
    rcases hδ with ⟨rfl, -⟩ | ⟨rfl, -⟩
    exacts [D.waves.small', D.waves.small]
  constructor
  · rintro (h' | h') <;> obtain ⟨j, c, rfl⟩ := mem_iUnion.1 h' <;>
      rcases eq_or_ne j F.μ with rfl | hj
    · exact Or.inl ⟨c, by rw [waveFamily_self]⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective c
      rw [waveFamily_exp _ _ hj] at hz
      exact absurd hz (band_notMem_pairStrip P W hι D.upper.gap hj
        ((Isotopy.abs_wave_le u s).trans (hsize.trans (by norm_num))) _ _)
    · exact Or.inr ⟨c, rfl⟩
    · obtain ⟨s, rfl⟩ := Circle.exp_surjective c
      rw [F.core_exp] at hz
      exact absurd hz (band_notMem_pairStrip P W hι D.upper.gap hj (by norm_num) _ _)
  · rintro (⟨c, rfl⟩ | h')
    · exact Or.inl (mem_iUnion.2 ⟨F.μ, c, by rw [waveFamily_self]⟩)
    · exact Or.inr (mem_iUnion.2 ⟨F.μ, h'⟩)

omit [T2Space X] in
/-- **The triangles of a bridge.**  From the first crossing, in the window `n₀`, each passage of
the meridian up to the next period bounds with the two steps the points between them: a triangle
out of the bands of the tunnels up to the height `3 / 4`. -/
theorem IsStepSystem.exists_crossingRegion
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hb : b' < b) (hb' : b < b' + ε) (hh₂ : h₂ ≤ 0)
    (hout : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b' + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    {n₀ : ℤ} (hn₀ : (q : ℤ) ∣ N * n₀ - r) {θ₁ : ℝ} (hθ₁ : θ₁ ∈ Ioo l₁ h₁)
    (he : L' (N * n₀) θ₁ = L (N * n₀) θ₁) {i : ℤ} (hi : i ∈ Ioc n₀ (n₀ + q)) :
    ∃ (E : Set S) (Φ' : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet F.core) (F.core F.μ) γ' γ
        (pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
          (stackedLevel N a₀ δ₀ (angleStrands σ L'))
          (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π))) E Φ' Ψ φ ∧
      Ψ (-Complex.I) = F.band F.μ (L' (N * i) 0, 0) ∧
      Ψ Complex.I = F.band F.μ (L (N * i) 0, 0) ∧
      Ψ (-1) = F.band F.μ (L (N * n₀) θ₁, θ₁) ∧
      (∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → F.band j p ∉
        pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
          (stackedLevel N a₀ δ₀ (angleStrands σ L'))
          (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π))) ∧
      ∀ u δ, (u = v' ∧ δ = γ' ∨ u = v ∧ δ = γ) →
        ReachesFrontier (circleSet (waveFamily F u δ) ∪ circleSet F.core)
          (pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
            (stackedLevel N a₀ δ₀ (angleStrands σ L'))
            (a₀ + n₀ * (2 * π) - δ₀ * θ₁) (a₀ + i * (2 * π))) := by
  obtain ⟨θ₂, ⟨m₂, -⟩, -⟩ := D.pair.existsUnique_second (N * n₀) hn₀
  obtain ⟨hz₁l, hz₁r⟩ := abs_lt.1 (D.zone θ₁ (Or.inl hθ₁)).2
  have hθ₁0 : θ₁ < 0 := by linarith [hθ₁.2, D.zone_le, m₂.1, m₂.2]
  have hδ := D.upper.frame.pos
  have hδ1 := D.upper.frame.le_one
  have hπ := Real.pi_gt_three
  have hin : (i : ℝ) ≤ n₀ + q := by exact_mod_cast hi.2
  have hn : (n₀ : ℝ) + 1 ≤ i := by exact_mod_cast (Int.add_one_le_iff.2 hi.1)
  have hlt : a₀ + n₀ * (2 * π) - δ₀ * θ₁ < a₀ + i * (2 * π) := by nlinarith
  refine D.exists_crossingRegion_of_passage h hφ hε hεq (abs_lt.2 ⟨by linarith, by linarith⟩) hout
    (Or.inl hθ₁) he ?_ (fun m θ hres hz hlev hx => ?_) (mul_pos (sub_pos.2 hlt)
      (sub_pos.2 (D.pair.lt_of_ge D.upper.strands D.lower.strands hb D.zone_le _ hh₂)))
  · rw [abs_of_pos (sub_pos.2 hlt)]
    nlinarith
  rw [uIcc_of_le hlt.le] at hx
  obtain ⟨hθl, hθr⟩ := abs_lt.1 (D.zone θ hz).2
  have hθ0 : θ < 0 := by rcases hz with h' | h' <;> linarith [h'.2, D.zone_le, m₂.1, m₂.2]
  have hmlo : (n₀ : ℝ) < m + 1 := by nlinarith [hx.1]
  have hmhi : (m : ℝ) < i := by nlinarith [hx.2]
  have hmlo' : n₀ < m + 1 := by exact_mod_cast hmlo
  have hmhi' : m < i := by exact_mod_cast hmhi
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ m - n₀ := D.upper.strands.coprime.dvd_of_dvd_mul_left (by
    rw [mul_sub, show N * m - N * n₀ = N * m - r - (N * n₀ - r) by ring]
    exact dvd_sub hres hn₀)
  obtain rfl : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with h' | h' <;> nlinarith [hi.1, hi.2]
  obtain rfl : m = n₀ := by linarith
  have hle : θ ≤ θ₁ := le_of_mul_le_mul_left (by linarith [hx.1]) hδ
  obtain ⟨_, -, huniq⟩ := D.pair.existsUnique_first _ hn₀
  simp only [add_zero] at huniq
  rcases hz with h' | h'
  · rw [huniq θ ⟨h', hlev⟩, ← huniq θ₁ ⟨hθ₁, he⟩]
  · linarith [h'.1, hθ₁.2, D.zone_le]

omit [T2Space X] in
/-- **The triangles of a step under a curve of higher base**, as in the last step of a bridge.
From the second crossing, in the window `n₀`, each passage of the meridian back to the period
before bounds with the two curves a triangle. -/
theorem IsStepSystem.exists_crossingRegion_above
    (D : IsStepSystem T φT (level C ∘ Φ) F a₀ δ₀ σ q N ε b' b η L' L v' v γ' γ 0 r l₁ h₁ l₂ h₂)
    (h : SurfaceCollar oY T φT oX C) (hφ : IsTunnelCharts T.closedTube φT) (hε : 0 < ε)
    (hεq : ε * q ≤ 2 * π) (hb : b < b') (hb' : b' < b + ε) (hh₂ : h₂ ≤ 0)
    (hout : ∀ j, ∃ k : ℤ, |b + slotLevel q ε j - k * (2 * π) - F.s₀| < η ∧
      |b' + slotLevel q ε j - k * (2 * π) - F.s₀| < η)
    {n₀ : ℤ} (hn₀ : (q : ℤ) ∣ N * n₀ - r) {θ₂ : ℝ} (hθ₂ : θ₂ ∈ Ioo l₂ h₂)
    (he : L' (N * n₀) θ₂ = L (N * n₀) θ₂) {i : ℤ} (hi : i ∈ Ioc (n₀ - q) n₀) :
    ∃ (E : Set S) (Φ' : S → ℂ) (Ψ : ℂ → S) (φ : OpenPartialHomeomorph S ℂ),
      IsTranslateRegion (circleSet F.core) (F.core F.μ) γ' γ
        (pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
          (stackedLevel N a₀ δ₀ (angleStrands σ L'))
          (a₀ + n₀ * (2 * π) - δ₀ * θ₂) (a₀ + i * (2 * π))) E Φ' Ψ φ ∧
      Ψ (-Complex.I) = F.band F.μ (L' (N * i) 0, 0) ∧
      Ψ Complex.I = F.band F.μ (L (N * i) 0, 0) ∧
      Ψ (-1) = F.band F.μ (L (N * n₀) θ₂, θ₂) ∧
      (∀ j, j ≠ F.μ → ∀ p : ℝ × ℝ, |p.2| ≤ 3 / 4 → F.band j p ∉
        pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
          (stackedLevel N a₀ δ₀ (angleStrands σ L'))
          (a₀ + n₀ * (2 * π) - δ₀ * θ₂) (a₀ + i * (2 * π))) ∧
      ∀ u δ, (u = v' ∧ δ = γ' ∨ u = v ∧ δ = γ) →
        ReachesFrontier (circleSet (waveFamily F u δ) ∪ circleSet F.core)
          (pairStrip T (level C ∘ Φ) (stackedLevel N a₀ δ₀ (angleStrands σ L))
            (stackedLevel N a₀ δ₀ (angleStrands σ L'))
            (a₀ + n₀ * (2 * π) - δ₀ * θ₂) (a₀ + i * (2 * π))) := by
  obtain ⟨hz₂l, hz₂r⟩ := abs_lt.1 (D.zone θ₂ (Or.inr hθ₂)).2
  have hθ₂0 : θ₂ < 0 := by linarith [hθ₂.2]
  have hδ := D.upper.frame.pos
  have hδ1 := D.upper.frame.le_one
  have hπ := Real.pi_gt_three
  have hin : (i : ℝ) ≤ n₀ := by exact_mod_cast hi.2
  have hn : (n₀ : ℝ) - q + 1 ≤ i := by exact_mod_cast (Int.add_one_le_iff.2 hi.1)
  have hlt : a₀ + i * (2 * π) < a₀ + n₀ * (2 * π) - δ₀ * θ₂ := by nlinarith
  refine D.exists_crossingRegion_of_passage h hφ hε hεq (abs_lt.2 ⟨by linarith, by linarith⟩) hout
    (Or.inr hθ₂) he ?_ (fun m θ hres hz hlev hx => ?_) (mul_pos_of_neg_of_neg (sub_neg.2 hlt)
      (sub_neg.2 (D.pair.symm_zero.lt_of_ge D.lower.strands D.upper.strands hb D.zone_le _ hh₂)))
  · rw [abs_of_neg (sub_neg.2 hlt)]
    nlinarith
  rw [uIcc_of_ge hlt.le] at hx
  obtain ⟨hθl, hθr⟩ := abs_lt.1 (D.zone θ hz).2
  have hθ0 : θ < 0 := by rcases hz with h' | h' <;> linarith [h'.2, D.zone_le, hθ₂.1, hθ₂.2]
  have hmlo : (i : ℝ) < m + 1 := by nlinarith [hx.1]
  have hmhi : (m : ℝ) < n₀ + 1 := by nlinarith [hx.2]
  have hmlo' : i < m + 1 := by exact_mod_cast hmlo
  have hmhi' : m < n₀ + 1 := by exact_mod_cast hmhi
  obtain ⟨c, hc⟩ : (q : ℤ) ∣ m - n₀ := D.upper.strands.coprime.dvd_of_dvd_mul_left (by
    rw [mul_sub, show N * m - N * n₀ = N * m - r - (N * n₀ - r) by ring]
    exact dvd_sub hres hn₀)
  obtain rfl : c = 0 := by
    by_contra hc0
    rcases lt_or_gt_of_ne hc0 with h' | h' <;> nlinarith [hi.1, hi.2]
  obtain rfl : m = n₀ := by linarith
  have hle : θ₂ ≤ θ := le_of_mul_le_mul_left (by linarith [hx.2]) hδ
  obtain ⟨_, -, huniq⟩ := D.pair.existsUnique_second _ hn₀
  simp only [add_zero] at huniq
  rcases hz with h' | h'
  · linarith [h'.2, hθ₂.1, D.zone_le]
  · rw [huniq θ ⟨h', hlev⟩, ← huniq θ₂ ⟨hθ₂, he⟩]

end Bridge

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
