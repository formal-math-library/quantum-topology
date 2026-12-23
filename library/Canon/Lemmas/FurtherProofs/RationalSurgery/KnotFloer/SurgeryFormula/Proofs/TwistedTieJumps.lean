/-
The segments on which a domain of the twisted system finds the passages of its edges.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula.Proofs.TwistedTies

/-!
# Segments across the twisted curves

A domain jumps across the two twisted curves and the meridian by the passages of its edges.  Along
the horizontal segment at the height `-3 / 5` it therefore changes by the windows that the edges
pass.  Along the radius above all slots it changes in the zone of the turns, and for a negative
slope a triangle or a rectangle from a crossing of the turns at a first corner would be negative
at the lower end.  Along the radius of the longitude it changes by the passages of the meridian
alone, which gives its label.

## Main results

* `KnotFloer.SurgeryFormula.IsFractionalSystem.eventually_sub_eq_upward`: the jump at a steep
  strand along a radius.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.passages_eq_zero`: the windows passed.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.neg_of_turn_zone`: the zone of the turns.
* `KnotFloer.SurgeryFormula.IsTwistedSystem.segment_sub_eq`: the label.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Real Manifold3 Manifold3.TunnelFilling FloerAnalysis FloerAnalysis.Surgery
  FurtherProofs.RationalSurgery.FloerAnalysis.Surgery HeegaardFloer

noncomputable section

namespace FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

open _root_.KnotFloer.SurgeryFormula
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace E3 Y] {K : Knot.Link (𝓡 3) Y 1}
  {t : ℕ} {T : Knot.Tube K} {φT : Fin t → E3 → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {ι : S → Y} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ} {q : ℕ} {N : ℤ} {ε b η : ℝ} {L : ℤ → ℝ → ℝ} {γ : Circle → S}

/-- **The jump at a steep strand along a radius**: just below a rising strand in the height a
function exceeds its value just above by its jump across the curve there. -/
theorem IsFractionalSystem.eventually_sub_eq_upward
    (D : IsFractionalSystem T φT ι F a₀ δ₀ σ q N ε b η L γ) {fam : Fin (t + 1) → Circle → S}
    (hfam : CurveFamily.IsCurveFamily fam) (hμ : fam F.μ = γ) {C : Set S} (hC : IsClosed C)
    {f : S → ℤ} (hf : ∀ u ∈ Cᶜ, ∀ v ∈ connectedComponentIn Cᶜ u, f v = f u) {j : ℤ} {θ : ℝ}
    (hθ : |θ| < 3 / 4) (hrise : 0 < deriv (L j) θ) {k : ℤ}
    (hn : HasJump f γ ((a₀ + strandWindow q N j * (2 * π) - δ₀ * θ) / q) k)
    (hloc : ∀ᶠ y in 𝓝 (F.band F.μ (L j θ, θ)), y ∈ C → y ∈ range γ) :
    ∀ᶠ τ in 𝓝[>] 0,
      f (F.band F.μ (L j θ, θ - τ)) - f (F.band F.μ (L j θ, θ + τ)) = k := by
  have hq : (q : ℝ) ≠ 0 := by exact_mod_cast D.strands.pos.ne'
  have hδ := D.frame.pos
  set w : ℝ := strandWindow q N j * (2 * π) with hw
  set y₀ := (a₀ + w - δ₀ * θ) / q with hy₀
  set h : ℝ → ℝ := fun r => (a₀ + w - q * r) / δ₀ with hh
  have h0 : h y₀ = θ := by
    simp only [hh, hy₀]
    field_simp
    ring
  have hd : HasDerivAt h (-(q : ℝ) / δ₀) y₀ := by
    have := (((hasDerivAt_id y₀).const_mul (q : ℝ)).const_sub (a₀ + w)).div_const δ₀
    simpa using this
  have hnear : ∀ᶠ r in 𝓝 y₀, |h r| < 3 / 4 :=
    (hd.continuousAt.abs).preimage_mem_nhds (Iio_mem_nhds (by rw [h0]; exact hθ))
  have hcγ : ∀ᶠ r in 𝓝 y₀, γ (Circle.exp r) = F.band F.μ (L j (h r), h r) := by
    filter_upwards [hnear] with r hr
    rw [← D.apply_strandParam j hr.le, strandParam]
    congr 2
    simp only [hh, hw]
    field_simp
    ring
  have hLd : HasDerivAt (L j) (deriv (L j) θ) θ :=
    ((D.strands.contDiff j).differentiable (by simp) θ).hasDerivAt
  have hγd : HasDerivAt (fun r => (L j (h r), h r))
      (deriv (L j) θ * (-(q : ℝ) / δ₀), -(q : ℝ) / δ₀) y₀ :=
    (hLd.comp_of_eq y₀ hd h0.symm).prodMk hd
  have hband : γ (Circle.exp y₀) = F.band F.μ (L j θ, θ) := by
    rw [hcγ.self_of_nhds, h0]
  -- off the curves beside the point
  have hpath : Continuous fun u : ℝ => F.band F.μ (L j θ, θ - u) :=
    (F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)
  have hoff : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → F.band F.μ (L j θ, θ - u) ∉ C := by
    have hlev : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → F.band F.μ (L j θ, θ - u) ∉ range γ := by
      have hg := D.strands.strictMono θ
      have htend : Tendsto (fun u : ℝ => θ - u) (𝓝 0) (𝓝 θ) :=
        (continuous_const.sub continuous_id).tendsto' 0 θ (by simp)
      have hnear' : ∀ i, Tendsto (fun u => L i (θ - u)) (𝓝 0) (𝓝 (L i θ)) := fun i =>
        ((D.strands.contDiff i).continuous.tendsto θ).comp htend
      have hne : ∀ᶠ u in 𝓝 (0 : ℝ), u ≠ 0 → L j (θ - u) ≠ L j θ := by
        have := eventually_nhdsWithin_iff.1 (hLd.eventually_ne (c := L j θ) hrise.ne')
        filter_upwards [htend.eventually this] with u hu hu0
        exact hu fun e => hu0 (by simpa using e)
      filter_upwards [(hnear' (j - 1)).eventually (Iio_mem_nhds (hg (show j - 1 < j by omega))),
        (hnear' (j + 1)).eventually (Ioi_mem_nhds (hg (show j < j + 1 by omega))), hne,
        (htend.abs).eventually (Iio_mem_nhds hθ)] with u h1 h2 h3 h4 hu hmem
      obtain ⟨i, hi⟩ := (D.curve.band_mem_middle_iff D.strands D.frame D.injective
        (le_of_lt (show |θ - u| < 3 / 4 from h4))).1 hmem
      have hg' := D.strands.strictMono (θ - u)
      have hlt1 : j - 1 < i := hg'.lt_iff_lt.1 (by linarith)
      have hlt2 : i < j + 1 := hg'.lt_iff_lt.1 (by linarith)
      obtain rfl : i = j := by omega
      exact h3 hu hi.symm
    have hC' := (hpath.tendsto' 0 _ (by simp)).eventually hloc
    filter_upwards [hlev, hC'] with u hu hu' hne hmem
    exact hu hne (hu' hmem)
  obtain ⟨τ₀, hτ₀, hball⟩ := Metric.eventually_nhds_iff.1 hoff
  filter_upwards [Ioo_mem_nhdsGT hτ₀] with τ hτ
  have key := Plus.sub_eq_of_hasJump_coords_near (P := F.band F.μ) hC hf (c := γ)
    (by rw [← hμ]; exact hfam.injective _) (by rw [← hμ]; exact hfam.contMDiff _)
    (by rw [← hμ]; exact hfam.velocity_ne_zero _) hn (by rwa [hband]) hγd hcγ
    ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp))
    (by rw [h0]; exact F.band_pos F.μ (L j θ, θ) (hθ.trans (by norm_num)))
      (e := ((0 : ℝ), (-1 : ℝ)))
    (by
      have : 0 < deriv (L j) θ * ((q : ℝ) / δ₀) :=
        mul_pos hrise (div_pos (by exact_mod_cast D.strands.pos) hδ)
      dsimp only
      ring_nf at this ⊢
      linarith)
    hτ.1 ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun u hu hne => by
      simpa [h0, sub_eq_add_neg] using hball (show dist u 0 < τ₀ by
        rw [dist_zero_right, Real.norm_eq_abs]
        exact (abs_le.2 hu).trans_lt hτ.2) hne)
  simpa [h0, sub_eq_add_neg] using key

/-- The floor of a whole number and a part of a unit, divided by a natural number. -/
theorem floor_add_div_natCast (A : ℤ) (q : ℕ) {e : ℝ} :
    (0 ≤ e → e < 1 → ⌊((A : ℝ) + e) / q⌋ = A / q) ∧
      (-1 ≤ e → e < 0 → ⌊((A : ℝ) + e) / q⌋ = (A - 1) / q) := by
  constructor <;> intro h1 h2
  · rw [Int.floor_div_natCast, Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩]
  · rw [Int.floor_div_natCast, Int.floor_eq_iff.2 (show ((A - 1 : ℤ) : ℝ) ≤ A + e ∧ _ from
      ⟨by push_cast; linarith, by push_cast; linarith⟩)]

variable {n : ℤ} {m a : ℕ} {c φ : ℝ} {δ : Circle → S}

namespace IsTwistedSystem

variable (D : IsTwistedSystem T φT ι F a₀ δ₀ σ q n m a ε b c η φ γ δ) {f : S → ℤ}
  (hf : ∀ u ∈ (⋃ i, circleSet (families F φ γ δ i))ᶜ,
    ∀ v ∈ connectedComponentIn (⋃ i, circleSet (families F φ γ δ i))ᶜ u, f v = f u)
  {sγ eγ sδ eδ : ℝ}
  (hjγ : ∀ y, γ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪
    circleSet F.core → HasJump f γ y (crossCount y sγ eγ))
  (hjδ : ∀ y, δ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
    circleSet F.core → HasJump f δ y (crossCount y sδ eδ))

include D

omit [RiemannSurface S] in
/-- Outside the descent a strand of the first curve off the levels is off the other families. -/
theorem first_off {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4) (hθ' : 1 / 2 ≤ |θ|)
    (hlev : ∀ i, b + turnLevel q n ε j θ ∉ F.level F.μ i) :
    F.band F.μ (b + turnLevel q n ε j θ, θ) ∉
        circleSet F.lower ∪ circleSet (fractionalFamily F δ) ∪ circleSet F.core ∧
      ∀ k, k ≠ F.μ → F.band F.μ (b + turnLevel q n ε j θ, θ) ∉
        range (shiftedFamily F φ γ k) := by
  have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
  have h0 : θ ≠ 0 := fun e => by rw [e, abs_zero] at hθ'; linarith
  refine ⟨?_, fun k hk ⟨u, hu⟩ => ?_⟩
  · rintro ((h | h) | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hlev i (((F.isRadial F.μ).mem_iff i (_, θ) hθ1).1 hi)
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      rcases eq_or_ne k F.μ with rfl | hk
      · rw [fractionalFamily_self] at hu
        obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
          D.second.injective hθ.le).1 ⟨u, hu⟩
        obtain ⟨h1, h2⟩ := ((twistLevel_eq_turnLevel_iff D.first.strands.pos D.width_pos D.width_le
          D.neg.ne (by rw [abs_of_neg D.neg]; exact D.neg_lt) j).1 hl.symm).1
        rcases le_abs'.1 hθ' with h | h <;> linarith
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [fractionalFamily_exp δ hk] at hu
        exact hk (F.band_disjoint k F.μ _ _
          ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hθ1 hu)
    · exact F.band_notMem_core (j := F.μ) (p := (_, θ)) hθ1 h0 h
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [shiftedFamily_exp φ γ hk] at hu
    exact hk (F.band_disjoint k F.μ _ _
      (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)) hθ1 hu)

omit [RiemannSurface S] in
/-- Outside the descent a strand of the second curve off the levels is off the other families. -/
theorem second_off {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4) (hθ' : 1 / 2 ≤ |θ|)
    (hlev : ∀ i, twistLevel q n m a ε (b + c) j θ ∉ F.level F.μ i) :
    F.band F.μ (twistLevel q n m a ε (b + c) j θ, θ) ∉
        circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪ circleSet F.core ∧
      ∀ k, k ≠ F.μ → F.band F.μ (twistLevel q n m a ε (b + c) j θ, θ) ∉
        range (fractionalFamily F δ k) := by
  have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
  have h0 : θ ≠ 0 := fun e => by rw [e, abs_zero] at hθ'; linarith
  refine ⟨?_, fun k hk ⟨u, hu⟩ => ?_⟩
  · rintro ((h | h) | h)
    · obtain ⟨i, hi⟩ := mem_iUnion.1 h
      exact hlev i (((F.isRadial F.μ).mem_iff i (_, θ) hθ1).1 hi)
    · obtain ⟨k, u, hu⟩ := mem_iUnion.1 h
      rcases eq_or_ne k F.μ with rfl | hk
      · rw [shiftedFamily_self] at hu
        obtain ⟨l, hl⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
          D.first.injective hθ.le).1 ⟨u, hu⟩
        obtain ⟨h1, h2⟩ := ((twistLevel_eq_turnLevel_iff D.first.strands.pos D.width_pos D.width_le
          D.neg.ne (by rw [abs_of_neg D.neg]; exact D.neg_lt) l).1 hl).1
        rcases le_abs'.1 hθ' with h | h <;> linarith
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
        rw [shiftedFamily_exp φ γ hk] at hu
        exact hk (F.band_disjoint k F.μ _ _
          (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)) hθ1 hu)
    · exact F.band_notMem_core (j := F.μ) (p := (_, θ)) hθ1 h0 h
  · obtain ⟨s, rfl⟩ := Circle.exp_surjective u
    rw [fractionalFamily_exp δ hk] at hu
    exact hk (F.band_disjoint k F.μ _ _
      ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hθ1 hu)

/-- The families are closed. -/
theorem isClosed_families : IsClosed (⋃ i, circleSet (families F φ γ δ i)) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun k =>
    (isCompact_range ((D.isCurveFamily i).continuous k)).isClosed

/-- Near a point of one member of a family off everything else only that member is met. -/
theorem eventually_mem_range {i : Fin 4} {y : S}
    (h1 : ∀ i', i' ≠ i → y ∉ circleSet (families F φ γ δ i'))
    (h2 : ∀ k, k ≠ F.μ → y ∉ range (families F φ γ δ i k)) :
    ∀ᶠ z in 𝓝 y, z ∈ (⋃ i', circleSet (families F φ γ δ i')) →
      z ∈ range (families F φ γ δ i F.μ) := by
  have h : ∀ᶠ z in 𝓝 y, ∀ i' k, (i' ≠ i ∨ k ≠ F.μ) → z ∉ range (families F φ γ δ i' k) := by
    refine eventually_all.2 fun i' => eventually_all.2 fun k => ?_
    by_cases hik : i' ≠ i ∨ k ≠ F.μ
    · have hy : y ∉ range (families F φ γ δ i' k) := by
        rcases eq_or_ne i' i with rfl | hi
        · exact h2 k (hik.resolve_left fun h => h rfl)
        · exact fun hm => h1 i' hi (mem_iUnion.2 ⟨k, hm⟩)
      filter_upwards [(isCompact_range ((D.isCurveFamily i').continuous k)).isClosed.isOpen_compl
        |>.mem_nhds hy] with z hz _
      exact hz
    · exact Eventually.of_forall fun z h => absurd h hik
  filter_upwards [h] with z hz hzC
  obtain ⟨i', hi'⟩ := mem_iUnion.1 hzC
  obtain ⟨k, hk⟩ := mem_iUnion.1 hi'
  by_cases hik : i' ≠ i ∨ k ≠ F.μ
  · exact absurd hk (hz i' k hik)
  · push Not at hik
    rwa [hik.1, hik.2] at hk

include hjγ

/-- The jump at a strand of the first curve outside the descent. -/
theorem first_jump {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4) (hθ' : 1 / 2 ≤ |θ|)
    (hlev : ∀ i, b + turnLevel q n ε j θ ∉ F.level F.μ i) :
    HasJump f γ ((a₀ + strandWindow q n j * (2 * π) - δ₀ * θ) / q)
        (crossCount ((a₀ + strandWindow q n j * (2 * π) - δ₀ * θ) / q) sγ eγ) ∧
      ∀ᶠ y in 𝓝 (F.band F.μ (b + turnLevel q n ε j θ, θ)),
        y ∈ (⋃ i, circleSet (families F φ γ δ i)) → y ∈ range γ := by
  obtain ⟨h1, h2⟩ := D.first_off hθ hθ' hlev
  have hpt := D.first.apply_strandParam j hθ.le
  refine ⟨hjγ _ ?_, ?_⟩
  · rw [show Circle.exp ((a₀ + strandWindow q n j * (2 * π) - δ₀ * θ) / q) =
      strandParam a₀ δ₀ q n j θ from rfl, hpt]
    exact h1
  have key := D.eventually_mem_range (i := 1) (y := F.band F.μ (b + turnLevel q n ε j θ, θ))
    (fun i' hi' => ?_) h2
  · simpa only [families, Matrix.cons_val_one, Matrix.cons_val_zero, shiftedFamily_self] using key
  · fin_cases i'
    exacts [fun h => h1 (Or.inl (Or.inl h)), absurd rfl hi', fun h => h1 (Or.inl (Or.inr h)),
      fun h => h1 (Or.inr h)]

omit hjγ

include hjδ

/-- The jump at a strand of the second curve outside the descent. -/
theorem second_jump {j : ℤ} {θ : ℝ} (hθ : |θ| < 3 / 4) (hθ' : 1 / 2 ≤ |θ|)
    (hlev : ∀ i, twistLevel q n m a ε (b + c) j θ ∉ F.level F.μ i) :
    HasJump f δ ((a₀ + strandWindow q (n + q * m) j * (2 * π) - δ₀ * θ) / q)
        (crossCount ((a₀ + strandWindow q (n + q * m) j * (2 * π) - δ₀ * θ) / q) sδ eδ) ∧
      ∀ᶠ y in 𝓝 (F.band F.μ (twistLevel q n m a ε (b + c) j θ, θ)),
        y ∈ (⋃ i, circleSet (families F φ γ δ i)) → y ∈ range δ := by
  obtain ⟨h1, h2⟩ := D.second_off hθ hθ' hlev
  have hpt := D.second.apply_strandParam j hθ.le
  refine ⟨hjδ _ ?_, ?_⟩
  · rw [show Circle.exp ((a₀ + strandWindow q (n + q * m) j * (2 * π) - δ₀ * θ) / q) =
      strandParam a₀ δ₀ q (n + q * m) j θ from rfl, hpt]
    exact h1
  have key := D.eventually_mem_range (i := 2)
    (y := F.band F.μ (twistLevel q n m a ε (b + c) j θ, θ)) (fun i' hi' => ?_) h2
  · simpa only [families, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      fractionalFamily_self] using key
  · fin_cases i'
    exacts [fun h => h1 (Or.inl (Or.inl h)), fun h => h1 (Or.inl (Or.inr h)), absurd rfl hi',
      fun h => h1 (Or.inr h)]

include hf hjγ

/-- **The windows passed**: if the domain has one value at the two ends of the horizontal
segment, the edges on the two curves pass no windows in sum. -/
theorem passages_eq_zero {top : ℝ} (h1 : b + ε * q ≤ top) (h2 : top < F.s₀ + η)
    (h3 : top < F.s₀ + π)
    (hend : f (F.band F.μ (F.s₀, -(3 / 5))) = f (F.band F.μ (top, -(3 / 5)))) :
    crossCount (a₀ + δ₀ * (3 / 5)) (q * sγ) (q * eγ) +
      crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0 := by
  have hq := D.first.strands.pos
  have hθ : |(-(3 / 5) : ℝ)| < 3 / 4 := by norm_num
  have hθ' : (1 / 2 : ℝ) ≤ |(-(3 / 5) : ℝ)| := by norm_num
  have hslot : ∀ r : Fin q, slotLevel q ε ((r : ℕ) : ℤ) = ε * (r : ℕ) := fun r => by
    rw [slotLevel, Int.ediv_eq_zero_of_lt (by omega) (by exact_mod_cast r.2),
      Int.emod_eq_of_lt (by omega) (by exact_mod_cast r.2)]
    simp
  have hL1 : ∀ r : Fin q, b + turnLevel q n ε ((r : ℕ) : ℤ) (-(3 / 5)) = b + ε * (r : ℕ) :=
    fun r => by rw [turnLevel_of_le (by norm_num), hslot]
  have hL2 : ∀ r : Fin q,
      twistLevel q n m a ε (b + c) ((r : ℕ) : ℤ) (-(3 / 5)) = b + c + ε * (r : ℕ) := fun r => by
    rw [twistLevel, turnLevel_of_le (by norm_num), twistDescent_of_le (by norm_num), sub_zero,
      hslot]
  have key := D.horizontal_sum hf h1 h2 h3 (fun r => ?_) (fun r => ?_)
    (Jγ := fun r : Fin q => crossCount
      ((a₀ + strandWindow q n ((r : ℕ) : ℤ) * (2 * π) - δ₀ * (-(3 / 5))) / q) sγ eγ)
    (Jδ := fun r : Fin q => crossCount
      ((a₀ + strandWindow q (n + q * m) ((r : ℕ) : ℤ) * (2 * π) - δ₀ * (-(3 / 5))) / q) sδ eδ)
  · rw [← hend, sub_self, Finset.sum_congr rfl fun r _ => by
      rw [show a₀ + strandWindow q n ((r : ℕ) : ℤ) * (2 * π) - δ₀ * (-(3 / 5)) =
        a₀ + δ₀ * (3 / 5) + strandWindow q n ((r : ℕ) : ℤ) * (2 * π) by ring],
      sum_crossCount_windows hq D.first.strands.coprime, Finset.sum_congr rfl fun r _ => by
      rw [show a₀ + strandWindow q (n + q * m) ((r : ℕ) : ℤ) * (2 * π) - δ₀ * (-(3 / 5)) =
        a₀ + δ₀ * (3 / 5) + strandWindow q (n + q * m) ((r : ℕ) : ℤ) * (2 * π) by ring],
      sum_crossCount_windows hq D.second.strands.coprime] at key
    exact key.symm
  · have hlev : ∀ i, b + turnLevel q n ε ((r : ℕ) : ℤ) (-(3 / 5)) ∉ F.level F.μ i := fun i => by
      rw [turnLevel_of_le (by norm_num)]
      exact D.slot_notMem_level _ i
    obtain ⟨hn, hloc⟩ := D.first_jump hjγ hθ hθ' hlev
    have := D.first.eventually_sub_eq D.isCurveFamily_first (shiftedFamily_self φ γ)
      D.isClosed_families hf hθ hn hloc
    simpa only [hL1] using this
  · have hlev : ∀ i, twistLevel q n m a ε (b + c) ((r : ℕ) : ℤ) (-(3 / 5)) ∉ F.level F.μ i :=
      fun i h => D.level_ne_slot h (d := c) ⟨le_rfl, D.neg.le⟩ ((r : ℕ) : ℤ) 0 (by
        rw [hL2, hslot]
        push_cast
        ring)
    obtain ⟨hn, hloc⟩ := D.second_jump hjδ hθ hθ' hlev
    have := D.second.eventually_sub_eq
      (D.second.curve.isCurveFamily D.second.strands D.second.frame D.second.injective
        D.second.gap D.second.slots) (fractionalFamily_self δ) D.isClosed_families hf hθ hn hloc
    simpa only [hL2] using this

omit [RiemannSurface S] hf hjγ hjδ in
/-- The strands of the turns at a radius just below the period. -/
theorem turn_zone_iff (hn0 : n < 0) {d x : ℝ}
    (hlo : ε * q - 2 * π ≤ x - (b + d)) (hhi : x - (b + d) < 0) :
    (∀ j, j ∈ Finset.Ico n 0 → ∃ θ, θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) ∧
        b + d + turnLevel q n ε j θ = x ∧ 0 < deriv (turnLevel q n ε j) θ) ∧
      (∀ j θ, b + d + turnLevel q n ε j θ = x → j ∈ Finset.Ico n 0 ∧ θ ∈ Ioo (5 / 8 : ℝ) (3 / 4)) ∧
      (∀ j θ θ', b + d + turnLevel q n ε j θ = x → b + d + turnLevel q n ε j θ' = x → θ = θ') := by
  have hs := fun j => D.slot_lt_iff hlo hhi j
  have hout : ∀ j θ, b + d + turnLevel q n ε j θ = x →
      j ∈ Finset.Ico n 0 ∧ θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) := by
    intro j θ h
    have hne : ∀ l, x ≠ b + d + slotLevel q ε l := fun l e => by
      rcases lt_or_ge l 0 with hl | hl
      · have := (hs l).1.2 hl
        linarith
      · have := (hs l).2.2 hl
        linarith
    have hu := mem_uIoo_of_turnLevel_eq h (hne j) (hne (j - n))
    simp only [uIoo, mem_Ioo, inf_lt_iff, lt_sup_iff, (hs _).1, (hs _).2] at hu
    refine ⟨Finset.mem_Ico.2 (by omega), ?_, ?_⟩
    · by_contra! hle
      rw [turnLevel_of_le hle] at h
      exact hne j h.symm
    · by_contra! hle
      rw [turnLevel_of_ge hle] at h
      exact hne (j - n) h.symm
  refine ⟨fun j hj => ?_, hout, fun j θ θ' h h' => ?_⟩
  · rw [Finset.mem_Ico] at hj
    have h1 := (hs j).1.2 hj.2
    have h2 := (hs (j - n)).2.2 (by omega)
    obtain ⟨θ, ⟨hθ, he⟩, -⟩ := existsUnique_turnLevel (q := q) (n := n) (ε := ε) (b := b + d)
      (x := x) (j := j) (by rw [uIoo_of_lt (h1.trans h2)]; exact ⟨h1, h2⟩)
    refine ⟨θ, hθ, he, ?_⟩
    have hd : HasDerivAt (turnLevel q n ε j)
        (-((slotLevel q ε j - slotLevel q ε (j - n)) * deriv (smoothStep (5 / 8) (3 / 4)) θ)) θ :=
      (((contDiff_smoothStep _ _).differentiable (by simp) θ).hasDerivAt.const_mul _).const_sub _
    rw [hd.deriv, neg_pos]
    exact mul_neg_of_neg_of_pos (by linarith) (Real.deriv_smoothStep_pos hθ.1 hθ.2)
  · obtain ⟨hj, hθ⟩ := hout j θ h
    obtain ⟨-, hθ'⟩ := hout j θ' h'
    rw [Finset.mem_Ico] at hj
    have h1 := (hs j).1.2 hj.2
    have h2 := (hs (j - n)).2.2 (by omega)
    exact (existsUnique_turnLevel (q := q) (n := n) (ε := ε) (b := b + d)
      (x := x) (j := j) (by rw [uIoo_of_lt (h1.trans h2)]; exact ⟨h1, h2⟩)).unique
      ⟨hθ, h⟩ ⟨hθ', h'⟩

omit [RiemannSurface S] hf hjγ hjδ in
/-- **The passages of one strand of the turns** and of its translate on the second curve together:
none forwards, and one backwards on the strand of the end of the edge before that end. -/
theorem turn_passages {i J W l Wt lt Wu lu W' : ℤ} {θc θv θx : ℝ}
    (hθc : θc ∈ Ioo (1 / 4 : ℝ) (1 / 2)) (hθv : θv ∈ Ioc (-(3 / 5) : ℝ) (5 / 8))
    (hθx : θx ∈ Ioo (5 / 8 : ℝ) (3 / 4)) (ej : J = n * W + l * q)
    (ey : (q : ℝ) * eγ = a₀ + W * (2 * π) - δ₀ * θx) (et : i = n * Wt + lt * q)
    (eyt : (q : ℝ) * sγ = a₀ + Wt * (2 * π) - δ₀ * θc) (eu : i + m * q = (n + q * m) * Wu + lu * q)
    (eyu : (q : ℝ) * eδ = a₀ + Wu * (2 * π) - δ₀ * θc)
    (eyv : (q : ℝ) * sδ = a₀ + W' * (2 * π) - δ₀ * θv) (hpass : W - Wt + Wu - W' = 0) (j : ℤ)
    {θ₁ θ₂ : ℝ} (h1 : θ₁ ∈ Ioo (5 / 8 : ℝ) (3 / 4)) (h2 : θ₂ ∈ Ioo (5 / 8 : ℝ) (3 / 4)) :
    let Jγ := crossCount ((a₀ + strandWindow q n j * (2 * π) - δ₀ * θ₁) / q) sγ eγ
    let Jδ := crossCount
      ((a₀ + strandWindow q (n + q * m) (j + m * q) * (2 * π) - δ₀ * θ₂) / q) sδ eδ
    Jγ + Jδ ≤ 0 ∧ (j = J → θ₁ < θx → Jγ + Jδ < 0) := by
  intro Jγ Jδ
  have hq := D.first.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hπ := Real.pi_gt_three
  have hδp := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have hsmall : ∀ {θ θ' : ℝ}, θ ≤ θ' → θ' - θ < 2 → 0 ≤ δ₀ * (θ' - θ) / (2 * π) ∧
      δ₀ * (θ' - θ) / (2 * π) < 1 := fun h h' =>
    ⟨div_nonneg (mul_nonneg hδp.le (sub_nonneg.2 h)) Real.two_pi_pos.le,
      (div_lt_one Real.two_pi_pos).2 (by nlinarith)⟩
  have hfloor : ∀ (V w : ℤ) (θ θ' y : ℝ), (q : ℝ) * y = a₀ + V * (2 * π) - δ₀ * θ →
      ⌊(y - (a₀ + w * (2 * π) - δ₀ * θ') / q) / (2 * π)⌋ =
        ⌊(((V - w : ℤ) : ℝ) + δ₀ * (θ' - θ) / (2 * π)) / q⌋ := fun V w θ θ' y hy => by
    congr 1
    push_cast
    field_simp
    linarith
  obtain ⟨u, hu⟩ : (q : ℤ) ∣ Wu - Wt :=
    D.first.strands.coprime.dvd_of_dvd_mul_left
      (show (q : ℤ) ∣ n * (Wu - Wt) from ⟨lt - lu + m - m * Wu, by linear_combination et - eu⟩)
  set w := strandWindow q n j with hw
  set w' := strandWindow q (n + q * m) (j + m * q) with hw'
  have hwj := strandWindow_spec D.first.strands.coprime j
  have hwj' := strandWindow_spec D.second.strands.coprime (j + m * q)
  rw [← hw] at hwj
  rw [← hw'] at hwj'
  obtain ⟨p, hp⟩ : (q : ℤ) ∣ w' - w := D.first.strands.coprime.dvd_of_dvd_mul_left
    (show (q : ℤ) ∣ n * (w' - w) from ⟨strandTurns q n j + m -
      strandTurns q (n + q * m) (j + m * q) - m * w', by linear_combination hwj' - hwj⟩)
  obtain ⟨s1, s2⟩ := hsmall (θ := θc) (θ' := θ₁) (by linarith [hθc.2, h1.1])
    (by linarith [hθc.1, h1.2])
  obtain ⟨s3, s4⟩ := hsmall (θ := θc) (θ' := θ₂) (by linarith [hθc.2, h2.1])
    (by linarith [hθc.1, h2.2])
  obtain ⟨s5, s6⟩ := hsmall (θ := θv) (θ' := θ₂) (by linarith [hθv.2, h2.1])
    (by linarith [hθv.1, h2.2])
  have hcγ : Jγ = ⌊(((W - w : ℤ) : ℝ) + δ₀ * (θ₁ - θx) / (2 * π)) / q⌋ - (Wt - w) / q := by
    simp only [Jγ, crossCount]
    rw [hfloor W w θx θ₁ eγ ey, hfloor Wt w θc θ₁ sγ eyt,
      (floor_add_div_natCast _ q).1 s1 s2]
  have hcδ : Jδ = (Wt - w) / q - (W - w) / q := by
    simp only [Jδ, crossCount]
    rw [hfloor W' w' θv θ₂ sδ eyv, hfloor Wu w' θc θ₂ eδ eyu,
      (floor_add_div_natCast _ q).1 s3 s4, (floor_add_div_natCast _ q).1 s5 s6,
      show Wu - w' = Wt - w + (u - p) * q by linear_combination hu - hp,
      show W' - w' = W - w + (u - p) * q by linear_combination -hpass + hu - hp,
      Int.add_mul_ediv_right _ _ hqz.ne', Int.add_mul_ediv_right _ _ hqz.ne']
    ring
  have hlow : θ₁ < θx →
      ⌊(((W - w : ℤ) : ℝ) + δ₀ * (θ₁ - θx) / (2 * π)) / q⌋ = (W - w - 1) / q := fun h =>
    (floor_add_div_natCast _ q).2 (by
      rw [show θ₁ - θx = -(θx - θ₁) by ring, mul_neg, neg_div]
      linarith [(hsmall h.le (by linarith [hθx.2, h1.1])).2])
      (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hδp (by linarith)) Real.two_pi_pos)
  constructor
  · rcases le_or_gt θx θ₁ with h | h
    · have hb := hsmall h (by linarith [hθx.1, h1.2])
      rw [hcγ, hcδ, (floor_add_div_natCast _ q).1 hb.1 hb.2]
      linarith
    · rw [hcγ, hcδ, hlow h]
      have := Int.ediv_le_ediv hqz (show W - w - 1 ≤ W - w by omega)
      linarith
  · intro hjz h
    obtain ⟨v, hv⟩ : (q : ℤ) ∣ W - w := D.first.strands.coprime.dvd_of_dvd_mul_left
      (show (q : ℤ) ∣ n * (W - w) from ⟨strandTurns q n j - l, by
        linear_combination -hjz - hwj - ej⟩)
    rw [hcγ, hcδ, hlow h, hv, Int.mul_ediv_cancel_left _ hqz.ne']
    have : ((q : ℤ) * v - 1) / q < v := Int.ediv_lt_of_lt_mul hqz (by linarith)
    linarith

/-- **The zone of the turns for a negative slope**: an edge on the first curve to a crossing of
the turns from a corner on the left of it, with an edge on the second curve between points on the
left of it that together pass no windows, makes the domain negative below the zone. -/
theorem neg_of_turn_zone (hn0 : n < 0) {top : ℝ} (h1 : b + ε * q < top) (h2 : top < F.s₀ + η)
    (h3 : top < F.s₀ + π) {i j' : ℤ} {θc θv : ℝ} (hθc : θc ∈ Ioo (1 / 4 : ℝ) (1 / 2))
    (hθv : θv ∈ Ioc (-(3 / 5) : ℝ) (5 / 8)) {z : Circle × ℤ × ℝ}
    (hz : ∃ i, coreLevel F.s₀ z.1 ∈ F.level F.μ i)
    (hzl : b + turnLevel q n ε z.2.1 z.2.2 = coreLevel F.s₀ z.1)
    (hsγ : Circle.exp sγ = strandParam a₀ δ₀ q n i θc)
    (heγ : Circle.exp eγ = strandParam a₀ δ₀ q n z.2.1 z.2.2)
    (hsδ : Circle.exp sδ = strandParam a₀ δ₀ q (n + q * m) j' θv)
    (heδ : Circle.exp eδ = strandParam a₀ δ₀ q (n + q * m) (i + m * q) θc)
    (hpass : crossCount (a₀ + δ₀ * (3 / 5)) (q * sγ) (q * eγ) +
      crossCount (a₀ + δ₀ * (3 / 5)) (q * sδ) (q * eδ) = 0)
    (htop : f (F.band F.μ (top, 3 / 4)) = 0) : f (F.band F.μ (top, 5 / 8)) < 0 := by
  classical
  have hq := D.first.strands.pos
  have hqz : (0 : ℤ) < q := by exact_mod_cast hq
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hπ := Real.pi_gt_three
  have hδp := D.first.frame.pos
  have hδ1 := D.first.frame.le_one
  have hηp := D.first.gap.pos
  have hεq : 0 ≤ ε * q := mul_nonneg D.width_pos.le (Nat.cast_nonneg q)
  obtain ⟨hzθ, hzu⟩ := D.first_crossing_mem hz hzl
  obtain ⟨W, l, ej, ey, fe⟩ :=
    D.first.exists_strand_window (by linarith [hzθ.1]) hzθ.2.le heγ
  obtain ⟨Wt, lt, et, eyt, ft⟩ :=
    D.first.exists_strand_window (by linarith [hθc.1]) (by linarith [hθc.2]) hsγ
  obtain ⟨W', l', ev, eyv, fv⟩ :=
    D.second.exists_strand_window hθv.1 (by linarith [hθv.2]) hsδ
  obtain ⟨Wu, lu, eu, eyu, fu⟩ :=
    D.second.exists_strand_window (by linarith [hθc.1]) (by linarith [hθc.2]) heδ
  simp only [crossCount] at hpass
  rw [fe, ft, fv, fu] at hpass
  set x := top - 2 * π with hx
  have hlev : ∀ i, x ∉ F.level F.μ i := fun i h => by
    have := D.first.gap.level i x h (-2)
    rw [hx] at this
    push_cast at this
    rw [show top - 2 * π - (F.s₀ + -2 * π) = top - F.s₀ by ring,
      abs_of_nonneg (by linarith [D.radius_lt, D.neg])] at this
    linarith
  have hzone : ∀ {d : ℝ}, d ∈ Icc c 0 → ε * q - 2 * π ≤ x - (b + d) ∧ x - (b + d) < 0 := fun hd =>
    ⟨by linarith [hd.2], by linarith [hd.1, D.radius_lt]⟩
  have hd0 : (0 : ℝ) ∈ Icc c 0 := ⟨D.neg.le, le_rfl⟩
  have hdc : c ∈ Icc c 0 := ⟨le_rfl, D.neg.le⟩
  obtain ⟨hexγ, houtγ, huγ⟩ := D.turn_zone_iff hn0 (d := 0) (hzone hd0).1 (hzone hd0).2
  obtain ⟨hexδ, houtδ, huδ⟩ := D.turn_zone_iff hn0 (d := c) (hzone hdc).1 (hzone hdc).2
  choose! Θγ hΘγ hLγ hdγ using hexγ
  choose! Θδ hΘδ hLδ hdδ using hexδ
  simp only [add_zero] at hLγ houtγ huγ
  have hLδ' : ∀ j ∈ Finset.Ico n 0, twistLevel q n m a ε (b + c) (j + m * q) (Θδ j) = x :=
    fun j hj => by
      rw [twistLevel_of_ge hq (by linarith [(hΘδ j hj).1]), add_sub_cancel_right]
      exact hLδ j hj
  -- the jumps of the segment
  set Jγ : ℤ → ℤ := fun j => crossCount ((a₀ + strandWindow q n j * (2 * π) - δ₀ * Θγ j) / q) sγ eγ
    with hJγ
  set Jδ : ℤ → ℤ := fun j => crossCount
    ((a₀ + strandWindow q (n + q * m) (j + m * q) * (2 * π) - δ₀ * Θδ j) / q) sδ eδ with hJδ
  have habs : ∀ {θ : ℝ}, θ ∈ Ioo (5 / 8 : ℝ) (3 / 4) → |θ| < 3 / 4 ∧ 1 / 2 ≤ |θ| := fun hθ =>
    ⟨abs_lt.2 ⟨by linarith [hθ.1], hθ.2⟩, le_abs.2 (Or.inl (by linarith [hθ.1]))⟩
  have hjumpγ : ∀ j ∈ Finset.Ico n 0, ∀ᶠ τ in 𝓝[>] 0,
      f (F.band F.μ (x, Θγ j + τ)) - f (F.band F.μ (x, Θγ j - τ)) = -Jγ j := fun j hj => by
    obtain ⟨ha1, ha2⟩ := habs (hΘγ j hj)
    obtain ⟨hn', hloc⟩ := D.first_jump hjγ (j := j) ha1 ha2 (by rw [hLγ j hj]; exact hlev)
    have hd : 0 < deriv (fun θ => b + turnLevel q n ε j θ) (Θγ j) := by
      rw [deriv_const_add]
      exact hdγ j hj
    filter_upwards [D.first.eventually_sub_eq_upward D.isCurveFamily_first (shiftedFamily_self φ γ)
      D.isClosed_families hf ha1 hd hn' hloc] with τ hτ
    rw [hLγ j hj] at hτ
    simp only [hJγ]
    linarith
  have hjumpδ : ∀ j ∈ Finset.Ico n 0, ∀ᶠ τ in 𝓝[>] 0,
      f (F.band F.μ (x, Θδ j + τ)) - f (F.band F.μ (x, Θδ j - τ)) = -Jδ j := fun j hj => by
    obtain ⟨ha1, ha2⟩ := habs (hΘδ j hj)
    obtain ⟨hn', hloc⟩ := D.second_jump hjδ (j := j + m * q) ha1 ha2
      (by rw [hLδ' j hj]; exact hlev)
    have hd : 0 < deriv (twistLevel q n m a ε (b + c) (j + m * q)) (Θδ j) := by
      have he : twistLevel q n m a ε (b + c) (j + m * q) =ᶠ[𝓝 (Θδ j)]
          fun θ => b + c + turnLevel q n ε j θ := by
        filter_upwards [Ioi_mem_nhds (show (1 / 2 : ℝ) < Θδ j by linarith [(hΘδ j hj).1])] with θ hθ
        rw [twistLevel_of_ge hq (le_of_lt hθ), add_sub_cancel_right]
      rw [he.deriv_eq, deriv_const_add]
      exact hdδ j hj
    filter_upwards [D.second.eventually_sub_eq_upward
      (D.second.curve.isCurveFamily D.second.strands D.second.frame D.second.injective
        D.second.gap D.second.slots) (fractionalFamily_self δ) D.isClosed_families hf ha1 hd
      hn' hloc] with τ hτ
    rw [hLδ' j hj] at hτ
    simp only [hJδ]
    linarith
  set e : ↥(Finset.Ico n 0) ⊕ ↥(Finset.Ico n 0) → ℝ :=
    Sum.elim (fun j => Θγ j) fun j => Θδ j with he
  have hinj : Injective e := by
    have hdiff : ∀ j ∈ Finset.Ico n 0, ∀ j' ∈ Finset.Ico n 0, Θγ j ≠ Θδ j' :=
      fun j hj j' hj' h => by
      have h4 := hLγ j hj
      have h5 := hLδ j' hj'
      rw [← h] at h5
      exact turnLevel_add_ne (n := n) hq D.width_pos D.width_le D.neg.ne
        (by rw [abs_of_neg D.neg]; exact D.neg_lt) j j' (Θγ j) (by linarith)
    rintro (⟨j, hj⟩ | ⟨j, hj⟩) (⟨j', hj'⟩ | ⟨j', hj'⟩) h <;>
      simp only [he, Sum.elim_inl, Sum.elim_inr] at h
    · have h4 := hLγ j hj
      have h5 := hLγ j' hj'
      rw [← h] at h5
      obtain rfl := (D.first.strands.strictMono (Θγ j)).injective (h4.trans h5.symm)
      rfl
    · exact absurd h (hdiff j hj j' hj')
    · exact absurd h.symm (hdiff j' hj' j hj)
    · have h4 := hLδ j hj
      have h5 := hLδ j' hj'
      rw [← h] at h5
      obtain rfl : j = j' := (D.first.strands.strictMono (Θδ j)).injective
        (show b + turnLevel q n ε j (Θδ j) = b + turnLevel q n ε j' (Θδ j) by linarith)
      rfl
  have hval : ∀ z, e z ∈ Ioo (5 / 8 : ℝ) (3 / 4) := by
    rintro (⟨j, hj⟩ | ⟨j, hj⟩)
    exacts [hΘγ j hj, hΘδ j hj]
  set J : ℝ → ℤ := Function.extend e (Sum.elim (fun j => -Jγ j) fun j => -Jδ j) 0 with hJ
  have key := sub_eq_sum_jumps (f := fun θ => f (F.band F.μ (x, θ))) (J := J)
    (Finset.univ.image e) (A := 5 / 8) (B := 3 / 4) (by norm_num)
    (by simp only [Finset.mem_image, Finset.mem_univ, true_and]; rintro _ ⟨z, rfl⟩; exact hval z)
    (fun u v hu huv hv hne => ?_)
    (by
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      rintro _ ⟨⟨j, hj⟩ | ⟨j, hj⟩, rfl⟩ <;> rw [hJ, hinj.extend_apply]
      exacts [hjumpγ j hj, hjumpδ j hj])
  swap
  · refine (Plus.eq_of_isPreconnected hf ((isPreconnected_Icc (a := u) (b := v)).image
      (fun θ => F.band F.μ (x, θ)) (((F.isBand F.μ).contMDiff.continuous.comp
        (by fun_prop)).continuousOn)) ?_ ⟨u, left_mem_Icc.2 huv, rfl⟩
      ⟨v, right_mem_Icc.2 huv, rfl⟩).symm
    rintro _ ⟨θ, hθ, rfl⟩ hC
    have h58 : 5 / 8 ≤ θ := hu.trans hθ.1
    have h34 : θ ≤ 3 / 4 := hθ.2.trans hv
    have hθa : |θ| ≤ 3 / 4 := abs_le.2 ⟨by linarith, h34⟩
    have hθ1 : |θ| < 1 := hθa.trans_lt (by norm_num)
    obtain ⟨o, ho⟩ := mem_iUnion.1 hC
    obtain ⟨k, w, hw⟩ := mem_iUnion.1 ho
    fin_cases o <;> simp only [families, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at hw
    · exact hlev k (((F.isRadial F.μ).mem_iff k (x, θ) hθ1).1 ⟨w, hw⟩)
    · rcases eq_or_ne k F.μ with rfl | hk
      · rw [shiftedFamily_self] at hw
        obtain ⟨j, hj⟩ := (D.first.curve.band_mem_middle_iff D.first.strands D.first.frame
          D.first.injective hθa).1 ⟨w, hw⟩
        obtain ⟨hjm, -⟩ := houtγ j θ hj.symm
        exact hne (e (.inl ⟨j, hjm⟩)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (by simpa [he, huγ j θ (Θγ j) hj.symm (hLγ j hjm)] using hθ)
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective w
        rw [shiftedFamily_exp φ γ hk] at hw
        exact hk (F.band_disjoint k F.μ _ _
          (((shiftHeight_spec φ).2.2 s).trans_lt (by norm_num)) hθ1 hw)
    · rcases eq_or_ne k F.μ with rfl | hk
      · rw [fractionalFamily_self] at hw
        obtain ⟨l, hl⟩ := (D.second.curve.band_mem_middle_iff D.second.strands D.second.frame
          D.second.injective hθa).1 ⟨w, hw⟩
        rw [twistLevel_of_ge hq (by linarith)] at hl
        obtain ⟨hjm, -⟩ := houtδ (l - m * q) θ hl.symm
        exact hne (e (.inr ⟨_, hjm⟩)) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          (by simpa [he, huδ _ θ (Θδ (l - m * q)) hl.symm (hLδ _ hjm)] using hθ)
      · obtain ⟨s, rfl⟩ := Circle.exp_surjective w
        rw [fractionalFamily_exp δ hk] at hw
        exact hk (F.band_disjoint k F.μ _ _
          ((translateHeight_spec.2.2 s).trans_lt (by norm_num)) hθ1 hw)
    · exact F.band_notMem_core (j := F.μ) (p := (x, θ)) hθ1 (show θ ≠ 0 by linarith)
        (mem_iUnion.2 ⟨k, w, hw⟩)
  rw [Finset.sum_image fun _ _ _ _ h => hinj h, Fintype.sum_sum_type] at key
  simp only [hJ, hinj.extend_apply, Sum.elim_inl, Sum.elim_inr] at key
  rw [← Finset.sum_add_distrib, ← Finset.attach_eq_univ,
    Finset.sum_attach (Finset.Ico n 0) fun j => -Jγ j + -Jδ j] at key
  -- the passages at the strands
  have hterm : ∀ j ∈ Finset.Ico n 0, Jγ j + Jδ j ≤ 0 ∧ (j = z.2.1 → Jγ j + Jδ j < 0) :=
    fun j hj => by
      obtain ⟨h4, h5⟩ := D.turn_passages (sγ := sγ) (eγ := eγ) (sδ := sδ) (eδ := eδ) hθc hθv hzθ
        ej ey et eyt eu eyu eyv (show W - Wt + Wu - W' = 0 by linarith) j (hΘγ j hj) (hΘδ j hj)
      refine ⟨h4, fun hjz => h5 hjz ?_⟩
      by_contra! hle
      have h6 := hLγ j hj
      rw [hjz] at h6 hle
      have hmono := monotone_smoothStep (show (5 / 8 : ℝ) < 3 / 4 by norm_num) hle
      have hlt : slotLevel q ε z.2.1 < slotLevel q ε (z.2.1 - n) :=
        strictMono_slotLevel hq D.width_pos D.width_le (by omega)
      have hxz : x < coreLevel F.s₀ z.1 := by
        obtain ⟨i', hi'⟩ := hz
        linarith [(D.coreLevel_bounds hi').1]
      simp only [turnLevel] at hzl h6
      nlinarith [mul_le_mul_of_nonneg_left hmono (sub_nonneg.2 hlt.le)]
  have hmem : z.2.1 ∈ Finset.Ico n 0 := by
    obtain ⟨i', hi'⟩ := hz
    have := D.turn_strand_mem hi' hzu
    rw [Finset.mem_Ico]
    omega
  have hsum : ∑ j ∈ Finset.Ico n 0, (Jγ j + Jδ j) < 0 :=
    Finset.sum_neg' (fun j hj => (hterm j hj).1) ⟨z.2.1, hmem, (hterm _ hmem).2 rfl⟩
  simp only [← neg_add, Finset.sum_neg_distrib] at key
  have hper : ∀ θ, F.band F.μ (x, θ) = F.band F.μ (top, θ) := fun θ => by
    rw [hx, ← (F.isBand F.μ).periodic (top - 2 * π) θ, sub_add_cancel]
  rw [hper, hper, htop] at key
  omega

omit hjγ hjδ

/-- **The label**: on the radius of the longitude a domain changes between the points beside the
meridian by the passages of its edge on the meridian. -/
theorem segment_sub_eq {A B : ℝ}
    (hjβ : ∀ y, F.core F.μ (Circle.exp y) ∉ circleSet F.lower ∪ circleSet (shiftedFamily F φ γ) ∪
      circleSet (fractionalFamily F δ) → HasJump f (F.core F.μ) y (crossCount y A B)) :
    f (F.band F.μ (F.s₀, 1 / 4)) - f (F.band F.μ (F.s₀, -(1 / 4))) = crossCount F.s₀ A B := by
  have hpt : F.core F.μ (Circle.exp F.s₀) = F.band F.μ (F.s₀, 0) := F.core_exp _ _
  have h0 := D.segment_notMem (x := 0) (by norm_num)
  have hn := hjβ F.s₀ (by rw [hpt]; exact h0)
  have hC := D.isClosed_families
  have hoff : ∀ x : ℝ, |x| ≤ 1 / 4 → x ≠ 0 →
      F.band F.μ (F.s₀, x) ∉ ⋃ i, circleSet (families F φ γ δ i) := fun x hx hx0 hm => by
    have hseg := D.segment_notMem hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 hm
    fin_cases i <;> simp only [families, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons,
      Fin.mk_one, Fin.zero_eta, Fin.reduceFinMk] at hi
    · exact hseg (Or.inl (Or.inl hi))
    · exact hseg (Or.inl (Or.inr hi))
    · exact hseg (Or.inr hi)
    · exact F.notMem_core (hx.trans_lt (by norm_num)) hx0 hi
  have hloc : ∀ᶠ y in 𝓝 (F.core F.μ (Circle.exp F.s₀)),
      y ∈ (⋃ i, circleSet (families F φ γ δ i)) → y ∈ range (F.core F.μ) := by
    rw [hpt]
    refine D.eventually_mem_range (i := 3) (fun i hi h => ?_) fun k hk ⟨u, hu⟩ => ?_
    · fin_cases i
      exacts [h0 (Or.inl (Or.inl h)), h0 (Or.inl (Or.inr h)), h0 (Or.inr h), hi rfl]
    · obtain ⟨r, -, hr⟩ := F.exists_core_eq k u
      exact hk (F.band_disjoint k F.μ (r, 0) (F.s₀, 0) (by simp) (by simp) (hr.symm.trans hu))
  have hfam := F.isCurveFamily_core
  have key := Plus.sub_eq_of_hasJump_coords (P := F.band F.μ) hC hf (c := F.core F.μ)
    (hfam.injective _) (hfam.contMDiff _) (hfam.velocity_ne_zero _) hn hloc
    (γ := fun r => (r, (0 : ℝ))) (v := (1, 0))
    ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _)) (F.core_exp F.μ)
    ((F.isBand F.μ).contMDiff.mdifferentiableAt (by simp))
    (F.band_pos F.μ (F.s₀, 0) (by simp)) (e := ((0 : ℝ), (1 : ℝ))) (by norm_num)
    (show (0 : ℝ) < 1 / 4 by norm_num)
    ((F.isBand F.μ).contMDiff.continuous.comp (by fun_prop)).continuousOn
    (fun u hu hne => by simpa using hoff u (abs_le.2 ⟨hu.1, hu.2⟩) hne)
  simpa using key

end IsTwistedSystem

end FurtherProofs.RationalSurgery.KnotFloer.SurgeryFormula

end
