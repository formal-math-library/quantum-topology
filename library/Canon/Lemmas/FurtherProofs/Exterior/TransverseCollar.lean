/-
A flow that crosses the frontier of a compact set has a collar along its orbits.
-/
import Canon.Lemmas.Manifold.DerivativeAlongField
import Canon.Lemmas.Manifold.SmoothFlow
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Collars along a transverse flow

Let a flow cross the frontier of a compact set `A` only outwards: near each point of the frontier
an earlier point of a short piece of orbit is inside `A` when a later one is in `A`.  Then for
short times the flow carries the frontier onto an open band, and the time from the frontier is a
continuous function on it, negative exactly inside.  Such crossings come from functions that
increase along the flow where they vanish, and the vector fields that make finitely many functions
increase exist as soon as they do at each point.

## Main results

* `HQFTExterior.exists_collar`: the band and its time.
* `HQFTExterior.exists_crossing_of_sublevel`: crossings from a function with increasing zeros.
* `HQFTExterior.exists_field_pos`: the vector field.
-/

open Set Filter
open scoped Topology Manifold ContDiff

noncomputable section

namespace HQFTExterior

section Collar

variable {M : Type*} [TopologicalSpace M]

/-- If short pieces of orbits near each point of the frontier of a compact set enter its interior
backwards, the flow of the frontier for short times is an open band with a continuous time,
negative inside the set and positive outside. -/
theorem exists_collar [T2Space M] {θ : ℝ → M → M} (hθ : Continuous fun p : ℝ × M => θ p.1 p.2)
    (h0 : ∀ x, θ 0 x = x) (hadd : ∀ s t x, θ (s + t) x = θ s (θ t x)) {A : Set M}
    (hA : IsCompact A)
    (hcr : ∀ p ∈ frontier A, ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
      θ t q ∈ A → θ s q ∈ interior A) :
    ∃ ε > (0 : ℝ), ∃ (B : Set M) (τ : M → ℝ), IsOpen B ∧ ContinuousOn τ B ∧
      (∀ q ∈ B, τ q ∈ Ioo (-ε) ε ∧ θ (-τ q) q ∈ frontier A) ∧
      (∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) ε, θ t p ∈ B ∧ τ (θ t p) = t) ∧
      (∀ p ∈ frontier A, ∀ t ∈ Ioo (-ε) 0, θ t p ∈ interior A) ∧
      ∀ p ∈ frontier A, ∀ t ∈ Ioo 0 ε, θ t p ∉ A := by
  classical
  have hF : frontier A ⊆ A := hA.isClosed.frontier_subset
  obtain ⟨ε₀, hε₀, N, hN, hFN, hmono⟩ : ∃ ε > (0 : ℝ), ∃ N, IsOpen N ∧ frontier A ⊆ N ∧
      ∀ q ∈ N, ∀ s t, -ε < s → s < t → t < ε → θ t q ∈ A → θ s q ∈ interior A := by
    refine (hA.of_isClosed_subset isClosed_frontier hF).induction_on
      (p := fun S => ∃ ε > (0 : ℝ), ∃ N, IsOpen N ∧ S ⊆ N ∧
        ∀ q ∈ N, ∀ s t, -ε < s → s < t → t < ε → θ t q ∈ A → θ s q ∈ interior A) ?_ ?_ ?_ ?_
    · exact ⟨1, one_pos, ∅, isOpen_empty, Subset.rfl, fun q hq => hq.elim⟩
    · rintro S T hST ⟨ε, hε, N, hN, hTN, h⟩
      exact ⟨ε, hε, N, hN, hST.trans hTN, h⟩
    · rintro S T ⟨a, ha, N, hN, hSN, hS⟩ ⟨b, hb, N', hN', hTN, hT⟩
      refine ⟨min a b, lt_min ha hb, N ∪ N', hN.union hN', union_subset_union hSN hTN, ?_⟩
      rintro q (hq | hq) s t hs hst ht
      · exact hS q hq s t ((neg_le_neg (min_le_left a b)).trans_lt hs) hst
          (ht.trans_le (min_le_left a b))
      · exact hT q hq s t ((neg_le_neg (min_le_right a b)).trans_lt hs) hst
          (ht.trans_le (min_le_right a b))
    · intro p hp
      obtain ⟨U, hU, ε, hε, h⟩ := hcr p hp
      exact ⟨interior U ∩ frontier A, inter_mem (mem_nhdsWithin_of_mem_nhds
          (interior_mem_nhds.2 hU)) self_mem_nhdsWithin, ε, hε, interior U, isOpen_interior,
        inter_subset_left, fun q hq => h q (interior_subset hq)⟩
  have hneg : ∀ p ∈ frontier A, ∀ t, -ε₀ < t → t < 0 → θ t p ∈ interior A := fun p hp t h1 h2 =>
    hmono p (hFN hp) t 0 h1 h2 hε₀ (by rw [h0]; exact hF hp)
  have hpos : ∀ p ∈ frontier A, ∀ t, 0 < t → t < ε₀ → θ t p ∉ A := by
    intro p hp t h1 h2 h
    have := hmono p (hFN hp) 0 t (neg_neg_of_pos hε₀) h1 h2 h
    rw [h0] at this
    exact hp.2 this
  have hback : ∀ t x, θ (-t) (θ t x) = x := fun t x => by rw [← hadd, neg_add_cancel, h0]
  have hfwd : ∀ t x, θ t (θ (-t) x) = x := fun t x => by rw [← hadd, add_neg_cancel, h0]
  set ε := ε₀ / 2 with hεdef
  have hε : 0 < ε := by positivity
  -- two points of the frontier do not meet in short time
  have hinj : ∀ q, ∀ a ∈ Ioo (-ε) ε, ∀ b ∈ Ioo (-ε) ε, θ (-a) q ∈ frontier A →
      θ (-b) q ∈ frontier A → a = b := by
    intro q a ha b hb hqa hqb
    have key : ∀ a ∈ Ioo (-ε) ε, ∀ b ∈ Ioo (-ε) ε, θ (-a) q ∈ frontier A →
        θ (-b) q ∈ frontier A → ¬ a < b := by
      intro a ha b hb hqa hqb hab
      refine hpos _ hqb (b - a) (by linarith) (by linarith [ha.1, hb.2]) ?_
      rw [← hadd, show b - a + -b = -a by ring]
      exact hF hqa
    exact le_antisymm (not_lt.1 (key b hb a ha hqb hqa)) (not_lt.1 (key a ha b hb hqa hqb))
  set B := {q | ∃ t ∈ Ioo (-ε) ε, θ (-t) q ∈ frontier A} with hB
  let τ : M → ℝ := fun q => if h : q ∈ B then h.choose else 0
  have hτ : ∀ q ∈ B, τ q ∈ Ioo (-ε) ε ∧ θ (-τ q) q ∈ frontier A := fun q hq => by
    simp only [τ, dif_pos hq]
    exact hq.choose_spec
  have hτeq : ∀ q, ∀ t ∈ Ioo (-ε) ε, θ (-t) q ∈ frontier A → q ∈ B ∧ τ q = t :=
    fun q t ht hq => ⟨⟨t, ht, hq⟩,
      hinj q _ (hτ q ⟨t, ht, hq⟩).1 t ht (hτ q ⟨t, ht, hq⟩).2 hq⟩
  -- near a point of the band the time is near its time
  have hnear : ∀ q₀ ∈ B, ∀ δ > 0, ∀ᶠ q in 𝓝 q₀, q ∈ B ∧ |τ q - τ q₀| < δ := by
    intro q₀ hq₀ δ hδ
    obtain ⟨ht₀, hp⟩ := hτ q₀ hq₀
    set t₀ := τ q₀
    set p := θ (-t₀) q₀
    obtain ⟨η, hη, hη1, hη2, hη3⟩ : ∃ η > 0, η < δ ∧ η < ε - t₀ ∧ η < ε + t₀ := by
      have h1 : 0 < ε - t₀ := by linarith [ht₀.2]
      have h2 : 0 < ε + t₀ := by linarith [ht₀.1]
      have hm := lt_min hδ (lt_min h1 h2)
      refine ⟨min δ (min (ε - t₀) (ε + t₀)) / 2, half_pos hm, ?_, ?_, ?_⟩ <;>
        linarith [min_le_left δ (min (ε - t₀) (ε + t₀)), min_le_right δ (min (ε - t₀) (ε + t₀)),
          min_le_left (ε - t₀) (ε + t₀), min_le_right (ε - t₀) (ε + t₀)]
    have hq : θ t₀ p = q₀ := hfwd t₀ q₀
    have hin : θ (-(t₀ + η)) q₀ ∈ interior A := by
      rw [← hq, ← hadd, show -(t₀ + η) + t₀ = -η by ring]
      exact hneg p hp _ (by linarith [ht₀.1, ht₀.2]) (neg_neg_of_pos hη)
    have hout : θ (-(t₀ - η)) q₀ ∈ Aᶜ := by
      rw [← hq, ← hadd, show -(t₀ - η) + t₀ = η by ring]
      exact hpos p hp η hη (by linarith [ht₀.1, ht₀.2])
    have hc : ∀ t, Continuous (θ t) := fun t => hθ.comp (Continuous.prodMk_right t)
    filter_upwards [(hc _).continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hin),
      (hc _).continuousAt.preimage_mem_nhds (hA.isClosed.isOpen_compl.mem_nhds hout)] with q h1 h2
    set S := (fun t => θ (-t) q) '' Icc (t₀ - η) (t₀ + η)
    have hS : IsPreconnected S := isPreconnected_Icc.image _
      (hθ.comp ((continuous_neg).prodMk continuous_const)).continuousOn
    obtain ⟨z, ⟨t, ht, rfl⟩, hz⟩ : (S ∩ frontier A).Nonempty := by
      by_contra hne
      rw [not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem] at hne
      have hcov : S ⊆ interior A ∪ Aᶜ := fun z hz => by
        by_cases hzA : z ∈ A
        · by_contra hzi
          simp only [mem_union, mem_compl_iff, hzA, not_true_eq_false, or_false] at hzi
          exact hne z ⟨hz, subset_closure hzA, hzi⟩
        · exact Or.inr hzA
      obtain ⟨z, -, hz1, hz2⟩ := hS (interior A) Aᶜ isOpen_interior hA.isClosed.isOpen_compl hcov
        ⟨_, mem_image_of_mem _ (right_mem_Icc.2 (by linarith)), h1⟩
        ⟨_, mem_image_of_mem _ (left_mem_Icc.2 (by linarith)), h2⟩
      exact hz2 (interior_subset hz1)
    obtain ⟨hqB, e⟩ := hτeq q t ⟨by linarith [ht.1], by linarith [ht.2]⟩ hz
    refine ⟨hqB, ?_⟩
    rw [e, abs_lt]
    constructor <;> linarith [ht.1, ht.2]
  refine ⟨ε, hε, B, τ, isOpen_iff_mem_nhds.2 fun q hq => (hnear q hq 1 one_pos).mono fun _ h => h.1,
    fun q hq => ?_, hτ, fun p hp t ht => hτeq _ t ht (by rw [hback]; exact hp),
    fun p hp t ht => hneg p hp t (by linarith [ht.1]) ht.2,
    fun p hp t ht => hpos p hp t ht.1 (by linarith [ht.2])⟩
  refine ContinuousAt.continuousWithinAt (Metric.continuousAt_iff'.2 fun δ hδ => ?_)
  exact (hnear q hq δ hδ).mono fun _ h => h.2

/-- A function crosses its zero at a point: near the point it is negative at the earlier of two
times of a short piece of orbit when it is not positive at the later one. -/
def Crosses (θ : ℝ → M → M) (f : M → ℝ) (p : M) : Prop :=
  ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
    f (θ t q) ≤ 0 → f (θ s q) < 0

variable {θ : ℝ → M → M} {f g : M → ℝ} {p : M}

/-- The larger of two functions that cross does so as well. -/
theorem Crosses.max (hf : Crosses θ f p) (hg : Crosses θ g p) :
    Crosses θ (fun q => max (f q) (g q)) p := by
  obtain ⟨U, hU, a, ha, hf⟩ := hf
  obtain ⟨U', hU', b, hb, hg⟩ := hg
  refine ⟨U ∩ U', inter_mem hU hU', Min.min a b, lt_min ha hb, fun q hq s t hs hst ht h => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.1 h
  exact max_lt (hf q hq.1 s t ((neg_le_neg (min_le_left a b)).trans_lt hs) hst
      (ht.trans_le (min_le_left a b)) h1)
    (hg q hq.2 s t ((neg_le_neg (min_le_right a b)).trans_lt hs) hst
      (ht.trans_le (min_le_right a b)) h2)

/-- The smaller of two functions that cross does so as well. -/
theorem Crosses.min (hf : Crosses θ f p) (hg : Crosses θ g p) :
    Crosses θ (fun q => min (f q) (g q)) p := by
  obtain ⟨U, hU, a, ha, hf⟩ := hf
  obtain ⟨U', hU', b, hb, hg⟩ := hg
  refine ⟨U ∩ U', inter_mem hU hU', Min.min a b, lt_min ha hb, fun q hq s t hs hst ht h => ?_⟩
  rcases min_le_iff.1 h with h1 | h2
  · exact min_lt_of_left_lt (hf q hq.1 s t ((neg_le_neg (min_le_left a b)).trans_lt hs) hst
      (ht.trans_le (min_le_left a b)) h1)
  · exact min_lt_of_right_lt (hg q hq.2 s t ((neg_le_neg (min_le_right a b)).trans_lt hs) hst
      (ht.trans_le (min_le_right a b)) h2)

/-- A continuous function crosses at a point where it is not zero. -/
theorem crosses_of_ne_zero (hθ : Continuous fun r : ℝ × M => θ r.1 r.2) (h0 : ∀ x, θ 0 x = x)
    (hf : ContinuousAt f p) (hp : f p ≠ 0) : Crosses θ f p := by
  have hc : ContinuousAt (fun r : ℝ × M => f (θ r.1 r.2)) (0, p) :=
    hf.comp_of_eq hθ.continuousAt (h0 p)
  obtain ⟨u, hu, U, hU, hsub⟩ := mem_nhds_prod_iff.1 (hc.preimage_mem_nhds
    (show {y : ℝ | 0 < y * f p} ∈ 𝓝 (f (θ 0 p)) from
      ((isOpen_Ioi.preimage (continuous_mul_const (f p))).mem_nhds (by
        simpa [h0] using mul_self_pos.2 hp))))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨U, hU, ε, hε, fun q hq s t hs hst ht h => ?_⟩
  have hmem : ∀ r, -ε < r → r < ε → 0 < f (θ r q) * f p := fun r h1 h2 =>
    hsub (a := (r, q)) ⟨hball (by simpa [abs_lt] using And.intro h1 h2), hq⟩
  have h1 := hmem t (hs.trans hst) ht
  have h2 := hmem s hs (hst.trans ht)
  rcases hp.lt_or_gt with hneg | hpos <;> nlinarith

/-- Where a function crosses and cuts out a set as its non-positive values, the flow crosses the
set. -/
theorem exists_crossing_of_sublevel (hθ : Continuous fun r : ℝ × M => θ r.1 r.2)
    (h0 : ∀ x, θ 0 x = x) {A O : Set M} (hO : IsOpen O) (hp : p ∈ O) (hfc : ContinuousOn f O)
    (hA : ∀ q ∈ O, q ∈ A ↔ f q ≤ 0) (hf : Crosses θ f p) :
    ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, ∀ s t, -ε < s → s < t → t < ε →
      θ t q ∈ A → θ s q ∈ interior A := by
  obtain ⟨U, hU, ε, hε, hf⟩ := hf
  obtain ⟨u, hu, V, hV, hsub⟩ := mem_nhds_prod_iff.1 (hθ.continuousAt.preimage_mem_nhds
    (show O ∈ 𝓝 (θ 0 p) by rw [h0]; exact hO.mem_nhds hp))
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨U ∩ V, inter_mem hU hV, Min.min ε δ, lt_min hε hδ, fun q hq s t hs hst ht h => ?_⟩
  have hmem : ∀ r, -(Min.min ε δ) < r → r < Min.min ε δ → θ r q ∈ O := fun r h1 h2 =>
    hsub (a := (r, q)) ⟨hball (by
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]
      constructor <;> linarith [min_le_right ε δ]), hq.2⟩
  have hsO := hmem s hs (hst.trans ht)
  have hneg := hf q hq.1 s t ((neg_le_neg (min_le_left ε δ)).trans_lt hs) hst
    (ht.trans_le (min_le_left ε δ)) ((hA _ (hmem t (hs.trans hst) ht)).1 h)
  refine mem_interior_iff_mem_nhds.2 ?_
  filter_upwards [hO.mem_nhds hsO,
    (hfc.continuousAt (hO.mem_nhds hsO)).preimage_mem_nhds (Iio_mem_nhds hneg)] with r hr hlt
  exact (hA r hr).2 (le_of_lt hlt)

end Collar

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- A function with positive derivative along the field increases strictly on the short pieces of
orbit near the point. -/
theorem exists_strictMonoOn_flow {V : ∀ x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {θ : ℝ → M → M} (hθ : Continuous fun r : ℝ × M => θ r.1 r.2) (h0 : ∀ x, θ 0 x = x)
    (hint : ∀ x, IsMIntegralCurve (fun t => θ t x) V) {f : M → ℝ} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f O) {p : M} (hp : p ∈ O)
    (hpos : 0 < (show ℝ from mfderiv I 𝓘(ℝ) f p (V p))) :
    ∃ U ∈ 𝓝 p, ∃ ε > (0 : ℝ), ∀ q ∈ U, StrictMonoOn (fun t => f (θ t q)) (Ioo (-ε) ε) := by
  let g : M → ℝ := fun y => mfderiv I 𝓘(ℝ) f y (V y)
  have hg : ContinuousAt g p :=
    (Manifold.contMDiffAt_mfderiv_apply (hf.contMDiffAt (hO.mem_nhds hp)) (hV p)).continuousAt
  have hW : {y | y ∈ O ∧ 0 < g y} ∈ 𝓝 p :=
    inter_mem (hO.mem_nhds hp) (hg.preimage_mem_nhds (Ioi_mem_nhds hpos))
  obtain ⟨u, hu, U, hU, hsub⟩ := mem_nhds_prod_iff.1
    ((hθ.continuousAt (x := ((0 : ℝ), p))).preimage_mem_nhds
      (show {y | y ∈ O ∧ 0 < g y} ∈ 𝓝 (θ 0 p) by rw [h0]; exact hW))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hu
  refine ⟨U, hU, ε, hε, fun q hq => ?_⟩
  have hmem : ∀ t ∈ Ioo (-ε) ε, θ t q ∈ O ∧ 0 < g (θ t q) := fun t ht =>
    hsub (a := (t, q)) ⟨hball (by rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt]),
      hq⟩
  have hder : ∀ t ∈ Ioo (-ε) ε, HasDerivAt (fun r => f (θ r q)) (g (θ t q)) t := fun t ht => by
    have h := (((hf.contMDiffAt (hO.mem_nhds (hmem t ht).1)).mdifferentiableAt (by decide)
      ).hasMFDerivAt).comp t (hint q t)
    rw [hasMFDerivAt_iff_hasFDerivAt] at h
    have h' : HasDerivAt (fun r => f (θ r q)) _ t := HasFDerivAt.hasDerivAt h
    refine h'.congr_deriv ?_
    change (mfderiv I 𝓘(ℝ) f (θ t q)) ((1 : ℝ) • V (θ t q)) = g (θ t q)
    rw [one_smul]
  exact strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    (fun t ht => by rw [interior_Ioo] at ht; rw [(hder t ht).deriv]; exact (hmem t ht).2)

/-- A function with positive derivative along the field crosses at each point, whatever its
value. -/
theorem crosses_of_deriv_pos {V : ∀ x : M, TangentSpace I x} (hV : CMDiff ∞ (T% V))
    {θ : ℝ → M → M} (hθ : Continuous fun r : ℝ × M => θ r.1 r.2) (h0 : ∀ x, θ 0 x = x)
    (hint : ∀ x, IsMIntegralCurve (fun t => θ t x) V) {f : M → ℝ} {O : Set M} (hO : IsOpen O)
    (hf : ContMDiffOn I 𝓘(ℝ) ∞ f O) {p : M} (hp : p ∈ O)
    (hpos : f p = 0 → 0 < (show ℝ from mfderiv I 𝓘(ℝ) f p (V p))) : Crosses θ f p := by
  by_cases hz : f p = 0
  · obtain ⟨U, hU, ε, hε, h⟩ := exists_strictMonoOn_flow hV hθ h0 hint hO hf hp (hpos hz)
    exact ⟨U, hU, ε, hε, fun q hq s t hs hst ht hle =>
      (h q hq ⟨hs, hst.trans ht⟩ ⟨hs.trans hst, ht⟩ hst).trans_le hle⟩
  · exact crosses_of_ne_zero hθ h0 (hf.continuousOn.continuousAt (hO.mem_nhds hp)) hz

/-- Finitely many functions on closed pieces of a compact set of interior points increase along
some smooth vector field with compact support in the interior, if at each point they increase
along some vector. -/
theorem exists_field_pos [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M]
    [LocallyCompactSpace M] {A : Set M} (hA : IsCompact A) (hAint : ∀ x ∈ A, I.IsInteriorPoint x)
    {ι : Type*} [Finite ι] {O F : ι → Set M} {f : ι → M → ℝ} (hO : ∀ i, IsOpen (O i))
    (hFO : ∀ i, F i ⊆ O i) (hFA : ∀ i, F i ⊆ A) (hF : ∀ i, IsClosed (F i))
    (hf : ∀ i, ContMDiffOn I 𝓘(ℝ) ∞ (f i) (O i))
    (hv : ∀ p ∈ A, ∃ v : TangentSpace I p,
      ∀ i, p ∈ F i → 0 < (show ℝ from mfderiv I 𝓘(ℝ) (f i) p v)) :
    ∃ (V : ∀ x : M, TangentSpace I x) (K : Set M), CMDiff ∞ (T% V) ∧ IsCompact K ∧
      A ⊆ interior K ∧ (∀ x ∈ K, I.IsInteriorPoint x) ∧ (∀ x, x ∉ K → V x = 0) ∧
      ∀ i, ∀ p ∈ F i, 0 < (show ℝ from mfderiv I 𝓘(ℝ) (f i) p (V p)) := by
  obtain ⟨K, hK, hAK, hKI⟩ := exists_compact_between hA
    (I.isOpen_interior (M := M) (n := ∞) (by simp)) (fun x hx => hAint x hx)
  obtain ⟨V, hVmem⟩ := exists_contMDiffSection_forall_mem_convex_of_local (I := I) (n := (⊤ : ℕ∞))
    (TangentSpace I : M → Type _)
    (fun x => {v | (x ∉ interior K → v = 0) ∧
      ∀ i, x ∈ F i → 0 < (show ℝ from mfderiv I 𝓘(ℝ) (f i) x v)})
    (fun x => by
      intro v hv w hw a b ha hb hab
      refine ⟨fun hx => by simp [hv.1 hx, hw.1 hx], fun i hi => ?_⟩
      rw [map_add, map_smul, map_smul]
      exact convex_Ioi (0 : ℝ) (hv.2 i hi) (hw.2 i hi) ha hb hab)
    (fun x₀ => by
      by_cases hx : x₀ ∈ interior K
      · classical
        obtain ⟨v, hv⟩ : ∃ v : TangentSpace I x₀,
            ∀ i, x₀ ∈ F i → 0 < (show ℝ from mfderiv I 𝓘(ℝ) (f i) x₀ v) := by
          by_cases hxA : x₀ ∈ A
          · exact hv x₀ hxA
          · exact ⟨0, fun i hi => absurd (hFA i hi) hxA⟩
        let w : ∀ x : M, TangentSpace I x := FiberBundle.extend E v
        obtain ⟨W, hWmem, hW⟩ : ∃ W ∈ 𝓝 x₀, CMDiff[W] ∞ (T% w) :=
          FiberBundle.exists_contMDiffOn_extend (k := ∞) I E v
        have hw : CMDiffAt ∞ (T% w) x₀ := hW.contMDiffAt hWmem
        have hev : ∀ᶠ y in 𝓝 x₀, ∀ i, y ∈ F i →
            0 < (show ℝ from mfderiv I 𝓘(ℝ) (f i) y (w y)) := by
          refine eventually_all.2 fun i => ?_
          by_cases hi : x₀ ∈ F i
          · have hpos : 0 < (show ℝ from mfderiv I 𝓘(ℝ) (f i) x₀ (w x₀)) := by
              simpa only [w, FiberBundle.extend_apply_self] using hv i hi
            exact ((Manifold.contMDiffAt_mfderiv_apply ((hf i).contMDiffAt ((hO i).mem_nhds
              (hFO i hi))) hw).continuousAt.eventually_const_lt hpos).mono fun y hy _ => hy
          · exact ((hF i).isOpen_compl.eventually_mem hi).mono fun y hy h => absurd h hy
        exact ⟨_, inter_mem (inter_mem hWmem (isOpen_interior.mem_nhds hx)) hev, w,
          hW.mono (inter_subset_left.trans inter_subset_left),
          fun y hy => ⟨fun h => absurd hy.1.2 h, hy.2⟩⟩
      · have hxA : x₀ ∉ A := fun h => hx (hAK h)
        exact ⟨Aᶜ, hA.isClosed.isOpen_compl.mem_nhds hxA, fun _ => 0,
          (Bundle.contMDiff_zeroSection ℝ (TangentSpace I : M → Type _)).contMDiffOn,
          fun y hy => ⟨fun _ => rfl, fun i hi => absurd (hFA i hi) hy⟩⟩)
  exact ⟨fun x => V x, K, V.contMDiff, hK, hAK, hKI,
    fun x hx => (hVmem x).1 fun h => hx (interior_subset h), fun i p hp => (hVmem p).2 i hp⟩

end Smooth

end HQFTExterior
