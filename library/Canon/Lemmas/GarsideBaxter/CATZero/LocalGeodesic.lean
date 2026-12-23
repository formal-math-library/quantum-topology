import Canon.Lemmas.GarsideBaxter.CATZero.Local
import Mathlib.Topology.Order.IntermediateValue

/-!
# Local geodesics in spaces with the midpoint inequality

In a space with the midpoint inequality a curve that moves at constant speed on short intervals
does so on the whole of its interval: the squared distance from one of its points, less that in a
Euclidean line, lies below its chords. If the space is geodesic, the distance of two geodesics
lies below its chord as well.

* `GarsideBaxter.CATZero.IsMidpointCN.dist_eq_of_locally`: local geodesics are geodesics.
* `GarsideBaxter.CATZero.IsMidpointCN.dist_param_le`: the distance of two geodesics.
* `GarsideBaxter.CATZero.IsMidpointCN.geodesic_unique`: geodesics are unique.
-/

open Set EMetric Filter Topology

namespace GarsideBaxter.CATZero

variable {X : Type*} [MetricSpace X] {γ γ' : ℝ → X} {L L' : ℝ} {x y x' y' : X}

namespace IsMidpointCN

variable (hcn : IsMidpointCN X)
include hcn

/-- **Local geodesics are geodesics**: a curve of speed `c` on short intervals has speed `c`. -/
theorem dist_eq_of_locally {α : ℝ → X} {c : ℝ} (hc : 0 ≤ c)
    (hα : ∀ t ∈ Icc 0 L, ∃ δ > 0, ∀ a ∈ Icc 0 L, ∀ b ∈ Icc 0 L,
      |a - t| < δ → |b - t| < δ → dist (α a) (α b) = c * |a - b|)
    {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) : dist (α s) (α t) = c * |s - t| := by
  have hcont : ContinuousOn α (Icc 0 L) := by
    refine Metric.continuousOn_iff.2 fun b hb ε hε => ?_
    obtain ⟨δ, hδ, hd⟩ := hα b hb
    refine ⟨min δ (ε / (c + 1)), lt_min hδ (by positivity), fun a ha hab => ?_⟩
    rw [Real.dist_eq] at hab
    rw [hd a ha b hb (hab.trans_le (min_le_left _ _)) (by simpa using hδ)]
    have h := (lt_div_iff₀ (by positivity)).1 (hab.trans_le (min_le_right _ _))
    nlinarith [abs_nonneg (a - b)]
  wlog hst : s ≤ t generalizing s t
  · rw [dist_comm, abs_sub_comm, this ht hs (le_of_not_ge hst)]
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
  have hsub : Icc s t ⊆ Icc 0 L := Icc_subset_Icc hs.1 ht.2
  -- the length of the curve from `s` bounds the distance from `α s`
  have hup : dist (α s) (α t) ≤ c * (t - s) := by
    let S := {u | dist (α s) (α u) ≤ c * (u - s)}
    have hclosed : IsClosed (S ∩ Icc s t) := by
      have h1 : ContinuousOn (fun u => dist (α s) (α u) - c * (u - s)) (Icc s t) :=
        (continuous_dist.comp_continuousOn
          (continuousOn_const.prodMk (hcont.mono hsub))).sub
            (Continuous.continuousOn (by fun_prop))
      convert h1.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic (a := 0)) using 1
      ext u
      simp [S, and_comm]
    have := hclosed.Icc_subset_of_forall_mem_nhdsWithin (show s ∈ S by simp [S])
      fun u hu => ?_
    · exact this (right_mem_Icc.2 hst)
    obtain ⟨hu, hus, hut⟩ := hu
    obtain ⟨δ, hδ, hd⟩ := hα u (hsub ⟨hus, hut.le⟩)
    filter_upwards [Ioc_mem_nhdsGT (lt_min (lt_add_of_pos_right u (half_pos hδ)) hut)] with v hv
    have hvm := hv.2
    rw [le_min_iff] at hvm
    refine (dist_triangle _ (α u) _).trans ?_
    rw [hd u (hsub ⟨hus, hut.le⟩) v (hsub ⟨by linarith [hv.1], hvm.2⟩) (by simpa using hδ)
      (by rw [abs_of_nonneg (by linarith [hv.1])]; linarith [hvm.1]), abs_sub_comm,
      abs_of_nonneg (sub_nonneg.2 hv.1.le)]
    linarith [show dist (α s) (α u) ≤ c * (u - s) from hu]
  refine le_antisymm hup ?_
  rcases hst.eq_or_lt with rfl | hlt
  · simp
  rcases hc.eq_or_lt with rfl | hcpos
  · simp
  -- the squared distance from `α s`, less that in a line, lies below its chord
  set f : ℝ → ℝ := fun u => dist (α s) (α (s + u)) ^ 2 - c ^ 2 * u ^ 2 with hf
  have hmem : ∀ u ∈ Icc 0 (t - s), s + u ∈ Icc 0 L := fun u hu =>
    hsub ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hfc : ContinuousOn f (Icc 0 (t - s)) :=
    ((continuous_dist.comp_continuousOn (continuousOn_const.prodMk (hcont.comp
      (continuous_const.add continuous_id).continuousOn hmem))).pow 2).sub
      (continuous_const.mul (continuous_id.pow 2)).continuousOn
  obtain ⟨δ, hδ, hd⟩ := hα s hs
  set e := min (δ / 2) (t - s) with he
  have he0 : 0 < e := lt_min (half_pos hδ) (sub_pos.2 hlt)
  have heI : e ∈ Icc 0 (t - s) := ⟨he0.le, min_le_right _ _⟩
  have hfe : f e = 0 := by
    have := hd s hs (s + e) (hmem e heI) (by simpa using hδ)
      (by rw [add_sub_cancel_left, abs_of_pos he0]; linarith [min_le_left (δ / 2) (t - s)])
    simp only [hf, this, sub_add_cancel_left, abs_neg, abs_of_pos he0]
    ring
  have key := le_chord_of_local_midpoint hfc (fun u hu => ?_) heI
  · have hf0 : f 0 = 0 := by simp [hf]
    rw [hfe, hf0, mul_zero, zero_add] at key
    have := nonneg_of_mul_nonneg_right key (div_pos he0 (sub_pos.2 hlt))
    simp only [hf, add_sub_cancel, sub_nonneg, ← mul_pow] at this
    exact (sq_le_sq₀ (mul_nonneg hc (sub_nonneg.2 hst)) dist_nonneg).1 this
  obtain ⟨η, hη, hd'⟩ := hα (s + u) (hmem u ⟨hu.1.le, hu.2.le⟩)
  refine ⟨η / 2, half_pos hη, fun h hh hhu hut => ?_⟩
  -- the piece of the curve between `s + u - h` and `s + u + h` is a geodesic
  have hmid : 0 ≤ s + (u - h) ∧ s + (u + h) ≤ L := ⟨by linarith [hs.1], by linarith [ht.2]⟩
  have hseg : IsGeodesic (fun v => α (s + (u - h) + v / c)) (2 * c * h) (α (s + (u - h)))
      (α (s + (u + h))) := by
    refine ⟨by nlinarith [hh.1], by simp, ?_, fun a ha b hb => ?_⟩
    · simp only [mul_right_comm 2 c h, mul_div_cancel_right₀ _ hcpos.ne']
      ring_nf
    have hab : ∀ a ∈ Icc 0 (2 * c * h), s + (u - h) + a / c ∈ Icc 0 L ∧
        |s + (u - h) + a / c - (s + u)| < η := fun a ha => by
      have h1 : 0 ≤ a / c := div_nonneg ha.1 hc
      have h2 : a / c ≤ 2 * h := by rw [div_le_iff₀ hcpos]; linarith [ha.2]
      exact ⟨⟨by linarith [hmid.1], by linarith [hmid.2]⟩,
        abs_lt.2 ⟨by linarith [hh.2], by linarith [hh.2]⟩⟩
    rw [edist_dist, hd' _ (hab a ha).1 _ (hab b hb).1 (hab a ha).2 (hab b hb).2]
    congr 1
    rw [← abs_of_pos hcpos, ← abs_mul, abs_of_pos hcpos]
    congr 1
    field_simp
    ring
  have := hcn (α s) _ _ _ _ hseg
  simp only [← dist_edist] at this
  rw [show s + (u - h) + 2 * c * h / 2 / c = s + u by field_simp; ring] at this
  simp only [hf]
  linear_combination this

variable (hgeo : ∀ p q : X, ∃ (γ : ℝ → X) (L : ℝ), IsGeodesic γ L p q)
include hgeo

/-- The distance of two geodesics, each parametrised in proportion to its length, lies below its
chord. -/
theorem dist_param_le (h : IsGeodesic γ L x y) (h' : IsGeodesic γ' L' x' y') {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    dist (γ (u * L)) (γ' (u * L')) ≤ (1 - u) * dist x x' + u * dist y y' := by
  have hm : ∀ {γ : ℝ → X} {L : ℝ} {x y : X}, IsGeodesic γ L x y →
      ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1,
        IsMid (γ (a * L)) (γ (b * L)) (γ ((a + b) / 2 * L)) := by
    intro γ L x y h a ha b hb
    have hI : ∀ v ∈ Icc (0 : ℝ) 1, v * L ∈ Icc 0 L := fun v hv =>
      ⟨mul_nonneg hv.1 h.1, by simpa using mul_le_mul_of_nonneg_right hv.2 h.1⟩
    have hc : (a + b) / 2 ∈ Icc (0 : ℝ) 1 :=
      ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
    rw [IsMid, dist_geodesic h (hI a ha) (hI b hb), dist_geodesic h (hI a ha) (hI _ hc),
      dist_geodesic h (hI _ hc) (hI b hb), ← sub_mul, ← sub_mul, ← sub_mul, abs_mul, abs_mul,
      abs_mul, show a - (a + b) / 2 = (a - b) / 2 by ring,
      show (a + b) / 2 - b = (a - b) / 2 by ring, abs_div, abs_two]
    constructor <;> ring
  have hcont : ContinuousOn (fun v => dist (γ (v * L)) (γ' (v * L'))) (Icc 0 1) := by
    refine continuous_dist.comp_continuousOn (ContinuousOn.prodMk ?_ ?_)
    · exact (continuousOn_geodesic h).comp (continuous_mul_const L).continuousOn fun v hv =>
        ⟨mul_nonneg hv.1 h.1, by simpa using mul_le_mul_of_nonneg_right hv.2 h.1⟩
    · exact (continuousOn_geodesic h').comp (continuous_mul_const L').continuousOn fun v hv =>
        ⟨mul_nonneg hv.1 h'.1, by simpa using mul_le_mul_of_nonneg_right hv.2 h'.1⟩
  have key := le_chord_of_midpoint hcont (fun a ha b hb => ?_) hu
  · simpa [h.2.1, h.2.2.1, h'.2.1, h'.2.2.1] using key
  set A := γ (a * L); set B := γ (b * L); set A' := γ' (a * L'); set B' := γ' (b * L')
  exact (hcn.isLocallyCN hgeo (2 * (dist A B + dist A B' + dist A' B') + 1)).dist_mid_mid_le
    (D := dist A B + dist A B' + dist A' B') (by linarith) (hm h a ha b hb) (hm h' a ha b hb)
    (by linarith [dist_nonneg (x := A) (y := B'), dist_nonneg (x := A') (y := B')])
    (by linarith [dist_nonneg (x := A) (y := B), dist_nonneg (x := A') (y := B')])
    (by linarith [dist_nonneg (x := A) (y := B), dist_nonneg (x := A) (y := B')])

/-- Two points are joined by only one geodesic. -/
theorem geodesic_unique (h : IsGeodesic γ L x y) (h' : IsGeodesic γ' L' x y) {s : ℝ}
    (hs : s ∈ Icc 0 L) : γ s = γ' s := by
  obtain rfl : L = L' := (length_eq_dist h).trans (length_eq_dist h').symm
  rcases h.1.eq_or_lt with rfl | hL
  · obtain rfl : s = 0 := le_antisymm hs.2 hs.1
    rw [h.2.1, h'.2.1]
  have := hcn.dist_param_le hgeo h h' (u := s / L)
    ⟨div_nonneg hs.1 h.1, div_le_one_of_le₀ hs.2 h.1⟩
  rw [div_mul_cancel₀ _ hL.ne', dist_self, dist_self, mul_zero, mul_zero, add_zero] at this
  exact dist_le_zero.1 this

end IsMidpointCN

end GarsideBaxter.CATZero
