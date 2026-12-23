/-
A surface squashed off discs from a point inside each.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-!
# Squashing off discs

From a point `c` of the open unit disc every other point of the closed disc is pushed along its
ray to the circle, continuously in both.  Done in finitely many disjoint coordinate discs of a
space, this maps the space without the centres to the complement of the open discs, is the
identity there and moves continuously with the centres.

## Main definitions

* `FloerTheory.NegativeDefinite.rayExit c u`: the end of the ray from `c` through `u`.
* `FloerTheory.NegativeDefinite.discMap e F`: maps of the discs, glued by the identity.
* `FloerTheory.NegativeDefinite.squash e c`: the squashing map.
* `FloerTheory.NegativeDefinite.slide e c τ`: its stages.

## Main results

* `FloerTheory.NegativeDefinite.continuousOn_squash`: it is continuous with the centres.
-/

open Set Metric Function
open scoped ComplexConjugate Topology

noncomputable section

namespace FloerTheory.NegativeDefinite

/-- The point where the ray from `c` through `u` leaves the unit disc. -/
def rayExit (c u : ℂ) : ℂ :=
  c + (((-(conj c * (u - c)).re +
    √((conj c * (u - c)).re ^ 2 + Complex.normSq (u - c) * (1 - Complex.normSq c))) /
      Complex.normSq (u - c) : ℝ) : ℂ) * (u - c)

/-- The ray leaves the disc on the circle. -/
theorem norm_rayExit {c u : ℂ} (hc : ‖c‖ < 1) (hu : u ≠ c) : ‖rayExit c u‖ = 1 := by
  have hv : 0 < Complex.normSq (u - c) := Complex.normSq_pos.2 (sub_ne_zero.2 hu)
  have hc' : Complex.normSq c < 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_lt_one₀ (norm_nonneg c) hc two_ne_zero
  set a := (conj c * (u - c)).re with ha
  set n := Complex.normSq (u - c) with hn
  have hs := Real.sq_sqrt (show 0 ≤ a ^ 2 + n * (1 - Complex.normSq c) by
    nlinarith [sq_nonneg a, mul_pos hv (sub_pos.2 hc')])
  set t := (-a + √(a ^ 2 + n * (1 - Complex.normSq c))) / n with ht
  have hq : t ^ 2 * n + 2 * t * a + Complex.normSq c = 1 := by
    rw [ht]
    field_simp
    linear_combination hs
  have h1 : Complex.normSq (rayExit c u) = 1 := by
    show Complex.normSq (c + (t : ℂ) * (u - c)) = 1
    rw [← hq, ha, hn]
    simp only [Complex.normSq_apply, Complex.add_re, Complex.add_im, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
    ring
  rw [Complex.normSq_eq_norm_sq] at h1
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1

/-- The circle stays fixed. -/
theorem rayExit_of_norm_eq_one {c u : ℂ} (hc : ‖c‖ < 1) (hu : ‖u‖ = 1) : rayExit c u = u := by
  have hne : u ≠ c := fun e => by rw [e] at hu; exact hc.ne hu
  have hv : 0 < Complex.normSq (u - c) := Complex.normSq_pos.2 (sub_ne_zero.2 hne)
  have hu' : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
  set a := (conj c * (u - c)).re with ha
  set n := Complex.normSq (u - c) with hn
  have h1 : 1 - Complex.normSq c = 2 * a + n := by
    rw [← hu', ha, hn]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have hle : (conj u * c).re ≤ 1 := (Complex.re_le_norm _).trans (by
    rw [norm_mul, Complex.norm_conj, hu, one_mul]
    exact hc.le)
  have hnn : 0 ≤ a + n := by
    have e : a + n = 1 - (conj u * c).re := by
      rw [← hu', ha, hn]
      simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.sub_re, Complex.sub_im]
      ring
    linarith
  show c + (((-a + √(a ^ 2 + n * (1 - Complex.normSq c))) / n : ℝ) : ℂ) * (u - c) = u
  rw [h1, show a ^ 2 + n * (2 * a + n) = (a + n) ^ 2 by ring, Real.sqrt_sq hnn,
    show (-a + (a + n)) / n = 1 by field_simp; ring]
  simp

/-- The ray only moves a point of the closed disc away from the centre. -/
theorem exists_rayExit_eq_add {c u : ℂ} (hu : u ≠ c) (hu1 : ‖u‖ ≤ 1) :
    ∃ t : ℝ, 1 ≤ t ∧ rayExit c u = c + (t : ℂ) * (u - c) := by
  refine ⟨_, ?_, rfl⟩
  have hv : 0 < Complex.normSq (u - c) := Complex.normSq_pos.2 (sub_ne_zero.2 hu)
  rw [one_le_div hv]
  set a := (conj c * (u - c)).re with ha
  set n := Complex.normSq (u - c) with hn
  have h1 : Complex.normSq c + 2 * a + n = Complex.normSq u := by
    rw [ha, hn]
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      Complex.sub_re, Complex.sub_im]
    ring
  have h2 : Complex.normSq u ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg u) hu1
  rw [le_neg_add_iff_add_le]
  exact Real.le_sqrt_of_sq_le (by nlinarith)

/-- The end of the ray moves continuously. -/
theorem continuousOn_rayExit :
    ContinuousOn (fun p : ℂ × ℂ => rayExit p.1 p.2) {p | p.2 ≠ p.1} := by
  refine continuousOn_fst.add ((Complex.continuous_ofReal.comp_continuousOn
    (ContinuousOn.div ?_ ?_ fun p hp => ?_)).mul (continuousOn_snd.sub continuousOn_fst))
  · exact (Continuous.continuousOn (by simp only [Complex.normSq_apply]; fun_prop))
  · exact (Continuous.continuousOn (by simp only [Complex.normSq_apply]; fun_prop))
  · exact (Complex.normSq_pos.2 (sub_ne_zero.2 hp)).ne'

variable {X : Type*} [TopologicalSpace X] {κ : Type*} (e : κ → OpenPartialHomeomorph X ℂ)

/-- The closed coordinate discs. -/
def closedDisc (k : κ) : Set X := (e k).symm '' closedBall 0 1

/-- The open coordinate discs. -/
def openDisc (k : κ) : Set X := (e k).symm '' ball 0 1

open scoped Classical in
/-- The map equal in the discs to the maps `F` in their coordinates. -/
def discMap (F : κ → ℂ → ℂ) (p : X) : X :=
  if h : ∃ k, p ∈ closedDisc e k then (e h.choose).symm (F h.choose (e h.choose p)) else p

/-- The map which pushes the discs from the centres `c` to their circles. -/
def squash (c : κ → ℂ) : X → X := discMap e fun k => rayExit (c k)

/-- The stages of pushing the discs from the centres: every point on its way along its ray. -/
def slide (c : κ → ℂ) (τ : ℝ) : X → X :=
  discMap e fun k u => u + (τ : ℂ) * (rayExit (c k) u - u)

/-- The first stage moves nothing. -/
theorem slide_zero (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target) (c : κ → ℂ) (p : X) :
    slide e c 0 p = p := by
  unfold slide discMap
  split
  · next h =>
    simp only [Complex.ofReal_zero, zero_mul, add_zero]
    have hp := h.choose_spec
    revert hp
    generalize h.choose = k
    rintro ⟨u, hu, rfl⟩
    rw [(e k).right_inv (he k hu)]
  · rfl

/-- The last stage is the squashing map. -/
theorem slide_one (c : κ → ℂ) : slide e c 1 = squash e c := by
  funext p
  simp [slide, squash]

variable {e} (he : ∀ k, closedBall (0 : ℂ) 1 ⊆ (e k).target)
  (hd : Pairwise fun j k => Disjoint (closedDisc e j) (closedDisc e k))
include hd

omit he in
/-- The value in a disc. -/
theorem discMap_of_mem {F : κ → ℂ → ℂ} {k : κ} {p : X} (hp : p ∈ closedDisc e k) :
    discMap e F p = (e k).symm (F k (e k p)) := by
  have h : ∃ j, p ∈ closedDisc e j := ⟨k, hp⟩
  rw [discMap, dif_pos h]
  obtain rfl : h.choose = k := by_contra fun hne => disjoint_left.1 (hd hne) h.choose_spec hp
  rfl

omit he in
/-- The squashed point in a disc. -/
theorem squash_of_mem {c : κ → ℂ} {k : κ} {p : X} (hp : p ∈ closedDisc e k) :
    squash e c p = (e k).symm (rayExit (c k) (e k p)) :=
  discMap_of_mem hd hp

omit he hd in
/-- Off the discs nothing moves. -/
theorem discMap_of_forall_notMem {F : κ → ℂ → ℂ} {p : X} (hp : ∀ k, p ∉ closedDisc e k) :
    discMap e F p = p := by
  rw [discMap, dif_neg fun ⟨k, hk⟩ => hp k hk]

include he

/-- A map of the discs which fixes their circles fixes the points off the open discs. -/
theorem discMap_of_notMem {F : κ → ℂ → ℂ} (hF : ∀ k u, ‖u‖ = 1 → F k u = u) {p : X}
    (hp : ∀ k, p ∉ openDisc e k) : discMap e F p = p := by
  by_cases h : ∃ k, p ∈ closedDisc e k
  · obtain ⟨k, hk⟩ := h
    rw [discMap_of_mem hd hk]
    obtain ⟨u, hu, rfl⟩ := hk
    have hu1 : ‖u‖ = 1 := le_antisymm (mem_closedBall_zero_iff.1 hu) (not_lt.1 fun hlt =>
      hp k ⟨u, mem_ball_zero_iff.2 hlt, rfl⟩)
    rw [(e k).right_inv (he k hu), hF k u hu1]
  · exact discMap_of_forall_notMem fun k hk => h ⟨k, hk⟩

/-- The map fixes the points off the open discs. -/
theorem squash_of_notMem {c : κ → ℂ} (hc : ∀ k, ‖c k‖ < 1) {p : X}
    (hp : ∀ k, p ∉ openDisc e k) : squash e c p = p :=
  discMap_of_notMem he hd (fun k _ hu => rayExit_of_norm_eq_one (hc k) hu) hp

/-- Its values are off the open discs. -/
theorem squash_notMem_openDisc {c : κ → ℂ} (hc : ∀ k, ‖c k‖ < 1) {p : X}
    (hp : ∀ k, p ≠ (e k).symm (c k)) (j : κ) : squash e c p ∉ openDisc e j := by
  by_cases h : ∃ k, p ∈ closedDisc e k
  · obtain ⟨k, hk⟩ := h
    rw [squash_of_mem hd hk]
    obtain ⟨u, hu, rfl⟩ := hk
    rw [(e k).right_inv (he k hu)]
    have hne : u ≠ c k := fun e' => hp k (by rw [e'])
    have hn := norm_rayExit (hc k) hne
    rintro ⟨w, hw, hwe⟩
    have hmem : rayExit (c k) u ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hn.le
    obtain rfl : j = k := by_contra fun hjk => disjoint_left.1 (hd hjk)
      ⟨w, ball_subset_closedBall hw, hwe⟩ ⟨_, hmem, rfl⟩
    have := (e j).symm.injOn (he j (ball_subset_closedBall hw)) (he j hmem) hwe
    rw [mem_ball_zero_iff, this, hn] at hw
    exact lt_irrefl _ hw
  · rw [squash, discMap_of_forall_notMem fun k hk => h ⟨k, hk⟩]
    exact fun hj => h ⟨j, image_mono ball_subset_closedBall hj⟩

/-- **A family of maps of the discs glues continuously.** -/
theorem continuousOn_discMap [T2Space X] [Finite κ] {A : Type*} [TopologicalSpace A]
    {F : A → κ → ℂ → ℂ} {U : Set (A × X)} (hFid : ∀ a k u, ‖u‖ = 1 → F a k u = u)
    (hFmem : ∀ a k u, ‖u‖ ≤ 1 → (a, (e k).symm u) ∈ U → ‖F a k u‖ ≤ 1)
    (hFc : ∀ k, ContinuousOn (fun q : A × ℂ => F q.1 k q.2)
      {q | ‖q.2‖ ≤ 1 ∧ (q.1, (e k).symm q.2) ∈ U}) :
    ContinuousOn (fun q : A × X => discMap e (F q.1) q.2) U := by
  have hcl : ∀ k, IsClosed (closedDisc e k) := fun k =>
    ((isCompact_closedBall _ _).image_of_continuousOn
      ((e k).continuousOn_symm.mono (he k))).isClosed
  have hop : ∀ k, IsOpen (openDisc e k) := fun k =>
    (e k).isOpen_image_symm_of_subset_target isOpen_ball (ball_subset_closedBall.trans (he k))
  set O := Prod.snd ⁻¹' (⋃ k, openDisc e k)ᶜ with hO
  have hcover : U ⊆ (O ∩ U) ∪ ⋃ k, (Prod.snd ⁻¹' closedDisc e k) ∩ U := fun q hq => by
    by_cases h : ∃ k, q.2 ∈ openDisc e k
    · obtain ⟨k, hk⟩ := h
      exact Or.inr (mem_iUnion.2 ⟨k, image_mono ball_subset_closedBall hk, hq⟩)
    · exact Or.inl ⟨by simpa [hO] using h, hq⟩
  intro q hq
  refine ContinuousWithinAt.mono ?_ hcover
  refine ContinuousWithinAt.union ?_ ?_
  · by_cases hqO : q ∈ O
    · have heq : ∀ p ∈ O ∩ U, discMap e (F p.1) p.2 = p.2 := fun p hp =>
        discMap_of_notMem he hd (hFid p.1) fun k hk => hp.1 (mem_iUnion.2 ⟨k, hk⟩)
      exact continuousWithinAt_snd.congr heq (heq q ⟨hqO, hq⟩)
    · refine continuousWithinAt_of_notMem_closure fun h => hqO ?_
      exact closure_minimal inter_subset_left
        ((isOpen_iUnion hop).isClosed_compl.preimage continuous_snd) h
  · rw [ContinuousWithinAt, nhdsWithin_iUnion, Filter.tendsto_iSup]
    intro k
    by_cases hqk : q.2 ∈ closedDisc e k
    · have heq : ∀ p ∈ (Prod.snd ⁻¹' closedDisc e k) ∩ U,
          discMap e (F p.1) p.2 = (e k).symm (F p.1 k (e k p.2)) := fun p hp =>
        discMap_of_mem hd hp.1
      refine ContinuousWithinAt.congr ?_ heq (heq q ⟨hqk, hq⟩)
      have hball : ∀ p ∈ (Prod.snd ⁻¹' closedDisc e k) ∩ U,
          ‖e k p.2‖ ≤ 1 ∧ (p.1, (e k).symm (e k p.2)) ∈ U := by
        rintro ⟨a, _⟩ ⟨⟨u, hu, rfl⟩, hU⟩
        rw [(e k).right_inv (he k hu)]
        exact ⟨mem_closedBall_zero_iff.1 hu, hU⟩
      refine ((e k).continuousOn_symm.comp
        ((hFc k).comp (f := fun p : A × X => (p.1, e k p.2))
          (continuousOn_fst.prodMk ((e k).continuousOn.comp continuousOn_snd ?_)) hball)
        fun p hp => he k (mem_closedBall_zero_iff.2 (hFmem _ k _ (hball p hp).1
          (hball p hp).2))).continuousWithinAt ⟨hqk, hq⟩
      rintro p ⟨⟨u, hu, hue⟩, -⟩
      exact hue ▸ (e k).map_target (he k hu)
    · exact continuousWithinAt_of_notMem_closure fun h => hqk (closure_minimal inter_subset_left
        ((hcl k).preimage continuous_snd) h)

/-- **It is continuous with the centres.** -/
theorem continuousOn_squash [T2Space X] [Finite κ] {A : Type*} [TopologicalSpace A]
    {c : A → κ → ℂ} (hc : Continuous c) (hc1 : ∀ a k, ‖c a k‖ < 1) :
    ContinuousOn (fun q : A × X => squash e (c q.1) q.2)
      {q | ∀ k, q.2 ≠ (e k).symm (c q.1 k)} := by
  refine continuousOn_discMap he hd (fun a k _ hu => rayExit_of_norm_eq_one (hc1 a k) hu)
    (fun a k u hu hU => (norm_rayExit (hc1 a k) fun e' => hU k (by rw [e'])).le) fun k => ?_
  refine continuousOn_rayExit.comp (f := fun q : A × ℂ => (c q.1 k, q.2))
    (((continuous_apply k).comp (hc.comp continuous_fst)).continuousOn.prodMk continuousOn_snd) ?_
  exact fun q hq e' => hq.2 k (by rw [show q.2 = c q.1 k from e'])

/-- **The stages move continuously.** -/
theorem continuousOn_slide [T2Space X] [Finite κ] {c : κ → ℂ} (hc : ∀ k, ‖c k‖ < 1) :
    ContinuousOn (fun q : unitInterval × X => slide e c q.1 q.2)
      {q | ∀ k, q.2 ≠ (e k).symm (c k)} := by
  refine continuousOn_discMap he hd (F := fun (τ : unitInterval) k u =>
      u + ((τ : ℝ) : ℂ) * (rayExit (c k) u - u))
    (fun τ k u hu => by simp [rayExit_of_norm_eq_one (hc k) hu]) (fun τ k u hu hU => ?_)
    fun k => ?_
  · have hn := norm_rayExit (hc k) (u := u) fun e' => hU k (by rw [e'])
    have := (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem (mem_closedBall_zero_iff.2 hu)
      (mem_closedBall_zero_iff.2 hn.le) τ.2
    rw [mem_closedBall_zero_iff, Complex.real_smul] at this
    exact this
  · refine ContinuousOn.add continuousOn_snd (ContinuousOn.mul ?_ (ContinuousOn.sub ?_
      continuousOn_snd))
    · exact (Complex.continuous_ofReal.comp
        (continuous_subtype_val.comp continuous_fst)).continuousOn
    · exact continuousOn_rayExit.comp (f := fun q : unitInterval × ℂ => (c k, q.2))
        (continuousOn_const.prodMk continuousOn_snd) fun q hq e' => hq.2 k
          (by rw [show q.2 = c k from e'])

/-- A stage does not bring a point nearer to the centre of its disc. -/
theorem slide_mem_disc {c : κ → ℂ} {k : κ} (hc : ‖c k‖ < 1) {u : ℂ} (hu : ‖u‖ ≤ 1)
    (hne : u ≠ c k) {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) :
    ∃ v, ‖v‖ ≤ 1 ∧ slide e c τ ((e k).symm u) = (e k).symm v ∧ ‖u - c k‖ ≤ ‖v - c k‖ := by
  refine ⟨u + (τ : ℂ) * (rayExit (c k) u - u), ?_, ?_, ?_⟩
  · have := (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem (mem_closedBall_zero_iff.2 hu)
      (mem_closedBall_zero_iff.2 (norm_rayExit hc hne).le) hτ
    rw [mem_closedBall_zero_iff, Complex.real_smul] at this
    exact this
  · rw [slide, discMap_of_mem hd (k := k) ⟨u, mem_closedBall_zero_iff.2 hu, rfl⟩,
      (e k).right_inv (he k (mem_closedBall_zero_iff.2 hu))]
  · obtain ⟨t, ht, hte⟩ := exists_rayExit_eq_add hne hu
    rw [hte, show u + (τ : ℂ) * (c k + (t : ℂ) * (u - c k) - u) - c k =
      ((1 + τ * (t - 1) : ℝ) : ℂ) * (u - c k) by push_cast; ring, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (by nlinarith [hτ.1])]
    exact le_mul_of_one_le_left (norm_nonneg _) (by nlinarith [hτ.1])

end FloerTheory.NegativeDefinite

end
