/-
A closed smooth hypersurface of a vector space is the zero set of one function.
-/
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Surface.FlatCover.Parity.Glue
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Closed hypersurfaces have two sides

A closed subset of a finite-dimensional real vector space that is near each of its points the zero
set of a smooth function with nonzero differential is the zero set of one smooth function on the
whole space, with nonzero differential along it.  The signs of the local functions agree up to
sign near common points, so they glue to a locally constant function off the set, and the sizes of
the local functions are added with a partition of unity.

## Main definitions and results

* `FurtherNotions.IsHypersurface S`: the local condition.
* `FurtherNotions.IsHypersurface.exists_isSubmersiveLevelSet`: the function.
-/

open Set Filter Topology Metric
open scoped ContDiff Manifold

noncomputable section

namespace FurtherNotions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Near each of its points the set `S` is the zero set of a smooth function whose differential
at the point is not zero. -/
def IsHypersurface (S : Set E) : Prop :=
  ∀ p ∈ S, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ p ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
    (∀ x ∈ U, x ∈ S ↔ f x = 0) ∧ fderiv ℝ f p ≠ 0

/-- The sign of a real number, `1` at zero. -/
def unitSign (r : ℝ) : ℤˣ := if r < 0 then -1 else 1

/-- A number is its sign times its absolute value. -/
theorem unitSign_mul_abs (r : ℝ) : ((unitSign r : ℤ) : ℝ) * |r| = r := by
  unfold unitSign
  split_ifs with h
  · simp [abs_of_neg h]
  · simp [abs_of_nonneg (not_lt.1 h)]

/-- Positive numbers have the sign `1`. -/
theorem unitSign_of_pos {r : ℝ} (h : 0 < r) : unitSign r = 1 := if_neg h.not_gt

/-- Negative numbers have the sign `-1`. -/
theorem unitSign_of_neg {r : ℝ} (h : r < 0) : unitSign r = -1 := if_pos h

/-- A function that vanishes with nonzero differential takes both signs near the point. -/
theorem frequently_neg {f : E → ℝ} {p : E} (h0 : f p = 0) (hdf : fderiv ℝ f p ≠ 0) :
    ∃ᶠ z in 𝓝 p, f z < 0 := by
  intro h
  refine hdf (IsLocalMin.fderiv_eq_zero ?_)
  filter_upwards [h] with z hz
  rw [h0]
  exact not_lt.1 hz

/-- The complement of a hypersurface is dense. -/
theorem IsHypersurface.dense_compl {S : Set E} (hS : IsHypersurface S) : Dense Sᶜ := by
  intro p
  by_cases hp : p ∈ S
  · obtain ⟨U, f, hU, hpU, -, hz, hdf⟩ := hS p hp
    refine mem_closure_iff_frequently.2 (((frequently_neg ((hz p hpU).1 hp) hdf).and_eventually
      (hU.mem_nhds hpU)).mono fun x hx hxS => hx.1.ne ((hz x hx.2).1 hxS))
  · exact subset_closure hp

variable [FiniteDimensional ℝ E]

/-- **The sides of a regular zero set are connected.** -/
theorem exists_isPreconnected_sides {U : Set E} {f : E → ℝ} {p : E} (hU : U ∈ 𝓝 p)
    (hf : ContDiffAt ℝ ∞ f p) (hdf : fderiv ℝ f p ≠ 0) :
    ∃ R ∈ 𝓝 p, R ⊆ U ∧ IsPreconnected (R ∩ {z | 0 < f z}) ∧ IsPreconnected (R ∩ {z | f z < 0}) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hfs : HasStrictFDerivAt f (fderiv ℝ f p) p := hf.hasStrictFDerivAt (by simp)
  have hr : (fderiv ℝ f p).range = ⊤ := LinearMap.range_eq_top.2
    (LinearMap.surjective (f := (fderiv ℝ f p).toLinearMap) fun h =>
      hdf (by ext v; exact congr($h v)))
  let e := hfs.implicitToOpenPartialHomeomorph f (fderiv ℝ f p) hr
  have hpe : p ∈ e.source := hfs.mem_implicitToOpenPartialHomeomorph_source hr
  have he : ∀ x, (e x).1 = f x := fun x => hfs.implicitToOpenPartialHomeomorph_fst hr x
  have hmem : e.target ∩ e.symm ⁻¹' U ∈ 𝓝 (e p) :=
    inter_mem (e.open_target.mem_nhds (e.map_source hpe))
    ((e.continuousAt_symm (e.map_source hpe)).preimage_mem_nhds (by rwa [e.left_inv hpe]))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hmem
  have hfq : ∀ q ∈ ball (e p) ε, f (e.symm q) = q.1 := fun q hq => by
    rw [← he, e.right_inv (hball hq).1]
  have hcont : ContinuousOn e.symm (ball (e p) ε) :=
    e.symm.continuousOn.mono fun q hq => (hball hq).1
  have key : ∀ T : Set ℝ, Convex ℝ T → IsPreconnected (e.symm '' ball (e p) ε ∩ f ⁻¹' T) := by
    intro T hT
    have hset : e.symm '' ball (e p) ε ∩ f ⁻¹' T = e.symm '' (ball (e p) ε ∩ Prod.fst ⁻¹' T) := by
      ext z
      constructor
      · rintro ⟨⟨q, hq, rfl⟩, hz⟩
        exact ⟨q, ⟨hq, by rwa [mem_preimage, hfq q hq] at hz⟩, rfl⟩
      · rintro ⟨q, ⟨hq, hq1⟩, rfl⟩
        exact ⟨⟨q, hq, rfl⟩, by rwa [mem_preimage, hfq q hq]⟩
    rw [hset]
    have hconv : Convex ℝ (ball (e p) ε ∩ Prod.fst ⁻¹' T) :=
      (convex_ball _ _).inter (hT.linear_preimage (LinearMap.fst ℝ ℝ _))
    exact hconv.isPreconnected.image _ (hcont.mono inter_subset_left)
  refine ⟨e.symm '' ball (e p) ε, ?_, ?_, key (Ioi 0) (convex_Ioi 0), key (Iio 0) (convex_Iio 0)⟩
  · have := e.symm.image_mem_nhds (e.map_source hpe) (ball_mem_nhds (e p) hε)
    rwa [e.left_inv hpe] at this
  · rintro _ ⟨q, hq, rfl⟩
    exact (hball hq).2

/-- Two functions with the same zero set near a common zero, where their differentials are not
zero, have there the same sign up to a factor. -/
theorem sameSide_unitSign {S : Set E} {f g : E → ℝ} {p : E} (hf : ContDiffAt ℝ ∞ f p)
    (hdf : fderiv ℝ f p ≠ 0) (hSf : ∀ᶠ x in 𝓝 p, x ∈ S ↔ f x = 0)
    (hg : ∀ᶠ x in 𝓝 p, ContinuousAt g x)
    (hdg : fderiv ℝ g p ≠ 0) (hSg : ∀ᶠ x in 𝓝 p, x ∈ S ↔ g x = 0) (hp : p ∈ S) :
    Parity.SameSide S (fun x => unitSign (f x)) (fun x => unitSign (g x)) p := by
  obtain ⟨R, hR, hRU, hpos, hneg⟩ := exists_isPreconnected_sides (hSf.and (hSg.and hg)) hf hdf
  have hfR : ∀ x ∈ R, x ∈ S ↔ f x = 0 := fun x hx => (hRU hx).1
  have hgR : ∀ x ∈ R, x ∈ S ↔ g x = 0 := fun x hx => (hRU hx).2.1
  have hcR : ContinuousOn g R := fun x hx => (hRU hx).2.2.continuousWithinAt
  -- on a connected side the second function has one sign
  have side : ∀ T ⊆ R, IsPreconnected T → (∀ x ∈ T, f x ≠ 0) →
      (∀ x ∈ T, 0 < g x) ∨ ∀ x ∈ T, g x < 0 := by
    intro T hTR hT hT0
    have h0 : (0 : ℝ) ∉ g '' T := by
      rintro ⟨x, hx, h⟩
      exact hT0 x hx ((hfR x (hTR hx)).1 ((hgR x (hTR hx)).2 h))
    have hI := (hT.image g (hcR.mono hTR)).ordConnected
    by_contra! h
    obtain ⟨⟨x, hx, hgx⟩, y, hy, hgy⟩ := h
    exact h0 (hI.out (mem_image_of_mem g hx) (mem_image_of_mem g hy) ⟨hgx, hgy⟩)
  have h0g : g p = 0 := (hSg.self_of_nhds).1 hp
  have ev : ∀ (σ : ℤˣ), (∀ x ∈ R, 0 < f x → unitSign (g x) = σ) →
      (∀ x ∈ R, f x < 0 → unitSign (g x) = -σ) →
      Parity.SameSide S (fun x => unitSign (f x)) (fun x => unitSign (g x)) p := by
    intro σ h1 h2
    refine ⟨σ, mem_of_superset hR fun x hx hxS => ?_⟩
    rcases lt_trichotomy (f x) 0 with h | h | h
    · simp only [h2 x hx h, unitSign_of_neg h, mul_neg, mul_one]
    · exact absurd ((hfR x hx).2 h) hxS
    · simp only [h1 x hx h, unitSign_of_pos h, mul_one]
  have hR' : ∀ᶠ x in 𝓝 p, x ∈ R := hR
  rcases side _ inter_subset_left hpos fun x hx => ne_of_gt hx.2 with h1 | h1 <;>
    rcases side _ inter_subset_left hneg fun x hx => ne_of_lt hx.2 with h2 | h2
  · obtain ⟨x, hx, hxR⟩ := ((frequently_neg h0g hdg).and_eventually hR').exists
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact absurd (h2 x ⟨hxR, h⟩) hx.not_gt
    · exact absurd ((hgR x hxR).1 ((hfR x hxR).2 h)) hx.ne
    · exact absurd (h1 x ⟨hxR, h⟩) hx.not_gt
  · exact ev 1 (fun x hx h => unitSign_of_pos (h1 x ⟨hx, h⟩)) fun x hx h =>
      unitSign_of_neg (h2 x ⟨hx, h⟩)
  · exact ev (-1) (fun x hx h => unitSign_of_neg (h1 x ⟨hx, h⟩)) fun x hx h => by
      rw [neg_neg]; exact unitSign_of_pos (h2 x ⟨hx, h⟩)
  · have hdg' : fderiv ℝ (-g) p ≠ 0 := by
      rw [fderiv_neg]; exact neg_ne_zero.2 hdg
    obtain ⟨x, hx, hxR⟩ :=
      ((frequently_neg (f := -g) (by simp [h0g]) hdg').and_eventually hR').exists
    have hx : 0 < g x := by simpa using hx
    rcases lt_trichotomy (f x) 0 with h | h | h
    · exact absurd (h2 x ⟨hxR, h⟩) hx.not_gt
    · exact absurd ((hgR x hxR).1 ((hfR x hxR).2 h)) hx.ne'
    · exact absurd (h1 x ⟨hxR, h⟩) hx.not_gt

/-- **A closed hypersurface is one zero set.** -/
theorem IsHypersurface.exists_isSubmersiveLevelSet {S : Set E} (hS : IsHypersurface S)
    (hc : IsClosed S) : ∃ G : E → ℝ, Manifold.IsSubmersiveLevelSet S G := by
  classical
  -- local functions whose differential does not vanish on their domain
  have hloc : ∀ p : S, ∃ (U : Set E) (f : E → ℝ), IsOpen U ∧ (p : E) ∈ U ∧ ContDiffOn ℝ ∞ f U ∧
      (∀ x ∈ U, x ∈ S ↔ f x = 0) ∧ ∀ x ∈ U, fderiv ℝ f x ≠ 0 := fun p => by
    obtain ⟨U, f, hU, hpU, hf, hz, hdf⟩ := hS p p.2
    exact ⟨U ∩ fderiv ℝ f ⁻¹' {0}ᶜ, f, (hf.continuousOn_fderiv_of_isOpen hU
      (by simp)).isOpen_inter_preimage hU isOpen_compl_singleton, ⟨hpU, hdf⟩,
      hf.mono inter_subset_left, fun x hx => hz x hx.1, fun x hx => hx.2⟩
  choose U f hU hpU hf hz hdf using hloc
  have hfx : ∀ p, ∀ x ∈ U p, ContDiffAt ℝ ∞ (f p) x := fun p x hx =>
    (hf p).contDiffAt ((hU p).mem_nhds hx)
  -- the cover of the space by their domains and the complement
  let V : Option S → Set E := fun i => i.elim Sᶜ U
  let g : Option S → E → ℝ := fun i => i.elim (fun _ => 1) f
  have hV : ∀ i, IsOpen (V i) := fun i => by
    cases i with
    | none => exact hc.isOpen_compl
    | some p => exact hU p
  have hcov : ∀ x, ∃ i, x ∈ V i := fun x => by
    by_cases hx : x ∈ S
    exacts [⟨some ⟨x, hx⟩, hpU ⟨x, hx⟩⟩, ⟨none, hx⟩]
  have hgx : ∀ i, ∀ x ∈ V i, ContDiffAt ℝ ∞ (g i) x := fun i x hx => by
    cases i with
    | none => exact contDiffAt_const
    | some p => exact hfx p x hx
  have hg0 : ∀ i, ∀ x ∈ V i, x ∈ S ↔ g i x = 0 := fun i x hx => by
    cases i with
    | none => exact iff_of_false hx one_ne_zero
    | some p => exact hz p x hx
  have hconst : ∀ i, ∀ x ∈ V i \ S, ∀ᶠ y in 𝓝 x, unitSign (g i y) = unitSign (g i x) := by
    rintro i x ⟨hx, hxS⟩
    have hc := (hgx i x hx).continuousAt
    rcases lt_or_gt_of_ne (mt (hg0 i x hx).2 hxS) with h | h
    · filter_upwards [hc.eventually (gt_mem_nhds h)] with y hy
      rw [unitSign_of_neg hy, unitSign_of_neg h]
    · filter_upwards [hc.eventually (lt_mem_nhds h)] with y hy
      rw [unitSign_of_pos hy, unitSign_of_pos h]
  have hcompat : ∀ i j, ∀ x ∈ V i ∩ V j,
      Parity.SameSide S (fun y => unitSign (g i y)) (fun y => unitSign (g j y)) x := by
    rintro i j x ⟨hi, hj⟩
    by_cases hxS : x ∈ S
    · match i, j, hi, hj with
      | some p, some q, hi, hj =>
        exact sameSide_unitSign (hfx p x hi) (hdf p x hi)
          (mem_of_superset ((hU p).mem_nhds hi) (hz p))
          (mem_of_superset ((hU q).mem_nhds hj) fun y hy => (hfx q y hy).continuousAt) (hdf q x hj)
          (mem_of_superset ((hU q).mem_nhds hj) (hz q)) hxS
      | none, _, hi, _ => exact absurd hxS hi
      | _, none, _, hj => exact absurd hxS hj
    · exact .of_eventually_eq (hconst i x ⟨hi, hxS⟩) (hconst j x ⟨hj, hxS⟩)
  obtain ⟨s, hs, hsg⟩ := Parity.exists_side hV hcov hc hS.dense_compl hconst hcompat
  -- the sizes of the local functions with the common sign are smooth
  let F : Option S → E → ℝ := fun i x => ((s x : ℤ) : ℝ) * |g i x|
  have hF : ∀ i, ∀ x ∈ V i, ContDiffAt ℝ ∞ (F i) x := by
    intro i x hx
    obtain ⟨σ, hσ⟩ := hsg i x hx
    refine ((contDiffAt_const (c := ((σ : ℤ) : ℝ))).mul (hgx i x hx)).congr_of_eventuallyEq ?_
    filter_upwards [hσ, (hV i).mem_nhds hx] with y hy hyV
    by_cases hyS : y ∈ S
    · simp [F, (hg0 i y hyV).1 hyS]
    · simp only [F, hy hyS]
      conv_rhs => rw [← unitSign_mul_abs (g i y)]
      push_cast
      ring
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, E) isClosed_univ V hV
    fun x _ => mem_iUnion.2 (hcov x)
  have hρV : ∀ i x, ρ i x ≠ 0 → x ∈ V i := fun i x h => hρ i (subset_tsupport _ h)
  let G : E → ℝ := fun x => ∑ᶠ i, ρ i x • F i x
  have hG : ContDiff ℝ ∞ G := contMDiff_iff_contDiff.1
    (ρ.contMDiff_finsum_smul fun i x hx => (hF i x (hρ i hx)).contMDiffAt)
  -- each summand is bounded by the sum
  have hle : ∀ i x, ρ i x * |g i x| ≤ |G x| := fun i x => by
    have h1 : ((s x : ℤ) : ℝ) * G x = ∑ᶠ i, ρ i x * |g i x| := by
      rw [show ((s x : ℤ) : ℝ) * G x = ∑ᶠ i, ((s x : ℤ) : ℝ) * (ρ i x • F i x) from mul_finsum _ _]
      refine finsum_congr fun i => ?_
      have h2 : ((s x : ℤ) : ℝ) * ((s x : ℤ) : ℝ) = 1 := by
        rcases Int.units_eq_one_or (s x) with h | h <;> simp [h]
      simp only [F, smul_eq_mul]
      linear_combination (ρ i x * |g i x|) * h2
    have h3 : ρ i x * |g i x| ≤ ∑ᶠ i, ρ i x * |g i x| :=
      single_le_finsum (f := fun i => ρ i x * |g i x|) i ((ρ.locallyFinite.point_finite x).subset
        fun i hi h => hi (by simp [h])) fun i => mul_nonneg (ρ.nonneg i x) (abs_nonneg _)
    refine (h3.trans_eq h1.symm).trans ((le_abs_self _).trans_eq ?_)
    rw [abs_mul]
    rcases Int.units_eq_one_or (s x) with h | h <;> simp [h]
  have hmem : ∀ x, x ∈ S ↔ G x = 0 := fun x => by
    constructor
    · intro hx
      refine finsum_eq_zero_of_forall_eq_zero fun i => ?_
      by_cases h : ρ i x = 0
      · simp [h]
      · simp [F, (hg0 i x (hρV i x h)).1 hx]
    · intro h0
      obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
      refine (hg0 i x (hρV i x hi.ne')).2 (abs_nonpos_iff.1 ?_)
      have := hle i x
      rw [h0, abs_zero] at this
      exact nonpos_of_mul_nonpos_right this hi
  refine ⟨G, hmem, hG, fun x hx =>
    LinearMap.surjective (f := (fderiv ℝ G x).toLinearMap) fun h => ?_⟩
  obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ x)
  match i, hi, hρV i x hi.ne' with
  | none, _, hV => exact hV hx
  | some p, hi, hV =>
    have h0 : fderiv ℝ G x = 0 := by
      ext v
      exact congr($h v)
    have hd := (hG.differentiable (by simp) x).hasFDerivAt
    rw [h0, hasFDerivAt_iff_isLittleO] at hd
    refine hdf p x hV (HasFDerivAt.fderiv ?_)
    rw [hasFDerivAt_iff_isLittleO]
    refine (Asymptotics.IsBigO.of_bound (ρ (some p) x / 2)⁻¹ ?_).trans_isLittleO hd
    filter_upwards [((ρ (some p)).contMDiff.continuous.continuousAt (x := x)).eventually
      (lt_mem_nhds (half_lt_self hi))] with y hy
    have h1 := hle (some p) y
    simp only [(hmem x).1 hx, (hz p x hV).1 hx, zero_apply, sub_zero,
      Real.norm_eq_abs]
    rw [inv_mul_eq_div, le_div_iff₀ (half_pos hi), mul_comm]
    exact (mul_le_mul_of_nonneg_right hy.le (abs_nonneg _)).trans h1

end FurtherNotions
