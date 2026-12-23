/-
A disk between the unit circle and a segment that ends on it: one generator, and a class of
disks from the generator to itself that crosses the inside of the circle.
-/
import Canon.HeegaardFloer.Holomorphic.LinkComplex
import Canon.Lemmas.HeegaardFloer.BigonMultiplicity
import Canon.Lemmas.HeegaardFloer.PlaneModel

/-!
# The unit circle and a segment that ends on it

In the complex plane, seen as its own first symmetric product, the unit circle and the segment
`[-1, 0]` of the real axis meet in the point `-1` only, an end of the segment.

* There is one generator (`HeegaardFloer.FoldedDisk.circleTorus_inter_segmentTorus`).
* The segment has no tangent line at its end, so no Whitney disk between the two curves has a
  Maslov index (`HeegaardFloer.FoldedDisk.not_hasClassMaslovIndex`): no disk is counted.
* Folding the unit disc onto its right half and squaring gives a Whitney disk from the generator
  to itself, `HeegaardFloer.FoldedDisk.foldSq`: the boundary arc on the circle runs once around
  it and the other arc runs along the segment and back.  It has multiplicity one at the squares
  of the points of the open right half of the disc, and multiplicity zero outside the closed
  disc (`HeegaardFloer.FoldedDisk.hasClassMultiplicity_foldClass_of_inside`,
  `HeegaardFloer.FoldedDisk.hasClassMultiplicity_foldClass_of_outside`).
* Every class has multiplicity zero outside the closed disc, where the boundary of a disk does
  not wind (`HeegaardFloer.FoldedDisk.eq_zero_of_hasClassMultiplicity_of_one_lt`).

So a basepoint inside the circle and a basepoint outside are separated by a class of disks from
the generator to itself, and two basepoints outside are not.
-/

namespace HeegaardFloer

namespace FoldedDisk

open scoped Manifold ContDiff Topology

open Complex Metric ModelDisk PlaneModel

/-- The torus of the unit circle in the model `ℂ^1` of the first symmetric product of the
plane. -/
abbrev circleTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)

/-- The torus of the segment `[-1, 0]` of the real axis in the model. -/
abbrev segmentTorus : Set (Fin 1 → ℂ) :=
  torus.model (fun p : Fin 1 → ℂ => p) (fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0})

/-- The unit circle and the segment `[-1, 0]` meet in the point `-1` only. -/
theorem circleTorus_inter_segmentTorus : circleTorus ∩ segmentTorus = {fun _ => -1} := by
  rw [circleTorus, segmentTorus, torus_eq, torus_eq]
  ext p
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, mem_sphere_iff_norm, sub_zero,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    have h5 : ((p 0).re + 1) * ((p 0).re - 1) = 0 := by
      have := Complex.sq_norm (p 0)
      rw [h1, Complex.normSq_apply, h2] at this
      nlinarith
    have h6 : (p 0).re = -1 := by
      rcases mul_eq_zero.1 h5 with h | h <;> linarith
    funext k
    rw [Subsingleton.elim k 0]
    exact Complex.ext (by simp [h6]) (by simp [h2])
  · rintro rfl
    simp

/-- There is exactly one generator. -/
theorem nonempty_unique_generator : Nonempty (Unique ↥(circleTorus ∩ segmentTorus)) := by
  rw [circleTorus_inter_segmentTorus]
  exact ⟨Set.uniqueSingleton _⟩

/-- The generator `-1`. -/
noncomputable abbrev gen : ↥(circleTorus ∩ segmentTorus) :=
  ⟨fun _ => -1, by rw [circleTorus_inter_segmentTorus]; rfl⟩

/-! ### No Maslov index -/

/-- At its end `-1` the segment `[-1, 0]` has no tangent vector other than zero: a path in the
segment through the end has its real part smallest there. -/
theorem eq_zero_of_isTangentVector_segment {τ : ℂ}
    (h : IsTangentVector {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0} (-1 : ℂ) τ) : τ = 0 := by
  rw [isTangentVector_plane_iff] at h
  obtain ⟨γ, h0, hγ, -, hd⟩ := h
  have h1 : HasDerivAt (fun t => (γ t).im) τ.im 0 := imCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have h2 : HasDerivAt (fun t => (γ t).im) 0 0 := by
    have e : (fun t => (γ t).im) = fun _ => (0 : ℝ) := funext fun t => (hγ t).1
    rw [e]
    exact hasDerivAt_const 0 0
  have h3 : HasDerivAt (fun t => (γ t).re) τ.re 0 := reCLM.hasFDerivAt.comp_hasDerivAt 0 hd
  have hmin : IsLocalMin (fun t => (γ t).re) 0 := by
    refine Filter.Eventually.of_forall fun t => ?_
    have := (hγ t).2.1
    simpa [h0] using this
  exact Complex.ext (hmin.hasDerivAt_eq_zero h3) (h1.unique h2)

/-- No disk from the generator has a Maslov index: the corner angle at the generator is not
defined. -/
theorem not_hasMaslovIndex (y : Fin 1 → ℂ) (u : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)) (μ : ℤ) :
    ¬ HasMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0}) (fun _ => -1) y u μ := by
  rintro ⟨Ψ, ϑα, ϑβ, Θx, Θy, -, -, -, ⟨p, ta, tb, hp, h, -⟩, -, -⟩
  obtain ⟨-, -, -, htb, hne⟩ := h 0
  have hp0 : p 0 = -1 := congrFun hp 0
  rw [hp0, Set.iUnion_const] at htb
  exact hne (eq_zero_of_isTangentVector_segment htb)

/-- No class of Whitney disks between two generators has a Maslov index. -/
theorem not_hasClassMaslovIndex (x y : ↥(circleTorus ∩ segmentTorus))
    (φ : WhitneyClass circleTorus segmentTorus (x : Fin 1 → ℂ) (y : Fin 1 → ℂ)) (μ : ℤ) :
    ¬ HasClassMaslovIndex (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0}) φ μ := by
  obtain ⟨x, hx⟩ := x
  have hx' : x = fun _ => -1 := by
    have h := hx
    rw [circleTorus_inter_segmentTorus] at h
    exact h
  subst hx'
  rintro ⟨u, -, -, hμ⟩
  exact not_hasMaslovIndex _ u μ hμ

/-! ### The folded disk -/

/-- The closed unit disc folded onto its right half and squared: the right half of the disc is
opened to the whole disc, and the left half is sent to the segment `[-1, 0]`. -/
noncomputable def foldSq : C(closedBall (0 : ℂ) 1, ℂ) :=
  ⟨fun z => rightBigon z ^ 2, by fun_prop⟩

/-- The folded disk `foldSq` sends `z` to the square of `rightBigon z`. -/
theorem foldSq_apply (z : closedBall (0 : ℂ) 1) : foldSq z = rightBigon z ^ 2 := rfl

/-- The extension `diskExtension foldSq` of the folded disk to the plane is the square of the
extension `diskExtension rightBigon`. -/
theorem diskExtension_foldSq (z : ℂ) :
    diskExtension foldSq z = diskExtension rightBigon z ^ 2 := by
  unfold diskExtension
  split_ifs <;> rfl

/-- The folded disk is a Whitney disk from `-1` to `-1` between the unit circle and the segment
`[-1, 0]`. -/
theorem isWhitneyDisk_foldSq :
    IsWhitneyDisk (sphere (0 : ℂ) 1) {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0} (-1) (-1)
      foldSq := by
  refine ⟨fun z hz => ?_, fun z hz => ?_, fun z hz hr => ?_, fun z hz hr => ?_⟩
  · rw [foldSq_apply, rightBigon_of_re_nonneg (by rw [hz]; simp), hz, neg_sq, I_sq]
  · rw [foldSq_apply, rightBigon_of_re_nonneg (by rw [hz]; simp), hz, I_sq]
  · rw [foldSq_apply, rightBigon_of_re_nonneg hr, mem_sphere_zero_iff_norm, norm_pow, hz,
      one_pow]
  · have h1 : rightBigon z = ((z : ℂ).im : ℂ) * I := by
      rw [rightBigon_apply, max_eq_right hr]
      simp
    have h2 : foldSq z = ((-((z : ℂ).im ^ 2) : ℝ) : ℂ) := by
      rw [foldSq_apply, h1, mul_pow, I_sq]
      push_cast
      ring
    have h3 : (z : ℂ).im ^ 2 ≤ 1 := by
      have := Complex.sq_norm (z : ℂ)
      rw [hz, Complex.normSq_apply] at this
      nlinarith [sq_nonneg (z : ℂ).re]
    rw [h2]
    refine ⟨Complex.ofReal_im _, ?_, ?_⟩
    · rw [Complex.ofReal_re]
      linarith
    · rw [Complex.ofReal_re]
      nlinarith [sq_nonneg (z : ℂ).im]

/-- The folded disk has multiplicity one, and no other multiplicity, at the square of every
point of the open right half of the unit disc: it takes this value once, at the point itself,
where it is the squaring map. -/
theorem hasMultiplicity_foldSq_iff {ζ₀ : ℂ} (h₀ : 0 < ζ₀.re) (h₁ : ‖ζ₀‖ < 1) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) (ζ₀ ^ 2) (planeDisk foldSq) n ↔ n = 1 := by
  have hne : ζ₀ ≠ 0 := fun h => by rw [h] at h₀; simp at h₀
  have hpre : ∀ z ∈ closedBall (0 : ℂ) 1, diskExtension foldSq z = ζ₀ ^ 2 ↔ z = ζ₀ := by
    intro z hz
    rw [diskExtension_foldSq]
    constructor
    · intro h
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h' | h'
      · exact (diskExtension_rightBigon_eq_iff h₀ hz).1 h'
      · exfalso
        have h2 : 0 ≤ (diskExtension rightBigon z).re := by
          rw [diskExtension_rightBigon hz]
          simp
        rw [h', neg_re] at h2
        linarith
    · rintro rfl
      rw [(diskExtension_rightBigon_eq_iff h₀ hz).2 rfl]
  have hd : HasDerivAt (diskExtension foldSq) (2 * ζ₀) ζ₀ := by
    have h1 : HasDerivAt (fun z : ℂ => z ^ 2) (2 * ζ₀) ζ₀ := by
      simpa using hasDerivAt_pow 2 ζ₀
    refine h1.congr_of_eventuallyEq ?_
    have e1 : ∀ᶠ z in 𝓝 ζ₀, z ∈ ball (0 : ℂ) 1 := isOpen_ball.mem_nhds (by simpa using h₁)
    have e2 : ∀ᶠ z in 𝓝 ζ₀, 0 < z.re := (isOpen_lt continuous_const continuous_re).mem_nhds h₀
    filter_upwards [e1, e2] with z hz1 hz2
    rw [diskExtension_foldSq, diskExtension_rightBigon (ball_subset_closedBall hz1),
      max_eq_left hz2.le, Complex.re_add_im]
  refine hasMultiplicity_iff_of_crossing h₁ hpre (hd.hasFDerivAt.restrictScalars ℝ) (ε := 1)
    (Or.inl rfl) ?_
  rw [Int.cast_one, one_mul, ModelDisk.det_restrictScalars_toSpanSingleton]
  exact normSq_pos.2 (mul_ne_zero two_ne_zero hne)

/-- The folded disk has multiplicity zero, and no other multiplicity, at every point outside the
closed unit disc: it does not meet them. -/
theorem hasMultiplicity_foldSq_iff_of_one_lt {w : ℂ} (hw : 1 < ‖w‖) {n : ℤ} :
    HasMultiplicity (fun p : Fin 1 → ℂ => p) w (planeDisk foldSq) n ↔ n = 0 := by
  refine hasMultiplicity_iff_of_forall_ne fun z hz => ?_
  have h1 : ‖foldSq z‖ ≤ 1 := by
    rw [foldSq_apply, norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (norm_rightBigon_le z)
  rw [hz] at h1
  linarith

/-- The class of the folded disk among the Whitney disks from the generator to itself. -/
noncomputable def foldClass :
    WhitneyClass circleTorus segmentTorus (fun _ => -1) (fun _ => -1) :=
  Quot.mk _ ⟨planeDisk foldSq, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_foldSq⟩

/-- The class of the folded disk has multiplicity one at the square of every point of the open
right half of the unit disc. -/
theorem hasClassMultiplicity_foldClass_of_inside {ζ₀ : ℂ} (h₀ : 0 < ζ₀.re) (h₁ : ‖ζ₀‖ < 1) :
    HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0}) (ζ₀ ^ 2) foldClass 1 :=
  ⟨planeDisk foldSq, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_foldSq, rfl,
    (hasMultiplicity_foldSq_iff h₀ h₁).2 rfl⟩

/-- The class of the folded disk has multiplicity zero at every point outside the closed unit
disc. -/
theorem hasClassMultiplicity_foldClass_of_outside {w : ℂ} (hw : 1 < ‖w‖) :
    HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0}) w foldClass 0 :=
  ⟨planeDisk foldSq, isWhitneyDisk_planeDisk_iff.2 isWhitneyDisk_foldSq, rfl,
    (hasMultiplicity_foldSq_iff_of_one_lt hw).2 rfl⟩

/-! ### Multiplicities outside the circle -/

/-- A function on the unit circle with values in the closed unit disc does not wind around a
point outside the disc. -/
theorem hasWinding_sub_of_norm_le {f : ℂ → ℂ} (hc : ContinuousOn f (sphere 0 1))
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ 1) {w₀ : ℂ} (hw : 1 < ‖w₀‖) :
    HasWinding (fun z => f z - w₀) 0 := by
  have hw0 : w₀ ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans hw)
  have h1 : HasWinding (fun z => 1 - f z / w₀) 0 := by
    refine hasWinding_of_re_pos ((continuousOn_const.sub (hc.div_const w₀))) fun z hz => ?_
    have h2 : (f z / w₀).re ≤ ‖f z / w₀‖ := Complex.re_le_norm _
    have h3 : ‖f z / w₀‖ < 1 := by
      rw [norm_div, div_lt_one (zero_lt_one.trans hw)]
      exact (hf z hz).trans_lt hw
    rw [sub_re, one_re]
    linarith
  have h4 := (hasWinding_const (neg_ne_zero.2 hw0)).mul h1
  rw [add_zero] at h4
  refine h4.congr fun z _ => ?_
  field_simp
  ring

/-- A Whitney disk between the unit circle and the segment `[-1, 0]` has multiplicity zero at
every point outside the closed unit disc at which it has a multiplicity: its boundary stays in
the disc. -/
theorem eq_zero_of_hasMultiplicity_of_one_lt {U : C(closedBall (0 : ℂ) 1, Fin 1 → ℂ)}
    {x y : Fin 1 → ℂ} (hU : IsWhitneyDisk circleTorus segmentTorus x y U) {p : ℂ}
    (hp : 1 < ‖p‖) {n : ℤ} (h : HasMultiplicity (fun p : Fin 1 → ℂ => p) p U n) : n = 0 := by
  refine (hasWinding_of_hasMultiplicity_eval h).unique (hasWinding_sub_of_norm_le
    ((continuousOn_diskExtension _).mono sphere_subset_closedBall) (fun z hz => ?_) hp)
  have hz' : z ∈ closedBall (0 : ℂ) 1 := by
    rw [mem_closedBall_zero_iff]
    exact hz.le
  rw [diskExtension_of_mem _ hz']
  change ‖U ⟨z, hz'⟩ 0‖ ≤ 1
  obtain ⟨-, -, hα, hβ⟩ := hU
  rcases le_total 0 z.re with hr | hr
  · have h1 := hα ⟨z, hz'⟩ hz hr
    rw [circleTorus, torus_eq] at h1
    exact (mem_sphere_zero_iff_norm.1 h1).le
  · have h1 := hβ ⟨z, hz'⟩ hz hr
    rw [segmentTorus, torus_eq] at h1
    obtain ⟨h2, h3, h4⟩ := h1
    have h5 : ‖U ⟨z, hz'⟩ 0‖ ^ 2 ≤ 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply, h2]
      nlinarith
    nlinarith [norm_nonneg (U ⟨z, hz'⟩ 0)]

/-- A class of Whitney disks between the unit circle and the segment `[-1, 0]` has multiplicity
zero at every point outside the closed unit disc at which it has a multiplicity. -/
theorem eq_zero_of_hasClassMultiplicity_of_one_lt {x y : Fin 1 → ℂ}
    {φ : WhitneyClass circleTorus segmentTorus x y} {p : ℂ} (hp : 1 < ‖p‖) {n : ℤ}
    (h : HasClassMultiplicity (fun p : Fin 1 → ℂ => p) (fun _ => sphere (0 : ℂ) 1)
      (fun _ => {v : ℂ | v.im = 0 ∧ -1 ≤ v.re ∧ v.re ≤ 0}) p φ n) : n = 0 := by
  obtain ⟨U, hU, -, hn⟩ := h
  exact eq_zero_of_hasMultiplicity_of_one_lt hU hp hn

end FoldedDisk

end HeegaardFloer
