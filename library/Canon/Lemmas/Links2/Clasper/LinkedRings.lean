/-
Two Y-claspers with twisted leaves, of which two leaves are linked.
-/
import Canon.Lemmas.Clasper.IncidenceGraph
import Canon.Lemmas.Links2.Clasper.CollarFraming
import Canon.Lemmas.Links2.Clasper.DisjointAtlas
import Canon.Lemmas.Links2.Clasper.RingY

/-!
# Two linked leaves

The half turn `Clasper.ringSwap` of `ℝ × ℂ` exchanges the height with one of the coordinates of the
plane.  It carries the Y-clasper `Clasper.ringY` to one that is disjoint from it and has a leaf
which runs once through the disc of the first leaf of `Clasper.ringY`.

## Main definitions and results

* `Clasper.swappedY`, `Clasper.linkedY`: the image of the Y-clasper, and the union of the two.
* `Clasper.exists_leafDirection`: the core of a leaf that turns about its core runs around the leaf.
* `Clasper.mapDegree_eq_zero_of_disjoint_swappedY`: the first leaf does not turn about a core that
  bounds a disc in the complement of the first leaf of the image.
-/

open Set Metric Topology
open scoped Manifold ContDiff ComplexConjugate

noncomputable section

namespace Clasper

/-- The half turn `(h, x + iy) ↦ (y, 66/5 - x + ih)` of `ℝ × ℂ`. -/
def ringSwap (p : ℝ × ℂ) : ℝ × ℂ := (p.2.im, ⟨66 / 5 - p.2.re, p.1⟩)

theorem ringSwap_ringSwap (p : ℝ × ℂ) : ringSwap (ringSwap p) = p :=
  Prod.ext rfl (Complex.ext (sub_sub_cancel _ _) rfl)

theorem smoothPosAt_ringSwap (p : ℝ × ℂ) : SmoothPosAt ringSwap p := by
  have e : ringSwap = fun q : ℝ × ℂ =>
      (q.2.im, ((66 / 5 - q.2.re : ℝ) : ℂ) + (q.1 : ℂ) * Complex.I) :=
    funext fun q => Prod.ext rfl (Complex.mk_eq_add_mul_I _ _)
  have hc : ContDiff ℝ ∞ ringSwap := by
    rw [e]
    exact (Complex.imCLM.contDiff.comp contDiff_snd).prodMk
      ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub (Complex.reCLM.contDiff.comp
        contDiff_snd))).add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul contDiff_const))
  refine ⟨hc.contDiffAt, ?_⟩
  have h₀ : HasDerivAt (fun t : ℝ => ringSwap (t, p.2)) (0, Complex.I) p.1 := by
    rw [e]
    refine (HasDerivAt.prodMk (hasDerivAt_const p.1 p.2.im)
      (((hasDerivAt_id p.1).ofReal_comp.mul_const Complex.I).const_add
        ((66 / 5 - p.2.re : ℝ) : ℂ))).congr_deriv ?_
    simp
  have h₁ : HasDerivAt (fun t : ℝ => ringSwap (p.1, (t : ℂ) + (p.2.im : ℂ) * Complex.I))
      (0, -1) p.2.re := by
    rw [e]
    simp only [re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    refine (HasDerivAt.prodMk (hasDerivAt_const p.2.re p.2.im)
      (((hasDerivAt_id p.2.re).const_sub (66 / 5)).ofReal_comp.add_const
        ((p.1 : ℂ) * Complex.I))).congr_deriv ?_
    simp
  have h₂ : HasDerivAt (fun t : ℝ => ringSwap (p.1, (p.2.re : ℂ) + (t : ℂ) * Complex.I))
      (1, 0) p.2.im := by
    rw [e]
    simp only [re_ofReal_add_ofReal_mul_I, im_ofReal_add_ofReal_mul_I]
    exact HasDerivAt.prodMk (hasDerivAt_id p.2.im) (hasDerivAt_const p.2.im _)
  rw [det_fderiv_of_hasDerivAt (hc.differentiable (by simp) p) h₀ h₁ h₂]
  simp

/-- The twist of a point of the standard annulus on the half away from the band. -/
theorem ringTwist_of_re_neg {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) (hre : a.2.re < 0) :
    ringTwist a = ((‖a.2‖ - 2) * (twistMultiplier (planeDirection a.2).im).im,
      ((2 + (‖a.2‖ - 2) * (twistMultiplier (planeDirection a.2).im).re : ℝ) : ℂ) *
        planeDirection a.2) := by
  have h : ringDisplacement a = ((‖a.2‖ - 2 : ℝ) : ℂ) := Complex.ext rfl ha.1.1
  rw [ringTwist, if_pos hre, ringMul, h, mul_comm, Complex.im_ofReal_mul, Complex.re_ofReal_mul]

/-- The twist keeps the half planes bounded by the axis. -/
theorem exists_ringTwist_snd_eq {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) :
    ∃ ρ : ℝ, 0 < ρ ∧ (ringTwist a).2 = ρ * planeDirection a.2 := by
  have h3 := ha.1.2.1
  have h4 : 1 / 2 ≤ ‖a.2‖ := ha.2
  rcases le_or_gt 0 a.2.re with hre | hre
  · rw [ringTwist_of_re_nonneg hre]
    exact ⟨‖a.2‖, by linarith, (norm_mul_planeDirection (norm_pos_iff.1 (by linarith))).symm⟩
  · rw [ringTwist_of_re_neg ha hre]
    refine ⟨_, ?_, rfl⟩
    have h5 := (Complex.abs_re_le_norm _).trans ((norm_twistMultiplier _).trans_le
      (twistFactor_mem (planeDirection a.2).im).2)
    rw [abs_le] at h5
    nlinarith

/-- In the plane through its axis and its band, a twisted annulus is flat. -/
theorem ringTwist_of_im_eq_zero {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) (him : (ringTwist a).2.im = 0) :
    (ringTwist a).1 = 0 ∧ (1 / 2 ≤ (ringTwist a).2.re ∨
      (ringTwist a).2.re ∈ Icc (-(11 / 5)) (-(9 / 5))) := by
  have h3 := ha.1.2.1
  have h4 : 1 / 2 ≤ ‖a.2‖ := ha.2
  rcases le_or_gt 0 a.2.re with hre | hre
  · rw [ringTwist_of_re_nonneg hre] at him ⊢
    refine ⟨ha.1.1, Or.inl (h4.trans_eq ?_)⟩
    rw [← Complex.re_add_im a.2, him, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
      Real.norm_of_nonneg hre, Complex.ofReal_re]
  have h1 := re_sq_add_im_sq (norm_planeDirection (snd_ne_zero_of_mem_leafDomain
    (stdAnnulus_subset ha)))
  have h0 : (planeDirection a.2).im = 0 := by
    obtain ⟨ρ, hρ, h⟩ := exists_ringTwist_snd_eq ha
    rw [h, Complex.im_ofReal_mul] at him
    exact (mul_eq_zero.1 him).resolve_left hρ.ne'
  have h2 : (planeDirection a.2).re = -1 := by
    have h3 : (planeDirection a.2).re ≤ 0 := by
      rw [planeDirection_re]
      exact div_nonpos_of_nonpos_of_nonneg hre.le (norm_nonneg _)
    rw [h0] at h1
    nlinarith
  have h5 : twistMultiplier 0 = ((-(1 / 8) : ℝ) : ℂ) := by
    rw [twistMultiplier, twistFactor_of_abs_le (by norm_num), twistAngle,
      show ((1 : ℝ) / 4 - 0) * 2 = 1 / 2 by norm_num, Skein.smoothTransition_half,
      show -(2 * Real.pi) * (1 / 2) = -Real.pi by ring, Complex.ofReal_neg, neg_mul,
      Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [ringTwist_of_re_neg ha hre, h0, h5, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨mul_zero _, Or.inr ?_⟩
  rw [Complex.re_ofReal_mul, h2]
  constructor <;> linarith

/-- A twisted annulus leaves the plane of height `0` only near its side opposite to the band. -/
theorem ringTwist_fst_ne_zero {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) (h : (ringTwist a).1 ≠ 0) :
    (ringTwist a).2.re ≤ -(17 / 10) := by
  have hre : a.2.re < 0 := by
    by_contra hre
    rw [ringTwist_of_re_nonneg (not_lt.1 hre)] at h
    exact h ha.1.1
  have hn := norm_planeDirection (snd_ne_zero_of_mem_leafDomain (stdAnnulus_subset ha))
  have h3 := ha.1.2.1
  have h4 : 1 / 2 ≤ ‖a.2‖ := ha.2
  rw [ringTwist_of_re_neg ha hre] at h ⊢
  have h5 : |(planeDirection a.2).im| < 1 / 4 := by
    by_contra h5
    rw [twistMultiplier_of_le_abs (not_lt.1 h5), Complex.ofReal_im, mul_zero] at h
    exact h rfl
  have h6 := Complex.abs_re_le_norm (twistMultiplier (planeDirection a.2).im)
  rw [norm_twistMultiplier, twistFactor_of_abs_le h5.le, abs_le] at h6
  have h7 : (planeDirection a.2).re ≤ -(24 / 25) := by
    have h8 := re_sq_add_im_sq hn
    have h9 : (planeDirection a.2).re < 0 := by
      rw [planeDirection_re]
      exact div_neg_of_neg_of_pos hre (by linarith)
    rw [abs_lt] at h5
    nlinarith
  rw [Complex.re_ofReal_mul]
  have h8 : 9 / 5 ≤ 2 + (‖a.2‖ - 2) * (twistMultiplier (planeDirection a.2).im).re := by
    nlinarith
  nlinarith

/-- The part of the Y-clasper with twisted leaves far out in the direction of the slot `0` is its
first leaf. -/
theorem exists_of_mem_ringY_carrier {p : ℝ × ℂ} (hp : p ∈ ringY.carrier) (h : 16 / 5 < p.2.re) :
    ∃ a ∈ stdAnnulus, p = ((ringTwist a).1, 26 / 5 - (ringTwist a).2) ∧
      -3 < (ringTwist a).2.re := by
  have h0 : slotDir 0 = 1 := slotDir_eq_cases 0
  have hmem : p ∈ ringY.leaf (0 : Fin 3) := by
    by_contra hn
    have h1 := re_conj_slotDir_mul_le_of_mem 0 ringY_leaf_subset (Or.inl ⟨hp, hn⟩)
    rw [h0, map_one, one_mul] at h1
    linarith
  obtain ⟨_, ⟨a, ha, rfl⟩, rfl⟩ := hmem
  refine ⟨a, ha, ?_, ?_⟩
  · show slotRot 0 (stdFlip false _) = _
    simp [slotRot, h0, stdFlip]
  · rcases (ringTwist_mem (stdAnnulus_subset ha)).1.1 with h2 | h2
    · linarith [h2.2, (abs_le.1 (Complex.abs_re_le_norm (ringTwist a).2)).1]
    · linarith [h2.2.1]

theorem disjoint_ringSwap_ringY : Disjoint ringY.carrier (ringSwap '' ringY.carrier) := by
  rw [disjoint_left]
  rintro _ hp ⟨q, hq, rfl⟩
  have hbound {p : ℝ × ℂ} (hp : p ∈ ringY.carrier) : p.2.re < 41 / 5 := by
    by_contra h
    obtain ⟨a, -, h1, h2⟩ := exists_of_mem_ringY_carrier hp (by linarith)
    rw [h1] at h
    simp at h
    linarith
  have h1 : (ringSwap q).2.re = 66 / 5 - q.2.re := rfl
  obtain ⟨a, ha, ha1, -⟩ := exists_of_mem_ringY_carrier hp (by linarith [hbound hq])
  obtain ⟨b, hb, rfl, -⟩ := exists_of_mem_ringY_carrier hq (by linarith [hbound hp])
  have h2 : -(ringTwist b).2.im = (ringTwist a).1 := by simpa [ringSwap] using congrArg Prod.fst ha1
  have h3 : (ringTwist b).1 = -(ringTwist a).2.im := by
    simpa [ringSwap] using congrArg (fun p : ℝ × ℂ => p.2.im) ha1
  have h4 : 66 / 5 - (26 / 5 - (ringTwist b).2.re) = 26 / 5 - (ringTwist a).2.re := by
    simpa [ringSwap] using congrArg (fun p : ℝ × ℂ => p.2.re) ha1
  by_cases h0 : (ringTwist a).1 = 0
  · obtain ⟨h5, h6⟩ := ringTwist_of_im_eq_zero hb (by linarith)
    obtain ⟨-, h7⟩ := ringTwist_of_im_eq_zero ha (by linarith)
    rcases h6 with h6 | ⟨h6, h6'⟩ <;> rcases h7 with h7 | ⟨h7, h7'⟩ <;> linarith
  · have h5 := ringTwist_fst_ne_zero ha h0
    have h6 := ringTwist_fst_ne_zero hb fun h => h0 (ringTwist_of_im_eq_zero ha (by linarith)).1
    linarith

/-- The image of the Y-clasper with twisted leaves under the half turn. -/
def swappedY : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  ringY.map stdOr ∅ ringSwap (fun p => (smoothPosAt_ringSwap p).contMDiffAt)
    (Function.LeftInverse.injective ringSwap_ringSwap)
    (fun p => (smoothPosAt_ringSwap p).preservesAt)
    (fun x => by rw [ModelWithCorners.interior_eq_univ]; exact mem_univ _) fun _ => Iff.rfl

theorem carrier_swappedY : swappedY.carrier = ringSwap '' ringY.carrier :=
  GraphClasper.carrier_map ringY _ _ _ _ _

/-- The Y-clasper with twisted leaves together with its image under the half turn. -/
def linkedY : GraphClasper stdOr (∅ : Set (ℝ × ℂ)) :=
  ringY.sum swappedY (Published2.GraphClasper.exists_isSurgeryTube_disjoint
    (carrier_swappedY ▸ disjoint_ringSwap_ringY))

theorem carrier_linkedY : linkedY.carrier = ringY.carrier ∪ swappedY.carrier :=
  GraphClasper.carrier_sum _

theorem leaf_linkedY : linkedY.leaf (Fin.castAdd 3 (0 : Fin 3)) = ringY.leaf (0 : Fin 3) :=
  Fin.append_left ringY.leaf swappedY.leaf (0 : Fin 3)

/-! ### The linking -/

/-- The core of a leaf with a collar that turns about it runs around the leaf: the direction in
which the leaf sees the core from its centre has a degree, and the collar does not turn if this
degree is `0`. -/
theorem exists_leafDirection {M : Type*} [TopologicalSpace M] [T2Space M] {χ e : ℝ × ℂ → M}
    (hχ : ContinuousOn χ leafDomain) (hinj : InjOn χ leafDomain) (he : IsOpenEmbedding e)
    (u : C(Circle, Circle)) {r : ℝ} (hr : 0 < r)
    (hcollar : ∀ z : Circle, ∀ s ∈ Icc 0 r,
      e (-(s * (u z : ℂ).im), (1 + s * (u z : ℂ).re : ℝ) * (z : ℂ)) ∈ χ '' stdAnnulus) :
    ∃ d : C(Circle, Circle),
      (∀ z : Circle, ∃ a ∈ stdAnnulus, e (0, z) = χ a ∧ planeDirection a.2 = d z) ∧
      (Circle.degree d = 0 → Circle.mapDegree u = 0) := by
  have hs : 0 < min r (1 / 20) := lt_min hr (by norm_num)
  set s := min r (1 / 20) with hsdef
  have : CompactSpace stdAnnulus := isCompact_iff_compactSpace.1 isCompact_stdAnnulus
  have hg : IsClosedEmbedding fun a : stdAnnulus => χ a :=
    Continuous.isClosedEmbedding (hχ.comp_continuous continuous_subtype_val fun a =>
      stdAnnulus_subset a.2) fun a b h =>
        Subtype.ext (hinj (stdAnnulus_subset a.2) (stdAnnulus_subset b.2) h)
  have hmem (x : unitInterval × Circle) : ∃ a : stdAnnulus, χ a = e (-((x.1 * s) * (u x.2 : ℂ).im),
      (1 + (x.1 * s) * (u x.2 : ℂ).re : ℝ) * (x.2 : ℂ)) := by
    obtain ⟨a, ha, h⟩ := hcollar x.2 (x.1 * s) ⟨mul_nonneg x.1.2.1 hs.le,
      (mul_le_of_le_one_left hs.le x.1.2.2).trans (min_le_left _ _)⟩
    exact ⟨⟨a, ha⟩, h⟩
  choose Q hQ using hmem
  have hQc : Continuous Q := by
    rw [hg.isInducing.continuous_iff]
    have h1 : (fun a : stdAnnulus => χ a) ∘ Q = fun x => e (-((x.1 * s) * (u x.2 : ℂ).im),
      (1 + (x.1 * s) * (u x.2 : ℂ).re : ℝ) * (x.2 : ℂ)) := funext hQ
    rw [h1]
    have := he.continuous
    fun_prop
  have h0 (a : stdAnnulus) : a.1.2 ≠ 0 := snd_ne_zero_of_mem_leafDomain (stdAnnulus_subset a.2)
  let D : stdAnnulus → Circle := fun a =>
    ⟨planeDirection a.1.2, mem_sphere_zero_iff_norm.2 (norm_planeDirection (h0 a))⟩
  have hD : Continuous D := by
    refine Continuous.subtype_mk (Continuous.div₀ (by fun_prop) (by fun_prop) fun a => ?_) _
    exact_mod_cast norm_ne_zero_iff.2 (h0 a)
  let d (t : unitInterval) : C(Circle, Circle) := ⟨fun z => D (Q (t, z)), by fun_prop⟩
  have hd : Circle.degree (d 0) = Circle.degree (d 1) := Circle.degree_eq_of_homotopic ⟨{
    toFun := fun x => D (Q x)
    continuous_toFun := hD.comp hQc
    map_zero_left := fun _ => rfl
    map_one_left := fun _ => rfl }⟩
  refine ⟨d 0, fun z => ⟨Q (0, z), (Q (0, z)).2, by simp [hQ], rfl⟩, fun hdeg => ?_⟩
  obtain ⟨φ, hφ⟩ := Circle.exists_eq_exp_comp_of_degree_eq_zero (hd.symm.trans hdeg)
  have hρ (x : unitInterval × Circle) :
      (1 - x.1) * ‖(Q (1, x.2)).1.2‖ + x.1 ∈ Icc (1 / 2) (29 / 10) := by
    have h1 := (Q (1, x.2)).2.1.2.1
    have h2 := (Q (1, x.2)).2.2
    have h3 := x.1.2.1
    have h4 := x.1.2.2
    constructor <;> nlinarith
  let P : unitInterval × Circle → ℝ × ℂ := fun x => (x.1 / 2,
    (((1 - x.1) * ‖(Q (1, x.2)).1.2‖ + x.1 : ℝ) : ℂ) * Circle.exp ((1 - x.1) * φ x.2))
  have hn (x) : ‖(P x).2‖ = (1 - x.1) * ‖(Q (1, x.2)).1.2‖ + x.1 := by
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [(hρ x).1])]
  have hP (x) : P x ∈ leafDomain := by
    refine ⟨Or.inl ⟨?_, (hn x).trans_lt ((hρ x).2.trans_lt (by norm_num))⟩,
      ((by norm_num : (2 / 5 : ℝ) < 1 / 2).trans_le (hρ x).1).trans_eq (hn x).symm⟩
    show |(x.1 : ℝ) / 2| < 1
    rw [abs_of_nonneg (by linarith [x.1.2.1])]
    linarith [x.1.2.2]
  refine mapDegree_eq_zero_of_contraction he u hs (min_le_right _ _) (F := fun x => χ (P x))
    (hχ.comp_continuous (by fun_prop) hP) (fun z => ?_) (fun z z' => ?_) fun x hx z h => ?_
  · have h1 : P (0, z) = (Q (1, z)).1 := by
      refine Prod.ext ?_ ?_
      · simp [P, (Q (1, z)).2.1.1]
      · have h2 : (Circle.exp (φ z) : ℂ) = planeDirection (Q (1, z)).1.2 :=
          congrArg (fun c : Circle => (c : ℂ)) (hφ z).symm
        show (((1 - 0) * ‖(Q (1, z)).1.2‖ + 0 : ℝ) : ℂ) * Circle.exp ((1 - 0) * φ z) = _
        rw [sub_zero, one_mul, one_mul, add_zero, h2, norm_mul_planeDirection (h0 _)]
    show χ (P (0, z)) = _
    rw [h1, hQ]
    simp
  · simp [P]
  · obtain ⟨a, ha, h1⟩ := hcollar z 0 ⟨le_rfl, hr.le⟩
    have h2 : P x = a := hinj (hP x) (stdAnnulus_subset ha) (h.trans (by simpa using h1.symm))
    have h3 : (x.1 : ℝ) / 2 = 0 := (congrArg Prod.fst h2).trans ha.1.1
    exact hx (Subtype.ext (by simpa using h3))

/-- The winding function of the core of the first leaf of the image. -/
private def swappedWinding (p : ℝ × ℂ) : Circle :=
  wedgeCollapse ⟨‖((ringFrame 0).symm (ringSwap p)).2‖ - 1, ((ringFrame 0).symm (ringSwap p)).1⟩

private theorem continuousAt_swappedWinding {p : ℝ × ℂ} (hp : p ∉ swappedY.leaf (0 : Fin 3)) :
    ContinuousAt swappedWinding p := by
  have hc : Continuous fun p : ℝ × ℂ => (ringFrame 0).symm (ringSwap p) :=
    (ringFrame 0).symm.continuous.comp
      (continuous_iff_continuousAt.2 fun p => (smoothPosAt_ringSwap p).continuousAt)
  have h2 : Continuous fun p : ℝ × ℂ => (⟨‖((ringFrame 0).symm (ringSwap p)).2‖ - 1,
      ((ringFrame 0).symm (ringSwap p)).1⟩ : ℂ) := by
    simp_rw [Complex.mk_eq_add_mul_I]
    fun_prop
  refine ContinuousAt.comp (continuousOn_wedgeCollapse.continuousAt
    (isOpen_ne.mem_nhds fun h0 => hp ?_)) h2.continuousAt
  have h3 : ‖((ringFrame 0).symm (ringSwap p)).2‖ = 1 := sub_eq_zero.1 (congrArg Complex.re h0)
  have h4 := ringFrame_mem_leaf 0 ⟨_, mem_sphere_zero_iff_norm.2 h3⟩ (s := 0) ⟨le_rfl, by norm_num⟩
  refine ⟨ringSwap p, ?_, ringSwap_ringSwap p⟩
  convert h4 using 1
  rw [← Homeomorph.symm_apply_eq]
  refine Prod.ext ((congrArg Complex.im h0).trans ?_) ?_
  · simp
  · simp

private theorem swappedWinding_ne {a : ℝ × ℂ} (ha : a ∈ stdAnnulus) :
    (swappedWinding (flatYChart (Sum.inl 0) (ringTwist a)) : ℂ) ≠ -planeDirection a.2 := by
  intro h
  have h0 : (ringFrame 0).symm (ringSwap (flatYChart (Sum.inl 0) (ringTwist a))) =
      (-(ringTwist a).2.im / 2, ⟨-(14 / 5 + (ringTwist a).2.re) / 2, -(ringTwist a).1 / 2⟩) := by
    rw [Homeomorph.symm_apply_eq]
    refine Prod.ext ?_ (Complex.ext ?_ ?_)
    · simp [ringSwap, flatYChart, ringFrame, slotRot, stdFlip, slotDir_zero]
      ring
    · simp [ringSwap, flatYChart, ringFrame, slotRot, stdFlip, slotDir_zero]
      ring
    · simp [ringSwap, flatYChart, ringFrame, slotRot, stdFlip, slotDir_zero]
      ring
  rw [swappedWinding, h0] at h
  obtain ⟨ρ, hρ, h1⟩ := exists_ringTwist_snd_eq ha
  have h2 := wedgeCollapse_im_mul_im_nonpos ⟨‖(⟨-(14 / 5 + (ringTwist a).2.re) / 2,
    -(ringTwist a).1 / 2⟩ : ℂ)‖ - 1, -(ringTwist a).2.im / 2⟩
  have him : (ringTwist a).2.im = ρ * (planeDirection a.2).im := by rw [h1, Complex.im_ofReal_mul]
  have hre : (ringTwist a).2.re = ρ * (planeDirection a.2).re := by rw [h1, Complex.re_ofReal_mul]
  have h3 : (planeDirection a.2).im = 0 := by
    rw [h, Complex.neg_im] at h2
    have h4 : -(planeDirection a.2).im * (-(ringTwist a).2.im / 2) ≤ 0 := h2
    rw [him] at h4
    by_contra hne
    have h5 := mul_pos hρ (mul_self_pos.2 hne)
    nlinarith
  rw [h3, mul_zero] at him
  obtain ⟨h4, h5⟩ := ringTwist_of_im_eq_zero ha him
  have h6 := Complex.abs_re_le_norm ⟨-(14 / 5 + (ringTwist a).2.re) / 2, -(ringTwist a).1 / 2⟩
  have h7 := Complex.norm_le_abs_re_add_abs_im
    ⟨-(14 / 5 + (ringTwist a).2.re) / 2, -(ringTwist a).1 / 2⟩
  simp only [h4, neg_zero, zero_div, abs_zero, add_zero] at h6 h7
  rw [him, h4, neg_zero, zero_div] at h
  rcases h5 with h5 | ⟨h5, h5'⟩
  · have h8 := h.symm.trans (congrArg (fun c : Circle => (c : ℂ)) (wedgeCollapse_of_re_nonneg (by
      rw [abs_of_nonpos (by linarith)] at h6
      show 0 ≤ _ - (1 : ℝ)
      linarith)))
    have h9 := congrArg Complex.re h8
    rw [Complex.neg_re, Circle.coe_one, Complex.one_re] at h9
    nlinarith
  · have h8 := h.symm.trans (congrArg (fun c : Circle => (c : ℂ)) (wedgeCollapse_of_im_eq_zero (by
      rw [abs_of_nonpos (by linarith)] at h7
      show _ - (1 : ℝ) < 0
      linarith) rfl))
    have h9 := congrArg Complex.re h8
    rw [Complex.neg_re, Circle.coe_neg, Circle.coe_one, Complex.neg_re, Complex.one_re] at h9
    nlinarith

/-- If the disc of the core of the first leaf misses the first leaf of the image, then the leaf does
not turn about its core. -/
theorem mapDegree_eq_zero_of_disjoint_swappedY {e : ℝ × ℂ → ℝ × ℂ} (he : IsOpenEmbedding e)
    (u : C(Circle, Circle)) {r : ℝ} (hr : 0 < r)
    (hcollar : ∀ z : Circle, ∀ s ∈ Icc 0 r,
      e (-(s * (u z : ℂ).im), (1 + s * (u z : ℂ).re : ℝ) * (z : ℂ)) ∈ ringY.leaf (0 : Fin 3))
    (hdisc : ∀ w : ℂ, ‖w‖ ≤ 1 → e (0, w) ∉ swappedY.leaf (0 : Fin 3)) : Circle.mapDegree u = 0 := by
  have hchart : Continuous (flatYChart (Sum.inl 0)) := continuous_iff_continuousAt.2 fun p =>
    ((smoothPosAt_slotRot 0 _).comp (smoothPosAt_stdFlip p)).continuousAt
  have hchart' : Function.Injective (flatYChart (Sum.inl 0)) :=
    (slotRot_injective 0).comp (Function.LeftInverse.injective stdFlip_false_involutive)
  obtain ⟨d, hd, hzero⟩ := exists_leafDirection (χ := flatYChart (Sum.inl 0) ∘ ringTwist)
    (hchart.comp_continuousOn contMDiffOn_ringTwist.continuousOn)
    (fun a ha b hb h => injOn_ringTwist ha hb (hchart' h)) he u hr fun z s hs => by
      rw [image_comp]
      exact hcollar z s hs
  have hcont {X : Type} [TopologicalSpace X] {f : X → ℂ} (hf : Continuous f) (h : ∀ x, ‖f x‖ ≤ 1) :
      Continuous fun x => swappedWinding (e (0, f x)) :=
    continuous_iff_continuousAt.2 fun x => ContinuousAt.comp (f := fun x => e (0, f x))
      (continuousAt_swappedWinding (hdisc _ (h x)))
      (he.continuous.comp (continuous_const.prodMk hf)).continuousAt
  let W : C(Circle, Circle) := ⟨fun z => swappedWinding (e (0, z)),
    hcont continuous_subtype_val fun z => (Circle.norm_coe z).le⟩
  have hW : Circle.degree W = 0 := by
    rw [← Circle.degree_const (swappedWinding (e (0, 0)))]
    exact Circle.degree_eq_of_homotopic ⟨{
      toFun := fun x => swappedWinding (e (0, (1 - (x.1 : ℝ) : ℝ) * (x.2 : ℂ)))
      continuous_toFun := hcont (by fun_prop) fun x => by
        rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_of_nonneg (by linarith [x.1.2.2])]
        linarith [x.1.2.1]
      map_zero_left := fun z => by simp [W]
      map_one_left := fun z => by simp }⟩
  have h1 := Circle.degree_zpow_mul_zpow W d 1 (-1)
  rw [Circle.degree_eq_zero_of_forall_ne_neg_one, hW] at h1
  · exact hzero (by omega)
  · intro z hz
    obtain ⟨a, ha, h2, h3⟩ := hd z
    apply swappedWinding_ne ha
    simp only [ContinuousMap.coe_mk, zpow_one, zpow_neg] at hz
    rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at hz
    rw [h3, ← Circle.coe_neg, ← hz]
    exact congrArg (fun p => (swappedWinding p : ℂ)) h2.symm

end Clasper
