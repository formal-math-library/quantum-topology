/-
Surfaces in the slices of a slab and their insertions.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Bridge.Counting
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Surfaces in slabs

A slab is an open part of a four-manifold with a time from `0` to `1` whose slices are compact.
Every map of it to the circle gives surfaces in the slices.  Their insertions do not depend on the
slice, they depend only on the homotopy class of the map, and they are additive in it.

## Main definitions

* `FurtherProofs.PropertyP.Slab X`: the slabs in the piece `X`.
* `FurtherProofs.PropertyP.Slab.IsAngle S E`: the function `E` is a map of the slab to the circle.
* `FurtherProofs.PropertyP.Slab.place`: the surface `E = -1` in a slice.

## Main results

* `FurtherProofs.PropertyP.IsInvariant.place_congr`
* `FurtherProofs.PropertyP.IsInvariant.place_mul`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Topology

noncomputable section

namespace FurtherProofs.PropertyP

variable {G : Type} [Group G] {q : G → ℍ[ℝ]} {X : Piece G q}

/-- An open part of a piece with a time from `0` to `1` whose slices are compact. -/
structure Slab (X : Piece G q) where
  /-- The open part. -/
  region : Set X
  /-- The time. -/
  time : X → ℝ
  isOpen_region : IsOpen region
  smul_mem (g : G) {x : X} : x ∈ region → g • x ∈ region
  time_smul (g : G) {x : X} : x ∈ region → time (g • x) = time x
  contMDiffOn_time : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ time region
  isCompact {a b : ℝ} : 0 < a → b < 1 → IsCompact {x | x ∈ region ∧ time x ∈ Icc a b}

/-- A smooth step from `0` at `a` to `1` at `b`. -/
def stepBetween (a b t : ℝ) : ℝ := Real.smoothTransition ((t - a) / (b - a))

section Step

variable {a b t : ℝ}

theorem stepBetween_of_le (h : a < b) (ht : t ≤ a) : stepBetween a b t = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

theorem stepBetween_of_ge (h : a < b) (ht : b ≤ t) : stepBetween a b t = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

theorem contDiff_stepBetween : ContDiff ℝ ∞ (stepBetween a b) :=
  Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)

theorem stepBetween_mem : stepBetween a b t ∈ Icc (0 : ℝ) 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

end Step

/-- A combination of `1` and a number of norm one vanishes at most in the middle. -/
theorem eq_half_of_add_eq_zero {s : ℝ} {z : ℂ} (hz : ‖z‖ = 1) (h : (s : ℂ) + (1 - s) * z = 0) :
    s = 1 / 2 := by
  have h1 : ‖(s : ℂ)‖ = ‖((1 - s : ℝ) : ℂ)‖ := by
    have h2 : (s : ℂ) = -(((1 - s : ℝ) : ℂ) * z) := by
      push_cast
      exact eq_neg_of_add_eq_zero_left h
    rw [h2, norm_neg, norm_mul, hz, mul_one]
  rw [Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  rcases abs_eq_abs.1 h1 with h2 | h2 <;> linarith

/-- Products of smooth complex functions on a real manifold are smooth. -/
theorem contMDiffOn_complex_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f g : M → ℂ} {s : Set M} (hf : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ f s)
    (hg : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ g s) : ContMDiffOn I 𝓘(ℝ, ℂ) ∞ (fun x => f x * g x) s :=
  (contDiff_mul : ContDiff ℝ ∞ fun p : ℂ × ℂ => p.1 * p.2).contMDiff.comp_contMDiffOn
    (hf.prodMk_space hg)

namespace Slab

variable (S : Slab X)

/-- The function `E` is a smooth map of the slab to the circle. -/
structure IsAngle (E : X → ℂ) : Prop where
  contMDiffOn : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ E S.region
  norm_eq_one : ∀ x ∈ S.region, ‖E x‖ = 1
  apply_smul : ∀ (g : G), ∀ x ∈ S.region, E (g • x) = E x

variable {S} {E E' : X → ℂ} {a b a' b' : ℝ}

theorem IsAngle.mul (hE : S.IsAngle E) (hE' : S.IsAngle E') : S.IsAngle (E * E') where
  contMDiffOn := contMDiffOn_complex_mul hE.contMDiffOn hE'.contMDiffOn
  norm_eq_one x hx := by rw [Pi.mul_apply, norm_mul, hE.norm_eq_one x hx, hE'.norm_eq_one x hx,
    mul_one]
  apply_smul g x hx := by rw [Pi.mul_apply, Pi.mul_apply, hE.apply_smul g x hx,
    hE'.apply_smul g x hx]

variable (S E a b) in
/-- The function whose zeros are the points of one slice where the map `E` is `-1`. -/
def placeFun (x : X) : ℂ :=
  stepBetween a b (S.time x) + (1 - stepBetween a b (S.time x)) * E x

theorem contMDiffOn_step : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞
    (fun x => (stepBetween a b (S.time x) : ℂ)) S.region :=
  (Complex.ofRealCLM.contDiff.comp contDiff_stepBetween).contMDiff.comp_contMDiffOn
    S.contMDiffOn_time

theorem contMDiffOn_placeFun (hE : S.IsAngle E) :
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (S.placeFun E a b) S.region :=
  contMDiffOn_step.add
    (contMDiffOn_complex_mul (contMDiffOn_const.sub contMDiffOn_step) hE.contMDiffOn)

theorem placeFun_of_le (h : a < b) {x : X} (hx : S.time x ≤ a) : S.placeFun E a b x = E x := by
  simp [placeFun, stepBetween_of_le h hx]

theorem placeFun_of_ge (h : a < b) {x : X} (hx : b ≤ S.time x) : S.placeFun E a b x = 1 := by
  simp [placeFun, stepBetween_of_ge h hx]

theorem placeFun_smul (hE : S.IsAngle E) (g : G) {x : X} (hx : x ∈ S.region) :
    S.placeFun E a b (g • x) = S.placeFun E a b x := by
  rw [placeFun, placeFun, S.time_smul g hx, hE.apply_smul g x hx]

/-- The zeros lie in the given interval of time. -/
theorem time_mem_of_placeFun_eq_zero (hE : S.IsAngle E) (h : a < b) {x : X} (hx : x ∈ S.region)
    (h0 : S.placeFun E a b x = 0) : S.time x ∈ Ioo a b := by
  constructor
  · by_contra h1
    rw [placeFun_of_le h (not_lt.1 h1)] at h0
    simpa [h0] using hE.norm_eq_one x hx
  · by_contra h1
    rw [placeFun_of_ge h (not_lt.1 h1)] at h0
    exact one_ne_zero h0

/-- The zeros of a function in a part of the slab between two times form a compact set. -/
theorem isCompact_zeros {F : X → ℂ} {U : Set X} (hU : U ⊆ S.region) (hF : ContinuousOn F U)
    (ha : 0 < a) (hb : b < 1) (h : ∀ x ∈ S.region, S.time x ∈ Icc a b → x ∈ U)
    (h0 : ∀ x ∈ U, F x = 0 → S.time x ∈ Icc a b) : IsCompact {x | x ∈ U ∧ F x = 0} := by
  have hK := S.isCompact ha hb
  have h1 : {x | x ∈ U ∧ F x = 0} = {x | x ∈ S.region ∧ S.time x ∈ Icc a b} ∩ F ⁻¹' {0} := by
    ext x
    exact ⟨fun hx => ⟨⟨hU hx.1, h0 x hx.1 hx.2⟩, hx.2⟩, fun hx => ⟨h x hx.1.1 hx.1.2, hx.2⟩⟩
  rw [h1]
  exact hK.of_isClosed_subset ((hF.mono fun x hx => h x hx.1 hx.2).preimage_isClosed_of_isClosed
    hK.isClosed isClosed_singleton) inter_subset_left

/-- **The surface in a slice** where the map `E` to the circle is `-1`. -/
def place (hE : S.IsAngle E) (h : 0 < a ∧ a < b ∧ b < 1) : Place X where
  region := S.region
  toFun := S.placeFun E a b
  isOpen_region := S.isOpen_region
  smul_mem := S.smul_mem
  apply_smul g _ hx := placeFun_smul hE g hx
  contMDiffOn := contMDiffOn_placeFun hE
  isCompact := isCompact_zeros subset_rfl (contMDiffOn_placeFun hE).continuousOn h.1 h.2.2
    (fun _ hx _ => hx) fun _ hx h0 =>
      Ioo_subset_Icc_self (time_mem_of_placeFun_eq_zero hE h.2.1 hx h0)

theorem time_mem_of_mem_zeros (hE : S.IsAngle E) (h : 0 < a ∧ a < b ∧ b < 1) {x : X}
    (hx : x ∈ (S.place hE h).zeros) : x ∈ S.region ∧ S.time x ∈ Icc a b :=
  ⟨hx.1, Ioo_subset_Icc_self (time_mem_of_placeFun_eq_zero hE h.2.1 hx.1 hx.2)⟩

/-- Places are moved by a family of functions whose zeros stay between two times. -/
theorem isMove {p p' : Place X} {U : Set X} {h : ℝ × X → ℂ} {u : X → ℂ} (hU : IsOpen U)
    (hUg : ∀ (g : G), ∀ x ∈ U, g • x ∈ U) (hUS : U ⊆ S.region) (hUp : U ⊆ p.region ∩ p'.region)
    (hz : p.zeros ∪ p'.zeros ⊆ U)
    (hh : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ h (univ ×ˢ U))
    (hu : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ u U)
    (hg : ∀ (g : G), ∀ x ∈ U, u (g • x) = u x ∧ ∀ t, h (t, g • x) = h (t, x))
    (h1 : ∀ x ∈ U, h (0, x) = p.toFun x ∧ u x ≠ 0 ∧ h (1, x) = u x * p'.toFun x) (ha : 0 < a)
    (hb : b < 1) (hK : ∀ x ∈ S.region, S.time x ∈ Icc a b → x ∈ U)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ U, h (t, x) = 0 → S.time x ∈ Icc a b) : p.IsMove p' := by
  refine ⟨U, h, u, hU, hUg, ⟨hUp, hz⟩, hh, hu, hg, h1, ?_⟩
  have hc := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod (S.isCompact ha hb)
  have h2 : {z : ℝ × X | z.1 ∈ Icc 0 1 ∧ z.2 ∈ U ∧ h z = 0} =
      (Icc (0 : ℝ) 1 ×ˢ {x | x ∈ S.region ∧ S.time x ∈ Icc a b}) ∩ h ⁻¹' {0} := by
    ext z
    exact ⟨fun hz => ⟨⟨hz.1, hUS hz.2.1, h0 z.1 hz.1 z.2 hz.2.1 hz.2.2⟩, hz.2.2⟩,
      fun hz => ⟨hz.1.1, hK z.2 hz.1.2.1 hz.1.2.2, hz.2⟩⟩
  rw [h2]
  exact hc.of_isClosed_subset ((hh.continuousOn.mono fun z hz =>
    ⟨mem_univ z.1, hK z.2 hz.2.1 hz.2.2⟩).preimage_isClosed_of_isClosed hc.isClosed
      isClosed_singleton) inter_subset_left

/-- The surfaces of homotopic maps in two slices can be moved to each other. -/
theorem isMove_place (hE : S.IsAngle E) (hE' : S.IsAngle E') {φ : X → ℝ}
    (hφ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ φ S.region) (hφg : ∀ (g : G), ∀ x ∈ S.region, φ (g • x) = φ x)
    (h : ∀ x ∈ S.region, E' x = E x * Complex.exp (φ x * Complex.I)) (hab : 0 < a ∧ a < b ∧ b < 1)
    (hab' : 0 < a' ∧ a' < b' ∧ b' < 1) : (S.place hE hab).IsMove (S.place hE' hab') := by
  let s : ℝ × X → ℝ := fun z =>
    (1 - z.1) * stepBetween a b (S.time z.2) + z.1 * stepBetween a' b' (S.time z.2)
  let F : ℝ × X → ℂ := fun z => E z.2 * Complex.exp ((z.1 * φ z.2 : ℝ) * Complex.I)
  have hF : ∀ t, ∀ x ∈ S.region, ‖F (t, x)‖ = 1 := fun t x hx => by
    simp only [F, norm_mul, hE.norm_eq_one x hx, Complex.norm_exp_ofReal_mul_I, mul_one]
  have h2 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞ (Prod.snd : ℝ × X → X) (univ ×ˢ S.region) :=
    contMDiffOn_snd
  have h3 : MapsTo (Prod.snd : ℝ × X → X) (univ ×ˢ S.region) S.region := fun z hz => hz.2
  have h4 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ (Prod.fst : ℝ × X → ℝ) (univ ×ˢ S.region) :=
    contMDiffOn_fst
  have hs : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ) ∞ s (univ ×ˢ S.region) := by
    have h5 : ContDiff ℝ ∞ fun w : ℝ × ℝ =>
        (1 - w.1) * stepBetween a b w.2 + w.1 * stepBetween a' b' w.2 :=
      ((contDiff_const.sub contDiff_fst).mul (contDiff_stepBetween.comp contDiff_snd)).add
        (contDiff_fst.mul (contDiff_stepBetween.comp contDiff_snd))
    exact h5.contMDiff.comp_contMDiffOn (h4.prodMk_space (S.contMDiffOn_time.comp h2 h3))
  have hs' : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun z => (s z : ℂ)) (univ ×ˢ S.region) :=
    Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn hs
  have hF' : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ F (univ ×ˢ S.region) := by
    refine contMDiffOn_complex_mul (hE.contMDiffOn.comp h2 h3) ?_
    have h5 : ContDiff ℝ ∞ fun w : ℝ × ℝ => Complex.exp ((w.1 * w.2 : ℝ) * Complex.I) :=
      ((Complex.ofRealCLM.contDiff.comp (contDiff_fst.mul contDiff_snd)).mul contDiff_const).cexp
    exact h5.contMDiff.comp_contMDiffOn (h4.prodMk_space (hφ.comp h2 h3))
  refine S.isMove (h := fun z => s z + (1 - s z) * F z) (u := fun _ => 1) (a := min a a')
    (b := max b b') S.isOpen_region S.smul_mem subset_rfl (subset_inter subset_rfl subset_rfl)
    (union_subset (fun x hx => hx.1) fun x hx => hx.1)
    (hs'.add (contMDiffOn_complex_mul (contMDiffOn_const.sub hs') hF')) contMDiffOn_const
    (fun g x hx => ⟨rfl, fun t => ?_⟩) (fun x hx => ⟨?_, one_ne_zero, ?_⟩)
    (lt_min hab.1 hab'.1) (max_lt hab.2.2 hab'.2.2) (fun x hx _ => hx) fun t ht x hx h0 => ?_
  · simp only [s, F, S.time_smul g hx, hE.apply_smul g x hx, hφg g x hx]
  · simp [s, F, place, placeFun]
  · simp only [s, F, place, placeFun, h x hx]
    simp
  · have h5 := eq_half_of_add_eq_zero (hF t x hx) h0
    simp only [s] at h5
    constructor
    · by_contra h6
      rw [not_le, lt_min_iff] at h6
      rw [stepBetween_of_le hab.2.1 h6.1.le, stepBetween_of_le hab'.2.1 h6.2.le] at h5
      norm_num at h5
    · by_contra h6
      rw [not_le, max_lt_iff] at h6
      rw [stepBetween_of_ge hab.2.1 h6.1.le, stepBetween_of_ge hab'.2.1 h6.2.le] at h5
      norm_num at h5

/-- The zeros of the places in the list `l` are off the part of the slab between two times. -/
def IsFree (S : Slab X) (l : List (Place X)) (a b : ℝ) : Prop :=
  ∀ p ∈ l, ∀ x ∈ p.zeros, x ∈ S.region → S.time x ∉ Icc a b

theorem IsFree.mono {l : List (Place X)} (h : S.IsFree l a b) (ha : a ≤ a') (hb : b' ≤ b) :
    S.IsFree l a' b' := fun p hp x hx hxS hxt =>
  h p hp x hx hxS (Icc_subset_Icc ha hb hxt)

theorem IsFree.disjoint {l : List (Place X)} (h : S.IsFree l a b) {p : Place X}
    (hp : ∀ x ∈ p.zeros, x ∈ S.region ∧ S.time x ∈ Icc a b) : ∀ r ∈ l, Disjoint p.zeros r.zeros :=
  fun r hr => disjoint_left.2 fun x hx hxr => h r hr x hxr (hp x hx).1 (hp x hx).2

/-- The union of the surfaces of two maps in two slices, as the zeros of a product. -/
def mulPlace (hE : S.IsAngle E) (hE' : S.IsAngle E') (h : 0 < a ∧ a < b ∧ b < 1)
    (h' : 0 < a' ∧ a' < b' ∧ b' < 1) : Place X where
  region := S.region
  toFun x := S.placeFun E a b x * S.placeFun E' a' b' x
  isOpen_region := S.isOpen_region
  smul_mem := S.smul_mem
  apply_smul g _ hx := by rw [placeFun_smul hE g hx, placeFun_smul hE' g hx]
  contMDiffOn := contMDiffOn_complex_mul (contMDiffOn_placeFun hE) (contMDiffOn_placeFun hE')
  isCompact := isCompact_zeros (a := min a a') (b := max b b') subset_rfl
    (contMDiffOn_complex_mul (contMDiffOn_placeFun hE) (contMDiffOn_placeFun hE')).continuousOn
    (lt_min h.1 h'.1) (max_lt h.2.2 h'.2.2) (fun _ hx _ => hx) fun x hx h0 => by
      rcases mul_eq_zero.1 h0 with h0 | h0
      · have := time_mem_of_placeFun_eq_zero hE h.2.1 hx h0
        exact ⟨min_le_of_left_le this.1.le, le_max_of_le_left this.2.le⟩
      · have := time_mem_of_placeFun_eq_zero hE' h'.2.1 hx h0
        exact ⟨min_le_of_right_le this.1.le, le_max_of_le_right this.2.le⟩

/-- A place restricted to a part of its region which contains one side of its surface. -/
def restrictPlace (p : Place X) {U : Set X} (hU : IsOpen U) (hUg : ∀ (g : G), ∀ x ∈ U, g • x ∈ U)
    (hUp : U ⊆ p.region) (hc : IsCompact {x | x ∈ U ∧ p.toFun x = 0}) : Place X where
  region := U
  toFun := p.toFun
  isOpen_region := hU
  smul_mem g _ hx := hUg g _ hx
  apply_smul g _ hx := p.apply_smul g (hUp hx)
  contMDiffOn := p.contMDiffOn.mono hUp
  isCompact := hc

end Slab

/-- **Insertions in slices**: neither the slice matters nor the map within its homotopy class. -/
theorem IsInvariant.place_congr {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {S : Slab X.toPiece} {E E' : X.toPiece → ℂ} (hE : S.IsAngle E)
    (hE' : S.IsAngle E') {φ : X.toPiece → ℝ} (hφ : ContMDiffOn (𝓡 4) 𝓘(ℝ) ∞ φ S.region)
    (hφg : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ S.region, φ (g • x) = φ x)
    (h : ∀ x ∈ S.region, E' x = E x * Complex.exp (φ x * Complex.I)) {a b a' b' : ℝ}
    (hab : 0 < a ∧ a < b ∧ b < 1) (hab' : 0 < a' ∧ a' < b' ∧ b' < 1)
    {l : List (Place X.toPiece)} (hl : IsSeparated l) (h1 : S.IsFree l a b)
    (h2 : S.IsFree l a' b') : n X (S.place hE hab :: l) = n X (S.place hE' hab' :: l) :=
  hn.move hX (List.pairwise_cons.2 ⟨h1.disjoint fun _ => Slab.time_mem_of_mem_zeros hE hab, hl⟩)
    (List.pairwise_cons.2 ⟨h2.disjoint fun _ => Slab.time_mem_of_mem_zeros hE' hab', hl⟩)
    (Slab.isMove_place hE hE' hφ hφg h hab hab')

/-- **Insertions in slices are additive** in the map to the circle. -/
theorem IsInvariant.place_mul {n : Counting} (hn : IsInvariant n) {X : TwistedSpace}
    (hX : X.IsConnected) {S : Slab X.toPiece} {E E' : X.toPiece → ℂ} (hE : S.IsAngle E)
    (hE' : S.IsAngle E') {a b a' b' : ℝ} (ha : 0 < a) (hab : a < b) (hba : b < a') (hab' : a' < b')
    (hb : b' < 1) {l : List (Place X.toPiece)} (hl : IsSeparated l) (h : S.IsFree l a b') :
    n X (S.place (hE.mul hE') ⟨ha, hab.trans (hba.trans hab'), hb⟩ :: l) =
      n X (S.place hE ⟨ha, hab, hba.trans (hab'.trans hb)⟩ :: l) +
        n X (S.place hE' ⟨ha.trans (hab.trans hba), hab', hb⟩ :: l) := by
  have h1 : 0 < a ∧ a < b ∧ b < 1 := ⟨ha, hab, hba.trans (hab'.trans hb)⟩
  have h2 : 0 < a' ∧ a' < b' ∧ b' < 1 := ⟨ha.trans (hab.trans hba), hab', hb⟩
  have h3 : 0 < a ∧ a < b' ∧ b' < 1 := ⟨ha, hab.trans (hba.trans hab'), hb⟩
  obtain ⟨m, hm, hm'⟩ := exists_between hba
  let q := Slab.mulPlace hE hE' h1 h2
  have hq : ∀ x, q.toFun x = S.placeFun E a b x * S.placeFun E' a' b' x := fun _ => rfl
  -- the two sides
  let U₁ : Set X.toPiece := S.region ∩ S.time ⁻¹' Iio m
  let U₂ : Set X.toPiece := S.region ∩ S.time ⁻¹' Ioi m
  have hU₁ : IsOpen U₁ := S.contMDiffOn_time.continuousOn.isOpen_inter_preimage S.isOpen_region
    isOpen_Iio
  have hU₂ : IsOpen U₂ := S.contMDiffOn_time.continuousOn.isOpen_inter_preimage S.isOpen_region
    isOpen_Ioi
  have hg₁ : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U₁, g • x ∈ U₁ := fun g x hx =>
    ⟨S.smul_mem g hx.1, (S.time_smul g hx.1).trans_lt hx.2⟩
  have hg₂ : ∀ (g : Fin 2 → ℤˣ), ∀ x ∈ U₂, g • x ∈ U₂ := fun g x hx =>
    ⟨S.smul_mem g hx.1, hx.2.trans_eq (S.time_smul g hx.1).symm⟩
  have e₁ : ∀ x ∈ U₁, q.toFun x = E' x * S.placeFun E a b x := fun x hx => by
    rw [hq, Slab.placeFun_of_le hab' ((mem_Iio.1 hx.2).trans hm').le, mul_comm]
  have e₂ : ∀ x ∈ U₂, q.toFun x = S.placeFun E' a' b' x := fun x hx => by
    rw [hq, Slab.placeFun_of_ge hab (hm.trans (mem_Ioi.1 hx.2)).le, one_mul]
  have n' : ∀ x ∈ S.region, E' x ≠ 0 := fun x hx h0 => by simpa [h0] using hE'.norm_eq_one x hx
  have z₁ : ∀ x ∈ U₁, q.toFun x = 0 → S.time x ∈ Icc a b := fun x hx h0 => by
    rw [e₁ x hx] at h0
    exact Ioo_subset_Icc_self (Slab.time_mem_of_placeFun_eq_zero hE hab hx.1
      ((mul_eq_zero.1 h0).resolve_left (n' x hx.1)))
  have z₂ : ∀ x ∈ U₂, q.toFun x = 0 → S.time x ∈ Icc a' b' := fun x hx h0 => by
    rw [e₂ x hx] at h0
    exact Ioo_subset_Icc_self (Slab.time_mem_of_placeFun_eq_zero hE' hab' hx.1 h0)
  have i₁ : ∀ x ∈ S.region, S.time x ∈ Icc a b → x ∈ U₁ := fun x hx ht =>
    ⟨hx, ht.2.trans_lt hm⟩
  have i₂ : ∀ x ∈ S.region, S.time x ∈ Icc a' b' → x ∈ U₂ := fun x hx ht =>
    ⟨hx, hm'.trans_le ht.1⟩
  let q₁ := Slab.restrictPlace q hU₁ hg₁ inter_subset_left (Slab.isCompact_zeros inter_subset_left
    (q.contMDiffOn.continuousOn.mono inter_subset_left) ha h1.2.2 i₁ z₁)
  let q₂ := Slab.restrictPlace q hU₂ hg₂ inter_subset_left (Slab.isCompact_zeros inter_subset_left
    (q.contMDiffOn.continuousOn.mono inter_subset_left) h2.1 hb i₂ z₂)
  have hz : ∀ x ∈ q.zeros, S.time x ∈ Icc a b ∨ S.time x ∈ Icc a' b' := fun x hx => by
    rcases mul_eq_zero.1 ((hq x).symm.trans hx.2) with h0 | h0
    · exact .inl (Ioo_subset_Icc_self (Slab.time_mem_of_placeFun_eq_zero hE hab hx.1 h0))
    · exact .inr (Ioo_subset_Icc_self (Slab.time_mem_of_placeFun_eq_zero hE' hab' hx.1 h0))
  have hpart : q.IsPartition q₁ q₂ := by
    refine ⟨disjoint_left.2 fun x hx hx' => lt_asymm (show S.time x < m from hx.2) hx'.2,
      inter_subset_left, inter_subset_left, fun _ _ => rfl, fun _ _ => rfl, fun x hx => ?_⟩
    exact (hz x hx).imp (i₁ x hx.1) (i₂ x hx.1)
  -- all lists are separated
  have hl' : ∀ p : Place X.toPiece, (∀ x ∈ p.zeros, x ∈ S.region ∧ S.time x ∈ Icc a b') →
      IsSeparated (p :: l) := fun p hp => List.pairwise_cons.2 ⟨h.disjoint hp, hl⟩
  have k₁ : Icc a b ⊆ Icc a b' := Icc_subset_Icc le_rfl (hba.trans hab').le
  have k₂ : Icc a' b' ⊆ Icc a b' := Icc_subset_Icc (hab.trans hba).le le_rfl
  have sq := hl' q fun x hx => ⟨hx.1, (hz x hx).elim (fun h => k₁ h) fun h => k₂ h⟩
  have sq₁ := hl' q₁ fun x hx => ⟨hx.1.1, k₁ (z₁ x hx.1 hx.2)⟩
  have sq₂ := hl' q₂ fun x hx => ⟨hx.1.1, k₂ (z₂ x hx.1 hx.2)⟩
  have sp := hl' (S.place (hE.mul hE') h3) fun x => Slab.time_mem_of_mem_zeros (hE.mul hE') h3
  have sp₁ := hl' (S.place hE h1) fun x hx =>
    (Slab.time_mem_of_mem_zeros hE h1 hx).imp id fun h => k₁ h
  have sp₂ := hl' (S.place hE' h2) fun x hx =>
    (Slab.time_mem_of_mem_zeros hE' h2 hx).imp id fun h => k₂ h
  have c2 : ∀ {U : Set X.toPiece}, ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) (𝓡 4) ∞
      (Prod.snd : ℝ × X.toPiece → X.toPiece) (univ ×ˢ U) := contMDiffOn_snd
  have m2 : ∀ {U : Set X.toPiece}, MapsTo (Prod.snd : ℝ × X.toPiece → X.toPiece) (univ ×ˢ U) U :=
    fun hz => hz.2
  -- the three motions
  have M₀ : (S.place (hE.mul hE') h3).IsMove q := by
    have c1 : ContMDiffOn (𝓘(ℝ).prod (𝓡 4)) 𝓘(ℝ, ℂ) ∞ (fun z : ℝ × X.toPiece => (z.1 : ℂ))
        (univ ×ˢ S.region) := Complex.ofRealCLM.contDiff.contMDiff.comp_contMDiffOn contMDiffOn_fst
    refine S.isMove (h := fun z => (1 - z.1) * S.placeFun (E * E') a b' z.2 + z.1 * q.toFun z.2)
      (u := fun _ => 1) S.isOpen_region S.smul_mem subset_rfl (subset_inter subset_rfl subset_rfl)
      (union_subset (fun x hx => hx.1) fun x hx => hx.1) ?_ contMDiffOn_const
      (fun g x hx => ⟨rfl, fun t => ?_⟩) (fun x hx => ⟨?_, one_ne_zero, ?_⟩) ha hb
      (fun x hx _ => hx) fun t ht x hx h0 => ?_
    · exact (contMDiffOn_complex_mul (contMDiffOn_const.sub c1)
        ((Slab.contMDiffOn_placeFun (hE.mul hE')).comp c2 m2)).add
          (contMDiffOn_complex_mul c1 (q.contMDiffOn.comp c2 m2))
    · simp only [Slab.placeFun_smul (hE.mul hE') g hx, q.apply_smul g hx]
    · simp [Slab.place]
    · simp
    · have h5 : q.toFun x ≠ S.placeFun (E * E') a b' x ∨ q.toFun x = 0 := by
        by_contra! h5
        rw [h5.1] at h0
        exact h5.2 (h5.1.trans (by linear_combination h0))
      constructor
      · by_contra! h6
        rw [hq, Slab.placeFun_of_le hab h6.le, Slab.placeFun_of_le hab'
          (h6.trans (hab.trans hba)).le, Slab.placeFun_of_le h3.2.1 h6.le] at h5
        rcases h5 with h5 | h5
        · exact h5 rfl
        · simpa [h5] using (hE.mul hE').norm_eq_one x hx
      · by_contra! h6
        rw [hq, Slab.placeFun_of_ge hab ((hba.trans hab').trans h6).le, Slab.placeFun_of_ge hab'
          h6.le, Slab.placeFun_of_ge h3.2.1 h6.le] at h5
        simp at h5
  have M₁ : q₁.IsMove (S.place hE h1) := by
    refine S.isMove (h := fun z => q.toFun z.2) (u := E') hU₁ hg₁ inter_subset_left
      (subset_inter subset_rfl inter_subset_left) (union_subset (fun x hx => hx.1) fun x hx => ?_)
      ((q.contMDiffOn.mono inter_subset_left).comp c2 m2) (hE'.contMDiffOn.mono inter_subset_left)
      (fun g x hx => ⟨hE'.apply_smul g x hx.1, fun t => q.apply_smul g hx.1⟩)
      (fun x hx => ⟨rfl, n' x hx.1, e₁ x hx⟩) ha h1.2.2 i₁ fun t _ x hx h0 => z₁ x hx h0
    have := Slab.time_mem_of_mem_zeros hE h1 hx
    exact i₁ x this.1 this.2
  have M₂ : q₂.IsMove (S.place hE' h2) := by
    refine S.isMove (h := fun z => q.toFun z.2) (u := fun _ => 1) hU₂ hg₂ inter_subset_left
      (subset_inter subset_rfl inter_subset_left) (union_subset (fun x hx => hx.1) fun x hx => ?_)
      ((q.contMDiffOn.mono inter_subset_left).comp c2 m2) contMDiffOn_const
      (fun g x hx => ⟨rfl, fun t => q.apply_smul g hx.1⟩)
      (fun x hx => ⟨rfl, one_ne_zero, (e₂ x hx).trans (one_mul _).symm⟩) h2.1 hb i₂
      fun t _ x hx h0 => z₂ x hx h0
    have := Slab.time_mem_of_mem_zeros hE' h2 hx
    exact i₂ x this.1 this.2
  rw [hn.move hX sp sq M₀, hn.partition hX sq hpart, hn.move hX sq₁ sp₁ M₁, hn.move hX sq₂ sp₂ M₂]

end FurtherProofs.PropertyP
