/-
The plane of a deformed reflection, with its sides.
-/
import Canon.Lemmas.Hyperbolic.Reflection.CapFamily
import Canon.Lemmas.Hyperbolic.Reflection.CapTopology
import Canon.Lemmas.Hyperbolic.Reflection.Recognition
import Canon.Lemmas.Kleinian.Gluing.DenseAttracting
import Canon.Lemmas.Kleinian.Gluing.FrontierRigidity
import Mathlib.Topology.Compactification.OnePoint.Sphere
import Mathlib.Topology.Order.IntermediateValue

/-!
# The sides of a deformed reflection

A homeomorphism of the sphere conjugates the reflection in a plane to an isometry only off a
family of discs, and carries the discs as the isometry does.  The isometry, an
orientation-reversing involution, is then the reflection in a plane whose cap receives the points
and discs of the cap of the first plane.  The point is that a disc meeting the circle of the plane
has its boundary curve cut by the circle into one arc on each side, so that the side is locally
constant on the cap.

## Main results

* `Kleinian.Gluing.IsJordanDisc.frontier_inter_cap`: the boundary of a disc invariant under a
  reflection meets each cap in a connected set and the circle in two points.
* `Kleinian.Gluing.exists_refl_eq_of_conjugates_off_discs`: the plane and its sides.
-/

open Set Topology Hyperbolic Complex ComplexConjugate
open scoped OnePoint

noncomputable section

namespace Hyperbolic.Wall

variable (u : Wall)

/-- A point at infinity is in a cap or on the circle. -/
theorem mem_cap_or_idealValue_eq_zero (w : OnePoint ℂ) :
    w ∈ u.cap ∨ w ∈ u.neg.cap ∨ u.idealValue w = 0 := by
  rcases lt_trichotomy (u.idealValue w) 0 with h | h | h
  · exact .inl h
  · exact .inr (.inr h)
  · exact .inr (.inl (by show u.neg.idealValue w < 0; rw [idealValue_neg]; linarith))

/-- The two caps are disjoint. -/
theorem disjoint_cap_neg : Disjoint u.cap u.neg.cap := disjoint_left.2 fun w h1 h2 => by
  have h1' : u.idealValue w < 0 := h1
  have h2' : u.neg.idealValue w < 0 := h2
  rw [idealValue_neg] at h2'
  linarith

/-- The opposite of the opposite plane is the plane. -/
theorem neg_neg' : u.neg.neg = u := by ext <;> simp [neg]

/-- A reflection carries each cap to the other. -/
theorem sphereMap_refl_mem_neg_cap {w : OnePoint ℂ} :
    sphereMap u.refl w ∈ u.neg.cap ↔ w ∈ u.cap := by
  obtain ⟨k, hk, e⟩ := u.exists_idealValue_sphereMap_refl w
  show u.neg.idealValue _ < 0 ↔ u.idealValue w < 0
  rw [idealValue_neg, e, inner_self]
  constructor <;> intro h <;> nlinarith

/-- A reflection carries the opposite cap to the cap. -/
theorem sphereMap_refl_mem_cap {w : OnePoint ℂ} :
    sphereMap u.refl w ∈ u.cap ↔ w ∈ u.neg.cap := by
  have := u.neg.sphereMap_refl_mem_neg_cap (w := w)
  rwa [refl_neg, neg_neg'] at this

/-- The circle of a plane has two points. -/
theorem exists_two_idealValue_eq_zero :
    ∃ x y, x ≠ y ∧ u.idealValue x = 0 ∧ u.idealValue y = 0 := by
  have hn := u.normal
  rcases eq_or_ne u.a 0 with ha | ha
  · have hb : u.b ≠ 0 := fun hb => by simp [hb, ha] at hn
    refine ⟨((-(u.d / 2 : ℝ) * u.b : ℂ) : OnePoint ℂ), ∞, OnePoint.coe_ne_infty _, ?_, ha⟩
    rw [ha, zero_mul, sub_zero] at hn
    simp only [idealValue_coe, boundaryValue, ha, normSq_apply, mul_re, mul_im, neg_re, neg_im,
      conj_re, conj_im, ofReal_re, ofReal_im] at hn ⊢
    linear_combination (-u.d) * hn
  · have key : ∀ ε : ℝ, ε ^ 2 = 1 →
        u.idealValue (((-u.b + ε) / u.a : ℂ) : OnePoint ℂ) = 0 := fun ε hε => by
      simp only [idealValue_coe, boundaryValue, normSq_apply, mul_re, neg_re, neg_im, add_re,
        add_im, conj_re, conj_im, div_ofReal_re, div_ofReal_im, ofReal_re, ofReal_im] at hn ⊢
      field_simp
      linear_combination hε - hn
    refine ⟨_, _, ?_, key 1 (by norm_num), key (-1) (by norm_num)⟩
    rw [Ne, OnePoint.coe_eq_coe, div_left_inj' (ofReal_ne_zero.2 ha)]
    norm_num

end Hyperbolic.Wall

namespace Kleinian.Gluing

/-- The boundary of a Jordan disc without one of its points is a line. -/
private theorem IsJordanDisc.exists_embedding_frontier_diff {U : Set (OnePoint ℂ)}
    (hU : IsJordanDisc U) {a : OnePoint ℂ} (ha : a ∈ frontier U) :
    ∃ e : ℝ → OnePoint ℂ, IsEmbedding e ∧ range e = frontier U \ {a} := by
  obtain ⟨ψ, rfl⟩ := hU
  rw [← ψ.image_frontier, Uniformisation.frontier_coe_upper] at ha ⊢
  obtain ⟨p, hp, rfl⟩ := ha
  obtain ⟨M, hMp, hM⟩ : ∃ M : GL (Fin 2) ℂ, M • (∞ : OnePoint ℂ) = p ∧
      ∀ x, M • x ∈ Uniformisation.realCircle ↔ x ∈ Uniformisation.realCircle := by
    induction p using OnePoint.rec with
    | infty => exact ⟨1, one_smul _ _, fun x => by rw [one_smul]⟩
    | coe t =>
      have ht : t.im = 0 := Uniformisation.coe_mem_realCircle.1 hp
      let M : GL (Fin 2) ℂ := Matrix.GeneralLinearGroup.mkOfDetNeZero !![t, 1; 1, 0]
        (by simp [Matrix.det_fin_two])
      refine ⟨M, by simp [M, OnePoint.smul_infty_eq_ite,
        Matrix.GeneralLinearGroup.mkOfDetNeZero], fun x => ?_⟩
      induction x using OnePoint.rec with
      | infty =>
        simp [M, OnePoint.smul_infty_eq_ite, Matrix.GeneralLinearGroup.mkOfDetNeZero,
          Uniformisation.infty_mem_realCircle, ht]
      | coe z =>
        rw [OnePoint.smul_some_eq_ite]
        rcases eq_or_ne z 0 with rfl | hz
        · simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, Uniformisation.infty_mem_realCircle]
        · simp [M, Matrix.GeneralLinearGroup.mkOfDetNeZero, hz, ht, Complex.div_im, Complex.add_im,
            Complex.mul_im]
          rw [← sub_div,
            show t.re * z.im * z.re - (t.re * z.re + 1) * z.im = -z.im by ring]
          simp [hz]
  let f := (Uniformisation.sphereMoebius M).trans ψ
  refine ⟨f ∘ (↑) ∘ ((↑) : ℝ → ℂ), f.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.isometry_ofReal.isEmbedding), ?_⟩
  have hf : ∀ x, f x = ψ (M • x) := fun x => rfl
  ext y
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨⟨_, (hM _).2 (Uniformisation.coe_mem_realCircle.2 (ofReal_im x)), rfl⟩, fun h => ?_⟩
    have h' : ψ (M • ((x : ℂ) : OnePoint ℂ)) = ψ p := h
    rw [← hMp] at h'
    exact OnePoint.coe_ne_infty _ (MulAction.injective M (ψ.injective h'))
  · rintro ⟨⟨q, hq, rfl⟩, hne⟩
    obtain ⟨x, rfl⟩ : ∃ x, M • x = q := ⟨M⁻¹ • q, smul_inv_smul _ _⟩
    induction x using OnePoint.rec with
    | infty => exact absurd (congrArg ψ hMp) hne
    | coe z =>
      exact ⟨z.re, by
        show f ((z.re : ℂ) : OnePoint ℂ) = _
        rw [hf, show ((z.re : ℝ) : ℂ) = z from Complex.ext (by simp)
          (by simpa using (Uniformisation.coe_mem_realCircle.1 ((hM _).1 hq)).symm)]⟩

/-- **The boundary of an invariant disc.**  A reflection that preserves a Jordan disc cuts its
boundary into a connected part in each cap and fixes two of its points. -/
theorem IsJordanDisc.frontier_inter_cap {U : Set (OnePoint ℂ)} (hU : IsJordanDisc U) {u : Wall}
    (hr : sphereMap u.refl '' U = U) :
    IsPreconnected (frontier U ∩ u.cap) ∧
      ∃ x ∈ frontier U, ∃ y ∈ frontier U, x ≠ y ∧ u.idealValue x = 0 ∧ u.idealValue y = 0 := by
  set J := frontier U with hJdef
  have hrJ : ∀ x ∈ J, sphereMap u.refl x ∈ J := fun x hx => by
    have h1 := (sphereHomeomorph u.refl).image_frontier U
    rw [show (sphereHomeomorph u.refl : OnePoint ℂ → OnePoint ℂ) '' U = U from hr] at h1
    exact h1.subset (mem_image_of_mem _ hx)
  have hrr := u.sphereMap_refl_refl
  have hex : ∃ a ∈ J, u.idealValue a = 0 := by
    by_contra! hno
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := hU.exists_three_mem_frontier
    obtain ⟨e, he, hrange⟩ := hU.exists_embedding_frontier_diff ha
    have hne : ∀ x, e x ∈ J := fun x => (hrange.subset ⟨x, rfl⟩).1
    have hside : range e ⊆ u.cap ∨ range e ⊆ u.neg.cap := by
      refine (isPreconnected_range he.continuous).subset_or_subset u.isOpen_cap u.neg.isOpen_cap
        u.disjoint_cap_neg ?_
      rintro _ ⟨x, rfl⟩
      rcases u.mem_cap_or_idealValue_eq_zero (e x) with h | h | h
      exacts [.inl h, .inr h, absurd h (hno _ (hne x))]
    have key : ∀ x, sphereMap u.refl (e x) = a := fun x => by_contra fun h => by
      have hm : sphereMap u.refl (e x) ∈ range e := hrange ▸ ⟨hrJ _ (hne x), h⟩
      rcases hside with h' | h'
      · exact disjoint_left.1 u.disjoint_cap_neg (h' hm)
          (u.sphereMap_refl_mem_neg_cap.2 (h' ⟨x, rfl⟩))
      · exact disjoint_left.1 u.disjoint_cap_neg (u.sphereMap_refl_mem_cap.2 (h' ⟨x, rfl⟩)) (h' hm)
    exact zero_ne_one (α := ℝ) (he.injective (by
      rw [← hrr (e 0), key 0, ← key 1, hrr]))
  obtain ⟨a, ha, ha0⟩ := hex
  obtain ⟨e, he, hrange⟩ := hU.exists_embedding_frontier_diff ha
  have heJ : ∀ x, e x ∈ J := fun x => (hrange.subset ⟨x, rfl⟩).1
  have hea : ∀ x, e x ≠ a := fun x => (hrange.subset ⟨x, rfl⟩).2
  have hι : ∀ x, ∃ y, e y = sphereMap u.refl (e x) := fun x => hrange.superset ⟨hrJ _ (heJ x),
    fun h => hea x (by rw [← hrr (e x), show sphereMap u.refl (e x) = a from h,
      Wall.sphereMap_refl_eq_self ha0])⟩
  choose ι hι using hι
  have hιι : ∀ x, ι (ι x) = x := fun x => he.injective (by rw [hι, hι, hrr])
  have hιc : Continuous ι := by
    rw [he.isInducing.continuous_iff]
    exact ((sphereHomeomorph u.refl).continuous.comp he.continuous).congr fun x => (hι x).symm
  have hzero : ∀ x, ι x = x ↔ u.idealValue (e x) = 0 := fun x => by
    rw [← u.sphereMap_refl_eq_self_iff, ← hι, he.injective.eq_iff]
  have hJcap : J ∩ u.cap = e '' (e ⁻¹' u.cap) := by
    ext x
    constructor
    · rintro ⟨hxJ, hxc⟩
      obtain ⟨y, rfl⟩ := hrange.superset ⟨hxJ, fun h : x = a => by
        subst h; exact absurd (show u.idealValue x < 0 from hxc) (by linarith)⟩
      exact mem_image_of_mem _ hxc
    · rintro ⟨y, hy, rfl⟩
      exact ⟨heJ y, hy⟩
  rcases hιc.strictMono_of_inj (Function.LeftInverse.injective hιι) with hm | hm
  · have hid : ∀ x, ι x = x := fun x => by
      rcases lt_trichotomy (ι x) x with h | h | h
      · linarith [hιι x ▸ hm h]
      · exact h
      · linarith [hιι x ▸ hm h]
    have hemp : e ⁻¹' u.cap = ∅ := eq_empty_of_forall_notMem fun x hx => by
      have h' : u.idealValue (e x) < 0 := hx
      linarith [(hzero x).1 (hid x)]
    exact ⟨by rw [hJcap, hemp, image_empty]; exact isPreconnected_empty, e 0, heJ 0, e 1, heJ 1,
      he.injective.ne zero_ne_one, (hzero 0).1 (hid 0), (hzero 1).1 (hid 1)⟩
  · obtain ⟨c, hc⟩ : ∃ c, ι c = c := by
      have h0 : (0 : ℝ) ∈ (fun x => x - ι x) '' uIcc 0 (ι 0) := by
        refine intermediate_value_uIcc (continuous_id.sub hιc).continuousOn ?_
        show (0 : ℝ) ∈ uIcc (0 - ι 0) (ι 0 - ι (ι 0))
        rw [hιι]
        rcases le_total (ι 0) 0 with h | h
        · exact mem_uIcc.2 (.inr ⟨by linarith, by linarith⟩)
        · exact mem_uIcc.2 (.inl ⟨by linarith, by linarith⟩)
      obtain ⟨c, -, hc⟩ := h0
      exact ⟨c, by linarith [show c - ι c = 0 from hc]⟩
    refine ⟨?_, e c, heJ c, a, ha, hea c, (hzero c).1 hc, ha0⟩
    have hside : ∀ S : Set ℝ, IsPreconnected S → c ∉ S →
        e '' S ⊆ u.cap ∨ e '' S ⊆ u.neg.cap := fun S hS hcS => by
      refine (hS.image _ he.continuous.continuousOn).subset_or_subset u.isOpen_cap u.neg.isOpen_cap
        u.disjoint_cap_neg ?_
      rintro _ ⟨x, hx, rfl⟩
      rcases u.mem_cap_or_idealValue_eq_zero (e x) with h | h | h
      · exact .inl h
      · exact .inr h
      · exfalso
        have hix := (hzero x).2 h
        rcases lt_trichotomy x c with h' | h' | h'
        · linarith [hm h', hix, hc]
        · exact hcS (h' ▸ hx)
        · linarith [hm h', hix, hc]
    have hswap : ∀ x, x < c → c < ι x := fun x hx => hc ▸ hm hx
    have hswap' : ∀ x, c < x → ι x < c := fun x hx => hc ▸ hm hx
    have hcc : e c ∉ u.cap := fun h => by
      have h' : u.idealValue (e c) < 0 := h
      linarith [(hzero c).1 hc]
    rw [hJcap]
    refine IsPreconnected.image ?_ _ he.continuous.continuousOn
    rcases hside (Iio c) isPreconnected_Iio (fun h => lt_irrefl c h) with hL | hL
    · rw [show e ⁻¹' u.cap = Iio c from Subset.antisymm (fun x hx => by
        rcases lt_trichotomy x c with h | h | h
        · exact h
        · exact absurd (h ▸ hx) hcc
        · refine absurd (u.sphereMap_refl_mem_neg_cap.2 (hL ⟨_, hswap' x h, rfl⟩)) ?_
          rw [hι, hrr]
          exact disjoint_left.1 u.disjoint_cap_neg hx) fun x hx => hL ⟨x, hx, rfl⟩]
      exact isPreconnected_Iio
    · rw [show e ⁻¹' u.cap = Ioi c from Subset.antisymm (fun x hx => by
        rcases lt_trichotomy x c with h | h | h
        · exact absurd (hL ⟨x, h, rfl⟩) (disjoint_left.1 u.disjoint_cap_neg hx)
        · exact absurd (h ▸ hx) hcc
        · exact h) fun x hx => by
          have h := u.sphereMap_refl_mem_cap.2 (hL ⟨_, hswap' x hx, rfl⟩)
          rwa [hι, hrr] at h]
      exact isPreconnected_Ioi

/-- **The plane of a deformed reflection.**  Let a family of disjoint Jordan discs, bounded in the
set `L` that they leave, be permuted by a reflection, and let a homeomorphism of the sphere
conjugate the reflection on `L` to an orientation-reversing involution that carries the images
of the discs as the reflection carries the discs.  The involution is the reflection in a plane
whose sides are those of the first one, and the circle of the first plane has two points in `L`. -/
theorem exists_refl_eq_of_conjugates_off_discs {u : Wall}
    {g : UpperHalfSpace ≃ᵢ UpperHalfSpace} (hg2 : g * g = 1) (hg : g ∉ orientationPreserving)
    (ψ : OnePoint ℂ ≃ₜ OnePoint ℂ) {L : Set (OnePoint ℂ)} {DS : Set (Set (OnePoint ℂ))}
    (hcover : ∀ x ∉ L, ∃ U ∈ DS, x ∈ U) (hjordan : ∀ U ∈ DS, IsJordanDisc U)
    (hdisj : ∀ U ∈ DS, ∀ V ∈ DS, U = V ∨ Disjoint U V) (hDL : ∀ U ∈ DS, Disjoint U L)
    (hfr : ∀ U ∈ DS, frontier U ⊆ L) (hrDS : ∀ U ∈ DS, sphereMap u.refl '' U ∈ DS)
    (hconj : ∀ x ∈ L, ψ (sphereMap u.refl x) = sphereMap g (ψ x))
    (himage : ∀ U ∈ DS, sphereMap g '' (ψ '' U) = ψ '' (sphereMap u.refl '' U)) :
    ∃ w : Wall, w.refl = g ∧
      (∀ x ∈ L, (x ∈ u.cap → ψ x ∈ w.cap) ∧ (x ∈ u.neg.cap → ψ x ∈ w.neg.cap)) ∧
      (∀ U ∈ DS, (U ⊆ u.cap → ψ '' U ⊆ w.cap) ∧ (U ⊆ u.neg.cap → ψ '' U ⊆ w.neg.cap)) ∧
      ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ u.idealValue x = 0 ∧ u.idealValue y = 0 := by
  have hrr := u.sphereMap_refl_refl
  have hinv : ∀ U ∈ DS, ∀ q ∈ U, u.idealValue q = 0 → sphereMap u.refl '' U = U :=
    fun U hU q hq h0 => (hdisj _ (hrDS U hU) U hU).resolve_right fun hd =>
      disjoint_left.1 hd ⟨q, hq, Wall.sphereMap_refl_eq_self h0⟩ hq
  obtain ⟨x₀, hx₀, y₀, hy₀, hxy, hx0, hy0⟩ :
      ∃ x ∈ L, ∃ y ∈ L, x ≠ y ∧ u.idealValue x = 0 ∧ u.idealValue y = 0 := by
    by_cases h : ∃ U ∈ DS, ∃ q ∈ U, u.idealValue q = 0
    · obtain ⟨U, hU, q, hq, h0⟩ := h
      obtain ⟨-, x, hx, y, hy, h⟩ := (hjordan U hU).frontier_inter_cap (hinv U hU q hq h0)
      exact ⟨x, hfr U hU hx, y, hfr U hU hy, h⟩
    · obtain ⟨x, y, hne, hx, hy⟩ := u.exists_two_idealValue_eq_zero
      have hL : ∀ z, u.idealValue z = 0 → z ∈ L := fun z hz => by_contra fun hzL =>
        let ⟨U, hU, hzU⟩ := hcover z hzL
        h ⟨U, hU, z, hzU, hz⟩
      exact ⟨x, hL x hx, y, hL y hy, hne, hx, hy⟩
  obtain ⟨w₀, hw₀⟩ := Wall.exists_refl_eq hg2 hg (w := ψ x₀)
    (by rw [← hconj x₀ hx₀, Wall.sphereMap_refl_eq_self hx0])
  subst hw₀
  have hrL : ∀ x ∈ L, sphereMap u.refl x ∈ L := fun x hx => by_contra fun h => by
    obtain ⟨U, hU, hxU⟩ := hcover _ h
    exact disjoint_left.1 (hDL _ (hrDS U hU)) ⟨_, hxU, hrr x⟩ hx
  -- off the circle the image is off the circle
  have hoff : ∀ x ∈ L, u.idealValue x ≠ 0 → ψ x ∈ w₀.cap ∪ w₀.neg.cap := fun x hx hne => by
    rcases w₀.mem_cap_or_idealValue_eq_zero (ψ x) with h | h | h
    · exact .inl h
    · exact .inr h
    · refine absurd (u.sphereMap_refl_eq_self_iff.1 (ψ.injective ?_)) hne
      rw [hconj x hx, Wall.sphereMap_refl_eq_self h]
  -- the image of a disc in a cap has one side
  have hside : ∀ U ∈ DS, U ⊆ u.cap → ψ '' U ⊆ w₀.cap ∨ ψ '' U ⊆ w₀.neg.cap := fun U hU hUc => by
    refine ((hjordan U hU).isConnected.isPreconnected.image _
      ψ.continuous.continuousOn).subset_or_subset w₀.isOpen_cap w₀.neg.isOpen_cap
      w₀.disjoint_cap_neg ?_
    rintro _ ⟨q, hq, rfl⟩
    rcases w₀.mem_cap_or_idealValue_eq_zero (ψ q) with h | h | h
    · exact .inl h
    · exact .inr h
    · exfalso
      have hmem : ψ q ∈ sphereMap w₀.refl '' (ψ '' U) :=
        ⟨_, mem_image_of_mem _ hq, Wall.sphereMap_refl_eq_self h⟩
      rw [himage U hU, ψ.injective.mem_set_image] at hmem
      obtain ⟨p, hp, rfl⟩ := hmem
      exact disjoint_left.1 u.disjoint_cap_neg (hUc hq) (u.sphereMap_refl_mem_neg_cap.2 (hUc hp))
  -- it suffices to find the side of the cap
  suffices ∃ w : Wall, w.refl = w₀.refl ∧ (∀ x ∈ L, x ∈ u.cap → ψ x ∈ w.cap) ∧
      ∀ U ∈ DS, U ⊆ u.cap → ψ '' U ⊆ w.cap by
    obtain ⟨w, hw, hwL, hwU⟩ := this
    refine ⟨w, hw, fun x hx => ⟨hwL x hx, fun h => ?_⟩,
      fun U hU => ⟨hwU U hU, fun hUn => ?_⟩, x₀, hx₀, y₀, hy₀, hxy, hx0, hy0⟩
    · rw [← hrr x, hconj _ (hrL x hx), ← hw, w.sphereMap_refl_mem_neg_cap]
      exact hwL _ (hrL x hx) (u.sphereMap_refl_mem_cap.2 h)
    · have hr : sphereMap u.refl '' U ⊆ u.cap := by
        rintro _ ⟨q, hq, rfl⟩
        exact u.sphereMap_refl_mem_cap.2 (hUn hq)
      rw [show ψ '' U = sphereMap w₀.refl '' (ψ '' (sphereMap u.refl '' U)) by
        rw [himage _ (hrDS U hU), image_image (sphereMap u.refl) (sphereMap u.refl)]; simp [hrr]]
      rintro _ ⟨q, hq, rfl⟩
      rw [← hw, w.sphereMap_refl_mem_neg_cap]
      exact hwU _ (hrDS U hU) hr hq
  have hcap : IsPreconnected u.cap :=
    (u.isSimplyConnected_cap (UpperHalfSpace.mk 0 1 one_pos)).isPathConnected.isConnected
      |>.isPreconnected
  by_cases hbig : ∃ U ∈ DS, u.cap ⊆ U
  · -- one disc is the cap
    obtain ⟨U, hU, hsub⟩ := hbig
    have hUc : U ⊆ u.cap := by
      intro q hq
      by_contra hqc
      have hUU : sphereMap u.refl '' U = U := by
        refine (hdisj _ (hrDS U hU) U hU).resolve_right fun hd => ?_
        rcases u.mem_cap_or_idealValue_eq_zero q with h | h | h
        · exact hqc h
        · exact disjoint_left.1 hd ⟨_, hsub (u.sphereMap_refl_mem_cap.2 h), hrr q⟩ hq
        · exact disjoint_left.1 hd ⟨q, hq, Wall.sphereMap_refl_eq_self h⟩ hq
      refine (hjordan U hU).exterior_nonempty.ne_empty
        (eq_empty_of_forall_notMem fun z hz => hz ?_)
      rcases u.mem_cap_or_idealValue_eq_zero z with h | h | h
      · exact subset_closure (hsub h)
      · exact subset_closure (hUU ▸ ⟨_, hsub (u.sphereMap_refl_mem_cap.2 h), hrr z⟩)
      · exact closure_mono hsub (u.mem_closure_cap h)
    have hnoL : ∀ x ∈ L, x ∉ u.cap := fun x hx h => disjoint_left.1 (hDL U hU) (hsub h) hx
    have hall : ∀ V ∈ DS, V ⊆ u.cap → V = U := fun V hV hVc =>
      (hdisj V hV U hU).resolve_right fun hd => by
        obtain ⟨q, hq⟩ := (hjordan V hV).isConnected.nonempty
        exact disjoint_left.1 hd hq (hsub (hVc hq))
    rcases hside U hU hUc with h | h
    · exact ⟨w₀, rfl, fun x hx hc => absurd hc (hnoL x hx),
        fun V hV hVc => hall V hV hVc ▸ h⟩
    · exact ⟨w₀.neg, w₀.refl_neg, fun x hx hc => absurd hc (hnoL x hx),
        fun V hV hVc => hall V hV hVc ▸ h⟩
  push Not at hbig
  have : LocallyConnectedSpace (OnePoint ℂ) := by
    have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩
    have : LocallyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
      ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) _
    exact (onePointEquivSphereOfFinrankEq (ι := Fin 3) (V := ℂ) (by simp)).locallyConnectedSpace
  -- the boundary of a disc in the cap has one side
  have hbd : ∀ U ∈ DS, ∀ z ∈ frontier U, z ∈ u.cap → ∀ z' ∈ frontier U, z' ∈ u.cap →
      ψ z ∈ w₀.cap → ψ z' ∈ w₀.cap := by
    intro U hU z hz hzc z' hz' hzc' hs
    have hne : ∀ y ∈ frontier U ∩ u.cap, ψ y ∈ w₀.cap ∪ w₀.neg.cap := fun y hy =>
      hoff y (hfr U hU hy.1) (ne_of_lt (show u.idealValue y < 0 from hy.2))
    by_cases hq : ∃ q ∈ U, u.idealValue q = 0
    · obtain ⟨q, hq, h0⟩ := hq
      have hpre := ((hjordan U hU).frontier_inter_cap (hinv U hU q hq h0)).1
      rcases (hpre.image _ ψ.continuous.continuousOn).subset_or_subset w₀.isOpen_cap
        w₀.neg.isOpen_cap w₀.disjoint_cap_neg (image_subset_iff.2 hne) with h | h
      · exact h ⟨z', ⟨hz', hzc'⟩, rfl⟩
      · exact absurd (h ⟨z, ⟨hz, hzc⟩, rfl⟩) (disjoint_left.1 w₀.disjoint_cap_neg hs)
    · push Not at hq
      have hUc : U ⊆ u.cap := by
        rcases (hjordan U hU).isConnected.isPreconnected.subset_or_subset u.isOpen_cap
          u.neg.isOpen_cap u.disjoint_cap_neg (fun q hq' => by
            rcases u.mem_cap_or_idealValue_eq_zero q with h | h | h
            exacts [.inl h, .inr h, absurd h (hq q hq')]) with h | h
        · exact h
        · obtain ⟨p, hp, hpU⟩ := mem_closure_iff.1 (frontier_subset_closure hz) _ u.isOpen_cap hzc
          exact absurd (h hpU) (disjoint_left.1 u.disjoint_cap_neg hp)
      have key : ∀ y ∈ frontier U, ψ y ∈ closure (ψ '' U) := fun y hy =>
        ψ.image_closure U ▸ mem_image_of_mem _ (frontier_subset_closure hy)
      rcases hside U hU hUc with h | h
      · refine (hne z' ⟨hz', hzc'⟩).resolve_right fun h' => ?_
        obtain ⟨p, hp, hpU⟩ := mem_closure_iff.1 (key z' hz') _ w₀.neg.isOpen_cap h'
        exact disjoint_left.1 w₀.disjoint_cap_neg (h hpU) hp
      · obtain ⟨p, hp, hpU⟩ := mem_closure_iff.1 (key z hz) _ w₀.isOpen_cap hs
        exact absurd (h hpU) (disjoint_left.1 w₀.disjoint_cap_neg hp)
  -- so the side is locally constant on the cap
  have hmeet : ∀ U ∈ DS, ∀ q ∈ U, q ∈ u.cap → ∃ z ∈ frontier U, z ∈ u.cap := by
    intro U hU q hq hqc
    by_contra! hno
    exact hbig U hU (Uniformisation.subset_of_isPreconnected (hjordan U hU).isOpen hcap
      ⟨q, hqc, hq⟩ (disjoint_left.2 fun z hz hz' => hno z hz' hz))
  let Q : Set (OnePoint ℂ) → Set (OnePoint ℂ) := fun S => {y | y ∈ u.cap ∧
    ((y ∈ L ∧ ψ y ∈ S) ∨ ∃ U ∈ DS, y ∈ U ∧ ∃ z ∈ frontier U, z ∈ u.cap ∧ ψ z ∈ S)}
  have hopen : ∀ S, IsOpen S → IsOpen (Q S) := by
    intro S hS
    refine isOpen_iff_forall_mem_open.2 ?_
    rintro y ⟨hyc, ⟨hyL, hyS⟩ | ⟨U, hU, hyU, z, hz⟩⟩
    · set O := u.cap ∩ ψ ⁻¹' S
      have hO : IsOpen O := u.isOpen_cap.inter (hS.preimage ψ.continuous)
      refine ⟨connectedComponentIn O y, fun q hq => ?_, hO.connectedComponentIn,
        mem_connectedComponentIn ⟨hyc, hyS⟩⟩
      have hqO := connectedComponentIn_subset O y hq
      refine ⟨hqO.1, ?_⟩
      by_cases hqL : q ∈ L
      · exact .inl ⟨hqL, hqO.2⟩
      obtain ⟨U, hU, hqU⟩ := hcover q hqL
      obtain ⟨z, hzC, hzf⟩ : ∃ z ∈ connectedComponentIn O y, z ∈ frontier U := by
        by_contra! hno
        exact disjoint_left.1 (hDL U hU) (Uniformisation.subset_of_isPreconnected
          (hjordan U hU).isOpen isPreconnected_connectedComponentIn ⟨q, hq, hqU⟩
          (disjoint_left.2 hno) (mem_connectedComponentIn ⟨hyc, hyS⟩)) hyL
      exact .inr ⟨U, hU, hqU, z, hzf, connectedComponentIn_subset O y hzC⟩
    · exact ⟨U ∩ u.cap, fun q hq => ⟨hq.2, .inr ⟨U, hU, hq.1, z, hz⟩⟩,
        (hjordan U hU).isOpen.inter u.isOpen_cap, hyU, hyc⟩
  have hQ : Disjoint (Q w₀.cap) (Q w₀.neg.cap) := disjoint_left.2 fun y h₁ h₂ => by
    rcases h₁.2 with ⟨hL, hS⟩ | ⟨U, hU, hyU, z, hz, hzc, hS⟩
    · rcases h₂.2 with ⟨-, hS'⟩ | ⟨U', hU', hyU', -⟩
      · exact disjoint_left.1 w₀.disjoint_cap_neg hS hS'
      · exact disjoint_left.1 (hDL U' hU') hyU' hL
    · rcases h₂.2 with ⟨hL, -⟩ | ⟨U', hU', hyU', z', hz', hzc', hS'⟩
      · exact disjoint_left.1 (hDL U hU) hyU hL
      · rw [← (hdisj U hU U' hU').resolve_right fun hd => disjoint_left.1 hd hyU hyU'] at hz'
        exact disjoint_left.1 w₀.disjoint_cap_neg (hbd U hU z hz hzc z' hz' hzc' hS) hS'
  have hsub : u.cap ⊆ Q w₀.cap ∪ Q w₀.neg.cap := fun y hy => by
    by_cases hyL : y ∈ L
    · exact (hoff y hyL (ne_of_lt (show u.idealValue y < 0 from hy))).imp
        (fun h => ⟨hy, .inl ⟨hyL, h⟩⟩) fun h => ⟨hy, .inl ⟨hyL, h⟩⟩
    obtain ⟨U, hU, hyU⟩ := hcover y hyL
    obtain ⟨z, hz, hzc⟩ := hmeet U hU y hyU hy
    exact (hoff z (hfr U hU hz) (ne_of_lt (show u.idealValue z < 0 from hzc))).imp
      (fun h => ⟨hy, .inr ⟨U, hU, hyU, z, hz, hzc, h⟩⟩)
      fun h => ⟨hy, .inr ⟨U, hU, hyU, z, hz, hzc, h⟩⟩
  obtain ⟨w, hw, hwQ, hw2⟩ : ∃ w : Wall, w.refl = w₀.refl ∧ u.cap ⊆ Q w.cap ∧
      ∀ T, T ⊆ w₀.cap ∨ T ⊆ w₀.neg.cap → T ⊆ w.cap ∨ T ⊆ w.neg.cap := by
    rcases hcap.subset_or_subset (hopen _ w₀.isOpen_cap) (hopen _ w₀.neg.isOpen_cap) hQ hsub with
      h | h
    · exact ⟨w₀, rfl, h, fun T => id⟩
    · exact ⟨w₀.neg, w₀.refl_neg, h, fun T hT => by rw [Wall.neg_neg']; exact hT.symm⟩
  refine ⟨w, hw, fun x hx hxc => ?_, fun U hU hUc => ?_⟩
  · rcases (hwQ hxc).2 with ⟨-, h⟩ | ⟨U, hU, hxU, -⟩
    · exact h
    · exact absurd hx (disjoint_left.1 (hDL U hU) hxU)
  · obtain ⟨q, hq⟩ := (hjordan U hU).isConnected.nonempty
    rcases (hwQ (hUc hq)).2 with ⟨hL, -⟩ | ⟨U', hU', hqU', z, hz, -, hzw⟩
    · exact absurd hL (disjoint_left.1 (hDL U hU) hq)
    · rw [← (hdisj U hU U' hU').resolve_right fun hd => disjoint_left.1 hd hq hqU'] at hz
      obtain ⟨p, hp, hpU⟩ := mem_closure_iff.1 (ψ.image_closure U ▸
        mem_image_of_mem _ (frontier_subset_closure hz)) _ w.isOpen_cap hzw
      exact (hw2 _ (hside U hU hUc)).resolve_right fun h =>
        disjoint_left.1 w.disjoint_cap_neg hp (h hpU)

end Kleinian.Gluing
