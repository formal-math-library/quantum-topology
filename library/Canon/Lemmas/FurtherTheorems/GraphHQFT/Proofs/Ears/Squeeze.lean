/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Erase.Body
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Ears.RayMove
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Slide.Piece

/-!
# The box of a coupon squeezed into its port

A coupon with one slot is on a strand.  An isotopy of the manifold squeezes its box into the port,
the middle third of the box, so that the box becomes a part of the thickened strand.  The rest of
the body of the graph does not move.

## Main definitions

* `FurtherTheorems.GraphHQFT.boxSize`, `portSize`: the sizes about the middle of a box whose units are
  the box and the column over its middle third.
* `FurtherTheorems.GraphHQFT.CutGraph.Squeeze`: the isotopies.

## Main results

* `FurtherTheorems.GraphHQFT.CutGraph.nonempty_squeeze`: they exist.
-/

open Set Function RibbonGraphB
open FurtherTheory.GraphHQFT (within)
open FieldTheoryResults.SurgeryHQFT (box portPlace)
open scoped Manifold unitInterval

noncomputable section

namespace FurtherTheorems.GraphHQFT

/-- The middle of the box. -/
def boxMiddle : ℝ × ℝ × ℝ :=
  (1 / 2, 1 / 2, 0)

/-- The size about its middle whose unit is the box. -/
def boxSize (v : ℝ × ℝ × ℝ) : ℝ :=
  max (2 * |v.1|) (max (2 * |v.2.1|) |v.2.2|)

/-- The size whose unit is the column over the middle third of the box. -/
def portSize (v : ℝ × ℝ × ℝ) : ℝ :=
  max (6 * |v.1|) |v.2.2|

theorem isSize_boxSize : IsSize boxSize where
  continuous := by unfold boxSize; fun_prop
  smul a v ha := by
    simp only [boxSize, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg ha,
      mul_max_of_nonneg _ _ ha, mul_left_comm]

theorem isSize_portSize : IsSize portSize where
  continuous := by unfold portSize; fun_prop
  smul a v ha := by
    simp only [portSize, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, abs_mul, abs_of_nonneg ha,
      mul_max_of_nonneg _ _ ha, mul_left_comm]

theorem boxSize_le_iff {v : ℝ × ℝ × ℝ} {r : ℝ} :
    boxSize v ≤ r ↔ 2 * |v.1| ≤ r ∧ 2 * |v.2.1| ≤ r ∧ |v.2.2| ≤ r := by
  simp [boxSize]

theorem portSize_le_iff {v : ℝ × ℝ × ℝ} {r : ℝ} :
    portSize v ≤ r ↔ 6 * |v.1| ≤ r ∧ |v.2.2| ≤ r := by
  simp [portSize]

theorem boxSize_pos {v : ℝ × ℝ × ℝ} (hv : v ≠ 0) : 0 < boxSize v := by
  by_contra! h
  obtain ⟨h₁, h₂, h₃⟩ := boxSize_le_iff.1 h
  exact hv (Prod.ext (abs_nonpos_iff.1 (by linarith)) (Prod.ext (abs_nonpos_iff.1 (by linarith))
    (abs_nonpos_iff.1 h₃)))

theorem norm_le_boxSize (v : ℝ × ℝ × ℝ) : ‖v‖ ≤ boxSize v := by
  obtain ⟨h₁, h₂, h₃⟩ := boxSize_le_iff.1 (le_refl (boxSize v))
  simp only [Prod.norm_def, Real.norm_eq_abs, max_le_iff]
  exact ⟨by linarith [abs_nonneg v.1], by linarith [abs_nonneg v.2.1], h₃⟩

theorem boxSize_smul_le {a : ℝ} (ha : a ∈ Ioc (0 : ℝ) 1) (v : ℝ × ℝ × ℝ) :
    boxSize (a • v) ≤ boxSize v := by
  rw [isSize_boxSize.smul _ _ ha.1.le]
  exact mul_le_of_le_one_left ((norm_nonneg v).trans (norm_le_boxSize v)) ha.2

theorem portSize_le (v : ℝ × ℝ × ℝ) : portSize v ≤ 3 * boxSize v := by
  obtain ⟨h₁, h₂, h₃⟩ := boxSize_le_iff.1 (le_refl (boxSize v))
  exact portSize_le_iff.2 ⟨by linarith, by linarith [abs_nonneg v.2.2]⟩

theorem mem_box_iff {p : ℝ × ℝ × ℝ} : p ∈ box ↔ boxSize (p - boxMiddle) ≤ 1 := by
  rw [boxSize_le_iff]
  have h : ∀ x : ℝ, 2 * |x - 1 / 2| ≤ 1 ↔ x ∈ Icc (0 : ℝ) 1 := fun x => by
    rw [← le_div_iff₀' two_pos, abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  simp only [boxMiddle, Prod.fst_sub, Prod.snd_sub, sub_zero, h, abs_le]
  rfl

namespace CutGraph

variable {W : HQFT.Cobordism.{0} 2} (Γ : CutGraph W) (D : Fin Γ.coupons)

/-- **A squeeze of a coupon with one slot**: an isotopy of the manifold that moves the points of its
box towards the middle and squeezes the box into its port.  The rest of the body of the graph and
the boundary of the manifold do not move. -/
structure Squeeze where
  /-- The isotopy. -/
  map : I → W.W ≃ₜ W.W
  continuous_map : Continuous fun p : I × W.W => map p.1 p.2
  map_zero : ∀ x, map 0 x = x
  map_eq_self : ∀ t, ∀ x ∈ Γ.body ∪ (𝓡∂ (2 + 1)).boundary W.W, x ∉ Γ.coupon D '' box → map t x = x
  exists_map_eq : ∀ t, ∀ p ∈ box, ∃ a ∈ Ioc (0 : ℝ) 1,
    map t (Γ.coupon D p) = Γ.coupon D (boxMiddle + a • (p - boxMiddle))
  map_coupon_eq_self : ∀ t, ∀ p ∈ box, portSize (p - boxMiddle) ≤ boxSize (p - boxMiddle) →
    map t (Γ.coupon D p) = Γ.coupon D p
  image_box : map 1 '' (Γ.coupon D '' box) = Γ.port (Γ.first D) '' box

variable {D}

/-- The port of a coupon with one slot is the middle third of its box. -/
theorem image_port_eq (hD : Γ.size D = 1) : Γ.port (Γ.first D) '' box =
    Γ.coupon D '' {p | p ∈ box ∧ portSize (p - boxMiddle) ≤ 1} := by
  have hp : ∀ s : ℝ, portPlace (Γ.size D) 0 s = (1 + s) / 3 := fun s => by
    rw [hD, portPlace]
    norm_num
  have h : ∀ x : ℝ, 6 * |x - 1 / 2| ≤ 1 ↔ 3 * x - 1 ∈ Icc (0 : ℝ) 1 := fun x => by
    rw [← le_div_iff₀' (by norm_num), abs_le]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith
  ext x
  constructor
  · rintro ⟨p, ⟨h₁, h₂, h₃⟩, rfl⟩
    refine ⟨(portPlace (Γ.size D) 0 p.1, p.2), ⟨Γ.portPlace_mem_box (Γ.first D) ⟨h₁, h₂, h₃⟩,
      portSize_le_iff.2 ⟨(h _).2 ?_, ?_⟩⟩, rfl⟩
    · rw [hp]
      convert h₁ using 1
      ring
    · simpa [boxMiddle, abs_le] using h₃
  · rintro ⟨p, ⟨⟨h₁, h₂, h₃⟩, hps⟩, rfl⟩
    refine ⟨(3 * p.1 - 1, p.2), ⟨(h _).1 (portSize_le_iff.1 hps).1, h₂, h₃⟩, ?_⟩
    show Γ.coupon D (portPlace (Γ.size D) 0 _, p.2) = _
    rw [hp]
    exact congrArg _ (Prod.ext (by ring) rfl)

/-- In the coordinates of a coupon with one slot the body is the box and the column over its middle
third, near the box. -/
theorem exists_nhds_body_eq (hD : Γ.size D = 1) (C : ThickChart ∅ (Γ.coupon D)) :
    ∃ h > 1, ∀ v, boxSize v ≤ h → boxMiddle + v ∈ C.dom ∧
      (Γ.coupon D (boxMiddle + v) ∈ Γ.body → boxSize v ≤ 1 ∨ portSize v ≤ 1) := by
  choose! N hN hNC hyN hbody using fun y₀ (hy₀ : y₀ ∈ box) => Γ.exists_body_eq_coupon D C hy₀
  obtain ⟨δ, hδ, hsub⟩ := isCompact_box.exists_thickening_subset_open
    (isOpen_biUnion hN) fun y hy => mem_biUnion hy (hyN y hy)
  refine ⟨1 + δ / 2, by linarith, fun v hv => ?_⟩
  have hmem : boxMiddle + v ∈ ⋃ y ∈ box, N y := by
    refine hsub (Metric.mem_thickening_iff.2 ⟨boxMiddle + (1 + δ / 2)⁻¹ • v, ?_, ?_⟩)
    · rw [mem_box_iff, add_sub_cancel_left, isSize_boxSize.smul _ _ (by positivity),
        inv_mul_le_one₀ (by positivity)]
      exact hv
    · have hr : (1 + δ / 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
      have e : v - (1 + δ / 2)⁻¹ • v = (1 - (1 + δ / 2)⁻¹) • v := by rw [sub_smul, one_smul]
      rw [dist_add_left, dist_eq_norm, e, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 hr)]
      refine (mul_le_mul_of_nonneg_left ((norm_le_boxSize v).trans hv)
        (sub_nonneg.2 hr)).trans_lt ?_
      rw [sub_mul, inv_mul_cancel₀ (by positivity)]
      linarith
  obtain ⟨y, hy, hyv⟩ := mem_iUnion₂.1 hmem
  refine ⟨hNC y hy hyv, fun hb => ?_⟩
  refine ((hbody y hy _ hyv).1.1 hb).imp (fun h => by simpa using mem_box_iff.1 h) ?_
  rintro ⟨i, e, ⟨h₁, h₂⟩, -, h₃⟩
  have hi : (i : ℕ) = 0 := by omega
  rw [hi, hD] at h₁ h₂
  norm_num [portPlace, boxMiddle] at h₁ h₂ h₃
  refine portSize_le_iff.2 ⟨?_, abs_le.2 h₃⟩
  rw [← le_div_iff₀' (by norm_num), abs_le]
  constructor <;> linarith

/-- **Coupons with one slot are squeezed.** -/
theorem nonempty_squeeze (hD : Γ.size D = 1) : Nonempty (Γ.Squeeze D) := by
  obtain ⟨C⟩ := nonempty_thickChart (Γ.isThick_coupon D)
  obtain ⟨h, hh, hdom⟩ := Γ.exists_nhds_body_eq hD C
  obtain ⟨F, hF, hF₀, hFa, hFe, hF₁⟩ := exists_isotopy_ray isSize_boxSize (fun _ => boxSize_pos)
    isSize_portSize portSize_le hh
  -- the isotopy on a neighbourhood of the box
  let K : Set (ℝ × ℝ × ℝ) := {v | boxSize v ≤ h}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℝ × ℝ × ℝ) h).of_isClosed_subset
    (isClosed_le isSize_boxSize.continuous continuous_const)
      fun v hv => mem_closedBall_zero_iff.2 ((norm_le_boxSize v).trans hv)
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hFK : ∀ t, ∀ v ∈ K, F t v ∈ K := fun t v hv => by
    obtain ⟨a, ha, e⟩ := hFa t v
    exact e ▸ (boxSize_smul_le ha v).trans hv
  have hKC : ∀ v ∈ K, boxMiddle + v ∈ C.dom ∩ within ∅ := fun v hv =>
    ⟨(hdom v hv).1, within_empty ▸ trivial⟩
  let j : C(K, W.W) := ⟨fun v => Γ.coupon D (boxMiddle + v),
    C.continuousOn.comp_continuous (by fun_prop) fun v => hKC v v.2⟩
  have hj : Injective j := fun v v' e =>
    Subtype.ext (add_left_cancel (C.injOn (hKC v v.2) (hKC v' v'.2) e))
  let u : C(I × K, K) := ⟨fun p => ⟨F p.1 p.2, hFK _ _ p.2.2⟩,
    (hF.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _⟩
  have hu : ∀ k, j k ∈ closure (range j)ᶜ → ∀ t, u (t, k) = k := fun k hk t => by
    refine Subtype.ext (hFe t k (.inl (not_lt.1 fun hlt => ?_)))
    rw [closure_compl] at hk
    refine hk (mem_interior.2 ⟨_, ?_, C.isOpen_image_of_subset
      (N := {p | boxSize (p - boxMiddle) < h}) (isOpen_lt (isSize_boxSize.continuous.comp
        (by fun_prop)) continuous_const) fun p hp => ?_, boxMiddle + k, ⟨?_, (hKC k k.2).2⟩, rfl⟩)
    · rintro _ ⟨p, ⟨hp, -⟩, rfl⟩
      exact ⟨⟨p - boxMiddle, le_of_lt (b := h) hp⟩, congrArg (Γ.coupon D) (add_sub_cancel _ _)⟩
    · simpa using (hdom (p - boxMiddle) (le_of_lt hp)).1
    · simpa using hlt
  have hub : ∀ t, Bijective fun k => u (t, k) := fun t => by
    refine ⟨fun k k' e => Subtype.ext ((F t).injective (congrArg Subtype.val e)), fun k => ?_⟩
    have hk : (F t).symm k ∈ K := by
      by_contra hn
      have := hFe t ((F t).symm k) (.inl (not_le.1 hn).le)
      rw [(F t).apply_symm_apply] at this
      exact hn (this ▸ k.2)
    exact ⟨⟨_, hk⟩, Subtype.ext ((F t).apply_symm_apply k)⟩
  let G := pieceMotion hj u hu
  have hG : ∀ t, Bijective fun x => G (t, x) := fun t => bijective_pieceMotion hj u hu (hub t)
  have hbK : ∀ p ∈ box, p - boxMiddle ∈ K := fun p hp => (mem_box_iff.1 hp).trans hh.le
  have hGp : ∀ t, ∀ p ∈ box, G (t, Γ.coupon D p) = Γ.coupon D (boxMiddle + F t (p - boxMiddle)) :=
    fun t p hp => by
    have e : Γ.coupon D p = j ⟨p - boxMiddle, hbK p hp⟩ :=
      congrArg (Γ.coupon D) (add_sub_cancel _ _).symm
    rw [e]
    exact pieceMotion_apply hj u hu t _
  refine ⟨{
    map t := (show Continuous (Equiv.ofBijective _ (hG t)) from
      G.continuous.comp (Continuous.prodMk_right t)).homeoOfEquivCompactToT2
    continuous_map := G.continuous
    map_zero := fun x => ?_
    map_eq_self := fun t x hx hxD => ?_
    exists_map_eq := fun t p hp => ?_
    map_coupon_eq_self := fun t p hp hps => ?_
    image_box := ?_ }⟩
  · by_cases hx : x ∈ range j
    · obtain ⟨k, rfl⟩ := hx
      exact (pieceMotion_apply hj u hu 0 k).trans (congrArg j (Subtype.ext (hF₀ k)))
    · exact pieceMotion_of_notMem hj u hu 0 hx
  · by_cases hr : x ∈ range j
    · obtain ⟨k, rfl⟩ := hr
      refine (pieceMotion_apply hj u hu t k).trans (congrArg j (Subtype.ext (hFe t k (.inr ?_))))
      have hk : 1 < boxSize k := by
        by_contra! hk
        exact hxD ⟨_, mem_box_iff.2 (by simpa using hk), rfl⟩
      rcases hx with hx | hx
      · exact (((hdom k k.2).2 hx).resolve_left hk.not_ge).trans hk.le
      · obtain ⟨i, hi, -⟩ := (C.mem_boundary _ (hKC k k.2)).1 hx
        exact hi.elim
    · exact pieceMotion_of_notMem hj u hu t hr
  · obtain ⟨a, ha, e⟩ := hFa t (p - boxMiddle)
    exact ⟨a, ha, e ▸ hGp t p hp⟩
  · refine (hGp t p hp).trans ?_
    rw [hFe t _ (.inr hps), add_sub_cancel]
  · rw [Γ.image_port_eq hD]
    ext x
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩
      have hp' := mem_box_iff.1 hp
      obtain ⟨a, ha, e⟩ := hFa 1 (p - boxMiddle)
      refine ⟨boxMiddle + F 1 (p - boxMiddle), ⟨mem_box_iff.2 ?_, ?_⟩, (hGp 1 p hp).symm⟩
      · rw [add_sub_cancel_left, e]
        exact (boxSize_smul_le ha _).trans hp'
      · rw [add_sub_cancel_left]
        exact (hF₁ _).2 (.inr hp')
    · rintro ⟨q, ⟨hq, hq'⟩, rfl⟩
      obtain ⟨v, hv⟩ := (F 1).surjective (q - boxMiddle)
      have hvb : boxSize v ≤ 1 := by
        by_contra! hn
        have h₁ := ((hF₁ v).1 (hv ▸ hq')).resolve_right hn.not_ge
        rw [hFe 1 v (.inr (h₁.trans hn.le))] at hv
        exact hn.not_ge (hv ▸ mem_box_iff.1 hq)
      have hp : boxMiddle + v ∈ box := mem_box_iff.2 (by simpa using hvb)
      refine ⟨_, ⟨_, hp, rfl⟩, (hGp 1 _ hp).trans ?_⟩
      rw [add_sub_cancel_left, hv, add_sub_cancel]

end CutGraph

end FurtherTheorems.GraphHQFT

end
