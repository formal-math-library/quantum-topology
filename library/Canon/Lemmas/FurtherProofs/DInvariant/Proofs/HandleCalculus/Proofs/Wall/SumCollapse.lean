import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.Sum
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.StableInvariance.SumUnique
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.HandleCalculus.Proofs.Stable.SumSimplyConnected
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.FindSyntax
import Mathlib.Tactic.Have

/-!
# Collapsing one summand of a connected sum

Two spaces glued along punctured balls by inversion map onto each of them: the squeeze, radial on
the ball of radius two, sends the ball of radius one to the centre and is homotopic to the
identity; read on the glued space it is a continuous map which is the inverse of the gluing map
outside that ball and sends the other summand into the ball.

## Main definitions

* `FurtherProofs.DInvariant.HandleCalculus.Wall.IsNeck`: two spaces glued along punctured balls.

## Main results

* `FurtherProofs.DInvariant.HandleCalculus.Wall.IsNeck.exists_collapse`: the collapse.
* `FurtherProofs.DInvariant.HandleCalculus.Wall.isNeck_of_sumData`: interior sums of bordisms are
  of this form. -/

open Set Function Filter Topology Metric EuclideanGeometry

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace FurtherProofs.DInvariant.HandleCalculus.Wall

open FurtherProofs.DInvariant

/-- Four-dimensional Euclidean space. -/
@[reducible] private def R4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The space `Z` is `X` and `Y` glued along the punctured balls `i₁`, `i₂` by inversion, through
the maps `j₁`, `j₂` of the complements of the centres. -/
structure IsNeck {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    (i₁ : EuclideanSpace ℝ (Fin 4) → X) (i₂ : EuclideanSpace ℝ (Fin 4) → Y) (j₁ : X → Z)
    (j₂ : Y → Z) : Prop where
  left : IsOpenEmbedding i₁
  right : IsOpenEmbedding i₂
  emb₁ : IsOpenEmbedding (({i₁ 0}ᶜ : Set X).domRestrict j₁)
  emb₂ : IsOpenEmbedding (({i₂ 0}ᶜ : Set Y).domRestrict j₂)
  cover : j₁ '' {i₁ 0}ᶜ ∪ j₂ '' {i₂ 0}ᶜ = univ
  meet : ∀ x y, x ≠ i₁ 0 → y ≠ i₂ 0 →
    (j₁ x = j₂ y ↔ ∃ v, v ≠ 0 ∧ x = i₁ v ∧ y = i₂ (inversion 0 1 v))

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  {i₁ : R4 → X} {i₂ : R4 → Y} {j₁ : X → Z} {j₂ : Y → Z}

namespace IsNeck

/-- The roles of the two summands may be exchanged. -/
theorem symm (h : IsNeck i₁ i₂ j₁ j₂) : IsNeck i₂ i₁ j₂ j₁ where
  left := h.right
  right := h.left
  emb₁ := h.emb₂
  emb₂ := h.emb₁
  cover := (union_comm _ _).trans h.cover
  meet y x hy hx := by
    rw [eq_comm, h.meet x y hx hy]
    constructor <;> rintro ⟨v, hv, rfl, rfl⟩ <;>
      exact ⟨inversion 0 1 v, fun e => hv ((inversion_eq_center one_ne_zero).1 e),
        by simp, by simp⟩

/-- The first gluing map is injective off the centre. -/
theorem inj₁ (h : IsNeck i₁ i₂ j₁ j₂) {x x' : X} (hx : x ≠ i₁ 0) (hx' : x' ≠ i₁ 0)
    (e : j₁ x = j₁ x') : x = x' :=
  congrArg Subtype.val (h.emb₁.injective (show ({i₁ 0}ᶜ : Set X).domRestrict j₁ ⟨x, hx⟩ =
    ({i₁ 0}ᶜ : Set X).domRestrict j₁ ⟨x', hx'⟩ from e))

/-- A radial factor: `t` on the unit ball, `1` outside the ball of radius two. -/
theorem exists_radialFactor : ∃ φ : C(I × R4, ℝ), (∀ t v, ‖v‖ ≤ 1 → φ (t, v) = t) ∧
    (∀ t v, 2 ≤ ‖v‖ → φ (t, v) = 1) ∧ (∀ v, φ (1, v) = 1) ∧
    ∀ t v, 0 ≤ φ (t, v) ∧ φ (t, v) ≤ 1 := by
  refine ⟨⟨fun p => (p.1 : ℝ) + (1 - p.1) * max 0 (min 1 (‖p.2‖ - 1)), by fun_prop⟩,
    fun t v hv => ?_, fun t v hv => ?_, fun v => ?_, fun t v => ?_⟩
  · simp [max_eq_left (show min 1 (‖v‖ - 1) ≤ 0 from (min_le_right _ _).trans (by linarith))]
  · simp [min_eq_left (show (1 : ℝ) ≤ ‖v‖ - 1 by linarith)]
  · simp
  · have h1 : max 0 (min 1 (‖v‖ - 1)) ≤ 1 := max_le zero_le_one (min_le_left _ _)
    have h2 : (0 : ℝ) ≤ max 0 (min 1 (‖v‖ - 1)) := le_max_left _ _
    exact ⟨add_nonneg t.2.1 (mul_nonneg (by linarith [t.2.2]) h2),
      by simp only [ContinuousMap.coe_mk]; nlinarith [t.2.1, t.2.2]⟩

/-- **The squeeze**: a homotopy of the identity to a map that sends the unit ball to the centre,
stationary outside the ball of radius two and keeping the ball of radius two. -/
theorem exists_squeeze [T2Space X] {i : R4 → X} (hi : IsOpenEmbedding i) :
    ∃ F : C(I × X, X), (∀ x, F (1, x) = x) ∧ (∀ v, ‖v‖ ≤ 1 → F (0, i v) = i 0) ∧
      (∀ t x, x ∉ i '' closedBall 0 2 → F (t, x) = x) ∧
      (∀ t x, x ∈ range i → F (t, x) ∈ range i) ∧
      ∀ t x, x ∈ i '' closedBall 0 2 → F (t, x) ∈ i '' closedBall 0 2 := by
  classical
  obtain ⟨φ, hφ1, hφ2, hφone, hφb⟩ := exists_radialFactor
  let f : I × X → X := fun p => if h : p.2 ∈ range i then i (φ (p.1, h.choose) • h.choose) else p.2
  have hfi : ∀ t v, f (t, i v) = i (φ (t, v) • v) := fun t v => by
    have h : i v ∈ range i := ⟨v, rfl⟩
    simp only [f, dif_pos h]
    rw [hi.injective h.choose_spec]
  have hout : ∀ t x, x ∉ i '' closedBall 0 2 → f (t, x) = x := fun t x hx => by
    by_cases h : x ∈ range i
    · obtain ⟨v, rfl⟩ := h
      rw [hfi, hφ2 t v (le_of_not_gt fun hv => hx ⟨v, mem_closedBall_zero_iff.2 hv.le, rfl⟩),
        one_smul]
    · simp only [f, dif_neg h]
  have hcont : Continuous f := by
    refine continuous_iff_continuousAt.2 fun ⟨t, x⟩ => ?_
    by_cases h : x ∈ range i
    · obtain ⟨v, rfl⟩ := h
      have he : IsOpenEmbedding (Prod.map (id : I → I) i) := IsOpenEmbedding.id.prodMap hi
      rw [show (t, i v) = Prod.map (id : I → I) i (t, v) from rfl,
        ← he.continuousAt_iff (g := f),
        show f ∘ Prod.map (id : I → I) i = fun p => i (φ p • p.2) from funext fun p => hfi p.1 p.2]
      exact hi.continuous.continuousAt.comp ((φ.continuous.smul continuous_snd).continuousAt)
    · have hK : IsClosed (i '' closedBall 0 2) :=
        ((isCompact_closedBall 0 2).image hi.continuous).isClosed
      refine continuousAt_snd.congr (eventually_of_mem
        ((hK.isOpen_compl.preimage continuous_snd).mem_nhds
          (show x ∉ i '' closedBall 0 2 from fun h' => h (image_subset_range _ _ h')))
        fun p hp => (hout p.1 p.2 hp).symm)
  refine ⟨⟨f, hcont⟩, fun x => ?_, fun v hv => ?_, hout, ?_, ?_⟩
  · show f (1, x) = x
    by_cases h : x ∈ range i
    · obtain ⟨v, rfl⟩ := h
      rw [hfi, hφone, one_smul]
    · exact hout 1 x fun h' => h (image_subset_range _ _ h')
  · show f (0, i v) = i 0
    simp [hfi, hφ1 0 v hv]
  · rintro t _ ⟨v, rfl⟩
    exact ⟨_, (hfi t v).symm⟩
  · rintro t _ ⟨v, hv, rfl⟩
    refine ⟨φ (t, v) • v, mem_closedBall_zero_iff.2 ?_, (hfi t v).symm⟩
    rw [norm_smul, Real.norm_of_nonneg (hφb t v).1]
    exact (mul_le_of_le_one_left (norm_nonneg v) (hφb t v).2).trans (mem_closedBall_zero_iff.1 hv)

/-- **The collapse of the second summand.**  A continuous map of the glued space onto the first
summand: read through the first gluing map it is homotopic to the inclusion, it inverts it
outside the ball of radius two, it sends the second summand into the ball and its part outside
the unit ball to the centre. -/
theorem exists_collapse [T2Space X] [T2Space Y] (h : IsNeck i₁ i₂ j₁ j₂) :
    ∃ (c : C(Z, X)) (F : C(I × ↥({i₁ 0}ᶜ : Set X), X)),
      (∀ x, F (1, x) = x) ∧ (∀ x, F (0, x) = c (j₁ x)) ∧
      (∀ y, y ≠ i₂ 0 → c (j₂ y) ∈ range i₁) ∧
      (∀ y, y ∉ i₂ '' closedBall 0 1 → c (j₂ y) = i₁ 0) ∧
      (∀ x, x ∉ i₁ '' closedBall 0 2 → c (j₁ x) = x) ∧
      ∀ z, c z ∉ i₁ '' closedBall 0 2 → z = j₁ (c z) := by
  classical
  obtain ⟨F, hF1, hF0, hFout, hFr, hFK⟩ := exists_squeeze h.left
  let F₀ : X → X := fun x => F (0, x)
  have hF₀ : Continuous F₀ := F.continuous.comp (Continuous.prodMk_right 0)
  let c : Z → X := fun z =>
    if hz : z ∈ j₁ '' {i₁ 0}ᶜ then F₀ hz.choose else i₁ 0
  have hc1 : ∀ x, x ≠ i₁ 0 → c (j₁ x) = F₀ x := fun x hx => by
    have hz : j₁ x ∈ j₁ '' {i₁ 0}ᶜ := ⟨x, hx, rfl⟩
    simp only [c, dif_pos hz]
    rw [h.inj₁ hz.choose_spec.1 hx hz.choose_spec.2]
  -- on the second summand, through the coordinates of the neck
  have hc2 : ∀ u, u ≠ 0 → c (j₂ (i₂ u)) = F₀ (i₁ (inversion 0 1 u)) := fun u hu => by
    have hv : inversion 0 1 u ≠ 0 := fun e => hu ((inversion_eq_center one_ne_zero).1 e)
    have hx : i₁ (inversion 0 1 u) ≠ i₁ 0 := fun e => hv (h.left.injective e)
    have e : j₁ (i₁ (inversion 0 1 u)) = j₂ (i₂ u) :=
      (h.meet _ _ hx fun e => hu (h.right.injective e)).2
        ⟨_, hv, rfl, by rw [inversion_inversion _ one_ne_zero]⟩
    rw [← e, hc1 _ hx]
  have hc3 : ∀ y, y ∉ i₂ '' closedBall 0 1 → c (j₂ y) = i₁ 0 := fun y hy => by
    have hy0 : y ≠ i₂ 0 := fun e => hy (e ▸ ⟨0, mem_closedBall_self zero_le_one, rfl⟩)
    by_cases hz : j₂ y ∈ j₁ '' {i₁ 0}ᶜ
    · obtain ⟨x, hx, e⟩ := hz
      obtain ⟨v, hv, rfl, rfl⟩ := (h.meet x y hx hy0).1 e
      rw [← e, hc1 _ hx]
      refine hF0 v (le_of_not_gt fun hv1 => hy ⟨_, mem_closedBall_zero_iff.2 ?_, rfl⟩)
      rw [norm_inversion_unit, div_le_one (norm_pos_iff.2 hv)]
      exact hv1.le
    · simp only [c, dif_neg hz]
  have hrange : ∀ y, y ≠ i₂ 0 → c (j₂ y) ∈ range i₁ := fun y hy => by
    by_cases hy' : y ∈ i₂ '' closedBall 0 1
    · obtain ⟨u, -, rfl⟩ := hy'
      rw [hc2 u fun e => hy (congrArg i₂ e)]
      exact hFr 0 _ (mem_range_self _)
    · rw [hc3 y hy']
      exact mem_range_self 0
  have hcont : Continuous c := by
    refine continuous_iff_continuousAt.2 fun z => ?_
    rcases h.cover.symm.subset (mem_univ z) with ⟨x, hx, rfl⟩ | ⟨y, hy, rfl⟩
    · rw [show j₁ x = ({i₁ 0}ᶜ : Set X).domRestrict j₁ ⟨x, hx⟩ from rfl,
        ← h.emb₁.continuousAt_iff (g := c)]
      exact ((hF₀.comp continuous_subtype_val).congr
        (g := c ∘ ({i₁ 0}ᶜ : Set X).domRestrict j₁) fun x => (hc1 x.1 x.2).symm).continuousAt
    · rw [show j₂ y = ({i₂ 0}ᶜ : Set Y).domRestrict j₂ ⟨y, hy⟩ from rfl,
        ← h.emb₂.continuousAt_iff (g := c)]
      by_cases hy' : y ∈ range i₂
      · obtain ⟨u, rfl⟩ := hy'
        have hu : u ≠ 0 := fun e => hy (congrArg i₂ e)
        have he : IsOpenEmbedding
            (fun v : ↥({0}ᶜ : Set R4) => (⟨i₂ v, fun e => v.2 (h.right.injective e)⟩ :
              ↥({i₂ 0}ᶜ : Set Y))) :=
          IsOpenEmbedding.of_comp _
            (isOpen_compl_singleton (X := Y)).isOpenEmbedding_subtypeVal
            (h.right.comp isOpen_compl_singleton.isOpenEmbedding_subtypeVal)
        rw [show (⟨i₂ u, hy⟩ : ↥({i₂ 0}ᶜ : Set Y)) = (fun v : ↥({0}ᶜ : Set R4) =>
            (⟨i₂ v, fun e => v.2 (h.right.injective e)⟩ : ↥({i₂ 0}ᶜ : Set Y))) ⟨u, hu⟩ from rfl,
          ← he.continuousAt_iff]
        have hinv : Continuous fun v : ↥({0}ᶜ : Set R4) => inversion (0 : R4) 1 (v : R4) :=
          Continuous.inversion continuous_const continuous_const continuous_subtype_val fun v => v.2
        exact ((hF₀.comp (h.left.continuous.comp hinv)).congr
          (g := (c ∘ ({i₂ 0}ᶜ : Set Y).domRestrict j₂) ∘ fun v : ↥({0}ᶜ : Set R4) =>
            (⟨i₂ v, fun e => v.2 (h.right.injective e)⟩ : ↥({i₂ 0}ᶜ : Set Y)))
          fun v => (hc2 v v.2).symm).continuousAt
      · have hK : IsClosed (i₂ '' closedBall 0 1) :=
          ((isCompact_closedBall 0 1).image h.right.continuous).isClosed
        refine (continuousAt_const (y := i₁ 0)).congr (eventually_of_mem
          ((hK.isOpen_compl.preimage continuous_subtype_val).mem_nhds
            (show y ∉ i₂ '' closedBall 0 1 from fun h' => hy' (image_subset_range _ _ h')))
          fun v hv => (hc3 v hv).symm)
  refine ⟨⟨c, hcont⟩, ⟨fun p => F (p.1, p.2), by fun_prop⟩, fun x => hF1 x,
    fun x => (hc1 x x.2).symm, hrange, hc3, fun x hx => ?_, fun z hz => ?_⟩
  · have hx0 : x ≠ i₁ 0 := fun e => hx (e ▸ ⟨0, mem_closedBall_self zero_le_two, rfl⟩)
    exact (hc1 x hx0).trans (hFout 0 x hx)
  · simp only [ContinuousMap.coe_mk] at hz ⊢
    by_cases hmem : z ∈ j₁ '' {i₁ 0}ᶜ
    · obtain ⟨x, hx, rfl⟩ := hmem
      rw [hc1 x hx] at hz ⊢
      have hx' : x ∉ i₁ '' closedBall 0 2 := fun h' => hz (hFK 0 x h')
      rw [show F₀ x = x from hFout 0 x hx']
    · refine absurd ?_ hz
      simp only [c, dif_neg hmem]
      exact ⟨0, mem_closedBall_self zero_le_two, rfl⟩

end IsNeck

open _root_.BordismB FurtherProofs.DInvariant.BordismB in
/-- The data of an interior sum glue the summands along punctured balls. -/
theorem isNeck_of_sumData {A B : ClosedOrientedManifold 3}
    {S : BordismB (ClosedOrientedManifold.empty 3) (ClosedOrientedManifold.empty 3)}
    {W W' : BordismB A B} {o : _root_.Orientation ℝ R4 (Fin (Module.finrank ℝ R4))}
    {i₁ : R4 → W.carrier} {i₂ : R4 → S.carrier} {j₁ : W.carrier → W'.carrier}
    {j₂ : S.carrier → W'.carrier} (h : IsSumData o S W W' i₁ i₂ j₁ j₂) :
    IsNeck i₁ i₂ j₁ j₂ where
  left := IsOpenEmbedding.of_continuous_injective_isOpenMap h.left.contMDiff.continuous h.left_inj
    h.left.isOpenMap
  right := IsOpenEmbedding.of_continuous_injective_isOpenMap h.right.contMDiff.continuous
    h.right_inj h.right.isOpenMap
  emb₁ := isOpenEmbedding_domRestrict isOpen_compl_singleton h.smooth₁ h.injOn₁
  emb₂ := isOpenEmbedding_domRestrict isOpen_compl_singleton h.smooth₂ h.injOn₂
  cover := h.cover
  meet x y hx hy := ⟨fun e => h.exists_of_eq hx hy e, fun ⟨v, hv, hxv, hyv⟩ => by
    rw [hxv, hyv]
    exact h.glue v hv⟩

end FurtherProofs.DInvariant.HandleCalculus.Wall
