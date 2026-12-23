/-
Topological concordance of links is transitive.
-/
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.FlatCharts
import Canon.Lemmas.TopologicalTheories.CG.SolutionDisc.SeamChart
import Canon.Lemmas.RegularNeighbourhood.ProductPush
import Canon.Topology.Knot.Concordance.Topological
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Topological concordance is transitive

Two concordances are stacked: the cylinder `S³ × [0, 1]` is cut at height `1 / 2` and each half
carries one of them.

Route: off the seam the charts of the two concordances are used; at the seam a chart of the first
at its end takes any prescribed values there, so those of a chart of the second, and the two glue
(`FarTopology.CG.hasFlatChartAt_seam`).

## Main results

* `Knot.StackedConcordance.isLocallyFlatEmbedding_of_charts`: a locally flat embedding is
  recognised by charts.
* `Knot.TopologicallyConcordant.trans`: topological concordance is transitive.
-/

open Set Metric Topology Function TopManifold FarTopology.CG
open scoped unitInterval NNReal

noncomputable section

namespace Knot.StackedConcordance

section Charts

variable {X Y S : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace S]

/-- A chart into a cone contains, around a point from which the cone looks the same, a chart onto
the whole cone, in which the vectors from that point are scaled. -/
theorem exists_chart_onto_cone {C : Set (EuclideanSpace ℝ (Fin 4))}
    (Φ : OpenPartialHomeomorph X C) {p : X} (hp : p ∈ Φ.source)
    (hC : ∀ t : ℝ, 0 < t → ∀ v, (Φ p).1 + t • v ∈ C ↔ v ∈ C) :
    ∃ Ψ : C → X, IsOpenEmbedding Ψ ∧ p ∈ range Ψ ∧ range Ψ ⊆ Φ.source ∧
      ∀ v, ∃ t : ℝ, 0 < t ∧ (Φ (Ψ v)).1 = (Φ p).1 + t • v.1 := by
  obtain ⟨O, hO, hOt⟩ := isOpen_induced_iff.1 Φ.open_target
  have hpO : (Φ p).1 ∈ O := by
    have := Φ.map_source hp
    rwa [← hOt] at this
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hO _ hpO
  set e := OpenPartialHomeomorph.univBall (Φ p).1 r
  have he : IsOpenEmbedding e := e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have hrange : range e = ball (Φ p).1 r := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (Φ p).1 r, e.image_source_eq_target,
      OpenPartialHomeomorph.univBall_target _ hr]
  have hscale : ∀ v, ∃ t : ℝ, 0 < t ∧ e v = (Φ p).1 + t • v := fun v => by
    refine ⟨r * (√(1 + ‖v‖ ^ 2))⁻¹, by positivity, ?_⟩
    have hv : e v = OpenPartialHomeomorph.unitBallBall (Φ p).1 r hr
        (OpenPartialHomeomorph.univUnitBall v) := by
      simp only [e, OpenPartialHomeomorph.univBall, dif_pos hr]
      rfl
    rw [hv, OpenPartialHomeomorph.unitBallBall_apply, OpenPartialHomeomorph.univUnitBall_apply,
      smul_smul, vadd_eq_add, add_comm]
  have hmem : ∀ v, e v ∈ C ↔ v ∈ C := fun v => by
    obtain ⟨t, ht, h⟩ := hscale v
    rw [h, hC t ht]
  set ζ : C → C := fun v => ⟨e v, (hmem v).2 v.2⟩
  have hζ : IsOpenEmbedding ζ := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (he.isEmbedding.comp IsEmbedding.subtypeVal), ?_⟩
    have : range ζ = Subtype.val ⁻¹' range e := by
      ext x
      constructor
      · rintro ⟨v, rfl⟩
        exact ⟨v, rfl⟩
      · rintro ⟨v, hv⟩
        exact ⟨⟨v, (hmem v).1 (hv ▸ x.2)⟩, Subtype.ext hv⟩
    rw [this]
    exact he.isOpen_range.preimage continuous_subtype_val
  have hζt : ∀ v, ζ v ∈ Φ.target := fun v => by
    rw [← hOt]
    exact hball (hrange ▸ mem_range_self v.1)
  have : Nonempty C := ⟨Φ p⟩
  have h0 : ζ ⟨0, (hmem 0).1 (by simp [e, (Φ p).2])⟩ = Φ p := Subtype.ext (by simp [ζ, e])
  refine ⟨Φ.symm ∘ ζ, ?_, ⟨_, by rw [comp_apply, h0, Φ.left_inv hp]⟩, ?_, fun v => ?_⟩
  · refine ((hζ.toOpenPartialHomeomorph ζ).trans Φ.symm).isOpenEmbedding ?_
    exact eq_univ_of_forall fun v => ⟨trivial, hζt v⟩
  · rintro _ ⟨v, rfl⟩
    exact Φ.map_target (hζt v)
  · rw [comp_apply, Φ.right_inv (hζt v)]
    exact hscale v

/-- A chart of a locally flat surface at a point of `B` contains a chart onto the half-space
`[0, ∞) × ℝ³`. -/
theorem exists_splitChart_onto {D B : Set X} (Φ : OpenPartialHomeomorph X (ℝ≥0 × (Fin 3 → ℝ)))
    {p : X} (hp : p ∈ Φ.source) (hpD : p ∈ D) (hpB : p ∈ B)
    (hD : ∀ x ∈ Φ.source, x ∈ D ↔ OnAxis (Φ x).2) (hB : ∀ x ∈ Φ.source, x ∈ B ↔ (Φ x).1 = 0) :
    ∃ Ψ : ℝ≥0 × (Fin 3 → ℝ) → X, IsOpenEmbedding Ψ ∧ p ∈ range Ψ ∧ range Ψ ⊆ Φ.source ∧
      (∀ q, Ψ q ∈ D ↔ OnAxis q.2) ∧ ∀ q, Ψ q ∈ B ↔ q.1 = 0 := by
  set Φ' := Φ.transHomeomorph lastSplit.symm
  have hΦ' : ∀ x, lastSplit (Φ' x) = Φ x := fun x => lastSplit.apply_symm_apply _
  have h₁ : (Φ' p).1 1 = 0 := by
    have := ((hD p hp).1 hpD).1
    rwa [← hΦ'] at this
  have h₂ : (Φ' p).1 2 = 0 := by
    have := ((hD p hp).1 hpD).2
    rwa [← hΦ'] at this
  have h₃ : (Φ' p).1 3 = 0 := by
    have := congrArg NNReal.toReal ((hB p hp).1 hpB)
    rwa [← hΦ'] at this
  obtain ⟨Ψ, hΨ, hpΨ, hsub, hscale⟩ := exists_chart_onto_cone
      (C := {v : EuclideanSpace ℝ (Fin 4) | 0 ≤ v 3}) Φ' hp fun t ht v => by
    show 0 ≤ ((Φ' p).1 + t • v) 3 ↔ 0 ≤ v 3
    rw [PiLp.add_apply, h₃, zero_add, PiLp.smul_apply, smul_eq_mul, mul_nonneg_iff_of_pos_left ht]
  have hzero : ∀ (v : {v : EuclideanSpace ℝ (Fin 4) // 0 ≤ v 3}) (i : Fin 4),
      (Φ' p).1 i = 0 → ((Φ' (Ψ v)).1 i = 0 ↔ v.1 i = 0) := fun v i hi => by
    obtain ⟨t, ht, h⟩ := hscale v
    rw [h, PiLp.add_apply, hi, zero_add, PiLp.smul_apply, smul_eq_mul, mul_eq_zero_iff_left ht.ne']
  refine ⟨Ψ ∘ lastSplit.symm, hΨ.comp lastSplit.symm.isOpenEmbedding, ?_, ?_, fun q => ?_,
    fun q => ?_⟩
  · rwa [lastSplit.symm.surjective.range_comp]
  · rwa [lastSplit.symm.surjective.range_comp]
  · refine (hD _ (hsub (mem_range_self (lastSplit.symm q)))).trans ?_
    rw [← hΦ']
    exact and_congr (hzero _ 1 h₁) (hzero _ 2 h₂)
  · refine (hB _ (hsub (mem_range_self (lastSplit.symm q)))).trans ?_
    rw [← hΦ']
    exact (NNReal.coe_eq_zero.symm.trans (hzero _ 3 h₃)).trans NNReal.coe_eq_zero

/-- The inverse of an embedding, followed by a homeomorphism, carries the part of a set in the image
to its preimage. -/
theorem image_toHomeomorph_symm_trans {Ψ : Y → X} (hΨ : IsEmbedding Ψ) (g : Y ≃ₜ S) (D : Set X) :
    hΨ.toHomeomorph.symm.trans g '' {u | u.1 ∈ D} = {v | Ψ (g.symm v) ∈ D} := by
  ext v
  constructor
  · rintro ⟨u, hu, rfl⟩
    show Ψ (g.symm (g (hΨ.toHomeomorph.symm u))) ∈ D
    rwa [g.symm_apply_apply, show Ψ (hΨ.toHomeomorph.symm u) = u from
      congrArg Subtype.val (hΨ.toHomeomorph.apply_symm_apply u)]
  · exact fun hv => ⟨hΨ.toHomeomorph (g.symm v), hv,
      (congrArg g (hΨ.toHomeomorph.symm_apply_apply _)).trans (g.apply_symm_apply v)⟩

/-- An embedding with flat charts off `B` and charts into `[0, ∞) × ℝ³` at the points of `B` is
locally flat: the converse of `FarTopology.CG.hasFlatChartAt_of_isLocallyFlatEmbedding` and
`FarTopology.CG.exists_splitChart_of_isLocallyFlatEmbedding`. -/
theorem isLocallyFlatEmbedding_of_charts {B : Set X} {c : S → X} (hc : IsEmbedding c)
    (hint : ∀ p ∈ range c, p ∉ B → HasFlatChartAt 4 2 (range c) p)
    (hbd : ∀ p ∈ range c, p ∈ B → ∃ Φ : OpenPartialHomeomorph X (ℝ≥0 × (Fin 3 → ℝ)),
      p ∈ Φ.source ∧ (∀ x ∈ Φ.source, x ∈ range c ↔ OnAxis (Φ x).2) ∧
        ∀ x ∈ Φ.source, x ∈ B ↔ (Φ x).1 = 0) :
    IsLocallyFlatEmbedding B c := by
  refine ⟨hc, fun p hp => ⟨fun hpB => ?_, fun hpB => ?_⟩⟩
  · obtain ⟨Φ, hpΦ, hΦ⟩ := hint p hp hpB
    have hcoord : ∀ x ∈ Φ.source, x ∈ range c ↔ Φ x 2 = 0 ∧ Φ x 3 = 0 := fun x hx => by
      rw [mem_iff_of_image_source_inter_eq Φ hΦ hx]
      refine ⟨fun h => ⟨h 2 le_rfl, h 3 (by decide)⟩, fun h i hi => ?_⟩
      fin_cases i <;> simp at hi <;> first | exact h.1 | exact h.2
    obtain ⟨h₂, h₃⟩ := (hcoord p hpΦ).1 hp
    obtain ⟨Ψ, hΨ, hpΨ, hsub, hscale⟩ := exists_chart_onto_cone
      (Φ.transHomeomorph (Homeomorph.Set.univ _).symm) hpΦ fun _ _ _ => iff_of_true trivial trivial
    refine ⟨range Ψ, hΨ.isOpen_range, hpΨ,
      hΨ.isEmbedding.toHomeomorph.symm.trans (Homeomorph.Set.univ _),
      (image_toHomeomorph_symm_trans _ _ _).trans ?_⟩
    ext v
    obtain ⟨t, ht, h⟩ := hscale ((Homeomorph.Set.univ _).symm v)
    have h' : Φ (Ψ ((Homeomorph.Set.univ _).symm v)) = Φ p + t • v := h
    refine (hcoord _ (hsub (mem_range_self _))).trans ?_
    rw [h', PiLp.add_apply, PiLp.add_apply, h₂, h₃, zero_add, zero_add, PiLp.smul_apply,
      PiLp.smul_apply, smul_eq_mul, smul_eq_mul, mul_eq_zero_iff_left ht.ne',
      mul_eq_zero_iff_left ht.ne']
    rfl
  · obtain ⟨Φ, hpΦ, hD, hB⟩ := hbd p hp hpB
    obtain ⟨Ψ, hΨ, hpΨ, -, hΨD, hΨB⟩ := exists_splitChart_onto Φ hpΦ hp hpB hD hB
    refine ⟨range Ψ, hΨ.isOpen_range, hpΨ, hΨ.isEmbedding.toHomeomorph.symm.trans lastSplit.symm,
      (image_toHomeomorph_symm_trans _ _ _).trans ?_,
      (image_toHomeomorph_symm_trans _ _ _).trans ?_⟩
    · ext v
      exact hΨD _
    · ext v
      exact (hΨB _).trans NNReal.coe_eq_zero.symm

/-- Charts of a locally flat surface are carried back by charts between spaces. -/
theorem exists_charts_of_chart {B' : Set Y} {c : S → Y} (hc : IsLocallyFlatEmbedding B' c)
    (e : OpenPartialHomeomorph X Y) {D B : Set X} (hD : ∀ y ∈ e.source, y ∈ D ↔ e y ∈ range c)
    (hB : ∀ y ∈ e.source, y ∈ B ↔ e y ∈ B') {x : X} (hx : x ∈ e.source) (hxD : x ∈ D) :
    (x ∉ B → HasFlatChartAt 4 2 D x) ∧
      (x ∈ B → ∃ Φ : OpenPartialHomeomorph X (ℝ≥0 × (Fin 3 → ℝ)), x ∈ Φ.source ∧
        (∀ y ∈ Φ.source, y ∈ D ↔ OnAxis (Φ y).2) ∧ ∀ y ∈ Φ.source, y ∈ B ↔ (Φ y).1 = 0) := by
  constructor
  · intro hxB
    obtain ⟨Φ, hxΦ, hΦ⟩ := hasFlatChartAt_of_isLocallyFlatEmbedding hc ((hD x hx).1 hxD)
      fun h => hxB ((hB x hx).2 h)
    refine ⟨e.trans Φ, ⟨hx, hxΦ⟩, image_source_inter_eq_of_mem_iff _ _ _ fun y hy => ?_⟩
    exact (hD y hy.1).trans (mem_iff_of_image_source_inter_eq Φ hΦ hy.2)
  · intro hxB
    obtain ⟨Φ, hxΦ, -, hΦD, hΦB⟩ := exists_splitChart_of_isLocallyFlatEmbedding hc
      ((hD x hx).1 hxD) ((hB x hx).1 hxB) isOpen_univ trivial
    exact ⟨e.trans Φ, ⟨hx, hxΦ⟩, fun y hy => (hD y hy.1).trans (hΦD _ hy.2),
      fun y hy => (hB y hy.1).trans (hΦB _ hy.2)⟩

end Charts

section Halves

open ComparisonTheorems.RegularNeighbourhood

variable {Y : Type*}

/-- The cylinder as the lower half of itself. -/
def lowerPart (q : Y × I) : Y × I :=
  (q.1, ⟨(q.2 : ℝ) / 2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)

/-- The cylinder as the upper half of itself. -/
def upperPart (q : Y × I) : Y × I :=
  (q.1, ⟨(1 + q.2 : ℝ) / 2, by linarith [q.2.2.1], by linarith [q.2.2.2]⟩)

theorem lowerPart_injective : Injective (lowerPart (Y := Y)) := fun q q' h => by
  have h₁ : (q.2 : ℝ) / 2 = q'.2 / 2 := congrArg (fun x : Y × I => (x.2 : ℝ)) h
  exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (by linarith))

theorem upperPart_injective : Injective (upperPart (Y := Y)) := fun q q' h => by
  have h₁ : (1 + q.2 : ℝ) / 2 = (1 + q'.2) / 2 := congrArg (fun x : Y × I => (x.2 : ℝ)) h
  exact Prod.ext (congrArg Prod.fst h :) (Subtype.ext (by linarith))

theorem lowerPart_one (y : Y) : lowerPart (y, (1 : I)) = upperPart (y, (0 : I)) :=
  Prod.ext rfl (Subtype.ext (by simp [lowerPart, upperPart]))

/-- The two halves of a cylinder meet in the middle. -/
theorem eq_of_lowerPart_eq_upperPart {q q' : Y × I} (h : lowerPart q = upperPart q') :
    q = (q.1, 1) ∧ q' = (q.1, 0) := by
  have h' : (q.2 : ℝ) / 2 = (1 + q'.2) / 2 := congrArg (fun x : Y × I => (x.2 : ℝ)) h
  have h₁ : (q'.2 : ℝ) = 0 := le_antisymm (by linarith [q.2.2.2]) q'.2.2.1
  exact ⟨Prod.ext rfl (Subtype.ext (show (q.2 : ℝ) = 1 by linarith)),
    Prod.ext (congrArg Prod.fst h :).symm (Subtype.ext h₁)⟩

/-- The lower half of a cylinder contains the bottom of the cylinder, but not its top. -/
theorem eq_zero_of_lowerPart {q : Y × I} (h : (lowerPart q).2 = 0 ∨ (lowerPart q).2 = 1) :
    q.2 = 0 := by
  have hq : (q.2 : ℝ) ≤ 1 := q.2.2.2
  simp only [lowerPart, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one] at h ⊢
  rcases h with h | h <;> linarith

/-- The upper half of a cylinder contains the top of the cylinder, but not its bottom. -/
theorem eq_one_of_upperPart {q : Y × I} (h : (upperPart q).2 = 0 ∨ (upperPart q).2 = 1) :
    q.2 = 1 := by
  have hq : 0 ≤ (q.2 : ℝ) := q.2.2.1
  simp only [upperPart, Subtype.ext_iff, Icc.coe_zero, Icc.coe_one] at h ⊢
  rcases h with h | h <;> linarith

variable [TopologicalSpace Y]

theorem continuous_lowerPart : Continuous (lowerPart (Y := Y)) := by
  unfold lowerPart
  fun_prop

theorem continuous_upperPart : Continuous (upperPart (Y := Y)) := by
  unfold upperPart
  fun_prop

/-- The lower half of a cylinder without its top, stretched to the cylinder without its top. -/
def lowerChart (Y : Type*) [TopologicalSpace Y] : OpenPartialHomeomorph (Y × I) (Y × I) where
  toFun q := (q.1, lowerHalf q.2)
  invFun := lowerPart
  source := {q | (q.2 : ℝ) < 1 / 2}
  target := {q | (q.2 : ℝ) < 1}
  map_source' q (hq : (q.2 : ℝ) < 1 / 2) := by
    show (lowerHalf q.2 : ℝ) < 1
    linarith [coe_lowerHalf hq.le]
  map_target' q (hq : (q.2 : ℝ) < 1) := by
    show (q.2 : ℝ) / 2 < 1 / 2
    linarith
  left_inv' q (hq : (q.2 : ℝ) < 1 / 2) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (lowerHalf q.2 : ℝ) / 2 = q.2
    linarith [coe_lowerHalf hq.le]
  right_inv' q (hq : (q.2 : ℝ) < 1) :=
    Prod.ext rfl (Subtype.ext ((coe_lowerHalf (show (q.2 : ℝ) / 2 ≤ 1 / 2 by linarith)).trans
      (mul_div_cancel₀ _ two_ne_zero)))
  open_source := isOpen_lt (by fun_prop) continuous_const
  open_target := isOpen_lt (by fun_prop) continuous_const
  continuousOn_toFun := by
    unfold lowerHalf
    fun_prop
  continuousOn_invFun := continuous_lowerPart.continuousOn

/-- The upper half of a cylinder without its bottom, stretched to the cylinder without its
bottom. -/
def upperChart (Y : Type*) [TopologicalSpace Y] : OpenPartialHomeomorph (Y × I) (Y × I) where
  toFun q := (q.1, upperHalf q.2)
  invFun := upperPart
  source := {q | 1 / 2 < (q.2 : ℝ)}
  target := {q | 0 < (q.2 : ℝ)}
  map_source' q (hq : 1 / 2 < (q.2 : ℝ)) := by
    show 0 < (upperHalf q.2 : ℝ)
    linarith [coe_upperHalf hq.le]
  map_target' q (hq : 0 < (q.2 : ℝ)) := by
    show 1 / 2 < (1 + q.2 : ℝ) / 2
    linarith
  left_inv' q (hq : 1 / 2 < (q.2 : ℝ)) := by
    refine Prod.ext rfl (Subtype.ext ?_)
    show (1 + upperHalf q.2 : ℝ) / 2 = q.2
    linarith [coe_upperHalf hq.le]
  right_inv' q (hq : 0 < (q.2 : ℝ)) := by
    refine Prod.ext rfl (Subtype.ext
      ((coe_upperHalf (show 1 / 2 ≤ (1 + q.2 : ℝ) / 2 by linarith)).trans ?_))
    show 2 * ((1 + q.2 : ℝ) / 2) - 1 = q.2
    ring
  open_source := isOpen_lt continuous_const (by fun_prop)
  open_target := isOpen_lt continuous_const (by fun_prop)
  continuousOn_toFun := by
    unfold upperHalf
    fun_prop
  continuousOn_invFun := continuous_upperPart.continuousOn

/-- The end of a surface in one cylinder and the beginning of a surface in a second one make a flat
surface in the cylinder that they form. -/
theorem hasFlatChartAt_stack [CompactSpace Y] [T2Space Y] {S₁ S₂ : Type*} [TopologicalSpace S₁]
    [TopologicalSpace S₂] {c₁ : S₁ → Y × I} {c₂ : S₂ → Y × I}
    (hc₁ : IsLocallyFlatEmbedding {q | q.2 = 0 ∨ q.2 = 1} c₁)
    (hc₂ : IsLocallyFlatEmbedding {q | q.2 = 0 ∨ q.2 = 1} c₂) {E : Set (Y × I)}
    (hE₁ : ∀ q, lowerPart q ∈ E ↔ q ∈ range c₁) (hE₂ : ∀ q, upperPart q ∈ E ↔ q ∈ range c₂)
    {y : Y} (hy : (y, 0) ∈ range c₂) : HasFlatChartAt 4 2 E (upperPart (y, 0)) := by
  have hy₁ : (y, 1) ∈ range c₁ := (hE₁ _).1 (lowerPart_one y ▸ (hE₂ _).2 hy)
  obtain ⟨Φ₁, hp₁, hO₁, hD₁, hB₁⟩ := exists_splitChart_of_isLocallyFlatEmbedding hc₁ hy₁
    (Or.inr rfl) (O := {q | 0 < (q.2 : ℝ)}) (isOpen_lt continuous_const (by fun_prop)) (by simp)
  obtain ⟨Ψ, hΨ, hpΨ, hsub, hΨD, hΨB⟩ := exists_splitChart_onto Φ₁ hp₁ hy₁ (Or.inr rfl) hD₁ hB₁
  have hΨ₁ : ∀ q, (Ψ q).2 = 1 ↔ q.1 = 0 := fun q => by
    rw [← hΨB]
    refine ⟨Or.inr, fun h => h.resolve_left fun h0 => ?_⟩
    exact (hO₁ (hsub (mem_range_self q))).ne' (congrArg Subtype.val h0)
  have hΨ₀ : ∀ u, ((Ψ (0, u)).1, (1 : I)) = Ψ (0, u) := fun u => Prod.ext rfl ((hΨ₁ _).2 rfl).symm
  obtain ⟨Φ₂, hp₂, hO₂, hD₂, hB₂⟩ := exists_splitChart_of_isLocallyFlatEmbedding hc₂ hy
    (Or.inl rfl) (O := {q | (q.2 : ℝ) < 1} ∩ (fun q => (q.1, 1)) ⁻¹' range Ψ)
    ((isOpen_lt (by fun_prop) continuous_const).inter (hΨ.isOpen_range.preimage (by fun_prop)))
    ⟨by simp, hpΨ⟩
  set g : (Fin 3 → ℝ) → Y × I := fun u => ((Ψ (0, u)).1, 0)
  have hg : IsEmbedding g := by
    refine IsEmbedding.of_comp (g := fun q : Y × I => (q.1, (1 : I))) ?_ (by fun_prop) ?_
    · exact (continuous_fst.comp (hΨ.continuous.comp (by fun_prop))).prodMk continuous_const
    · rw [show (fun q : Y × I => (q.1, (1 : I))) ∘ g = Ψ ∘ fun u => (0, u) from funext hΨ₀]
      exact hΨ.isEmbedding.comp (isEmbedding_prodMkRight 0)
  obtain ⟨⟨s, u₀⟩, hu₀⟩ := hpΨ
  obtain rfl : s = 0 := (hΨ₁ (s, u₀)).1 (by rw [hu₀])
  have hgu : g u₀ = (y, 0) := by simp only [g, hu₀]
  rw [← hgu]
  refine hasFlatChartAt_seam (continuous_lowerPart.isClosedEmbedding lowerPart_injective)
    (continuous_upperPart.isClosedEmbedding upperPart_injective) ?_ hΨ hg ?_ ?_ Φ₂ ?_ ?_ ?_
    (hgu ▸ hp₂)
  · refine eq_univ_of_forall fun q => ?_
    rcases le_total (q.2 : ℝ) (1 / 2) with h | h
    · refine Or.inl ⟨(q.1, lowerHalf q.2), Prod.ext rfl (Subtype.ext ?_)⟩
      show (lowerHalf q.2 : ℝ) / 2 = q.2
      linarith [coe_lowerHalf h]
    · refine Or.inr ⟨(q.1, upperHalf q.2), Prod.ext rfl (Subtype.ext ?_)⟩
      show (1 + upperHalf q.2 : ℝ) / 2 = q.2
      linarith [coe_upperHalf h]
  · intro u
    rw [← hΨ₀, lowerPart_one]
  · rintro q ⟨q', h⟩
    exact (hΨ₁ q).1 (congrArg Prod.snd (eq_of_lowerPart_eq_upperPart h.symm).1)
  · intro b hb
    rw [← hB₂ b hb]
    constructor
    · intro h
      have h0 : b.2 = 0 := h.resolve_right fun h1 => (hO₂ hb).1.ne (congrArg Subtype.val h1)
      obtain ⟨⟨s, u⟩, hu⟩ := (hO₂ hb).2
      obtain rfl : s = 0 := (hΨ₁ (s, u)).1 (by rw [hu])
      exact ⟨u, Prod.ext (by simp only [g, hu]) h0.symm⟩
    · rintro ⟨u, rfl⟩
      exact Or.inl rfl
  · intro q
    rw [hE₁, hΨD, ← lowerPart_one, hΨ₀, hE₁, hΨD]
  · intro b hb
    rw [hE₂, hD₂ b hb]

/-- Two locally flat surfaces in cylinders, of which the first ends where the second begins, make a
locally flat surface in the cylinder that they form. -/
theorem isLocallyFlatEmbedding_stack [CompactSpace Y] [T2Space Y] {S₁ S₂ S : Type*}
    [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S] {c₁ : S₁ → Y × I}
    {c₂ : S₂ → Y × I} {c : S → Y × I} (hc₁ : IsLocallyFlatEmbedding {q | q.2 = 0 ∨ q.2 = 1} c₁)
    (hc₂ : IsLocallyFlatEmbedding {q | q.2 = 0 ∨ q.2 = 1} c₂) (hc : IsEmbedding c)
    (hE₁ : ∀ q, lowerPart q ∈ range c ↔ q ∈ range c₁)
    (hE₂ : ∀ q, upperPart q ∈ range c ↔ q ∈ range c₂) :
    IsLocallyFlatEmbedding {q | q.2 = 0 ∨ q.2 = 1} c := by
  have key : ∀ q ∈ range c, (q ∉ {q : Y × I | q.2 = 0 ∨ q.2 = 1} →
      HasFlatChartAt 4 2 (range c) q) ∧ (q ∈ {q : Y × I | q.2 = 0 ∨ q.2 = 1} →
      ∃ Φ : OpenPartialHomeomorph (Y × I) (ℝ≥0 × (Fin 3 → ℝ)), q ∈ Φ.source ∧
        (∀ y ∈ Φ.source, y ∈ range c ↔ OnAxis (Φ y).2) ∧
        ∀ y ∈ Φ.source, y ∈ {q : Y × I | q.2 = 0 ∨ q.2 = 1} ↔ (Φ y).1 = 0) := by
    intro q hq
    rcases lt_trichotomy (q.2 : ℝ) (1 / 2) with h | h | h
    · refine exists_charts_of_chart hc₁ (lowerChart Y) (fun y hy => ?_)
        (fun y (hy : (y.2 : ℝ) < 1 / 2) => ?_) h hq
      · rw [← hE₁]
        exact iff_of_eq (congrArg (· ∈ range c) ((lowerChart Y).left_inv hy).symm)
      · show y.2 = 0 ∨ y.2 = 1 ↔ lowerHalf y.2 = 0 ∨ lowerHalf y.2 = 1
        simp only [Subtype.ext_iff, coe_lowerHalf hy.le, Icc.coe_zero, Icc.coe_one]
        constructor <;> rintro (h | h) <;> exact Or.inl (by linarith)
    · have hq' : q = upperPart (q.1, 0) :=
        Prod.ext rfl (Subtype.ext (h.trans (by simp [upperPart])))
      refine ⟨fun _ => ?_, fun hB => ?_⟩
      · rw [hq']
        exact hasFlatChartAt_stack hc₁ hc₂ hE₁ hE₂ ((hE₂ _).1 (hq' ▸ hq))
      · rcases hB with h0 | h1
        · rw [h0] at h
          norm_num at h
        · rw [h1] at h
          norm_num at h
    · refine exists_charts_of_chart hc₂ (upperChart Y) (fun y hy => ?_)
        (fun y (hy : 1 / 2 < (y.2 : ℝ)) => ?_) h hq
      · rw [← hE₂]
        exact iff_of_eq (congrArg (· ∈ range c) ((upperChart Y).left_inv hy).symm)
      · show y.2 = 0 ∨ y.2 = 1 ↔ upperHalf y.2 = 0 ∨ upperHalf y.2 = 1
        simp only [Subtype.ext_iff, coe_upperHalf hy.le, Icc.coe_zero, Icc.coe_one]
        constructor <;> rintro (h | h) <;> exact Or.inr (by linarith)
  exact isLocallyFlatEmbedding_of_charts hc (fun q hq => (key q hq).1) fun q hq => (key q hq).2

end Halves

end Knot.StackedConcordance

namespace Knot

open StackedConcordance ComparisonTheorems.RegularNeighbourhood

/-- A proper family of cylinders meets each end of a cylinder in its own end. -/
theorem StackedConcordance.height_eq_iff {Y A : Type*} {m : ℕ} {K L : Fin m × A → Y}
    {c : Fin m × A × I → Y × I} (h₀ : ∀ i z, c (i, z, 0) = (K (i, z), 0))
    (h₁ : ∀ i z, c (i, z, 1) = (L (i, z), 1))
    (hp : ∀ p, ((c p).2 = 0 ∨ (c p).2 = 1) → (p.2.2 = 0 ∨ p.2.2 = 1)) (i : Fin m) (z : A) (s : I) :
    ((c (i, z, s)).2 = 0 ↔ s = 0) ∧ ((c (i, z, s)).2 = 1 ↔ s = 1) := by
  refine ⟨⟨fun hs => (hp (i, z, s) (Or.inl hs)).resolve_right fun h => ?_, ?_⟩,
    ⟨fun hs => (hp (i, z, s) (Or.inr hs)).resolve_left fun h => ?_, ?_⟩⟩
  · obtain rfl : s = 1 := h
    rw [h₁] at hs
    exact one_ne_zero hs
  · rintro rfl
    rw [h₀]
  · obtain rfl : s = 0 := h
    rw [h₀] at hs
    exact zero_ne_one hs
  · rintro rfl
    rw [h₁]

/-- **Topological concordance is transitive**: two concordances are stacked. -/
theorem TopologicallyConcordant.trans {m : ℕ}
    {K L M : Fin m × Circle → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : TopologicallyConcordant K L) (h' : TopologicallyConcordant L M) :
    TopologicallyConcordant K M := by
  obtain ⟨c₁, h₁0, h₁1, hp₁, hc₁⟩ := h
  obtain ⟨c₂, h₂0, h₂1, hp₂, hc₂⟩ := h'
  have hs₁ := height_eq_iff h₁0 h₁1 hp₁
  have hs₂ := height_eq_iff h₂0 h₂1 hp₂
  set F := fun p : (Fin m × Circle) × I => lowerPart (c₁ (p.1.1, p.1.2, p.2)) with hF
  set G := fun p : (Fin m × Circle) × I => upperPart (c₂ (p.1.1, p.1.2, p.2)) with hG
  have hFG : ∀ p q, F p = G q → p.2 = 1 ∧ q.2 = 0 := fun p q h => by
    obtain ⟨h1, h0⟩ := eq_of_lowerPart_eq_upperPart h
    exact ⟨(hs₁ _ _ _).2.1 (congrArg Prod.snd h1), (hs₂ _ _ _).1.1 (congrArg Prod.snd h0)⟩
  obtain ⟨H, hHc, hHi, hHr, hlow, hup⟩ := exists_glued_product (F := F) (G := G)
    (continuous_lowerPart.comp (hc₁.1.continuous.comp (by fun_prop)))
    (continuous_upperPart.comp (hc₂.1.continuous.comp (by fun_prop)))
    (fun p q h => by
      have := hc₁.1.injective (lowerPart_injective h)
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Prod.ext this.1 this.2.1) this.2.2)
    (fun p q h => by
      have := hc₂.1.injective (upperPart_injective h)
      simp only [Prod.mk.injEq] at this
      exact Prod.ext (Prod.ext this.1 this.2.1) this.2.2)
    (fun x => by simp only [hF, hG, h₁1, h₂0, lowerPart_one])
    (fun p q h => Or.inl (hFG p q h).1)
  set c := H ∘ (Homeomorph.prodAssoc (Fin m) Circle I).symm
  have hr : range c = range F ∪ range G := ((Homeomorph.surjective _).range_comp H).trans hHr
  have hc : IsEmbedding c := ((hHc.isClosedEmbedding hHi).comp
    (Homeomorph.isClosedEmbedding _)).isEmbedding
  have hE₁ : ∀ q, lowerPart q ∈ range c ↔ q ∈ range c₁ := fun q => by
    rw [hr]
    constructor
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · exact ⟨_, lowerPart_injective hp⟩
      · obtain ⟨hq, hq'⟩ := eq_of_lowerPart_eq_upperPart hp.symm
        rw [(hs₂ _ _ _).1.1 (congrArg Prod.snd hq'), h₂0] at hq'
        exact ⟨(p.1.1, p.1.2, 1), by rw [h₁1, hq]; exact Prod.ext (congrArg Prod.fst hq' :) rfl⟩
    · rintro ⟨⟨i, z, t⟩, rfl⟩
      exact Or.inl ⟨((i, z), t), rfl⟩
  have hE₂ : ∀ q, upperPart q ∈ range c ↔ q ∈ range c₂ := fun q => by
    rw [hr]
    constructor
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · obtain ⟨hq, rfl⟩ := eq_of_lowerPart_eq_upperPart hp
        exact ⟨(p.1.1, p.1.2, 0), by rw [(hs₁ _ _ _).2.1 (congrArg Prod.snd hq), h₁1, h₂0]⟩
      · exact ⟨_, upperPart_injective hp⟩
    · rintro ⟨⟨i, z, t⟩, rfl⟩
      exact Or.inr ⟨((i, z), t), rfl⟩
  refine ⟨c, fun i z => ?_, fun i z => ?_, fun p hp => ?_,
    isLocallyFlatEmbedding_stack hc₁ hc₂ hc hE₁ hE₂⟩
  · have h : ((0 : I) : ℝ) ≤ 1 / 2 := by simp
    refine (hlow ((i, z), 0) h).trans ?_
    simp only [hF, show lowerHalf 0 = 0 from
      Subtype.ext ((coe_lowerHalf h).trans (mul_zero _)), h₁0]
    exact Prod.ext rfl (Subtype.ext (zero_div _))
  · have h : 1 / 2 ≤ ((1 : I) : ℝ) := by norm_num
    refine (hup ((i, z), 1) h).trans ?_
    simp only [hG, show upperHalf 1 = 1 from
      Subtype.ext ((coe_upperHalf h).trans (by norm_num)), h₂1]
    exact Prod.ext rfl (Subtype.ext (by norm_num [upperPart]))
  · rcases le_total (p.2.2 : ℝ) (1 / 2) with ht | ht
    · rw [show c p = F _ from hlow ((p.1, p.2.1), p.2.2) ht] at hp
      have := congrArg Subtype.val ((hs₁ _ _ _).1.1 (eq_zero_of_lowerPart hp))
      rw [coe_lowerHalf ht, Icc.coe_zero] at this
      exact Or.inl (Subtype.ext (by simpa using this))
    · rw [show c p = G _ from hup ((p.1, p.2.1), p.2.2) ht] at hp
      have := congrArg Subtype.val ((hs₂ _ _ _).2.1 (eq_one_of_upperPart hp))
      rw [coe_upperHalf ht, Icc.coe_one] at this
      exact Or.inr (Subtype.ext (show (p.2.2 : ℝ) = 1 by linarith))

end Knot
