/-
Nested families of intervals of the line over a chain of finite sets with ordered fibres.
-/
import Canon.Lemmas.FurtherNotions.LineAlgebras.NestedBoxes
import Mathlib.Topology.Algebra.Order.Field

/-!
# Nested families of intervals of the line

An increasing bijection of the line onto `(-1, 1)` turns the open intervals, bounded or not, into
the boxes in `[-1, 1]`.  So the chains of families of intervals over a chain of finite sets with
ordered fibres form a preorder with weakly contractible nerve, as those of boxes do.

## Main results

* `FurtherNotions.LineAlgebras.isContractible_nerve_chainLift_orders`
-/

open CategoryTheory Set SSet Topology
open FactorizationHomology FactorizationHomology.IntervalOp FurtherNotions.GluedExcision

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- The part of the line that goes to a box under the bijection onto `(-1, 1)`. -/
def linePart (c : RnBox 1) : Set ℝ :=
  {x | (orderIsoIooNegOneOne ℝ x : ℝ) ∈ interval c}

/-- A box lies in `[-1, 1]`. -/
def InUnit (c : RnBox 1) : Prop :=
  -1 ≤ c.lo 0 ∧ c.hi 0 ≤ 1

namespace InUnit

variable {c c' : RnBox 1}

theorem image_linePart (h : InUnit c) :
    (fun x => (orderIsoIooNegOneOne ℝ x : ℝ)) '' linePart c = interval c := by
  refine subset_antisymm (image_subset_iff.2 fun _ h => h) fun y hy => ?_
  let y' : Ioo (-1 : ℝ) 1 := ⟨y, h.1.trans_lt hy.1, hy.2.trans_le h.2⟩
  have hy' : (orderIsoIooNegOneOne ℝ ((orderIsoIooNegOneOne ℝ).symm y') : ℝ) = y :=
    congrArg Subtype.val ((orderIsoIooNegOneOne ℝ).apply_symm_apply y')
  exact ⟨(orderIsoIooNegOneOne ℝ).symm y', (congrArg (· ∈ interval c) hy').mpr hy, hy'⟩

theorem isBasic_linePart (h : InUnit c) : IsBasic univ (linePart c) := by
  have hemb := isOpenEmbedding_coe_orderIso (orderIsoIooNegOneOne ℝ)
  refine isBasic_univ_iff.2 ⟨?_, ⟨fun x hx y hy z hz => ?_⟩, isOpen_Ioo.preimage hemb.continuous⟩
  · exact image_nonempty.1
      ((congrArg Set.Nonempty h.image_linePart).mpr (nonempty_Ioo.2 (c.lo_lt_hi 0)))
  · exact ordConnected_Ioo.out hx hy
      ⟨(orderIsoIooNegOneOne ℝ).monotone hz.1, (orderIsoIooNegOneOne ℝ).monotone hz.2⟩

theorem linePart_subset_iff (h : InUnit c) (h' : InUnit c') :
    linePart c ⊆ linePart c' ↔ c ≤ c' := by
  have hi := (isOpenEmbedding_coe_orderIso (orderIsoIooNegOneOne ℝ)).injective
  rw [← image_subset_image_iff hi, h.image_linePart, h'.image_linePart,
    Ioo_subset_Ioo_iff (c.lo_lt_hi 0)]
  exact ⟨fun h i => by obtain rfl := Subsingleton.elim i 0; exact h, fun h => h 0⟩

theorem precedes_linePart_iff (h : InUnit c) (h' : InUnit c') :
    Precedes (linePart c) (linePart c') ↔ c.hi 0 ≤ c'.lo 0 := by
  rw [← precedes_interval_iff, ← h.image_linePart, ← h'.image_linePart]
  refine ⟨?_, fun H x hx y hy => (orderIsoIooNegOneOne ℝ).lt_iff_lt.1
    (H _ (mem_image_of_mem _ hx) _ (mem_image_of_mem _ hy))⟩
  rintro H _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact (orderIsoIooNegOneOne ℝ).lt_iff_lt.2 (H x hx y hy)

end InUnit

/-- Every open interval is the part of the line of a box in `[-1, 1]`. -/
theorem exists_linePart_eq {I : Set ℝ} (hI : IsBasic univ I) :
    ∃ c : RnBox 1, InUnit c ∧ linePart c = I := by
  have hi := (isOpenEmbedding_coe_orderIso (orderIsoIooNegOneOne ℝ)).injective
  have key : ∀ x ∈ (fun x => (orderIsoIooNegOneOne ℝ x : ℝ)) '' I, x ∈ Ioo (-1 : ℝ) 1 := by
    rintro _ ⟨x, -, rfl⟩
    exact (orderIsoIooNegOneOne ℝ x).2
  rcases isBasic_Icc_iff.1 (hI.image_orderIso (orderIsoIooNegOneOne ℝ)) with
    ⟨a, ha, -, h⟩ | ⟨a, b, ha, hab, hb, h⟩ | ⟨b, -, hb, h⟩
  · exact absurd (key (-1) (h ▸ ⟨le_rfl, ha⟩)).1 (lt_irrefl _)
  · have hc : InUnit (RnBox.ofEnds (fun _ => a) (fun _ => b) fun _ => hab) := by
      rw [InUnit, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
      exact ⟨ha, hb⟩
    refine ⟨_, hc, hi.image_injective ?_⟩
    rw [h, hc.image_linePart, interval, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
  · exact absurd (key 1 (h ▸ ⟨hb, le_rfl⟩)).2 (lt_irrefl _)

/-- A family of intervals lies over another with the same orders when its members are smaller. -/
theorem isVertical_orders_iff {k : ℕ} {I I' : Fin k → {I : Set ℝ // IsBasic univ I}} :
    IsVertical orders ⟨k, I⟩ ⟨k, I'⟩ ↔ ∀ a, (I a).1 ⊆ (I' a).1 := by
  constructor
  · rintro ⟨f, e, he⟩ a
    exact f.2.2 a a (congrArg (fun g : Ass.Hom k k => g.toFinPointed.hom.toFun (some a)) he)
  · intro h
    let f : (⟨k, I⟩ : IntervalFam) ⟶ ⟨k, I'⟩ :=
      ⟨some, fun a a' b ha ha' hne => absurd (Option.some_injective _ (ha.trans ha'.symm)) hne,
        fun a b hab => by obtain rfl := Option.some_injective _ hab; exact h a⟩
    exact ⟨f, rfl, (IntervalFam.eq_orderMap f (𝟙 (show Assoc from k) :) (fun _ => rfl)
      fun _ => List.pairwise_singleton _ _).symm⟩

namespace NestedBoxes

variable {n : ℕ} {τ : ComposableArrows Assoc n}

theorem coordinates_le_one_iff {z : NestedBoxes τ} :
    z.coordinates ≤ 1 ↔ ∀ i a, InUnit (z.box i a) :=
  ⟨fun h i a => ⟨neg_le.1 (h (.inl ⟨i, a⟩)), h (.inr ⟨i, a⟩)⟩, by
    rintro h (x | x)
    exacts [neg_le.1 (h x.1 x.2).1, (h x.1 x.2).2]⟩

/-- The chain of families of intervals. -/
def lineChain (z : NestedBoxes τ) (hz : ∀ i a, InUnit (z.box i a)) :
    ComposableArrows IntervalFam n where
  obj i := ⟨count τ i, fun a => ⟨_, (hz i a).isBasic_linePart⟩⟩
  map {i j} h := ⟨place τ h, fun _ _ _ ha ha' hne => (disjoint_interval
      (z.disjoint h ha ha' hne)).preimage _, fun a b hab =>
        ((hz i a).linePart_subset_iff (hz j b)).2 (z.box_le h hab)⟩
  map_id i := Subtype.ext (funext fun a => congrArg
    (fun f : Ass.Hom (count τ i) (count τ i) => f.toFinPointed.hom.toFun (some a)) (τ.map_id i))
  map_comp h h' := Subtype.ext (funext fun a => place_comp τ h h' a)

/-- The chain lies over the given one. -/
theorem lineChain_comp (z : NestedBoxes τ) (hz : ∀ i a, InUnit (z.box i a)) :
    z.lineChain hz ⋙ orders = τ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (IntervalFam.eq_orderMap ((z.lineChain hz).map h) (step τ h) (fun _ => rfl)
    fun b => (z.ordered h b).imp fun {a a'} h' =>
      ((hz i a).precedes_linePart_iff (hz i a')).2 h').symm

/-- The lift of a chain. -/
def lineLift (z : NestedBoxes τ) (hz : ∀ i a, InUnit (z.box i a)) : ChainLift orders τ :=
  ⟨z.lineChain hz, z.lineChain_comp hz⟩

theorem lineLift_le_iff {z z' : NestedBoxes τ} {hz : ∀ i a, InUnit (z.box i a)}
    {hz' : ∀ i a, InUnit (z'.box i a)} :
    z.lineLift hz ≤ z'.lineLift hz' ↔ z.coordinates ≤ z'.coordinates := by
  rw [coordinates_le_iff, lift_le_lift_iff]
  exact forall_congr' fun i => isVertical_orders_iff.trans
    (forall_congr' fun a => (hz i a).linePart_subset_iff (hz' i a))

/-- Every lift of a chain is a nested family of boxes. -/
theorem exists_lineLift (x : ChainLift orders τ) :
    ∃ (z : NestedBoxes τ) (hz : ∀ i a, InUnit (z.box i a)),
      z.lineLift hz ≤ x ∧ x ≤ z.lineLift hz := by
  obtain ⟨c, rfl⟩ := x
  choose b hb h using fun i a => exists_linePart_eq ((c.obj i).interval a).2
  refine ⟨{ box := b
            box_le := fun i j h' a a' haa' => ((hb i a).linePart_subset_iff (hb j a')).1
              ((h i a).subset.trans (((c.map h').2.2 a a' haa').trans (h j a').superset))
            ordered := fun i j h' a =>
              (IntervalFam.pairwise_fibre_orderMap (c.map h') a).imp fun {a a'} h'' =>
                ((hb i a).precedes_linePart_iff (hb i a')).1
                  (h''.mono (h i a).subset (h i a').subset) }, hb,
    fun i => isVertical_orders_iff.2 fun a => (h i a).subset,
    fun i => isVertical_orders_iff.2 fun a => (h i a).superset⟩

/-- A nested family of boxes can be scaled. -/
theorem smul_coordinates_mem_range (z : NestedBoxes τ) {δ : ℝ} (hδ : 0 < δ) :
    δ • z.coordinates ∈ Set.range (coordinates (τ := τ)) := by
  refine mem_range_coordinates (fun i c => ?_) (fun i j h c d hcd => ?_) fun i j h d => ?_
  · have := mul_lt_mul_of_pos_left (z.neg_coordinates_lt i c) hδ
    simpa using this
  · have h₁ := z.box_le h hcd 0
    exact ⟨mul_le_mul_of_nonneg_left (neg_le_neg h₁.1) hδ.le, mul_le_mul_of_nonneg_left h₁.2 hδ.le⟩
  · refine (z.ordered h d).imp fun {c c'} h => ?_
    have := mul_le_mul_of_nonneg_left h hδ.le
    simpa [coordinates] using this

variable (τ) in
/-- There is a nested family of boxes in `[-1, 1]`. -/
theorem exists_coordinates_le_one : ∃ z : NestedBoxes τ, z.coordinates ≤ 1 := by
  obtain ⟨z⟩ := nonempty τ
  obtain ⟨δ, h, hδ⟩ := ((Filter.eventually_all.2 fun k => (((continuous_id.mul
    (continuous_const (y := z.coordinates k))).tendsto' (0 : ℝ) 0 (zero_mul _)).mono_left
      nhdsWithin_le_nhds).eventually_le_const one_pos).and
        self_mem_nhdsWithin : ∀ᶠ δ in 𝓝[>] (0 : ℝ), _).exists
  obtain ⟨z', hz'⟩ := z.smul_coordinates_mem_range hδ
  exact ⟨z', hz'.le.trans h⟩

end NestedBoxes

/-- **The families of intervals over a chain form a preorder with weakly contractible nerve.** -/
theorem isContractible_nerve_chainLift_orders {n : ℕ} (τ : ComposableArrows Assoc n) :
    Nonempty (ChainLift orders τ) ∧ IsContractible (nerve (ChainLift orders τ)) := by
  have hne : Nonempty (ChainLift orders τ) := by
    obtain ⟨z, hz⟩ := NestedBoxes.exists_coordinates_le_one τ
    exact ⟨z.lineLift (NestedBoxes.coordinates_le_one_iff.1 hz)⟩
  refine ⟨hne, ?_⟩
  choose z hz h h' using NestedBoxes.exists_lineLift (τ := τ)
  have hle : ∀ x y, x ≤ y ↔ (z x).coordinates ≤ (z y).coordinates := fun x y =>
    ⟨fun hxy => NestedBoxes.lineLift_le_iff.1 ((h x).trans (hxy.trans (h' y))),
      fun hxy => (h' x).trans ((NestedBoxes.lineLift_le_iff.2 hxy).trans (h y))⟩
  have hrange : Set.range (fun x => (z x).coordinates) =
      Set.range (NestedBoxes.coordinates (τ := τ)) ∩ Set.Iic 1 := by
    refine subset_antisymm (fun _ ⟨x, hx⟩ => hx ▸ ⟨⟨z x, rfl⟩,
      NestedBoxes.coordinates_le_one_iff.2 (hz x)⟩) ?_
    rintro _ ⟨⟨w, rfl⟩, hw⟩
    have hw' := NestedBoxes.coordinates_le_one_iff.1 hw
    exact ⟨w.lineLift hw', le_antisymm (NestedBoxes.lineLift_le_iff (hz' := hw').1 (h _))
      (NestedBoxes.lineLift_le_iff (hz := hw').1 (h' _))⟩
  refine isContractible_nerve_of_convex (fun x => (z x).coordinates) hle
    (hrange ▸ NestedBoxes.convex_range_coordinates.inter (convex_Iic 1)) fun x => ?_
  obtain ⟨ε, hε, h⟩ := (z x).exists_smaller
  refine ⟨ε, hε, hrange ▸ ⟨h, ?_⟩⟩
  exact (sub_le_self _ fun _ => hε.le).trans (NestedBoxes.coordinates_le_one_iff.2 (hz x))

end FurtherNotions.LineAlgebras

end
