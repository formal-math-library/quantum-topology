/-
Nested families of boxes of the line over a chain of finite sets with ordered fibres.
-/
import Canon.Lemmas.FurtherNotions.GluedExcision.ChainLift
import Canon.Lemmas.FurtherNotions.GluedExcision.ConvexPreorder
import Canon.Lemmas.FurtherNotions.LineAlgebras.Boxes

/-!
# Nested families of boxes of the line

The chains of families of boxes of the line over a chain of finite sets with ordered fibres are the
nested families of boxes in which the boxes with one image lie in the given order.  They form a
convex set of a finite-dimensional real space, and all boxes can be made a little smaller, so they
form a preorder with weakly contractible nerve.

## Main results

* `FurtherNotions.LineAlgebras.isContractible_nerve_chainLift_boxOrders`
-/

open CategoryTheory Set SSet Topology
open FactorizationHomology FurtherNotions.GluedExcision

noncomputable section

namespace FurtherNotions.LineAlgebras

/-- One interval precedes another when it ends before the other begins. -/
theorem precedes_interval_iff {a b : RnBox 1} :
    Precedes (interval a) (interval b) ↔ a.hi 0 ≤ b.lo 0 := by
  refine ⟨fun h => not_lt.1 fun hlt => ?_, fun h x hx y hy => hx.2.trans_le (h.trans hy.1.le)⟩
  obtain ⟨y, hy, hy'⟩ := exists_between (lt_min (b.lo_lt_hi 0) hlt)
  obtain ⟨x, hx, hx'⟩ := exists_between (max_lt (a.lo_lt_hi 0) (lt_min_iff.1 hy').2)
  exact lt_asymm ((le_max_right _ _).trans_lt hx)
    (h x ⟨(le_max_left _ _).trans_lt hx, hx'⟩ y ⟨hy, (lt_min_iff.1 hy').1⟩)

variable {n : ℕ} (τ : ComposableArrows Assoc n)

/-- The number of elements at a time. -/
abbrev count (i : Fin (n + 1)) : ℕ :=
  τ.obj i

/-- The map of sets with ordered fibres between two times. -/
abbrev step {i j : Fin (n + 1)} (h : i ⟶ j) : Ass.Hom (count τ i) (count τ j) :=
  τ.map h

/-- The place of an element at a later time. -/
abbrev place {i j : Fin (n + 1)} (h : i ⟶ j) (a : Fin (count τ i)) : Option (Fin (count τ j)) :=
  (step τ h).toFinPointed.hom.toFun (some a)

theorem step_comp {i j k : Fin (n + 1)} (h : i ⟶ j) (h' : j ⟶ k) :
    step τ (h ≫ h') = @CategoryStruct.comp Assoc _ _ _ _ (step τ h) (step τ h') :=
  τ.map_comp h h'

theorem place_comp {i j k : Fin (n + 1)} (h : i ⟶ j) (h' : j ⟶ k) (a : Fin (count τ i)) :
    place τ (h ≫ h') a = (place τ h a).bind (place τ h') := by
  refine (congrArg (fun f => f.toFinPointed.hom.toFun (some a)) (step_comp τ h h')).trans ?_
  change (step τ h').toFinPointed.hom.toFun (place τ h a) = _
  cases place τ h a with
  | none => exact (step τ h').toFinPointed.hom.map_point
  | some b => rfl

/-- Nested families of boxes of the line. -/
structure NestedBoxes where
  box : ∀ i, Fin (count τ i) → RnBox 1
  box_le : ∀ ⦃i j⦄ (h : i ⟶ j) ⦃a b⦄, place τ h a = some b → box i a ≤ box j b
  ordered : ∀ ⦃i j⦄ (h : i ⟶ j) (b),
    ((step τ h).fibre b).Pairwise fun a a' => (box i a).hi 0 ≤ (box i a').lo 0

namespace NestedBoxes

variable {τ} (z : NestedBoxes τ)

/-- The boxes with one image are disjoint. -/
theorem disjoint {i j : Fin (n + 1)} (h : i ⟶ j) {a a' : Fin (count τ i)} {b : Fin (count τ j)}
    (ha : place τ h a = some b) (ha' : place τ h a' = some b) (hne : a ≠ a') :
    Disjoint (z.box i a).set (z.box i a').set := by
  have : Std.Symm fun a a' => Disjoint (z.box i a).set (z.box i a').set :=
    ⟨fun _ _ h => h.symm⟩
  refine List.Pairwise.forall (R := fun a a' => Disjoint (z.box i a).set (z.box i a').set)
    ((z.ordered h b).imp fun {a a'} h => ?_) (((step τ h).mem_fibre _ _).2 ha)
    (((step τ h).mem_fibre _ _).2 ha') hne
  exact Set.disjoint_left.2 fun x hx hx' =>
    lt_asymm ((RnBox.mem_set.1 hx 0).2.trans_le h) (RnBox.mem_set.1 hx' 0).1

/-- The chain of families of boxes. -/
def chain : ComposableArrows (BoxTuple 1) n where
  obj i := ⟨count τ i, z.box i⟩
  map h := ⟨place τ h, fun _ _ hab => z.box_le h hab, fun _ _ _ ha ha' => z.disjoint h ha ha'⟩
  map_id i := Subtype.ext (funext fun a => congrArg
    (fun f : Ass.Hom (count τ i) (count τ i) => f.toFinPointed.hom.toFun (some a)) (τ.map_id i))
  map_comp h h' := Subtype.ext (funext fun a => place_comp τ h h' a)

/-- The chain lies over the given one. -/
theorem chain_comp : z.chain ⋙ boxOrders = τ := by
  refine CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact (IntervalFam.eq_orderMap (boxIntervals.map (z.chain.map h)) (step τ h) (fun _ => rfl)
    fun b => (z.ordered h b).imp fun h => precedes_interval_iff.2 h).symm

/-- The lift of a chain. -/
def lift : ChainLift boxOrders τ :=
  ⟨z.chain, z.chain_comp⟩

/-- Every lift of a chain is a nested family of boxes. -/
theorem lift_surjective : Function.Surjective (lift (τ := τ)) := by
  rintro ⟨c, rfl⟩
  refine ⟨{ box := fun i => (c.obj i).box
            box_le := fun i j h a b hab => (c.map h).2.1 a b hab
            ordered := fun i j h b =>
              (IntervalFam.pairwise_fibre_orderMap (boxIntervals.map (c.map h)) b).imp
                fun h => precedes_interval_iff.1 h },
    Subtype.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun i j h => ?_)⟩
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact Subtype.ext (funext fun _ => rfl)

/-- The lifts are ordered by inclusion of their boxes. -/
theorem lift_le_lift_iff {z z' : NestedBoxes τ} :
    z.lift ≤ z'.lift ↔ ∀ i a, z.box i a ≤ z'.box i a := by
  constructor
  · intro h i a
    obtain ⟨f, e, he⟩ := h i
    exact f.2.1 a a (congrArg (fun g : Ass.Hom (count τ i) (count τ i) =>
      g.toFinPointed.hom.toFun (some a)) he)
  · intro h i
    let f : z.chain.obj i ⟶ z'.chain.obj i :=
      ⟨some, fun a b hab => by obtain rfl := Option.some_injective _ hab; exact h i a,
        fun a a' b ha ha' hne => absurd (Option.some_injective _ (ha.trans ha'.symm)) hne⟩
    exact ⟨f, rfl, (IntervalFam.eq_orderMap (boxIntervals.map f)
      (𝟙 (show Assoc from count τ i) :) (fun _ => rfl) fun _ => List.pairwise_singleton _ _).symm⟩

/-- The negatives of the left ends and the right ends. -/
def coordinates : (Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → ℝ :=
  Sum.elim (fun x => -(z.box x.1 x.2).lo 0) fun x => (z.box x.1 x.2).hi 0

/-- The coordinates are monotone and detect inclusions. -/
theorem coordinates_le_iff {z z' : NestedBoxes τ} :
    z.coordinates ≤ z'.coordinates ↔ z.lift ≤ z'.lift := by
  rw [lift_le_lift_iff]
  constructor
  · intro h i a k
    obtain rfl := Subsingleton.elim k 0
    exact ⟨neg_le_neg_iff.1 (h (.inl ⟨i, a⟩)), h (.inr ⟨i, a⟩)⟩
  · rintro h (x | x)
    exacts [neg_le_neg (h x.1 x.2 0).1, (h x.1 x.2 0).2]

/-- The nested family of boxes with given ends. -/
theorem mem_range_coordinates {e : (Σ i, Fin (count τ i)) ⊕ (Σ i, Fin (count τ i)) → ℝ}
    (h₀ : ∀ i a, -e (.inl ⟨i, a⟩) < e (.inr ⟨i, a⟩))
    (h₁ : ∀ ⦃i j⦄ (h : i ⟶ j) ⦃a b⦄, place τ h a = some b →
      e (.inl ⟨i, a⟩) ≤ e (.inl ⟨j, b⟩) ∧ e (.inr ⟨i, a⟩) ≤ e (.inr ⟨j, b⟩))
    (h₂ : ∀ ⦃i j⦄ (h : i ⟶ j) (b), ((step τ h).fibre b).Pairwise fun a a' =>
      e (.inr ⟨i, a⟩) ≤ -e (.inl ⟨i, a'⟩)) :
    e ∈ Set.range (coordinates (τ := τ)) := by
  refine ⟨{ box := fun i a => RnBox.ofEnds (fun _ => -e (.inl ⟨i, a⟩)) (fun _ => e (.inr ⟨i, a⟩))
              fun _ => h₀ i a
            box_le := fun i j h a b hab k => by simpa using h₁ h hab
            ordered := fun i j h b => by simpa using h₂ h b }, ?_⟩
  ext (x | x) <;> simp [coordinates]

/-- The inequalities between the coordinates. -/
theorem neg_coordinates_lt (i : Fin (n + 1)) (a : Fin (count τ i)) :
    -z.coordinates (.inl ⟨i, a⟩) < z.coordinates (.inr ⟨i, a⟩) := by
  simpa [coordinates] using (z.box i a).lo_lt_hi 0

/-- Nested families of boxes form a convex set. -/
theorem convex_range_coordinates : Convex ℝ (Set.range (coordinates (τ := τ))) := by
  rintro _ ⟨z, rfl⟩ _ ⟨z', rfl⟩ a b ha hb hab
  have hle : ∀ {x y x' y' : ℝ}, x ≤ y → x' ≤ y' → a * x + b * x' ≤ a * y + b * y' := fun h h' =>
    add_le_add (mul_le_mul_of_nonneg_left h ha) (mul_le_mul_of_nonneg_left h' hb)
  have hlt : ∀ {x y x' y' : ℝ}, x < y → x' < y' → a * x + b * x' < a * y + b * y' := fun h h' => by
    rcases ha.eq_or_lt with rfl | ha
    · obtain rfl : b = 1 := by linarith
      linarith
    · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left h ha)
        (mul_le_mul_of_nonneg_left h'.le hb)
  refine mem_range_coordinates (fun i c => ?_) (fun i j h c d hcd => ?_) fun i j h d => ?_
  · have := hlt (z.neg_coordinates_lt i c) (z'.neg_coordinates_lt i c)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    linarith
  · have h₁ := z.box_le h hcd 0
    have h₂ := z'.box_le h hcd 0
    exact ⟨hle (neg_le_neg h₁.1) (neg_le_neg h₂.1), hle h₁.2 h₂.2⟩
  · refine ((z.ordered h d).and (z'.ordered h d)).imp fun {c c'} h => ?_
    have := hle h.1 h.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, coordinates, Sum.elim_inl, Sum.elim_inr]
    linarith

/-- All boxes can be made a little smaller. -/
theorem exists_smaller : ∃ ε > 0, z.coordinates - Function.const _ ε ∈
    Set.range (coordinates (τ := τ)) := by
  obtain ⟨ε, h, hε⟩ := ((Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun a =>
    Ioo_mem_nhdsGT (half_pos (sub_pos.2 ((z.box i a).lo_lt_hi 0)))).and
      self_mem_nhdsWithin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), _).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, mem_range_coordinates (fun i c => ?_) (fun i j h c d hcd => ?_) fun i j h d => ?_⟩
  · have := (h i c).2
    simp only [Pi.sub_apply, Function.const_apply, coordinates, Sum.elim_inl, Sum.elim_inr]
    linarith
  · have h₁ := z.box_le h hcd 0
    exact ⟨sub_le_sub_right (neg_le_neg h₁.1) ε, sub_le_sub_right h₁.2 ε⟩
  · refine (z.ordered h d).imp fun {c c'} h => ?_
    simp only [Pi.sub_apply, Function.const_apply, coordinates, Sum.elim_inl, Sum.elim_inr]
    linarith

/-- The part with number `r` of `l + 1` equal parts of a box. -/
def part (c : RnBox 1) (l r : ℕ) : RnBox 1 :=
  RnBox.ofEnds (fun _ => c.lo 0 + r * ((c.hi 0 - c.lo 0) / (l + 1)))
    (fun _ => c.lo 0 + (r + 1) * ((c.hi 0 - c.lo 0) / (l + 1))) fun _ => by
      have := div_pos (sub_pos.2 (c.lo_lt_hi 0)) (Nat.cast_add_one_pos (α := ℝ) l)
      linarith

theorem part_le (c : RnBox 1) {l r : ℕ} (h : r ≤ l) : part c l r ≤ c := fun k => by
  obtain rfl := Subsingleton.elim k 0
  have hl := Nat.cast_add_one_pos (α := ℝ) l
  have := div_pos (sub_pos.2 (c.lo_lt_hi 0)) hl
  have hr : (r : ℝ) + 1 ≤ l + 1 := by exact_mod_cast Nat.succ_le_succ h
  have := mul_le_mul_of_nonneg_right hr this.le
  rw [mul_div_cancel₀ _ hl.ne'] at this
  simp only [part, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
  exact ⟨le_add_of_nonneg_right (by positivity), by linarith⟩

theorem hi_part_le_lo_part (c : RnBox 1) {l r s : ℕ} (h : r < s) :
    (part c l r).hi 0 ≤ (part c l s).lo 0 := by
  have := div_pos (sub_pos.2 (c.lo_lt_hi 0)) (Nat.cast_add_one_pos (α := ℝ) l)
  have hr : (r : ℝ) + 1 ≤ s := by exact_mod_cast h
  simp only [part, RnBox.lo_ofEnds, RnBox.hi_ofEnds]
  gcongr

/-- There are boxes inside given boxes in every order. -/
theorem exists_boxes {m k : ℕ} (f : Ass.Hom m k) (B : Fin k → RnBox 1) :
    ∃ A : Fin m → RnBox 1, (∀ ⦃a b⦄, f.toFinPointed.hom.toFun (some a) = some b → A a ≤ B b) ∧
      ∀ b, (f.fibre b).Pairwise fun a a' => (A a).hi 0 ≤ (A a').lo 0 := by
  let A (a : Fin m) : RnBox 1 := (f.toFinPointed.hom.toFun (some a)).elim (Classical.arbitrary _)
    fun b => part (B b) (f.fibre b).length ((f.fibre b).idxOf a)
  have hA : ∀ {a b}, f.toFinPointed.hom.toFun (some a) = some b →
      A a = part (B b) (f.fibre b).length ((f.fibre b).idxOf a) := fun {a b} h => by
    simp only [A, h, Option.elim_some]
  refine ⟨A, fun a b h => ?_, fun b => List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩
  · rw [hA h]
    exact part_le _ List.idxOf_le_length
  · rw [hA ((f.mem_fibre _ _).1 (List.getElem_mem hi)), hA ((f.mem_fibre _ _).1
      (List.getElem_mem hj)), (f.nodup b).idxOf_getElem, (f.nodup b).idxOf_getElem]
    exact hi_part_le_lo_part _ hij

theorem step_self {i : Fin (n + 1)} (h : i ⟶ i) : step τ h = 𝟙 (show Assoc from count τ i) :=
  (congrArg τ.map (Subsingleton.elim h (𝟙 i))).trans (τ.map_id i)

variable (τ) in
/-- There is a nested family of boxes. -/
theorem nonempty : Nonempty (NestedBoxes τ) := by
  induction n with
  | zero =>
    refine ⟨fun _ _ => Classical.arbitrary _, fun i j h a b hab => le_rfl, fun i j h b => ?_⟩
    obtain rfl := Subsingleton.elim (α := Fin 1) i j
    rw [step_self]
    exact List.pairwise_singleton _ _
  | succ n ih =>
    obtain ⟨z⟩ := ih τ.δ₀
    let h₀ : (0 : Fin (n + 2)) ⟶ 1 := homOfLE (Fin.zero_le 1)
    obtain ⟨A, hA, hA'⟩ := exists_boxes (step τ h₀) (z.box 0)
    let h₁ (j : Fin (n + 1)) : (1 : Fin (n + 2)) ⟶ j.succ :=
      homOfLE (Fin.succ_le_succ_iff.2 (Fin.zero_le j))
    refine ⟨Fin.cases A z.box, fun i j => ?_, fun i j => ?_⟩
    · refine i.cases (j.cases (fun h a b hab => ?_) fun j h a b hab => ?_)
        fun i => j.cases (fun h => absurd (leOfHom h) (Fin.succ_pos i).not_ge) fun j h a b hab => ?_
      · rw [place, step_self] at hab
        obtain rfl : a = b := Option.some_injective _ hab
        exact le_rfl
      · obtain ⟨c, hc, hcb⟩ := Option.bind_eq_some_iff.1 ((place_comp τ h₀ (h₁ j) a).symm.trans hab)
        exact (hA hc).trans (z.box_le (homOfLE (Fin.zero_le j)) hcb)
      · exact z.box_le (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom h))) hab
    · refine i.cases (j.cases (fun h b => ?_) fun j h b => ?_)
        fun i => j.cases (fun h => absurd (leOfHom h) (Fin.succ_pos i).not_ge) fun j h b => ?_
      · rw [step_self]
        exact List.pairwise_singleton _ _
      · refine (congrArg (fun f : Ass.Hom (count τ 0) (count τ j.succ) => (f.fibre b).Pairwise
          fun a a' => (A a).hi 0 ≤ (A a').lo 0) (step_comp τ h₀ (h₁ j))).mpr ?_
        refine List.pairwise_flatMap.2 ⟨fun c _ => hA' c, (z.ordered (homOfLE (Fin.zero_le j))
          b).imp fun {c c'} hc a ha a' ha' => ?_⟩
        exact ((hA (((step τ h₀).mem_fibre _ _).1 ha)) 0).2.trans
          (hc.trans ((hA (((step τ h₀).mem_fibre _ _).1 ha')) 0).1)
      · exact z.ordered (homOfLE (Fin.succ_le_succ_iff.1 (leOfHom h))) b

end NestedBoxes

/-- **The families of boxes over a chain form a preorder with weakly contractible nerve.** -/
theorem isContractible_nerve_chainLift_boxOrders :
    Nonempty (ChainLift boxOrders τ) ∧ IsContractible (nerve (ChainLift boxOrders τ)) := by
  have hne : Nonempty (ChainLift boxOrders τ) := (NestedBoxes.nonempty τ).map NestedBoxes.lift
  refine ⟨hne, ?_⟩
  choose z hz using NestedBoxes.lift_surjective (τ := τ)
  have hrange : Set.range (fun x => (z x).coordinates) =
      Set.range (NestedBoxes.coordinates (τ := τ)) := by
    refine subset_antisymm (fun _ ⟨x, hx⟩ => ⟨z x, hx⟩) fun _ ⟨x, hx⟩ => ⟨x.lift, ?_⟩
    rw [← hx]
    exact le_antisymm (NestedBoxes.coordinates_le_iff.2 (hz _).le)
      (NestedBoxes.coordinates_le_iff.2 (hz _).ge)
  refine isContractible_nerve_of_convex (fun x => (z x).coordinates)
    (fun x y => ?_) (hrange ▸ NestedBoxes.convex_range_coordinates)
    fun x => hrange ▸ (z x).exists_smaller
  rw [NestedBoxes.coordinates_le_iff, hz, hz]

end FurtherNotions.LineAlgebras

end
