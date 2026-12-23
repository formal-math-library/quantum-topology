import Canon.InfinityCat.NDelta
import Canon.Lemmas.FactorizationHomology.GapConfiguration
import Canon.Lemmas.FurtherNotions.GluedExcision.ChainLift
import Canon.Lemmas.FurtherNotions.GluedExcision.ConvexPreorder

/-!
# Nested configurations of gaps

The configurations of gaps over a chain in the opposite simplex category are families of nested
intervals with given containments.  They are points of a convex set of a finite-dimensional real
space, and all gaps can be enlarged a little, so they form a preorder with weakly contractible
nerve.

## Main results

* `FurtherNotions.GluedExcision.isContractible_nerve_chainLift_gapCount`
-/

universe w

open CategoryTheory Opposite SSet Simplicial Topology
open InfinityCat FactorizationHomology.Bridge

namespace FurtherNotions.GluedExcision

/-- The count of gaps: a configuration goes to the ordered set of its gaps. -/
noncomputable def gapCount : ULift.{w} GapData ⥤ ULiftHom.{w} (DeltaN.{w} 1)ᵒᵖ where
  obj X := ULiftHom.objUp (op (DeltaN.of fun _ => ⦋X.down.deg⦌))
  map {X Y} h := ULift.up (Quiver.Hom.op
    (X := DeltaN.of fun _ => ⦋Y.down.deg⦌) (Y := DeltaN.of fun _ => ⦋X.down.deg⦌)
    fun _ => SimplexCategory.Hom.mk (GapData.index (show X ≤ Y from leOfHom h)))
  map_id X := ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ =>
    SimplexCategory.Hom.ext _ _ (GapData.index_refl X.down)))
  map_comp {X Y Z} f g := ULift.ext _ _ (Quiver.Hom.unop_inj (funext fun _ =>
    SimplexCategory.Hom.ext _ _ (GapData.index_trans (show X ≤ Y from leOfHom f)
      (show Y ≤ Z from leOfHom g))))

variable {n : ℕ} (τ : ComposableArrows (ULiftHom.{w} (DeltaN.{w} 1)ᵒᵖ) n)

/-- One less than the number of gaps at a time. -/
def gapDeg (i : Fin (n + 1)) : ℕ :=
  ((ULiftHom.objDown (τ.obj i)).unop.shape 0).len

/-- The gap around a later one. -/
def gapAround {i j : Fin (n + 1)} (h : i ⟶ j) : Fin (gapDeg τ j + 1) →o Fin (gapDeg τ i + 1) :=
  ((τ.map h).down.unop 0).toOrderHom

theorem gapAround_comp {i j k : Fin (n + 1)} (h : i ⟶ j) (h' : j ⟶ k) :
    gapAround τ (h ≫ h') = (gapAround τ h).comp (gapAround τ h') :=
  congrArg (fun f => (f.down.unop 0).toOrderHom) (τ.map_comp h h')

theorem gapAround_id (i : Fin (n + 1)) : gapAround τ (𝟙 i) = OrderHom.id :=
  congrArg (fun f => (f.down.unop 0).toOrderHom) (τ.map_id i)

/-- Nested families of gaps. -/
structure NestedGaps where
  start : ∀ i, Fin (gapDeg τ i + 1) → ℝ
  stop : ∀ i, Fin (gapDeg τ i + 1) → ℝ
  start_le_stop : ∀ i k, start i k ≤ stop i k
  neg_one_lt : ∀ i k, -1 < start i k
  stop_lt_one : ∀ i k, stop i k < 1
  separated : ∀ i ⦃k l⦄, k < l → stop i k < start i l
  start_le : ∀ ⦃i j⦄ (h : i ⟶ j) k, start i (gapAround τ h k) ≤ start j k
  le_stop : ∀ ⦃i j⦄ (h : i ⟶ j) k, stop j k ≤ stop i (gapAround τ h k)

/-- An object of the category of one multisimplex coordinate is that coordinate. -/
theorem eq_of_shape_zero (X : DeltaN.{w} 1) : X = DeltaN.of fun _ => X.shape 0 :=
  ULift.ext _ _ (funext fun i => congrArg X.shape (Subsingleton.elim i 0))

/-- A morphism of the category of one multisimplex coordinate is its component. -/
theorem heq_of_component_zero (X Y : DeltaN.{w} 1) (f : X ⟶ Y) :
    HEq (show DeltaN.of.{w} (fun _ : Fin 1 => X.shape 0) ⟶ DeltaN.of fun _ => Y.shape 0 from
      fun _ => f 0) f := by
  obtain ⟨a, rfl⟩ : ∃ a, X = DeltaN.of fun _ => a := ⟨_, eq_of_shape_zero X⟩
  obtain ⟨b, rfl⟩ : ∃ b, Y = DeltaN.of fun _ => b := ⟨_, eq_of_shape_zero Y⟩
  exact heq_of_eq (funext fun i => by obtain rfl := Subsingleton.elim i 0; rfl)

namespace NestedGaps

variable {τ}

/-- The configuration at a time. -/
def data (z : NestedGaps τ) (i : Fin (n + 1)) : GapData where
  deg := gapDeg τ i
  start := z.start i
  stop := z.stop i
  start_le_stop := z.start_le_stop i
  neg_one_lt := z.neg_one_lt i
  stop_lt_one := z.stop_lt_one i
  separated := z.separated i

theorem data_le (z : NestedGaps τ) {i j : Fin (n + 1)} (h : i ⟶ j) : z.data i ≤ z.data j :=
  fun k => ⟨gapAround τ h k, z.start_le h k, z.le_stop h k⟩

/-- The chain of configurations. -/
def chain (z : NestedGaps τ) : ComposableArrows (ULift.{w} GapData) n where
  obj i := ⟨z.data i⟩
  map h := homOfLE (show ULift.up _ ≤ ULift.up _ from z.data_le h)

theorem chain_comp (z : NestedGaps τ) : z.chain ⋙ gapCount = τ := by
  refine CategoryTheory.Functor.hext (fun i => congrArg op (eq_of_shape_zero _).symm)
    fun i j h => ?_
  have key : ∀ {X X' Y Y' : DeltaN.{w} 1} (_ : X' = X) (_ : Y' = Y) {f : X ⟶ Y} {f' : X' ⟶ Y'},
      HEq f' f → HEq (ULift.up f'.op : ULiftHom.objUp (op Y') ⟶ ULiftHom.objUp (op X'))
        (ULift.up f.op : ULiftHom.objUp (op Y) ⟶ ULiftHom.objUp (op X)) := by
    rintro _ _ _ _ rfl rfl _ _ h
    cases h
    rfl
  refine HEq.trans (heq_of_eq ?_) (key (eq_of_shape_zero _).symm (eq_of_shape_zero _).symm
    (heq_of_component_zero _ _ (τ.map h).down.unop))
  refine congrArg ULift.up (congrArg Quiver.Hom.op (funext fun _ => ?_))
  exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k =>
    GapData.index_eq _ (z.start_le h k) (z.le_stop h k)))

/-- The lift of a chain. -/
def lift (z : NestedGaps τ) : ChainLift gapCount τ :=
  ⟨z.chain, z.chain_comp⟩

/-- Every lift of a chain is a nested family of gaps. -/
theorem lift_surjective : Function.Surjective (lift (τ := τ)) := by
  rintro ⟨c, rfl⟩
  refine ⟨{ start := fun i => (c.obj i).down.start
            stop := fun i => (c.obj i).down.stop
            start_le_stop := fun i => (c.obj i).down.start_le_stop
            neg_one_lt := fun i => (c.obj i).down.neg_one_lt
            stop_lt_one := fun i => (c.obj i).down.stop_lt_one
            separated := fun i => (c.obj i).down.separated
            start_le := fun i j h k =>
              (GapData.index_spec (show c.obj i ≤ c.obj j from leOfHom (c.map h)) k).1
            le_stop := fun i j h k =>
              (GapData.index_spec (show c.obj i ≤ c.obj j from leOfHom (c.map h)) k).2 },
    Subtype.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)⟩

/-- The lifts are ordered by reverse inclusion of their gaps. -/
theorem lift_le_lift_iff {z z' : NestedGaps τ} : z.lift ≤ z'.lift ↔
    ∀ i k, z.start i k ≤ z'.start i k ∧ z'.stop i k ≤ z.stop i k := by
  constructor
  · intro h i k
    obtain ⟨f, e, he⟩ := h i
    have h : z.data i ≤ z'.data i := show ULift.up _ ≤ ULift.up _ from leOfHom f
    have hk : GapData.index h k = k := congrArg (fun f => (f.down.unop 0).toOrderHom k) he
    have := GapData.index_spec h k
    rwa [hk] at this
  · intro h i
    have hle : z.data i ≤ z'.data i := fun k => ⟨k, h i k⟩
    refine ⟨homOfLE (show ULift.up _ ≤ ULift.up _ from hle), rfl, ?_⟩
    refine congrArg ULift.up (congrArg Quiver.Hom.op (funext fun _ => ?_))
    exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun k =>
      GapData.index_eq _ (h i k).1 (h i k).2))

/-- The left ends and the negatives of the right ends. -/
def coordinates (z : NestedGaps τ) :
    (Σ i, Fin (gapDeg τ i + 1)) ⊕ (Σ i, Fin (gapDeg τ i + 1)) → ℝ :=
  Sum.elim (fun x => z.start x.1 x.2) fun x => -z.stop x.1 x.2

/-- Nested families of gaps form a convex set. -/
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
  refine ⟨{ start := fun i k => a * z.start i k + b * z'.start i k
            stop := fun i k => a * z.stop i k + b * z'.stop i k
            start_le_stop := fun i k => hle (z.start_le_stop i k) (z'.start_le_stop i k)
            neg_one_lt := fun i k => by linarith [hlt (z.neg_one_lt i k) (z'.neg_one_lt i k)]
            stop_lt_one := fun i k => by linarith [hlt (z.stop_lt_one i k) (z'.stop_lt_one i k)]
            separated := fun i k l h => hlt (z.separated i h) (z'.separated i h)
            start_le := fun i j h k => hle (z.start_le h k) (z'.start_le h k)
            le_stop := fun i j h k => hle (z.le_stop h k) (z'.le_stop h k) }, ?_⟩
  ext (x | x)
  · rfl
  · simp only [coordinates, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- All gaps can be enlarged a little. -/
theorem exists_enlarged (z : NestedGaps τ) :
    ∃ ε > 0, z.coordinates - Function.const _ ε ∈ Set.range (coordinates (τ := τ)) := by
  have small : ∀ δ > 0, ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < δ := fun δ hδ => by
    filter_upwards [Ioo_mem_nhdsGT hδ] with ε h using h.2
  obtain ⟨ε, ⟨⟨h₁, h₂⟩, h₃⟩, hε⟩ := ((((Filter.eventually_all.2 fun i =>
    Filter.eventually_all.2 fun k => small (z.start i k + 1) (by linarith [z.neg_one_lt i k])).and
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
      small (1 - z.stop i k) (by linarith [z.stop_lt_one i k]))).and
    (Filter.eventually_all.2 fun i => Filter.eventually_all.2 fun k =>
      Filter.eventually_all.2 fun l => Filter.eventually_all.2 fun h : k < l =>
        small ((z.start i l - z.stop i k) / 2) (by linarith [z.separated i h]))).and
    self_mem_nhdsWithin).exists
  replace hε : 0 < ε := hε
  refine ⟨ε, hε, { start := fun i k => z.start i k - ε
                   stop := fun i k => z.stop i k + ε
                   start_le_stop := fun i k => by linarith [z.start_le_stop i k]
                   neg_one_lt := fun i k => by linarith [h₁ i k]
                   stop_lt_one := fun i k => by linarith [h₂ i k]
                   separated := fun i k l h => by linarith [h₃ i k l h]
                   start_le := fun i j h k => sub_le_sub_right (z.start_le h k) ε
                   le_stop := fun i j h k => add_le_add_left (z.le_stop h k) ε }, ?_⟩
  ext (x | x)
  · rfl
  · simp only [coordinates, Sum.elim_inr, Pi.sub_apply, Function.const_apply]
    ring

variable (τ) in
/-- The number of the gap at time `l` around the gap `k` at time `i`; the number `c` if `l` is
later. -/
noncomputable def digit (c : ℝ) (i : Fin (n + 1)) (k : Fin (gapDeg τ i + 1)) (l : Fin (n + 1)) :
    ℝ :=
  if h : l ≤ i then (gapAround τ (homOfLE h) k : ℕ) else c

variable (τ) in
/-- There is a nested family of gaps: the numbers of the gaps around a gap are the digits of its
position. -/
theorem nonempty : Nonempty (NestedGaps τ) := by
  let K : ℝ := ∑ i, (gapDeg τ i : ℝ)
  have hK : 0 ≤ K := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  have hdeg : ∀ {i} (k : Fin (gapDeg τ i + 1)), ((k : ℕ) : ℝ) ≤ K := fun {i} k =>
    (Nat.cast_le.2 (Nat.lt_succ_iff.1 k.2)).trans
      (Finset.single_le_sum (f := fun i => (gapDeg τ i : ℝ)) (fun _ _ => Nat.cast_nonneg _)
        (Finset.mem_univ i))
  have h₀ : ∀ i k l, 0 ≤ digit τ 0 i k l := fun i k l => by
    unfold digit
    split_ifs
    exacts [Nat.cast_nonneg _, le_rfl]
  have h₁ : ∀ i k l, digit τ K i k l ≤ K := fun i k l => by
    unfold digit
    split_ifs
    exacts [hdeg _, le_rfl]
  have h₂ : ∀ i k l, digit τ 0 i k l ≤ digit τ K i k l := fun i k l => by
    unfold digit
    split_ifs
    exacts [le_rfl, hK]
  have hcomp : ∀ {i j : Fin (n + 1)} (h : i ⟶ j) (k) {l} (_ : l ≤ i) (c : ℝ),
      digit τ c i (gapAround τ h k) l = digit τ c j k l := fun {i j} h k l hl c => by
    rw [digit, dif_pos hl, digit, dif_pos (hl.trans (leOfHom h)),
      show homOfLE (hl.trans (leOfHom h)) = homOfLE hl ≫ h from rfl, gapAround_comp]
    rfl
  let ε : ℝ := 1 / ((n + 1) * K + 1)
  have hε : 0 < ε := by positivity
  have hε' : (n + 1) * K * ε < 1 := by
    rw [mul_one_div, div_lt_one (by positivity)]
    linarith
  have hε₁ : ε ≤ 1 := (div_le_one (by positivity)).2 (by
    linarith [show 0 ≤ (n + 1) * K by positivity])
  let S (c : ℝ) (i) (k : Fin (gapDeg τ i + 1)) : ℝ := ∑ l, digit τ c i k l * ε ^ ((l : ℕ) + 1)
  refine ⟨{ start := S 0
            stop := S K
            start_le_stop := fun i k => Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_right (h₂ i k l) (by positivity)
            neg_one_lt := fun i k => neg_one_lt_zero.trans_le (Finset.sum_nonneg fun l _ =>
              mul_nonneg (h₀ i k l) (by positivity))
            stop_lt_one := fun i k => ?_
            separated := fun i k k' h => ?_
            start_le := fun i j h k => Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_right ?_ (by positivity)
            le_stop := fun i j h k => Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_right ?_ (by positivity) }⟩
  · refine (Finset.sum_le_card_nsmul _ _ (K * ε) fun l _ => mul_le_mul (h₁ i k l)
      (pow_le_of_le_one hε.le hε₁ (Nat.succ_ne_zero _)) (by positivity) hK).trans_lt ?_
    simpa [mul_assoc] using hε'
  · have hterm : ∀ l, digit τ K i k l * ε ^ ((l : ℕ) + 1) +
        (if l = i then ε ^ ((i : ℕ) + 1) else 0) ≤
          digit τ 0 i k' l * ε ^ ((l : ℕ) + 1) + K * ε ^ ((i : ℕ) + 2) := fun l => by
      have hKε : 0 ≤ K * ε ^ ((i : ℕ) + 2) := by positivity
      rcases lt_trichotomy l i with hl | rfl | hl
      · rw [if_neg hl.ne, digit, dif_pos hl.le, digit, dif_pos hl.le]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2
          (Fin.le_def.1 ((gapAround τ (homOfLE hl.le)).monotone h.le)))
          (show 0 ≤ ε ^ ((l : ℕ) + 1) by positivity)
        linarith
      · rw [if_pos rfl, digit, dif_pos le_rfl, digit, dif_pos le_rfl,
          show homOfLE (le_refl l) = 𝟙 l from rfl, gapAround_id]
        have := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ).2 (Nat.succ_le_of_lt
          (Fin.lt_def.1 h))) (show 0 ≤ ε ^ ((l : ℕ) + 1) by positivity)
        rw [Nat.cast_succ] at this
        change (k : ℕ) * ε ^ ((l : ℕ) + 1) + ε ^ ((l : ℕ) + 1) ≤ (k' : ℕ) * ε ^ ((l : ℕ) + 1) + _
        linarith
      · rw [if_neg hl.ne', digit, dif_neg hl.not_ge, digit, dif_neg hl.not_ge, zero_mul, zero_add,
          add_zero]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hε.le hε₁
          (Nat.succ_le_succ (Nat.succ_le_of_lt (Fin.lt_def.1 hl)))) hK
    have hsum := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) => hterm l
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i,
      if_pos (Finset.mem_univ i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_succ] at hsum
    have hlt := mul_lt_mul_of_pos_left hε' (show 0 < ε ^ ((i : ℕ) + 1) by positivity)
    have hpow : ε ^ ((i : ℕ) + 1) * ((n + 1) * K * ε) = (n + 1) * (K * ε ^ ((i : ℕ) + 2)) := by ring
    change ∑ l, _ < ∑ l, _
    linarith
  · by_cases hl : l ≤ i
    · exact (hcomp h k hl 0).le
    · rw [digit, dif_neg hl]
      exact h₀ j k l
  · by_cases hl : l ≤ i
    · exact (hcomp h k hl K).ge
    · rw [digit.eq_def _ _ i, dif_neg hl]
      exact h₁ j k l

end NestedGaps

/-- **The configurations of gaps over a chain form a preorder with weakly contractible nerve.** -/
theorem isContractible_nerve_chainLift_gapCount :
    Nonempty (ChainLift gapCount τ) ∧ IsContractible (nerve (ChainLift gapCount τ)) := by
  have hne : Nonempty (ChainLift gapCount τ) := (NestedGaps.nonempty τ).map NestedGaps.lift
  refine ⟨hne, ?_⟩
  choose z hz using NestedGaps.lift_surjective (τ := τ)
  have hle : ∀ z z' : NestedGaps τ, z.lift ≤ z'.lift ↔ z.coordinates ≤ z'.coordinates :=
    fun z z' => NestedGaps.lift_le_lift_iff.trans
      ⟨fun h => by
        rintro (x | x)
        exacts [(h x.1 x.2).1, neg_le_neg (h x.1 x.2).2],
      fun h i k => ⟨h (.inl ⟨i, k⟩), neg_le_neg_iff.1 (h (.inr ⟨i, k⟩))⟩⟩
  have hrange : Set.range (fun x => (z x).coordinates) =
      Set.range (NestedGaps.coordinates (τ := τ)) := by
    refine subset_antisymm (fun _ ⟨x, hx⟩ => ⟨z x, hx⟩) fun _ ⟨x, hx⟩ => ⟨x.lift, ?_⟩
    rw [← hx]
    exact le_antisymm ((hle _ _).1 (hz _).le) ((hle _ _).1 (hz _).ge)
  refine isContractible_nerve_of_convex (fun x => (z x).coordinates)
    (fun x y => ?_) (hrange ▸ NestedGaps.convex_range_coordinates)
    fun x => hrange ▸ (z x).exists_enlarged
  rw [← hle, hz, hz]

end FurtherNotions.GluedExcision
