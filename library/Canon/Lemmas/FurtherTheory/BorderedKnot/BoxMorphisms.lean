/-
The box tensor product of a morphism with a fixed inner bimodule.
-/
import Canon.Lemmas.BorderedKnot.BoxSettled
import Canon.Lemmas.FurtherTheory.BorderedKnot.BimoduleMorphisms

/-!
# The box tensor product of morphisms

From each generator of an inner bimodule whose arcs all run through, and each list of inputs, only
finitely many lists of outputs come out.  So every family of maps of the outer bimodule can be fed
with them.  This respects composition and differentials, hence homotopy equivalence.

This file contains lemmas and auxiliary definitions for them only.

## Main definitions

* `FurtherTheory.IsShort.outputs`: the lists of outputs.
* `FurtherTheory.DAMaps.box`: the box tensor product of maps with an identity.

## Main results

* `FurtherTheory.DAMaps.comp_box`, `FurtherTheory.DAMaps.differential_box`: it respects composition
  and differentials.
* `FurtherTheory.DAHomotopyEquivalent.box`: it respects homotopy equivalence.
-/

namespace FurtherTheory

open BorderedKnot SliceAlgebra DAOperations Coefficients Finsupp Filter

section Outputs

variable {α β H Z : Type*} (y : H → List α → β × H →₀ ZMod 2)

/-- From each generator and each list of inputs, long iterates vanish. -/
def IsShort : Prop := ∀ h as, ∀ᶠ n in atTop, iterate y n h as = 0

variable {y}

/-- All lists of outputs from a generator and a list of inputs, with the generators they lead to. -/
noncomputable def IsShort.outputs (hy : IsShort y) (h : H) (as : List α) : List β × H →₀ ZMod 2 :=
  ∑ n ∈ Finset.range (eventually_atTop.1 (hy h as)).choose, iterate y n h as

/-- The lists of outputs as sums over the number of steps. -/
theorem IsShort.eventually_outputs (hy : IsShort y) (h : H) (as : List α) :
    ∀ᶠ N in atTop, hy.outputs h as = ∑ n ∈ Finset.range N, iterate y n h as := by
  have hc := (eventually_atTop.1 (hy h as)).choose_spec
  filter_upwards [eventually_ge_atTop (eventually_atTop.1 (hy h as)).choose] with N hN
  exact Finset.sum_subset (Finset.range_mono hN) fun n _ hn => hc n (by simpa using hn)

/-- The differential of the lists of outputs is their value on the differential of the inputs. -/
theorem IsShort.outputs_barD (hy : IsShort y) (mulA : α → α → α →₀ ZMod 2) (dA : α → α →₀ ZMod 2)
    (mulB : β → β → β →₀ ZMod 2) (dB : β → β →₀ ZMod 2)
    (hrel : ∀ h as, Coefficients.relation mulA dA mulB dB y h as = 0) (h : H) (as : List α) :
    spread (onFst (barD mulB dB)) (hy.outputs h as) = spread (hy.outputs h) (barD mulA dA as) := by
  obtain ⟨N, h1, h2, h3⟩ := ((hy.eventually_outputs h as).and ((hy h as).and
    ((barD mulA dA as).support.eventually_all.2 fun bs _ => hy.eventually_outputs h bs))).exists
  have hd : ∀ n, spread (onFst (barD mulB dB)) (iterate y n h as) =
      spread (onFst (dList dB)) (iterate y n h as) +
        spread (onFst (pList mulB)) (iterate y n h as) := fun n => by
    rw [← spread_add]
    exact spread_congr fun q _ => by simp only [onFst, barD, mapDomain_add]
  have h0 : spread (onFst (pList mulB)) (iterate y 0 h as) = 0 := by
    simp only [iterate]
    split_ifs <;> simp [onFst, pList]
  have hshift := Finset.sum_range_succ' (fun n => spread (onFst (pList mulB)) (iterate y n h as)) N
  rw [Finset.sum_range_succ, h2, map_zero, add_zero, h0, add_zero] at hshift
  rw [h1, spread_congr h3, sum_spread, map_sum, Finset.sum_congr rfl fun n _ => hd n,
    Finset.sum_add_distrib, hshift, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun n _ => iterate_barD mulA dA mulB dB y hrel n h as

/-- Cutting the lists of outputs is cutting the inputs. -/
theorem IsShort.outputs_split (hy : IsShort y) (h : H) (as : List α)
    (F : List β → List β → H → Z →₀ ZMod 2) :
    spread (fun q => splitSum (fun a b => F a b q.2) q.1) (hy.outputs h as) =
      splitSum (fun u v => spread (fun q => spread (fun r => F q.1 r.1 r.2) (hy.outputs q.2 v))
        (hy.outputs h u)) as := by
  set ξ : ℕ → List α → List α → Z →₀ ZMod 2 := fun n u v => ∑ ij ∈ Finset.antidiagonal n,
    spread (fun q => spread (fun r => F q.1 r.1 r.2) (iterate y ij.2 q.2 v)) (iterate y ij.1 h u)
    with hξ
  set ζ : List α → List α → Z →₀ ZMod 2 := fun u v =>
    spread (fun q => spread (fun r => F q.1 r.1 r.2) (hy.outputs q.2 v)) (hy.outputs h u) with hζ
  have hzz : ∀ u v, ∀ᶠ N in atTop, ∑ n ∈ Finset.range N, ξ n u v = ζ u v := by
    intro u v
    have hK := eventually_sum_antidiagonal (fun i j => spread (fun q => spread
      (fun r => F q.1 r.1 r.2) (iterate y j q.2 v)) (iterate y i h u))
      ((hy h u).mono fun i hi j => by simp [hi])
      fun i => ((iterate y i h u).support.eventually_all.2
        fun q _ => hy q.2 v).mono fun j hj =>
          spread_eq_zero fun q hq => by simp [hj q hq]
    obtain ⟨K, hK, hu, hv⟩ := (hK.and ((hy.eventually_outputs h u).and
      ((hy.outputs h u).support.eventually_all.2
        fun q _ => hy.eventually_outputs q.2 v))).exists
    filter_upwards [hK] with N hN
    have hζ' : ζ u v = spread (fun q => spread (fun r => F q.1 r.1 r.2)
        (∑ j ∈ Finset.range K, iterate y j q.2 v)) (∑ i ∈ Finset.range K, iterate y i h u) := by
      rw [← hu]
      exact spread_congr fun q hq => by rw [hv q hq]
    rw [hζ', hξ, hN]
    simp only [map_sum, sum_spread]
  obtain ⟨N, h1, h2⟩ := ((hy.eventually_outputs h as).and
    (eventually_splitSum (fun N u v => ∑ n ∈ Finset.range N, ξ n u v) ζ hzz as)).exists
  rw [h1, ← h2, map_sum, splitSum_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hξ, splitSum_sum]
  exact iterate_split y n h as F

end Outputs

attribute [local instance] Classical.propDecidable

variable {m₃ k₃ m₂ k₂ m₁ k₁ : ℕ} {S₃ S₂ S₁ : Finset ℕ}
variable {P : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-- A bimodule whose arcs all run through has short runs. -/
theorem isShort_of_through (hP : P.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} (hA : P.IsGradedBy W)
    (hW : RunsThrough m₂ m₁ W) : IsShort P.opSum := fun p as => by
  -- an outer bimodule without laws that kills nothing
  let e : IdemState 0 0 := ⟨∅, by simp⟩
  let X : DAOperations 0 0 ∅ m₂ k₂ S₂ :=
    { Gen := Unit, fintype := inferInstance, left := fun _ => e, right := fun _ => P.left p,
      maslov := fun _ => 0, alexander := fun _ => 0,
      op := fun _ _ _ => basisElem (PureElement.idem e) }
  obtain ⟨N, hN⟩ := settled_of_through (X := X) hP hA hW () p as
  filter_upwards [eventually_ge_atTop N] with n hn
  rw [iterate_eq_sum_steps, Finset.sum_eq_zero]
  intro steps hs
  have h : basisElem (PureElement.idem e) = (0 : SliceAlgebra 0 0 ∅) := (hN n hn steps hs ()).1
  exact absurd ((Finsupp.single_eq_same (a := PureElement.idem e)).symm.trans
    (congrArg (coeff · (PureElement.idem e)) h)) (one_ne_zero (α := ZMod 2))

/-- The coefficients of an iterate are the multiplicities. -/
theorem iterate_apply (n : ℕ) (p : P.Gen) (as : List (PureElement m₁ k₁ S₁))
    (bs : List (PureElement m₂ k₂ S₂)) (q : P.Gen) :
    iterate P.opSum n p as (bs, q) = if bs.length = n then P.multiplicity p as bs q else 0 := by
  rw [iterate_eq_sum_steps, Finsupp.finsetSum_apply]
  split_ifs with h
  · subst h
    rw [multiplicity_eq_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun steps _ => ?_
    by_cases he : P.endOf p steps = q
    · subst he; simp [Finsupp.single_apply]
    · simp [he, pathCoeff_eq_zero steps p q he]
  · refine Finset.sum_eq_zero fun steps hs => Finsupp.single_eq_of_ne fun e => h ?_
    rw [← length_of_mem_stepsOf n p as steps hs, (Prod.mk.inj e).1]
    exact List.length_map _

/-- The coefficients of the lists of outputs are the multiplicities. -/
theorem outputs_apply (hP : IsShort P.opSum) (p : P.Gen) (as : List (PureElement m₁ k₁ S₁))
    (bs : List (PureElement m₂ k₂ S₂)) (q : P.Gen) :
    hP.outputs p as (bs, q) = P.multiplicity p as bs q := by
  obtain ⟨N, hN, hl⟩ := ((hP.eventually_outputs p as).and
    (eventually_gt_atTop bs.length)).exists
  rw [hN, Finsupp.finsetSum_apply, Finset.sum_eq_single bs.length]
  · rw [iterate_apply, if_pos rfl]
  · exact fun n _ hn => by rw [iterate_apply, if_neg hn.symm]
  · exact fun h => absurd (Finset.mem_range.2 hl) h

/-- The value at the lists of outputs that end at one generator. -/
noncomputable def feedAt (q : P.Gen)
    (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃) :
    (List (PureElement m₂ k₂ S₂) × P.Gen →₀ ZMod 2) →ₗ[ZMod 2] SliceAlgebra m₃ k₃ S₃ :=
  linearCombination (ZMod 2) fun r => if r.2 = q then f r.1 else 0

/-- The value on one list. -/
theorem feedAt_single (q : P.Gen) (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (r : List (PureElement m₂ k₂ S₂) × P.Gen) (c : ZMod 2) :
    feedAt q f (single r c) = c • if r.2 = q then f r.1 else 0 :=
  linearCombination_single _ _ _

/-- The value of a sum. -/
theorem feedAt_add (q : P.Gen) (f g : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (L : List (PureElement m₂ k₂ S₂) × P.Gen →₀ ZMod 2) :
    feedAt q (fun l => f l + g l) L = feedAt q f L + feedAt q g L := by
  induction L using Finsupp.induction_linear with
  | zero => simp only [map_zero, add_zero]
  | add v w hv hw => rw [map_add, map_add, map_add, hv, hw]; abel
  | single r c =>
    rw [feedAt_single, feedAt_single, feedAt_single, ← smul_add]
    split_ifs
    · rfl
    · rw [add_zero]

/-- Products with the values at all generators. -/
theorem sum_feedAt_mul (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (G : P.Gen → SliceAlgebra m₃ k₃ S₃) (L : List (PureElement m₂ k₂ S₂) × P.Gen →₀ ZMod 2) :
    ∑ w, feedAt w f L * G w = linearCombination (ZMod 2) (fun r => f r.1 * G r.2) L := by
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, add_mul, Finset.sum_add_distrib, hv, hw]
  | single r c =>
    rw [Finset.sum_eq_single r.2]
    · rw [feedAt_single, if_pos rfl, SliceAlgebra.smul_mul', linearCombination_single]
    · exact fun w _ hw => by rw [feedAt_single, if_neg hw.symm, smul_zero, zero_mul]
    · exact fun h => absurd (Finset.mem_univ _) h

/-- A product with a value. -/
theorem mul_feedAt (q : P.Gen) (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (a : SliceAlgebra m₃ k₃ S₃) (L : List (PureElement m₂ k₂ S₂) × P.Gen →₀ ZMod 2) :
    a * feedAt q f L = feedAt q (fun l => a * f l) L := by
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, mul_add, hv, hw]
  | single r c =>
    rw [feedAt_single, feedAt_single, SliceAlgebra.mul_smul']
    split_ifs
    · rfl
    · rw [mul_zero]

/-- The value of a function of the two parts of a list. -/
theorem IsShort.feedAt_splitSum (hP : IsShort P.opSum) (p q : P.Gen)
    (as : List (PureElement m₁ k₁ S₁))
    (F : List (PureElement m₂ k₂ S₂) → List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃) :
    feedAt q (splitSum F) (hP.outputs p as) = splitSum (fun u v =>
      linearCombination (ZMod 2) (fun r => feedAt q (F r.1) (hP.outputs r.2 v))
        (hP.outputs p u)) as := by
  refine Eq.trans ?_ (hP.outputs_split p as fun a b h => if h = q then toFinsupp (F a b) else 0)
  refine spread_congr fun r _ => ?_
  split_ifs
  · rfl
  · exact (splitSum_zero r.1).symm

/-- The lists of outputs from `p` to `q`, fed to a function on lists. -/
noncomputable def IsShort.feed (hP : IsShort P.opSum) (p q : P.Gen) :
    Convolution (PureElement m₂ k₂ S₂) (SliceAlgebra m₃ k₃ S₃) →+
      Convolution (PureElement m₁ k₁ S₁) (SliceAlgebra m₃ k₃ S₃) :=
  AddMonoidHom.mk' (fun f as => feedAt q f (hP.outputs p as))
    fun f g => funext fun as => feedAt_add q f g (hP.outputs p as)

/-- The value of a function that is fed. -/
theorem IsShort.feed_apply (hP : IsShort P.opSum) (p q : P.Gen)
    (f : Convolution (PureElement m₂ k₂ S₂) (SliceAlgebra m₃ k₃ S₃))
    (as : List (PureElement m₁ k₁ S₁)) :
    hP.feed p q f as = feedAt q f (hP.outputs p as) := rfl

/-- Feeding in terms of multiplicities. -/
theorem IsShort.feed_eq_finsum (hP : IsShort P.opSum) (p q : P.Gen)
    (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃) (as : List (PureElement m₁ k₁ S₁)) :
    hP.feed p q f as = ∑ᶠ bs, P.multiplicity p as bs q • f bs := by
  refine (linearCombination_apply _ _).trans ?_
  rw [finsum_eq_sum_of_support_subset
    (s := ((hP.outputs p as).support.filter (fun r => r.2 = q)).image Prod.fst), Finset.sum_image,
    Finset.sum_filter, Finsupp.sum]
  · refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [← h, ← outputs_apply hP]
    · exact smul_zero _
  · intro r hr r' hr' h
    exact Prod.ext h ((Finset.mem_filter.1 hr).2.trans (Finset.mem_filter.1 hr').2.symm)
  · intro bs hbs
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(bs, q), Finset.mem_filter.2 ⟨?_, rfl⟩, rfl⟩)
    rw [Finsupp.mem_support_iff, outputs_apply]
    exact left_ne_zero_of_smul hbs

/-- Feeding respects convolution. -/
theorem IsShort.feed_mul (hP : IsShort P.opSum) (p q : P.Gen)
    (f g : Convolution (PureElement m₂ k₂ S₂) (SliceAlgebra m₃ k₃ S₃)) :
    hP.feed p q (f * g) = ∑ w, hP.feed p w f * hP.feed w q g := funext fun as => by
  have h : (∑ w, hP.feed p w f * hP.feed w q g) as = ∑ w, (hP.feed p w f * hP.feed w q g) as :=
    Finset.sum_apply as _ _
  rw [h]
  refine (hP.feedAt_splitSum p q as fun u v => f u * g v).trans ?_
  refine Eq.trans ?_ (splitSum_sum _ (fun w u v => hP.feed p w f u * hP.feed w q g v) as)
  refine splitSum_congr as fun u v => ?_
  refine Eq.trans ?_ (sum_feedAt_mul f (fun w => hP.feed w q g v) (hP.outputs p u)).symm
  exact congrArg (linearCombination (ZMod 2) · _) (funext fun r => (mul_feedAt q g _ _).symm)

/-- The value of a differential. -/
theorem feedAt_differential (q : P.Gen) (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (L : List (PureElement m₂ k₂ S₂) × P.Gen →₀ ZMod 2) :
    feedAt q (fun l => SliceAlgebra.differential (f l)) L =
      SliceAlgebra.differential (feedAt q f L) := by
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single r c =>
    rw [feedAt_single, feedAt_single, map_smul]
    split_ifs
    · rfl
    · rw [map_zero]

/-- The value of a linear extension to combinations of lists. -/
theorem feedAt_extend (q : P.Gen) (f : List (PureElement m₂ k₂ S₂) → SliceAlgebra m₃ k₃ S₃)
    (D : List (PureElement m₂ k₂ S₂) → List (PureElement m₂ k₂ S₂) →₀ ZMod 2)
    (L : List (PureElement m₂ k₂ S₂) × P.Gen →₀ ZMod 2) :
    feedAt q (fun l => Coefficients.extend f (D l)) L = feedAt q f (spread (onFst D) L) := by
  have h : ∀ v r, feedAt q f (mapDomain (fun l => (l, r)) v) =
      if r = q then Coefficients.extend f v else 0 := fun v r => by
    induction v using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw =>
      rw [mapDomain_add, map_add, map_add, hv, hw]
      split_ifs
      · rfl
      · rw [add_zero]
    | single l c =>
      rw [mapDomain_single, feedAt_single, Coefficients.extend, linearCombination_single]
      split_ifs
      · rfl
      · rw [smul_zero]
  induction L using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | single r c =>
    rw [feedAt_single, ← mul_one c, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, map_smul,
      spread_single, onFst, h, smul_eq_mul, mul_one]

/-- Feeding respects the differentials. -/
theorem boundary_feed (hP : IsShort P.opSum) (hDA : P.IsDABimodule) (p q : P.Gen)
    (f : Convolution (PureElement m₂ k₂ S₂) (SliceAlgebra m₃ k₃ S₃)) :
    Convolution.boundary (hP.feed p q f) = hP.feed p q (Convolution.boundary f) :=
    funext fun as => by
  have h1 : Coefficients.extend (fun l => feedAt q f (hP.outputs p l)) (barD mulCoef diffCoef as) =
      feedAt q f (spread (hP.outputs p) (barD mulCoef diffCoef as)) := by
    generalize barD mulCoef diffCoef as = L
    induction L using Finsupp.induction_linear with
    | zero => simp
    | add v w hv hw => simp only [map_add, hv, hw]
    | single l c =>
      rw [Coefficients.extend, linearCombination_single, spread, linearCombination_single, map_smul]
  have h2 := hP.outputs_barD mulCoef diffCoef mulCoef diffCoef
    (fun h as => (P.relation_eq_zero_iff h as).2 (hDA.structure_eq h as)) p as
  refine (congrArg (SliceAlgebra.differential (feedAt q f (hP.outputs p as)) + ·) h1).trans ?_
  rw [← h2]
  refine Eq.trans ?_ (feedAt_add q (fun l => SliceAlgebra.differential (f l)) (fun l =>
    Coefficients.extend f (barD mulCoef diffCoef l)) (hP.outputs p as)).symm
  exact congrArg₂ (· + ·) (feedAt_differential q f _).symm (feedAt_extend q f _ _).symm

namespace DAMaps

variable {X Y Z : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}

/-- The box tensor product of maps with the identity of the inner bimodule. -/
noncomputable def box (f : DAMaps X Y) (hP : IsShort P.opSum) : DAMaps (X.box P) (Y.box P) :=
  fun p as q => hP.feed p.1.2 q.1.2 (matrix f p.1.1 q.1.1) as

/-- The operations of a box product as maps. -/
theorem box_op (hP : IsShort P.opSum) :
    box (X := X) (Y := X) X.op hP = (X.box P).op :=
  funext fun p => funext fun as => funext fun q =>
    hP.feed_eq_finsum p.1.2 q.1.2 (fun l => X.op p.1.1 l q.1.1) as

/-- The box product of a sum. -/
theorem add_box (f g : DAMaps X Y) (hP : IsShort P.opSum) :
    (f + g).box hP = f.box hP + g.box hP :=
  funext fun p => funext fun as => funext fun q => congrFun
    (map_add (hP.feed p.1.2 q.1.2) (matrix f p.1.1 q.1.1) (matrix g p.1.1 q.1.1)) as

/-- Where the terms of a box product come from. -/
theorem exists_steps_of_box {f : DAMaps X Y} {hP : IsShort P.opSum} {p : (X.box P).Gen}
    {q : (Y.box P).Gen} {as : List (PureElement m₁ k₁ S₁)} {c : PureElement m₃ k₃ S₃}
    (hc : coeff (f.box hP p as q) c ≠ 0) :
    ∃ steps : List P.Step, (steps.map fun s => s.1).flatten = as ∧
      P.pathCoeff p.1.2 steps q.1.2 ≠ 0 ∧ coeff (f p.1.1 (P.outputsOf steps) q.1.1) c ≠ 0 := by
  have h : f.box hP p as q = _ := hP.feed_eq_finsum p.1.2 q.1.2 (fun l => f p.1.1 l q.1.1) as
  rw [h] at hc
  by_cases hfin : (Function.support fun bs : List (PureElement m₂ k₂ S₂) =>
      P.multiplicity p.1.2 as bs q.1.2 • f p.1.1 bs q.1.1).Finite
  · rw [finsum_eq_sum _ hfin, coeff_eq, map_sum, Finsupp.finsetSum_apply] at hc
    obtain ⟨bs, -, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero hc
    rw [map_smul, Finsupp.smul_apply, smul_eq_mul, mul_ne_zero_iff, ← coeff_eq] at hs
    obtain ⟨steps, hfl, rfl, hp⟩ := exists_steps_of_multiplicity_ne_zero hs.1
    exact ⟨steps, hfl, hp, hs.2⟩
  · rw [finsum_of_infinite_support hfin] at hc
    exact absurd rfl hc

/-- The box product of a morphism is a morphism of the same degree. -/
theorem IsMorphism.box {d : ℤ} {f : DAMaps X Y} (hf : f.IsMorphism d) (hDA : P.IsDABimodule)
    (hP : IsShort P.opSum) : (f.box hP).IsMorphism d := fun p as q c hc => by
  obtain ⟨steps, hfl, hp, hx⟩ := exists_steps_of_box hc
  obtain ⟨h1, -, h3, h4⟩ := hf _ _ _ c hx
  have hbal := path_induction (fun h u l h' => Composable (P.right h) u (P.right h') ∧
      (l.map PureElement.maslov).sum + l.length + P.maslov h' =
        P.maslov h + (u.map PureElement.maslov).sum + u.length ∧
      (l.map PureElement.alexander).sum + P.alexander h' =
        P.alexander h + (u.map PureElement.alexander).sum)
    (fun h => ⟨rfl, by simp, by simp⟩)
    (fun h u b z v l h' hb hv => by
      have h1 := hDA.maslov_op h u z b hb
      have h2 := hDA.alexander_op h u z b hb
      obtain ⟨hv1, hv2, hv3⟩ := hv
      refine ⟨composable_append (hDA.incoming h u z fun h0 => hb (by rw [h0]; rfl)) hv1, ?_, ?_⟩
      · simp only [List.map_cons, List.sum_cons, List.length_cons, List.map_append,
          List.sum_append, List.length_append, Nat.cast_add, Nat.cast_one]
        omega
      · simp only [List.map_cons, List.sum_cons, List.map_append, List.sum_append]
        linarith) steps _ _ hp
  rw [hfl] at hbal
  obtain ⟨hc1, hc2, hc3⟩ := hbal
  refine ⟨h1, hc1, ?_, ?_⟩
  · show c.maslov + (Y.maslov q.1.1 + P.maslov q.1.2) =
      X.maslov p.1.1 + P.maslov p.1.2 + (as.map PureElement.maslov).sum + as.length + d
    omega
  · show c.alexander + (Y.alexander q.1.1 + P.alexander q.1.2) =
      X.alexander p.1.1 + P.alexander p.1.2 + (as.map PureElement.alexander).sum
    linarith

/-- A morphism reads lists that match the idempotents. -/
theorem IsMorphism.composable {d : ℤ} {f : DAMaps X Y} (hf : f.IsMorphism d) (x : X.Gen)
    (as : List (PureElement m₂ k₂ S₂)) (y : Y.Gen) (hne : f x as y ≠ 0) :
    Composable (X.right x) as (Y.right y) := by
  obtain ⟨b, hb⟩ := exists_coeff_ne_zero hne
  exact (hf x as y b hb).2.1

/-- The box product of the identity is the identity. -/
theorem id_box (hP : IsShort P.opSum) : (DAMaps.id X).box hP = DAMaps.id (X.box P) := by
  funext p as q
  have h : (DAMaps.id X).box hP p as q = _ :=
    hP.feed_eq_finsum p.1.2 q.1.2 (fun l => DAMaps.id X p.1.1 l q.1.1) as
  rw [h, finsum_eq_single _ []]
  · rw [multiplicity_nil, id_apply, id_apply, ite_smul, one_smul, zero_smul]
    by_cases hpq : p = q
    · subst hpq
      by_cases has : as = []
      · rw [if_pos ⟨has, rfl⟩, if_pos ⟨rfl, rfl⟩, if_pos ⟨has, rfl⟩]; rfl
      · rw [if_neg fun h => has h.1, if_neg fun h => has h.1]
    · rw [← ite_and, if_neg, if_neg fun h => hpq h.2]
      exact fun h => hpq (Subtype.ext (Prod.ext h.2.2 h.1.2))
  · intro bs hbs
    rw [id_apply, if_neg fun h => hbs h.1, smul_zero]

/-- Maps that respect the idempotents feed on outputs only where the states match. -/
theorem feed_eq_zero {f : DAMaps X Y} (hP : IsShort P.opSum) (hDA : P.IsDABimodule)
    (hf : ∀ x as y, f x as y ≠ 0 → Composable (X.right x) as (Y.right y)) {x : X.Gen} {p q : P.Gen}
    {y : Y.Gen} (hx : X.right x = P.left p) (hy : Y.right y ≠ P.left q) :
    hP.feed p q (matrix f x y) = 0 := funext fun as => by
  refine (hP.feed_eq_finsum p q (fun l => f x l y) as).trans (finsum_eq_zero_of_forall_eq_zero
    fun bs => ?_)
  by_contra hne
  obtain ⟨steps, hfl, rfl, hc⟩ :=
    exists_steps_of_multiplicity_ne_zero (left_ne_zero_of_smul hne)
  have he : P.endOf p steps = q := by
    by_contra he
    exact hc (pathCoeff_eq_zero steps p q he)
  subst he
  have h1 := composable_outputsOf hDA.outgoing steps p hc
  have h2 := hf x _ y (right_ne_zero_of_smul hne)
  rw [hx] at h2
  exact hy (composable_unique h2 h1)

/-- The box product respects composition. -/
theorem comp_box {f : DAMaps X Y} (g : DAMaps Y Z) (hP : IsShort P.opSum)
    (hDA : P.IsDABimodule)
    (hf : ∀ x as y, f x as y ≠ 0 → Composable (X.right x) as (Y.right y)) :
    (f.comp g).box hP = (f.box hP).comp (g.box hP) := by
  refine matrix_injective (funext fun p => funext fun q => ?_)
  have h1 : matrix ((f.comp g).box hP) p q = hP.feed p.1.2 q.1.2 (matrix (f.comp g) p.1.1 q.1.1) :=
    rfl
  rw [h1, matrix_comp, matrix_comp, Matrix.mul_apply, Matrix.mul_apply, map_sum]
  simp only [IsShort.feed_mul]
  rw [← Fintype.sum_prod_type' fun w₁ w₂ => hP.feed p.1.2 w₂ (matrix f p.1.1 w₁) *
    hP.feed w₂ q.1.2 (matrix g w₁ q.1.1)]
  refine Eq.trans ?_ (Finset.sum_subtype (Finset.univ.filter fun w : Y.Gen × P.Gen =>
    Y.right w.1 = P.left w.2) (fun w => by simp) fun w => hP.feed p.1.2 w.2 (matrix f p.1.1 w.1) *
      hP.feed w.2 q.1.2 (matrix g w.1 q.1.1))
  refine (Finset.sum_filter_of_ne fun w _ hw => ?_).symm
  by_contra hne
  exact hw (by rw [feed_eq_zero hP hDA hf p.2 hne, zero_mul])

/-- The box product respects differentials. -/
theorem differential_box {f : DAMaps X Y} (hP : IsShort P.opSum)
    (hDA : P.IsDABimodule) (hX : X.IsDABimodule)
    (hf : ∀ x as y, f x as y ≠ 0 → Composable (X.right x) as (Y.right y)) :
    f.differential.box hP = (f.box hP).differential := by
  refine matrix_injective (funext fun p => funext fun q => ?_)
  have h1 : matrix (f.differential.box hP) p q =
      hP.feed p.1.2 q.1.2 (matrix f.differential p.1.1 q.1.1) := rfl
  have h2 : matrix (f.box hP) p q = hP.feed p.1.2 q.1.2 (matrix f p.1.1 q.1.1) := rfl
  have h3 : matrix ((comp (X := X) (Y := X) X.op f).box hP) p q =
    hP.feed p.1.2 q.1.2 ((matrix (X := X) (Y := X) X.op * matrix f) p.1.1 q.1.1) := by
    rw [← matrix_comp]; rfl
  have h4 : matrix ((comp (X := X) (Y := Y) (Z := Y) f Y.op).box hP) p q =
    hP.feed p.1.2 q.1.2 ((matrix f * matrix (X := Y) (Y := Y) Y.op) p.1.1 q.1.1) := by
    rw [← matrix_comp]; rfl
  rw [comp_box (X := X) (Y := X) f hP hDA fun x as y => hX.incoming x as y, matrix_comp,
    box_op] at h3
  rw [comp_box _ hP hDA hf, matrix_comp, box_op] at h4
  rw [h1, matrix_differential, matrix_differential, Matrix.add_apply, Matrix.add_apply,
    Matrix.add_apply, Matrix.add_apply, Matrix.map_apply, Matrix.map_apply, map_add, map_add,
    ← boundary_feed hP hDA, ← h2, ← h3, ← h4]

end DAMaps

namespace DAHomotopyEquivalent

variable {X Y : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}

/-- The box tensor product of one half of a homotopy equivalence. -/
theorem box_half {f : DAMaps X Y} {g : DAMaps Y X} {h : DAMaps X X} (hs : IsShort P.opSum)
    (hP : P.IsDABimodule) (hX : X.IsDABimodule) (hf : f.IsMorphism 0) (hh : h.IsMorphism 1)
    (hfg : f.comp g - DAMaps.id X = h.differential) :
    (f.box hs).comp (g.box hs) - DAMaps.id (X.box P) = (h.box hs).differential := by
  rw [← DAMaps.comp_box g hs hP hf.composable, ← DAMaps.id_box hs,
    ← DAMaps.differential_box hs hP hX hh.composable, ← hfg, DAMaps.sub_eq_add, DAMaps.sub_eq_add,
    DAMaps.add_box]

/-- The box tensor product respects homotopy equivalence of the outer bimodule. -/
theorem box (h : DAHomotopyEquivalent X Y) (hP : P.IsDABimodule) {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ}
    (hA : P.IsGradedBy W) (hW : RunsThrough m₂ m₁ W) :
    DAHomotopyEquivalent (X.box P) (Y.box P) := by
  obtain ⟨hX, hY, f, g, h, h', ⟨hf, hf0⟩, ⟨hg, hg0⟩, ⟨hh, hhd⟩, hh', hhd'⟩ := h
  have hs := isShort_of_through hP hA hW
  have h0 : ∀ {X Z : DAOperations m₃ k₃ S₃ m₂ k₂ S₂}, (0 : DAMaps X Z).box hs = 0 := fun {X Z} => by
    have h := DAMaps.add_box (0 : DAMaps X Z) 0 hs
    rw [add_zero] at h
    exact left_eq_add.1 h
  exact ⟨(settled_of_through hP hA hW).isDABimodule_box hX hP,
    (settled_of_through hP hA hW).isDABimodule_box hY hP, f.box hs, g.box hs, h.box hs, h'.box hs,
    ⟨hf.box hP hs, by rw [← DAMaps.differential_box hs hP hX hf.composable, hf0, h0]⟩,
    ⟨hg.box hP hs, by rw [← DAMaps.differential_box hs hP hY hg.composable, hg0, h0]⟩,
    ⟨hh.box hP hs, box_half hs hP hX hf hh hhd⟩, hh'.box hP hs, box_half hs hP hY hg hh' hhd'⟩

end DAHomotopyEquivalent

end FurtherTheory
