/-
Blocks of closed nets, which are cut at base points in the necks.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.WordNet
import Mathlib.Algebra.Ring.NegOnePow

/-!
# Blocks of a net

A block is a half with letters and tubes in front of each of its ends, up to base points in the
necks.  Blocks in the same place of closed nets may be exchanged.

## Main definition

* `FurtherProofs.PropertyP.WordBlock`: blocks.

## Main results

* `FurtherProofs.PropertyP.WordBlock.IsLabelled.labels_left`: the labels of a block.
* `FurtherProofs.PropertyP.WordBlock.exchange`: the exchange law for the signs.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ Λ Λ' E' H' : Type} {N : Λ → Type} {N' : Λ' → Type} [NormedAddCommGroup E']
  [NormedSpace ℝ E'] [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}

namespace MarkedHalf

theorem labels_cons (p : MarkedHalf ϑ N J) (m : Multiset (MarkedHalf ϑ N J)) :
    labels (p ::ₘ m) = Finset.univ.val.map p.label + labels m :=
  Multiset.cons_bind _ _ _

theorem labels_sum {κ : Type*} (s : Finset κ) (m : κ → Multiset (MarkedHalf ϑ N J)) :
    labels (∑ k ∈ s, m k) = ∑ k ∈ s, labels (m k) :=
  map_sum (⟨⟨labels, rfl⟩, labels_add⟩ : Multiset (MarkedHalf ϑ N J) →+ Multiset Λ) m s

theorem univ_map_label (u : Λ → Λ') (p : MarkedHalf ϑ (fun l => N' (u l)) J) :
    Finset.univ.val.map (map u p).label = (Finset.univ.val.map p.label).map u :=
  (Multiset.map_map u p.label _).symm

section Neck

variable {I : Type} {N : I → Type} {i : I} {z : ℤ} {w : List (MarkedHalf ϑ (fun _ : ℤˣ => N i) J)}

theorem inNeck_cons (q : MarkedHalf ϑ (fun _ : ℤˣ => N i) J) : inNeck i z (q :: w) =
    atEnds (fun _ => i) (fun s => z + if s = 1 then 0 else 1) q ::ₘ inNeck i (z + 2) w := by
  simp only [inNeck, List.mapIdx_cons, ← Multiset.cons_coe, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_succ, mul_add, mul_one, add_assoc, add_comm (2 : ℤ)]

theorem mem_inNeck {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J} : p ∈ inNeck i z w ↔
    ∃ (n : ℕ) (h : n < w.length),
      atEnds (fun _ => i) (fun s => z + 2 * n + if s = 1 then 0 else 1) w[n] = p := by
  simp [inNeck]

/-- The labels of halves in a neck. -/
theorem labels_inNeck (hw : ∀ q ∈ w, Finset.univ.val.map q.label = Finset.univ.val) :
    labels (inNeck i z w) = (Multiset.range (2 * w.length)).map fun n : ℕ => (i, z + n) := by
  induction w generalizing z with
  | nil => rfl
  | cons q w ih =>
    rw [inNeck_cons, labels_cons, atEnds, univ_map_label, hw q List.mem_cons_self, UnitsInt.univ,
      ih fun q hq => hw q (List.mem_cons_of_mem _ hq), List.length_cons, mul_add_one,
      add_comm (2 * w.length), Multiset.range_add, Multiset.map_add, Multiset.map_map]
    refine congrArg₂ (· + ·) ?_ (Multiset.map_congr rfl fun n _ => by simp [add_assoc])
    simpa [Multiset.range_succ] using Multiset.pair_comm _ _

/-- The numbers of the labels of halves in a neck. -/
theorem label_of_mem_inNeck {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J} (hp : p ∈ inNeck i z w)
    (x : p.ends) : (p.label x).1 = i ∧ z ≤ (p.label x).2 ∧ (p.label x).2 < z + 2 * w.length := by
  obtain ⟨n, hn, rfl⟩ := mem_inNeck.1 hp
  refine ⟨rfl, ?_⟩
  change z ≤ z + 2 * n + (if w[n].label x = 1 then 0 else 1) ∧
    z + 2 * n + (if w[n].label x = 1 then 0 else 1) < _
  split_ifs <;> constructor <;> omega

end Neck

end MarkedHalf

open MarkedHalf

variable (ϑ N J) in
/-- A half with halves with two ends in front of each of its ends: the letters of a word, and the
tubes between them. -/
structure WordBlock where
  /-- The half. -/
  half : MarkedHalf ϑ N J
  /-- The letters. -/
  letters (e : Λ) : List (MarkedHalf ϑ (fun _ : ℤˣ => N e) J)
  /-- The tubes. -/
  tubes (e : Λ) : List (MarkedHalf ϑ (fun _ : ℤˣ => N e) J)

namespace WordBlock

variable {I : Type} {N : I → Type} {E : Type}

section Cut

variable {κ : E → I × ℤˣ}

/-- The side of the base point on which a label lies. -/
def sideOf (x : I × ℤ) : I × ℤˣ := (x.1, if x.2 ≤ 0 then 1 else -1)

/-- The labels of one side `κ e` of the necks are negative, those next to the base points are zero,
and all others are positive. -/
def cut (κ : E → I × ℤˣ) (x : I × ℤ) : SignType :=
  open scoped Classical in
  if sideOf x ∈ range κ then SignType.sign (if x.2 ≤ 0 then x.2 else 1 - x.2) else 1

theorem cut_nonpos {x : I × ℤ} (h : sideOf x ∈ range κ) : cut κ x ≤ 0 := by
  rw [cut, if_pos h]
  split_ifs with h1
  · exact sign_nonpos_iff.2 h1
  · exact sign_nonpos_iff.2 (by omega)

theorem cut_neg {x : I × ℤ} (h : sideOf x ∈ range κ) (h0 : x.2 ≠ 0) (h1 : x.2 ≠ 1) :
    cut κ x < 0 := by
  rw [cut, if_pos h]
  split_ifs with h2
  · rw [sign_neg (by omega)]
    decide
  · rw [sign_neg (by omega)]
    decide

theorem cut_pos {x : I × ℤ} (h : sideOf x ∉ range κ) : 0 < cut κ x := by
  rw [cut, if_neg h]
  decide

theorem cut_nonneg {x : I × ℤ} (h : x.2 = 0 ∨ x.2 = 1) : 0 ≤ cut κ x := by
  by_cases h1 : sideOf x ∈ range κ
  · rw [cut, if_pos h1]
    rcases h with h | h <;> simp [h]
  · exact (cut_pos h1).le

end Cut

variable [Fintype E]

/-- The first or the last label is left out. -/
private theorem singleton_add_map_range {X : Type*} (P : ℤ → X) (m : ℕ) :
    {P 0} + (Multiset.range m).map (fun n : ℕ => P (n + 1)) =
      (Multiset.range m).map (fun n : ℕ => P n) + {P m} := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Multiset.range_succ, Multiset.map_cons, ← Multiset.singleton_add, add_left_comm, ih,
      Multiset.map_cons, ← Multiset.singleton_add, Nat.cast_succ]
    ac_rfl

variable (κ : E → I × ℤˣ) (X : WordBlock ϑ (fun e => N (κ e).1) J)

/-- The left halves of a block at one side `κ e` of the necks.  The base points of the necks lie
between the numbers `0` and `1`. -/
def left : Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) J) :=
  atEnds (fun e => (κ e).1) (fun e => if (κ e).2 = 1 then -(2 * (X.letters e).length) else
    2 * (X.letters e).length + 1) X.half ::ₘ
    ∑ e, inNeck (κ e).1 (if (κ e).2 = 1 then 1 - 2 * (X.letters e).length else 1) (X.letters e)

/-- The tubes of a block at one side `κ e` of the necks. -/
def right : Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) J) :=
  ∑ e, inNeck (κ e).1 (if (κ e).2 = 1 then -(2 * (X.tubes e).length) else 2) (X.tubes e)

/-- There are as many tubes as letters, and the labels are those of the ends. -/
structure IsLabelled {N : E → Type} (X : WordBlock ϑ N J) : Prop where
  length_eq (e : E) : (X.tubes e).length = (X.letters e).length
  half : Finset.univ.val.map X.half.label = Finset.univ.val
  letters (e : E) : ∀ q ∈ X.letters e, Finset.univ.val.map q.label = Finset.univ.val
  tubes (e : E) : ∀ q ∈ X.tubes e, Finset.univ.val.map q.label = Finset.univ.val

variable {κ X}

/-- The labels of a block. -/
theorem IsLabelled.labels_left (h : X.IsLabelled) : labels (X.left κ) =
    labels (X.right κ) + ∑ e, {((κ e).1, if (κ e).2 = 1 then 0 else 1)} := by
  have h1 : ∀ P : E → ℤ, Finset.univ.val.map (atEnds (fun e => (κ e).1) P X.half).label =
      ∑ e, {((κ e).1, P e)} := fun P => by
    rw [atEnds, univ_map_label, h.half, ← Multiset.sum_map_singleton (Finset.univ.val.map _),
      Multiset.map_map]
    rfl
  rw [left, right, labels_cons, labels_sum, labels_sum, h1, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [labels_inNeck (h.letters e), labels_inNeck (h.tubes e), h.length_eq]
  split_ifs
  · simpa [sub_eq_neg_add, add_comm, add_left_comm, add_assoc] using
      singleton_add_map_range (fun n => ((κ e).1, n - 2 * (X.letters e).length))
        (2 * (X.letters e).length)
  · have h1 := singleton_add_map_range (fun n => ((κ e).1, n + 1)) (2 * (X.letters e).length)
    simpa [add_comm, add_left_comm, add_assoc, one_add_one_eq_two] using h1.symm

/-- The labels of the left halves of a block lie on its side of the necks. -/
theorem sideOf_left {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J} (hp : p ∈ X.left κ)
    (x : p.ends) : sideOf (p.label x) ∈ range κ := by
  rcases Multiset.mem_cons.1 hp with rfl | hp
  · refine ⟨X.half.label x, Prod.ext rfl ?_⟩
    change (κ (X.half.label x)).2 = if (if (κ (X.half.label x)).2 = 1 then
      -(2 * ((X.letters (X.half.label x)).length : ℤ)) else
        2 * (X.letters (X.half.label x)).length + 1) ≤ 0 then 1 else -1
    rcases Int.units_eq_one_or (κ (X.half.label x)).2 with h | h
    · simp [h]
    · rw [if_neg (by simp [h]), h]
  · obtain ⟨e, -, hp⟩ := Multiset.mem_sum.1 hp
    obtain ⟨h1, h2, h3⟩ := label_of_mem_inNeck hp x
    refine ⟨e, Prod.ext h1.symm ?_⟩
    rw [sideOf]
    rcases Int.units_eq_one_or (κ e).2 with h | h
    · rw [if_pos h] at h2 h3
      rw [if_pos (by omega), h]
    · rw [if_neg (by simp [h])] at h2 h3
      rw [if_neg (by omega), h]

/-- The labels of the tubes of a block lie on its side of the necks. -/
theorem sideOf_right {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J} (hp : p ∈ X.right κ)
    (x : p.ends) : sideOf (p.label x) ∈ range κ ∧ (p.label x).2 ≠ 0 ∧ (p.label x).2 ≠ 1 := by
  obtain ⟨e, -, hp⟩ := Multiset.mem_sum.1 hp
  obtain ⟨h1, h2, h3⟩ := label_of_mem_inNeck hp x
  rcases Int.units_eq_one_or (κ e).2 with h | h
  · rw [if_pos h] at h2 h3
    refine ⟨⟨e, Prod.ext h1.symm ?_⟩, by omega, by omega⟩
    rw [sideOf, if_pos (by omega), h]
  · rw [if_neg (by simp [h])] at h2 h3
    refine ⟨⟨e, Prod.ext h1.symm ?_⟩, by omega, by omega⟩
    rw [sideOf, if_neg (by omega), h]

section Data

variable [Fintype ϑ] [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E']
  [∀ i, TopologicalSpace (N i)] [∀ i, ChartedSpace H' (N i)] [∀ i, MulAction (Fin 2 → ℤˣ) (N i)]
  [∀ i, IsManifold J ∞ (N i)] [∀ i, MeasurableSpace (N i)] [∀ i, BorelSpace (N i)]
  {f : ∀ k : I × ℤˣ, Fin 3 → (y : N k.1) → TangentSpace J y}
  {hf : ∀ k, IsLocalFrameOn J E' ∞ (f k) univ}
  {hf' : ∀ k, IsLocalFrameOn J E' ∞ (fun i y => -f k i y) univ}
  {B : ∀ k : I × ℤˣ, N k.1 → Matrix (Fin 4) (Fin 4) ℝ} {b : ∀ k : I × ℤˣ, N k.1 → ℍ[ℝ]}
  {T : ∀ k, SliceTerm (hf k) pairTwist} {V : ∀ k : I × ℤˣ, Set (N k.1)}

/-- The data at the label `x`. -/
abbrev colour (x : I × ℤ) : I × ℤˣ := (x.1, x.2.negOnePow)

omit [Fintype E] in
theorem isAt_atEnds {κ : E → I} {ν : E → ℤˣ} {P : E → ℤ}
    {p : MarkedHalf ϑ (fun e => N (κ e)) J}
    (h : (map (N' := fun k : I × ℤˣ => N k.1) (fun e => (κ e, ν e)) p).IsAt B b T V)
    (hP : ∀ e, (P e).negOnePow = ν e) : (atEnds κ P p).IsAt (fun x => B (colour x))
      (fun x => b (colour x)) (fun x => T (colour x)) fun x => V (colour x) := by
  obtain rfl : (fun e => (P e).negOnePow) = ν := funext hP
  exact ⟨h.bijective, h.exists_isRegular⟩

variable (f B b T V hf') in
/-- The data at the ends of the halves of a block. -/
structure IsAt (X : WordBlock ϑ (fun e => N (κ e).1) J) : Prop where
  half : (map (N' := fun k : I × ℤˣ => N k.1) κ X.half).IsAt B b T V
  letters (e : E) : ∀ q ∈ X.letters e,
    (map (N' := fun k : I × ℤˣ => N k.1) (fun s => ((κ e).1, -s)) q).IsAt B b T V
  tubes (e : E) : ∀ q ∈ X.tubes e, (map (N' := fun k : I × ℤˣ => N k.1) (fun s => ((κ e).1, s))
    q).IsAt (fun k y => -B k y) b (fun k => (T k).reverse (hf' k)) V

private theorem negOnePow_add (z : ℤ) (n : ℕ) (s : ℤˣ) :
    (z + 2 * n + if s = 1 then 0 else 1).negOnePow = z.negOnePow * s := by
  rw [Int.negOnePow_add, Int.negOnePow_add, Int.negOnePow_two_mul, mul_one]
  rcases Int.units_eq_one_or s with rfl | rfl <;> simp

omit [Fintype E] in
private theorem isAt_of_mem_inNeck {i : I} {z : ℤ} {w : List (MarkedHalf ϑ (fun _ : ℤˣ => N i) J)}
    {ν : ℤˣ → ℤˣ} (hw : ∀ q ∈ w, (map (N' := fun k : I × ℤˣ => N k.1) (fun s => (i, ν s)) q).IsAt
      B b T V) (hz : ∀ s, z.negOnePow * s = ν s) {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J}
    (hp : p ∈ inNeck i z w) : p.IsAt (fun x => B (colour x)) (fun x => b (colour x))
      (fun x => T (colour x)) fun x => V (colour x) := by
  obtain ⟨n, hn, rfl⟩ := mem_inNeck.1 hp
  exact isAt_atEnds (hw _ (List.getElem_mem hn)) fun s => (negOnePow_add z n s).trans (hz s)

private theorem IsAt.left (h : X.IsAt (κ := κ) f hf' B b T V)
    {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J} (hp : p ∈ X.left κ) :
    p.IsAt (fun x => B (colour x)) (fun x => b (colour x)) (fun x => T (colour x))
      fun x => V (colour x) := by
  rcases Multiset.mem_cons.1 hp with rfl | hp
  · refine isAt_atEnds (ν := fun e => (κ e).2) h.half fun e => ?_
    rcases Int.units_eq_one_or (κ e).2 with h1 | h1
    · simp [h1]
    · simp [h1, Int.negOnePow_add]
  · obtain ⟨e, -, hp⟩ := Multiset.mem_sum.1 hp
    refine isAt_of_mem_inNeck (h.letters e) (fun s => ?_) hp
    have h1 : (if (κ e).2 = 1 then 1 - 2 * ((X.letters e).length : ℤ) else 1).negOnePow = -1 := by
      split_ifs <;> simp [Int.negOnePow_sub]
    rw [h1, neg_one_mul]

private theorem IsAt.right (h : X.IsAt (κ := κ) f hf' B b T V)
    {p : MarkedHalf ϑ (fun x : I × ℤ => N x.1) J} (hp : p ∈ X.right κ) :
    p.IsAt (fun x y => -B (colour x) y) (fun x => b (colour x))
      (fun x => (T (colour x)).reverse (hf' (colour x))) fun x => V (colour x) := by
  obtain ⟨e, -, hp⟩ := Multiset.mem_sum.1 hp
  refine isAt_of_mem_inNeck (hf := hf') (B := fun k y => -B k y)
    (T := fun k => (T k).reverse (hf' k)) (h.tubes e) (fun s => ?_) hp
  have h1 : (if (κ e).2 = 1 then -(2 * ((X.tubes e).length : ℤ)) else 2).negOnePow = 1 := by
    split_ifs
    · simp
    · rfl
  rw [h1, one_mul]

variable (f B b T V hf') in
/-- The halves `m` and the tubes `n` close up every block at the side `κ e` of the necks. -/
structure IsContext (κ : E → I × ℤˣ) (m n : Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) J)) :
    Prop where
  left : ∀ p ∈ m, p.IsAt (fun x => B (colour x)) (fun x => b (colour x)) (fun x => T (colour x))
    (fun x => V (colour x)) ∧ ∀ x, sideOf (p.label x) ∉ range κ
  right : ∀ q ∈ n, q.IsAt (fun x y => -B (colour x) y) (fun x => b (colour x))
    (fun x => (T (colour x)).reverse (hf' (colour x))) (fun x => V (colour x)) ∧
      ∀ x, sideOf (q.label x) ∉ range κ ∨ (q.label x).2 = 0 ∨ (q.label x).2 = 1
  labels_add_eq : labels m + ∑ e, {((κ e).1, if (κ e).2 = 1 then 0 else 1)} = labels n

section Net

variable {ι R : Type} [Fintype ι] [Fintype R] {E : R → Type} [∀ r, Fintype (E r)] {ρ : ι → I}
  {η : (Σ r, E r) ≃ ι × ℤˣ}

/-- The place of the end `e` of the half `r`. -/
abbrev endPlace (ρ : ι → I) (η : (Σ r, E r) ≃ ι × ℤˣ) (r : R) (e : E r) : I × ℤˣ :=
  (ρ (η ⟨r, e⟩).1, (η ⟨r, e⟩).2)

/-- A sum over all ends. -/
theorem sum_ends {M : Type*} [AddCommMonoid M] (η : (Σ r, E r) ≃ ι × ℤˣ) (F : ι × ℤˣ → M) :
    ∑ r, ∑ e, F (η ⟨r, e⟩) = ∑ i, (F (i, 1) + F (i, -1)) := by
  rw [← Fintype.sum_sigma' fun r e => F (η ⟨r, e⟩), Equiv.sum_comp η F, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [UnitsInt.univ, Finset.sum_pair (by decide)]

open scoped Classical in
/-- **A block of a net is closed up** by the other blocks and the tubes at the base points. -/
theorem isContext (hρ : Injective ρ)
    {X : ∀ r, WordBlock ϑ (fun e : E r => N (endPlace ρ η r e).1) J}
    {Q : ∀ i, MarkedHalf ϑ (fun _ : ℤˣ => N (ρ i)) J} (hX : ∀ r, (X r).IsLabelled)
    (hX' : ∀ r, (X r).IsAt (κ := endPlace ρ η r) f hf' B b T V)
    (hQ : ∀ i, Finset.univ.val.map (Q i).label = Finset.univ.val)
    (hQ' : ∀ i, (map (N' := fun k : I × ℤˣ => N k.1) (fun s => (ρ i, s)) (Q i)).IsAt
      (fun k y => -B k y) b (fun k => (T k).reverse (hf' k)) V) (r₀ : R) :
    IsContext f hf' B b T V (endPlace ρ η r₀) (∑ r ∈ {r₀}ᶜ, (X r).left (endPlace ρ η r))
      (∑ r ∈ {r₀}ᶜ, (X r).right (endPlace ρ η r) + ∑ i, inNeck (ρ i) 0 [Q i]) := by
  have h0 : ∀ r ∈ ({r₀}ᶜ : Finset R), ∀ x ∈ range (endPlace ρ η r),
      x ∉ range (endPlace ρ η r₀) := by
    rintro r hr _ ⟨e, rfl⟩ ⟨e', he⟩
    have h1 : η ⟨r₀, e'⟩ = η ⟨r, e⟩ :=
      Prod.ext (hρ (Prod.ext_iff.1 he).1) (Prod.ext_iff.1 he).2
    exact Finset.notMem_singleton.1 (Finset.mem_compl.1 hr)
      (congrArg Sigma.fst (η.injective h1)).symm
  refine ⟨fun p hp => ?_, fun q hq => ?_, ?_⟩
  · obtain ⟨r, hr, hp⟩ := Multiset.mem_sum.1 hp
    exact ⟨(hX' r).left hp, fun x => h0 r hr _ (sideOf_left hp x)⟩
  · rcases Multiset.mem_add.1 hq with hq | hq
    · obtain ⟨r, hr, hq⟩ := Multiset.mem_sum.1 hq
      exact ⟨(hX' r).right hq, fun x => .inl (h0 r hr _ (sideOf_right hq x).1)⟩
    · obtain ⟨i, -, hq⟩ := Multiset.mem_sum.1 hq
      refine ⟨isAt_of_mem_inNeck (hf := hf') (B := fun k y => -B k y)
        (T := fun k => (T k).reverse (hf' k)) (ν := id) (fun q hq => ?_) (fun s => by simp) hq,
        fun x => .inr ?_⟩
      · rw [List.mem_singleton.1 hq]
        exact hQ' i
      · obtain ⟨-, h1, h2⟩ := label_of_mem_inNeck hq x
        simp only [List.length_singleton] at h2
        omega
  · let F (r : R) : Multiset (I × ℤ) :=
      ∑ e, {((endPlace ρ η r e).1, if (endPlace ρ η r e).2 = 1 then 0 else 1)}
    have h1 : F r₀ + ∑ r ∈ {r₀}ᶜ, F r = ∑ i, labels (inNeck (ρ i) 0 [Q i]) := by
      rw [← Fintype.sum_eq_add_sum_compl]
      refine (sum_ends η fun j => ({(ρ j.1, if j.2 = 1 then 0 else 1)} : Multiset (I × ℤ))).trans
        (Finset.sum_congr rfl fun i _ => ?_)
      rw [labels_inNeck fun q hq => by rw [List.mem_singleton.1 hq]; exact hQ i]
      rfl
    rw [labels_add, labels_sum, labels_sum, labels_sum, ← h1, add_comm (F r₀), ← add_assoc,
      ← Finset.sum_add_distrib]
    exact congrArg (· + F r₀) (Finset.sum_congr rfl fun r _ => (hX r).labels_left)

end Net

variable [J.Boundaryless] [∀ i, T2Space (N i)] [∀ i, CompactSpace (N i)] [∀ i, Nonempty (N i)]
  {ht : ∀ k, IsTwist (f k) pairTwist} {U : Ultrafilter ℝ} {A C : Type}
  {Y : A → WordBlock ϑ (fun e => N (κ e).1) J}
  {m n : C → Multiset (MarkedHalf ϑ (fun x : I × ℤ => N x.1) J)}

/-- **The exchange law for blocks** in the same place of closed nets. -/
theorem exchange (hT : ∀ k, (T k).IsLoopSum (ht k) (V k)) (hY : ∀ a, (Y a).IsLabelled)
    (hY' : ∀ a, (Y a).IsAt (κ := κ) f hf' B b T V)
    (hmn : ∀ c, IsContext f hf' B b T V κ (m c) (n c)) (hU : (U : Filter ℝ) ≤ atTop)
    {s : A → C → ℤ}
    (hs : ∀ a c, HasNetSign U ((Y a).left κ + m c) ((Y a).right κ + n c) (s a c)) (a a' : A)
    (c c' : C) : s a c * s a' c' = s a c' * s a' c := by
  refine HasNetSign.exchange (ht := fun x => ht (colour x)) (fun x => hT (colour x)) (cut κ)
    (fun a p hp => ⟨(hY' a).left hp, fun x => cut_nonpos (sideOf_left hp x)⟩)
    (fun c p hp => ⟨((hmn c).left p hp).1, fun x => cut_pos (((hmn c).left p hp).2 x)⟩)
    (fun a q hq => ⟨(hY' a).right hq, fun x => ?_⟩)
    (fun c q hq => ⟨((hmn c).right q hq).1, fun x => ?_⟩) (fun a c => ?_) hU hs a a' c c'
  · obtain ⟨h1, h2, h3⟩ := sideOf_right hq x
    exact cut_neg h1 h2 h3
  · rcases ((hmn c).right q hq).2 x with h | h
    · exact (cut_pos h).le
    · exact cut_nonneg h
  · rw [labels_add, labels_add, (hY a).labels_left, ← (hmn c).labels_add_eq]
    exact (add_right_comm _ _ _).trans (add_assoc _ _ _)

end Data

end WordBlock

end FurtherProofs.PropertyP
