/-
The exchange law for words of solutions at the ends of a half.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NetSign

/-!
# The exchange law for words

A half with several ends is continued outwards by words of halves with two ends each, which are
joined by tubes.  The ends of the words are joined by further tubes, and perhaps by further halves,
to a closed net.  If two such nets are cut in the middle of the words, then they may exchange their
outer parts, and the product of their signs does not change.

## Main definitions

* `FurtherProofs.PropertyP.LabelledHalf.ofWord`: the halves of a word.
* `FurtherProofs.PropertyP.LabelledHalf.wordHalves`: the left halves of a net with words.
* `FurtherProofs.PropertyP.LabelledHalf.wordTubes`: the right halves of a net with words.

## Main results

* `FurtherProofs.PropertyP.HasNetSign.exchange_words`
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.PropertyP

variable {ϑ N Λ Λ' C E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'}

namespace LabelledHalf

/-- The halves `h c` with two ends for the letters `c` of a word.  The ends `s` and `-s` of the
letter with the number `n` have the labels `P (2 * n)` and `P (2 * n + 1)`. -/
def ofWord (h : C → LabelledHalf ϑ N ℤˣ J) (s : ℤˣ) (P : ℤ → Λ) (w : List C) :
    Multiset (LabelledHalf ϑ N Λ J) :=
  (w.mapIdx fun n c => (h c).map fun t => P (2 * n + if t = s then 0 else 1) : List _)

variable {h : C → LabelledHalf ϑ N ℤˣ J} {s : ℤˣ} {P : ℤ → Λ} {w : List C}

@[simp] theorem ofWord_nil : ofWord h s P [] = 0 := rfl

theorem ofWord_cons (c : C) : ofWord h s P (c :: w) =
    (h c).map (fun t => P (if t = s then 0 else 1)) ::ₘ ofWord h s (fun n => P (n + 2)) w := by
  simp only [ofWord, List.mapIdx_cons, ← Multiset.cons_coe, Nat.cast_zero, mul_zero, zero_add,
    Nat.cast_succ]
  congr 3
  ext1 n
  ext1 c
  congr 1
  ext1 t
  congr 1
  ring

theorem ofWord_append (w' : List C) : ofWord h s P (w ++ w') =
    ofWord h s P w + ofWord h s (fun n => P (n + 2 * w.length)) w' := by
  induction w generalizing P with
  | nil => simp
  | cons c w ih =>
    rw [List.cons_append, ofWord_cons, ih, ofWord_cons, Multiset.cons_add]
    simp only [List.length_cons, Nat.cast_succ]
    congr 3
    ext1 n
    congr 1
    ring

theorem map_ofWord (u : Λ → Λ') :
    (ofWord h s P w).map (map u) = ofWord h s (fun n => u (P n)) w := by
  induction w generalizing P with
  | nil => rfl
  | cons c w ih => rw [ofWord_cons, Multiset.map_cons, ih, ofWord_cons]; rfl

theorem exists_of_mem_ofWord {p : LabelledHalf ϑ N Λ J} (hp : p ∈ ofWord h s P w) :
    ∃ c ∈ w, ∃ n < w.length, p = (h c).map fun t => P (2 * n + if t = s then 0 else 1) := by
  rw [ofWord, Multiset.mem_coe, List.mem_mapIdx] at hp
  obtain ⟨n, hn, rfl⟩ := hp
  exact ⟨_, List.getElem_mem hn, n, hn, rfl⟩

theorem exists_label_eq {p : LabelledHalf ϑ N Λ J} (hp : p ∈ ofWord h s P w) (x : p.ends) :
    ∃ n : ℕ, n < 2 * w.length ∧ p.label x = P n := by
  obtain ⟨c, hc, n, hn, rfl⟩ := exists_of_mem_ofWord hp
  by_cases h1 : (h c).label x = s
  · exact ⟨2 * n, by omega, by simp [map, h1]⟩
  · exact ⟨2 * n + 1, by omega, by simp [map, h1]⟩

theorem labels_cons (p : LabelledHalf ϑ N Λ J) (m : Multiset (LabelledHalf ϑ N Λ J)) :
    labels (p ::ₘ m) = labels {p} + labels m := by
  rw [← Multiset.singleton_add, labels_add]

theorem labels_sum {κ : Type*} [Fintype κ] (m : κ → Multiset (LabelledHalf ϑ N Λ J)) :
    labels (∑ k, m k) = ∑ k, labels (m k) :=
  map_sum (⟨⟨labels, rfl⟩, labels_add⟩ : Multiset (LabelledHalf ϑ N Λ J) →+ Multiset Λ) m _

theorem labels_ofWord (hh : ∀ c, labels {h c} = Finset.univ.val) :
    labels (ofWord h s P w) = (Multiset.range (2 * w.length)).map fun n : ℕ => P n := by
  induction w generalizing P with
  | nil => rfl
  | cons c w ih =>
    have h1 : labels {(h c).map fun t => P (if t = s then 0 else 1)} = {P 0, P 1} := by
      rw [← Multiset.map_singleton, labels_map, hh, UnitsInt.univ]
      rcases Int.units_eq_one_or s with rfl | rfl
      · simp
      · simpa using Multiset.pair_comm _ _
    rw [ofWord_cons, labels_cons, ih, h1, List.length_cons, mul_add_one, add_comm, add_comm _ 2,
      Multiset.range_add, Multiset.map_add, Multiset.map_map, add_comm]
    congr 1
    refine Multiset.map_congr rfl fun n _ => ?_
    simp [add_comm]

end LabelledHalf

variable [Fintype ϑ] [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] {U : Ultrafilter ℝ}

variable [IsManifold J ∞ N] [MeasurableSpace N] [BorelSpace N] [J.Boundaryless] [T2Space N]
  [CompactSpace N] [Nonempty N] {f : Fin 3 → (y : N) → TangentSpace J y}

section Words

variable {κ E D : Type} [Fintype κ]

namespace LabelledHalf

omit [Fintype ϑ] [TopologicalSpace N] [ChartedSpace H' N] [MulAction (Fin 2 → ℤˣ) N]
  [FiniteDimensional ℝ E'] [MeasurableSpace E'] [BorelSpace E'] [IsManifold J ∞ N]
  [MeasurableSpace N] [BorelSpace N] [J.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]

/-- The left halves of a net: the half `V`, the letters of the words `w k` outwards from its ends,
and the halves `M`. -/
def wordHalves (σ : κ → ℤˣ) (h : C → LabelledHalf ϑ N ℤˣ J) (V : LabelledHalf ϑ N κ J)
    (M : Multiset (LabelledHalf ϑ N E J)) (w : κ → List C) :
    Multiset (LabelledHalf ϑ N (κ × ℤ ⊕ E) J) :=
  V.map (fun k => .inl (k, 0)) ::ₘ
    (∑ k, ofWord h (σ k) (fun n => .inl (k, n + 1)) (w k) + M.map (.map .inr))

/-- The right halves of a net: the tubes before the letters of the words `w k`, and the tubes `R` at
the ends of the words. -/
def wordTubes (σ : κ → ℤˣ) (t : ℤˣ → C → LabelledHalf ϑ N ℤˣ J)
    (R : Multiset (LabelledHalf ϑ N (κ ⊕ E) J)) (w : κ → List C) :
    Multiset (LabelledHalf ϑ N (κ × ℤ ⊕ E) J) :=
  ∑ k, ofWord (t (σ k)) (σ k) (fun n => .inl (k, n)) (w k) +
    R.map (.map (Sum.map (fun k => (k, 2 * (w k).length)) id))

variable {σ : κ → ℤˣ} {h : C → LabelledHalf ϑ N ℤˣ J} {V : LabelledHalf ϑ N κ J}
  {M : Multiset (LabelledHalf ϑ N E J)} {t : ℤˣ → C → LabelledHalf ϑ N ℤˣ J}
  {R : Multiset (LabelledHalf ϑ N (κ ⊕ E) J)}

/-- The labels from the ends of the words `x k`. -/
private def shift (x : κ → List C) : κ × ℤ ⊕ E → κ × ℤ ⊕ E :=
  Sum.map (fun p => (p.1, p.2 + 2 * (x p.1).length)) id

private theorem map_sum_multiset {X Y : Type*} (g : X → Y) (m : κ → Multiset X) :
    (∑ k, m k).map g = ∑ k, (m k).map g :=
  map_sum (Multiset.mapAddMonoidHom g) m Finset.univ

private theorem wordHalves_append (x y : κ → List C) :
    ((V.map (fun k => (Sum.inl (k, -(2 * (x k).length)) : κ × ℤ ⊕ E)) ::ₘ
      ∑ k, ofWord h (σ k) (fun n => Sum.inl (k, n + 1 - 2 * (x k).length)) (x k)) +
      (∑ k, ofWord h (σ k) (fun n => Sum.inl (k, n + 1)) (y k) + M.map (map Sum.inr))).map
        (map (shift x)) = wordHalves σ h V M fun k => x k ++ y k := by
  have h1 : map (shift x) (V.map fun k => (Sum.inl (k, -(2 * (x k).length)) : κ × ℤ ⊕ E)) =
      V.map fun k => Sum.inl (k, 0) := by
    refine congrArg (fun u : κ → κ × ℤ ⊕ E => V.map u)
      (show (shift x ∘ fun k => Sum.inl (k, -(2 * (x k).length))) = _ from funext fun k => ?_)
    simp [shift]
  simp only [Multiset.map_add, Multiset.map_cons, map_sum_multiset, map_ofWord, Multiset.map_map,
    wordHalves, ofWord_append, Finset.sum_add_distrib, Multiset.cons_add, add_assoc, h1]
  congr 1
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext1 n
    simp [shift]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  ext1 n
  simp [shift]
  ring

private theorem wordTubes_append (x y : κ → List C) :
    (∑ k, ofWord (t (σ k)) (σ k) (fun n => Sum.inl (k, n - 2 * (x k).length)) (x k) +
      wordTubes σ t R y).map (map (shift x)) = wordTubes σ t R fun k => x k ++ y k := by
  simp only [Multiset.map_add, map_sum_multiset, map_ofWord, Multiset.map_map,
    wordTubes, ofWord_append, Finset.sum_add_distrib, add_assoc]
  congr 1
  · refine Finset.sum_congr rfl fun k _ => ?_
    congr 1
    ext1 n
    simp [shift]
  congr 1
  refine Multiset.map_congr rfl fun q _ => ?_
  simp only [Function.comp_apply, map]
  congr 1
  ext1 l
  rcases q.label l with k | e
  · simp [shift]
    ring
  · rfl

end LabelledHalf

open LabelledHalf

section

omit [J.Boundaryless] [T2Space N] [CompactSpace N] [Nonempty N]

variable {Λ' Λ'' : Type} {δ : Λ' → Λ''} {e : Λ'' → Fin 3 → (y : N) → TangentSpace J y}
  {he : ∀ l, IsLocalFrameOn J E' ∞ (e l) univ} {B : Λ'' → N → Matrix (Fin 4) (Fin 4) ℝ}
  {b : Λ'' → N → ℍ[ℝ]} {T : ∀ l, SliceTerm (he l) pairTwist} {Z : Set N}

/-- New labels of a half at the same ends. -/
private theorem isAt_map {p : LabelledHalf ϑ N Λ J} {u : Λ → Λ'} {v : Λ → Λ''}
    (h : (p.map v).IsAt B b T Z) (huv : ∀ l, δ (u l) = v l) :
    (p.map u).IsAt (fun l => B (δ l)) (fun l => b (δ l)) (fun l => T (δ l)) Z := by
  obtain rfl : (fun l => δ (u l)) = v := funext huv
  exact ⟨h.bijective, h.exists_isRegular⟩

private theorem isAt_of_mem_ofWord {h : C → LabelledHalf ϑ N ℤˣ J} {r : ℤˣ} {P : ℤ → Λ'}
    {w : List C} {v : C → ℤˣ → Λ''} (hv : ∀ c, ((h c).map (v c)).IsAt B b T Z)
    (hP : ∀ c ∈ w, ∀ (n : ℤ) (s : ℤˣ), δ (P (2 * n + if s = r then 0 else 1)) = v c s)
    {p : LabelledHalf ϑ N Λ' J} (hp : p ∈ ofWord h r P w) :
    p.IsAt (fun l => B (δ l)) (fun l => b (δ l)) (fun l => T (δ l)) Z := by
  obtain ⟨c, hc, n, -, rfl⟩ := exists_of_mem_ofWord hp
  exact isAt_map (hv c) (hP c hc n)

end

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

private theorem mul_negOnePow (r s : ℤˣ) (n : ℤ) :
    r * (2 * n + if s = r then 0 else 1).negOnePow = s := by
  split_ifs with h
  · simp [h]
  · rw [Int.negOnePow_two_mul_add_one, mul_neg, mul_one, Int.units_ne_iff_eq_neg.1 h]

variable {σ : κ → ℤˣ} {h : C → LabelledHalf ϑ N ℤˣ J} {t : ℤˣ → C → LabelledHalf ϑ N ℤˣ J}
  {he : ∀ l : D × ℤˣ, IsLocalFrameOn J E' ∞ (fun k y => ((l.2 : ℤ) : ℝ) • f k y) univ}
  {he' : ∀ l : D × ℤˣ, IsLocalFrameOn J E' ∞ (fun k y => -(((l.2 : ℤ) : ℝ) • f k y)) univ}
  {B : D × ℤˣ → N → Matrix (Fin 4) (Fin 4) ℝ} {b : D × ℤˣ → N → ℍ[ℝ]}
  {T : ∀ l, SliceTerm (he l) pairTwist} {Z : Set N}
  {ht' : ∀ l : D × ℤˣ, IsTwist (fun k y => ((l.2 : ℤ) : ℝ) • f k y) pairTwist}
  {d : κ → D} {e : E → D × ℤˣ} {g : C → D} {I I' : Type}
  {V : I → LabelledHalf ϑ N κ J} {x : I → κ → List C} {M : I' → Multiset (LabelledHalf ϑ N E J)}
  {R : I' → Multiset (LabelledHalf ϑ N (κ ⊕ E) J)} {y : I' → κ → List C}

/-- **The exchange law for words** at all ends of a half. -/
theorem HasNetSign.exchange_words {hf : IsLocalFrameOn J E' ∞ f univ} (ht : IsTwist f pairTwist)
    (hT : ∀ l, (T l).IsLoopSum (ht' l) Z)
    (hh : ∀ c, ((h c).map fun s => (g c, -s)).IsAt B b T Z)
    (hh' : ∀ c, labels {h c} = Finset.univ.val)
    (hk : ∀ s c, ((t s c).map fun r => (g c, r)).IsAt (fun l y => -B l y) b
      (fun l => (T l).reverse (he' l)) Z)
    (hk' : ∀ s c, labels {t s c} = Finset.univ.val)
    (hV : ∀ i, ((V i).map fun k => (d k, σ k)).IsAt B b T Z)
    (hV' : ∀ i, labels {V i} = Finset.univ.val)
    (hx : ∀ i k, ∀ c ∈ x i k, g c = d k) (hy : ∀ j k, ∀ c ∈ y j k, g c = d k)
    (hM : ∀ j, ∀ p ∈ M j, (p.map e).IsAt B b T Z)
    (hR : ∀ j, ∀ q ∈ R j, (q.map (Sum.elim (fun k => (d k, σ k)) e)).IsAt (fun l y => -B l y) b
      (fun l => (T l).reverse (he' l)) Z)
    (hMR : ∀ j, labels (R j) = Finset.univ.val.map Sum.inl + (labels (M j)).map Sum.inr)
    (hU : (U : Filter ℝ) ≤ atTop) {s : I → I' → ℤ}
    (hs : ∀ i j, HasNetSign U (wordHalves σ h (V i) (M j) fun k => x i k ++ y j k)
      (wordTubes σ t (R j) fun k => x i k ++ y j k) (s i j)) (i₁ i₂ : I) (j₁ j₂ : I') :
    s i₁ j₁ * s i₂ j₂ = s i₁ j₂ * s i₂ j₁ := by
  let δ : κ × ℤ ⊕ E → D × ℤˣ := Sum.elim (fun p => (d p.1, σ p.1 * p.2.negOnePow)) e
  simp only [← wordHalves_append, ← wordTubes_append] at hs
  refine HasNetSign.exchange hf ht (T := fun l => T (δ l)) (fun l => hT (δ l))
    (he' := fun l => he' (δ l)) (B := fun l => B (δ l)) (b := fun l => b (δ l))
    (Sum.elim (fun p => SignType.sign p.2) fun _ => 1) ?_ ?_ ?_ ?_ ?_ hU
    (fun i j => (hs i j).of_map) i₁ i₂ j₁ j₂
  · intro i p hp
    rcases Multiset.mem_cons.1 hp with rfl | hp
    · exact ⟨isAt_map (hV i) fun k => by simp [δ], fun z => by simp [LabelledHalf.map]⟩
    · obtain ⟨k, -, hp⟩ := Multiset.mem_sum.1 hp
      refine ⟨isAt_of_mem_ofWord hh (fun c hc n s => ?_) hp, fun z => ?_⟩
      · have h1 := mul_negOnePow (σ k) s n
        simp [δ, Int.negOnePow_sub, Int.negOnePow_succ, hx i k c hc, h1]
      · obtain ⟨n, hn, hz⟩ := exists_label_eq hp z
        rw [hz]
        simp
        omega
  · intro j p hp
    rcases Multiset.mem_add.1 hp with hp | hp
    · obtain ⟨k, -, hp⟩ := Multiset.mem_sum.1 hp
      refine ⟨isAt_of_mem_ofWord hh (fun c hc n s => ?_) hp, fun z => ?_⟩
      · have h1 := mul_negOnePow (σ k) s n
        simp [δ, Int.negOnePow_succ, hy j k c hc, h1]
      · obtain ⟨n, hn, hz⟩ := exists_label_eq hp z
        rw [hz]
        rw [Sum.elim_inl, sign_eq_one_iff.2 (by omega : (0 : ℤ) < n + 1)]
        decide
    · obtain ⟨p, hp', rfl⟩ := Multiset.mem_map.1 hp
      exact ⟨isAt_map (hM j p hp') fun _ => rfl, fun z => (by decide : (0 : SignType) < 1)⟩
  · intro i q hq
    obtain ⟨k, -, hq⟩ := Multiset.mem_sum.1 hq
    refine ⟨isAt_of_mem_ofWord (hk _) (fun c hc n s => ?_) hq, fun z => ?_⟩
    · have h1 := mul_negOnePow (σ k) s n
      simp [δ, Int.negOnePow_sub, hx i k c hc, h1]
    · obtain ⟨n, hn, hz⟩ := exists_label_eq hq z
      rw [hz]
      have h1 : SignType.sign ((n : ℤ) - 2 * (x i k).length) = -1 :=
        sign_eq_neg_one_iff.2 (by omega)
      rw [Sum.elim_inl, h1]
      decide
  · intro j q hq
    rcases Multiset.mem_add.1 hq with hq | hq
    · obtain ⟨k, -, hq⟩ := Multiset.mem_sum.1 hq
      refine ⟨isAt_of_mem_ofWord (hk _) (fun c hc n s => ?_) hq, fun z => ?_⟩
      · have h1 := mul_negOnePow (σ k) s n
        simp [δ, hy j k c hc, h1]
      · obtain ⟨n, hn, hz⟩ := exists_label_eq hq z
        rw [hz]
        simp
    · obtain ⟨q, hq', rfl⟩ := Multiset.mem_map.1 hq
      refine ⟨isAt_map (hR j q hq') fun l => ?_, fun z => ?_⟩
      · rcases l with k | l
        · simp [δ]
        · rfl
      · simp only [LabelledHalf.map]
        rcases q.label z with k | l
        · simp
        · exact (by decide : (0 : SignType) ≤ 1)
  · intro i j
    have h1 : ∀ u : κ → κ × ℤ ⊕ E, Finset.univ.val.map u = ∑ k, {u k} := fun u => by
      rw [← Multiset.sum_map_singleton (Finset.univ.val.map u), Multiset.map_map]
      rfl
    have h2 : ∀ k, {(Sum.inl (k, -(2 * (x i k).length)) : κ × ℤ ⊕ E)} +
        (Multiset.range (2 * (x i k).length)).map
          (fun n : ℕ => (Sum.inl (k, n + 1 - 2 * (x i k).length) : κ × ℤ ⊕ E)) =
        (Multiset.range (2 * (x i k).length)).map
          (fun n : ℕ => (Sum.inl (k, n - 2 * (x i k).length) : κ × ℤ ⊕ E)) + {Sum.inl (k, 0)} :=
      fun k => by
        simpa using singleton_add_map_range
          (fun n => (Sum.inl (k, n - 2 * (x i k).length) : κ × ℤ ⊕ E)) (2 * (x i k).length)
    have h3 : ∀ k, {(Sum.inl (k, 0) : κ × ℤ ⊕ E)} + (Multiset.range (2 * (y j k).length)).map
          (fun n : ℕ => (Sum.inl (k, n + 1) : κ × ℤ ⊕ E)) =
        (Multiset.range (2 * (y j k).length)).map (fun n : ℕ => (Sum.inl (k, n) : κ × ℤ ⊕ E)) +
          {(Sum.inl (k, 2 * (y j k).length) : κ × ℤ ⊕ E)} := fun k => by
        simpa using singleton_add_map_range
          (fun n => (Sum.inl (k, n) : κ × ℤ ⊕ E)) (2 * (y j k).length)
    rw [labels_add, labels_add, labels_cons, labels_sum, labels_add, labels_sum, labels_map,
      ← Multiset.map_singleton, labels_map, hV', h1, wordTubes, labels_add, labels_sum, labels_sum,
      labels_map, hMR, Multiset.map_add, Multiset.map_map, Multiset.map_map, h1]
    simp only [labels_ofWord hh', labels_ofWord (hk' _)]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun k _ => h2 k, Finset.sum_add_distrib,
      add_assoc, ← add_assoc (∑ k, {Sum.inl (k, 0)}), ← Finset.sum_add_distrib,
      Finset.sum_congr rfl fun k _ => h3 k, Finset.sum_add_distrib, add_assoc]
    rfl

end Words

end FurtherProofs.PropertyP
