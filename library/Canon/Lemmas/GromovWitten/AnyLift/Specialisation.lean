/-
Sums over covers with marked points at special weights.
-/
import Canon.Lemmas.GromovWitten.AnyLift.ChernFlow
import Canon.Lemmas.Homfly.FangZong.AmplitudeSpecialisation

/-!
# Sums over covers at special weights

If the weights of the torus are power series in a parameter `t`, the numbers of the vertices with
marked points are regular at `t = 0`, and their values there are those for the constant terms of the
weights.  So the same holds for the sums over covers with marked points at both fixed points, and
for the terms of their derivative in a weight.

## Main results

* `Homfly.TorusKnot.Specializes.markedNumber`: the numbers of the vertices.
* `Homfly.TorusKnot.SpecializesSeries.markedAmplitude`: the amplitudes.
* `Homfly.TorusKnot.SpecializesSeries.twoSidedSum`: **the sums over covers.**
* `Homfly.TorusKnot.SpecializesSeries.twoSidedFlow`: the terms of their derivative.
-/

noncomputable section

open Finset GraphSum GromovWitten GromovWitten.AnyLift SymmetricFunction TopologicalVertex
  TopologicalVertex.HodgeSide TopologicalVertex.Continuation

namespace Homfly.TorusKnot

variable {F : Type*} [Field F]

namespace SpecializesSeries

variable {X Y : LaurentSeries (LaurentSeries F)} {X₀ Y₀ : LaurentSeries F}

/-- Sums. -/
theorem add (hX : SpecializesSeries X X₀) (hY : SpecializesSeries Y Y₀) :
    SpecializesSeries (X + Y) (X₀ + Y₀) := by
  obtain ⟨Z, rfl, rfl⟩ := hX
  obtain ⟨W, rfl, rfl⟩ := hY
  exact ⟨Z + W, map_add _ _ _, map_add _ _ _⟩

/-- Differences. -/
theorem sub (hX : SpecializesSeries X X₀) (hY : SpecializesSeries Y Y₀) :
    SpecializesSeries (X - Y) (X₀ - Y₀) := by
  obtain ⟨Z, rfl, rfl⟩ := hX
  obtain ⟨W, rfl, rfl⟩ := hY
  exact ⟨Z - W, map_sub _ _ _, map_sub _ _ _⟩

/-- Sums over multisets. -/
theorem multisetSum {ι : Type*} {s : Multiset ι} {X : ι → LaurentSeries (LaurentSeries F)}
    {X₀ : ι → LaurentSeries F} (h : ∀ i ∈ s, SpecializesSeries (X i) (X₀ i)) :
    SpecializesSeries (s.map X).sum (s.map X₀).sum := by
  induction s using Multiset.induction with
  | empty => simpa using zero
  | cons i s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons]
    exact (h i (s.mem_cons_self i)).add (ih fun j hj => h j (Multiset.mem_cons_of_mem hj))

end SpecializesSeries

variable [Algebra ℚ F] {w : Fin 3 → LaurentSeries F} {w₀ : Fin 3 → F} {a b c W : LaurentSeries F}
  {a₀ b₀ c₀ W₀ : F}

/-- **The numbers of the vertices** with marked points, the two-pointed one in genus `0` where its
denominator is not zero. -/
theorem Specializes.markedNumber (g : ℕ) (hw : ∀ i, Specializes (w i) (w₀ i))
    (hw₀ : ∀ i, w₀ i ≠ 0) {m : ℕ} {z : Fin m → LaurentSeries F} {z₀ : Fin m → F}
    (hz : ∀ j, Specializes (z j) (z₀ j)) (hz₀ : ∀ j, z₀ j ≠ 0)
    (hs : g = 0 → m = 2 → ∑ j, z₀ j ≠ 0) (k : Multiset ℕ) :
    Specializes (markedNumber g w z k) (markedNumber g w₀ z₀ k) := by
  rw [AnyLift.markedNumber, AnyLift.markedNumber]
  split_ifs
  · exact .flagNumber g hw hw₀ hz hz₀ hs
  · exact (prod fun i _ => hw i).mul (.prod fun j _ => (hz j).neg.pow _)
  · refine ((prod fun i _ => hw i).zpow (prod_ne_zero_iff.2 fun i _ => hw₀ i) _).mul
      (sum fun e _ => (prod fun j _ => ((hz j).inv (hz₀ j)).pow _).mul ?_)
    choose φ hφ hφ₀ using hw
    refine ⟨hodgeNumber g (univ.val.map (fun j => (e j : ℕ)) + k)
      (∏ i, dualHodgePolynomial g (φ i)), ?_, ?_⟩
    · rw [map_hodgeNumber, map_prod]
      simp only [map_dualHodgePolynomial, hφ]
    · rw [map_hodgeNumber, map_prod]
      simp only [map_dualHodgePolynomial, hφ₀]

/-- The factor of the covers of a cycle type. -/
theorem Specializes.coverWeight (ha : Specializes a a₀) (hb : Specializes b b₀) (μ : ℕ →₀ ℕ) :
    Specializes (coverWeight a b μ) (coverWeight a₀ b₀ μ) := by
  have : CharZero F := algebraRat.charZero F
  have hl : ∀ {a : LaurentSeries F} {a₀ : F}, Specializes a a₀ → ∀ j : ℕ,
      Specializes (lineBundleFactor 1 a (-1) (j + 1)) (lineBundleFactor 1 a₀ (-1) (j + 1)) :=
    fun ha j => by
      rw [lineBundleFactor, lineBundleFactor, if_neg (by decide), if_neg (by decide)]
      exact prod fun i _ => ha.add (((natCast i).mul one).div (natCast _)
        (Nat.cast_ne_zero.2 j.succ_ne_zero))
  refine prod fun j _ => (?_ : Specializes _ _).mul (neg ?_ |>.pow _)
  · exact algebraMap _
  rw [edgeContribution, edgeContribution]
  refine (mul ?_ (hl ha j)).mul (hl hb j)
  refine ((natCast _).inv (Nat.cast_ne_zero.2 j.succ_ne_zero)).mul
    (((one.neg.pow _).mul ((natCast _).pow _)).div (((natCast _).pow 2).mul (one.pow _)) ?_)
  exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))
    (pow_ne_zero _ one_ne_zero)

namespace SpecializesSeries

/-- **The connected vertex** with marked points and flags on the first axis. -/
theorem markedSeries (hw : ∀ i, Specializes (w i) (w₀ i)) (hw₀ : ∀ i, w₀ i ≠ 0)
    {M : Multiset ((Fin 3 × ℕ) ⊕ ℕ)} (hM : ∀ y, .inl y ∈ M → y.1 = 0 ∧ 0 < y.2) :
    SpecializesSeries (markedSeries w M) (markedSeries w₀ M) := by
  have : CharZero F := algebraRat.charZero F
  set L := M.filterMap Sum.getLeft?
  have hL : ∀ j : Fin L.toList.length, L.toList[j].1 = 0 ∧ 0 < L.toList[j].2 := fun j => by
    obtain ⟨x, hx, h⟩ := (Multiset.mem_filterMap _ _).1 (Multiset.mem_toList.1
      (List.getElem_mem j.2 : L.toList[j] ∈ L.toList))
    exact hM _ (Sum.getLeft?_eq_some_iff.1 h ▸ hx)
  have hpos : ∀ j : Fin L.toList.length, (L.toList[j].2 : F) ≠ 0 := fun j =>
    Nat.cast_ne_zero.2 (hL j).2.ne'
  have hnum : ∀ g, Specializes (markedVertex g w L (M.filterMap Sum.getRight?))
      (markedVertex g w₀ L (M.filterMap Sum.getRight?)) := fun g => by
    refine .markedNumber g hw hw₀ (fun j => (hw _).div (.natCast _) (hpos j))
      (fun j => div_ne_zero (hw₀ _) (hpos j)) (fun _ h2 => ?_) _
    rw [← (finCongr h2.symm).sum_comp, Fin.sum_univ_two]
    simp only [fun j => (hL j).1]
    rw [div_add_div _ _ (hpos _) (hpos _), mul_comm _ (w₀ 0), ← mul_add]
    refine div_ne_zero (mul_ne_zero (hw₀ 0) ?_) (mul_ne_zero (hpos _) (hpos _))
    exact_mod_cast (Nat.add_pos_left (hL _).2 _).ne'
  rw [AnyLift.markedSeries, AnyLift.markedSeries]
  split_ifs with h
  · exact zero
  refine (single .one _).mul (toLaurent_mk fun j => ?_)
  split_ifs
  · exact (Specializes.one.neg.pow _).mul (hnum _)
  · exact .zero

/-- **The amplitude** with marked points and flags on the first axis. -/
theorem markedAmplitude (hw : ∀ i, Specializes (w i) (w₀ i)) (hw₀ : ∀ i, w₀ i ≠ 0)
    {L : Multiset (Fin 3 × ℕ)} (hL : ∀ y ∈ L, y.1 = 0 ∧ 0 < y.2) (k : Multiset ℕ) :
    SpecializesSeries (markedAmplitude w L k) (markedAmplitude w₀ L k) := by
  rw [AnyLift.markedAmplitude, AnyLift.markedAmplitude, gatheringSum, gatheringSum]
  refine setPartitionSum _ fun M hM => markedSeries hw hw₀ fun y hy => hL y ?_
  rw [map_univ_toList] at hM
  simpa using Multiset.mem_of_le hM hy

/-- **The sum over covers** with marked points at both ends. -/
theorem twoSidedSum (ha : Specializes a a₀) (hb : Specializes b b₀) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha₁ : a₀ + 1 ≠ 0) (hb₁ : b₀ + 1 ≠ 0) (d : ℕ) (k k' : Multiset ℕ) :
    SpecializesSeries (twoSidedSum a b d k k') (twoSidedSum a₀ b₀ d k k') := by
  have hL : ∀ μ, ∀ y ∈ coverFlags μ, y.1 = 0 ∧ 0 < y.2 := fun μ y hy => by
    simp only [coverFlags, cycleParts, Multiset.map_map, Multiset.mem_map] at hy
    obtain ⟨j, -, rfl⟩ := hy
    exact ⟨rfl, j.succ_pos⟩
  refine sum fun μ _ => (C (ha.coverWeight hb μ)).mul
    ((markedAmplitude (fun i => ?_) (fun i => ?_) (hL μ) k).mul
      (markedAmplitude (fun i => ?_) (fun i => ?_) (hL μ) k')) <;> fin_cases i
  · exact .one
  · exact ha
  · exact hb
  · exact one_ne_zero
  · exact ha₀
  · exact hb₀
  · exact Specializes.one.neg
  · exact ha.add .one
  · exact hb.add .one
  · exact neg_ne_zero.2 one_ne_zero
  · exact ha₁
  · exact hb₁

/-- The terms of the derivative at one fixed point. -/
theorem chernFlow (hc : Specializes c c₀) (hW : Specializes W W₀) (hc₀ : c₀ ≠ 0) (hW₀ : W₀ ≠ 0)
    {G : Multiset ℕ → LaurentSeries (LaurentSeries F)} {G₀ : Multiset ℕ → LaurentSeries F}
    (hG : ∀ l, SpecializesSeries (G l) (G₀ l)) (N : ℕ) (k : Multiset ℕ) :
    SpecializesSeries (chernFlow c W N G k) (chernFlow c₀ W₀ N G₀ k) := by
  have : CharZero F := algebraRat.charZero F
  have h2 : Specializes (2 : LaurentSeries F) 2 := .natCast 2
  have h2W := (h2.mul hW).inv (mul_ne_zero two_ne_zero hW₀)
  have h1 (i : ℕ) : SpecializesSeries ((-1) ^ i : LaurentSeries (LaurentSeries F)) ((-1) ^ i) := by
    simpa only [map_pow, map_neg, map_one] using C ((Specializes.one (F := F)).neg.pow i)
  refine (sum fun p _ => (C ((Specializes.algebraMap _).mul ((hc.inv hc₀).pow _))).mul ?_).add
    ((C (hc.inv hc₀)).mul (((single h2W _).mul (hG _)).add
      ((C ((Specializes.natCast _).div h2 two_ne_zero)).mul (hG _))))
  exact (((single (hW.inv hW₀) _).mul (hG _)).sub (multisetSum fun j _ => hG _)).sub
    ((C h2W).mul (sum fun i _ => (h1 i).mul (hG _)))

/-- **The terms of the derivative** of the sum over covers. -/
theorem twoSidedFlow (ha : Specializes a a₀) (hb : Specializes b b₀) (ha₀ : a₀ ≠ 0) (hb₀ : b₀ ≠ 0)
    (ha₁ : a₀ + 1 ≠ 0) (hb₁ : b₀ + 1 ≠ 0) (d N : ℕ) (k k' : Multiset ℕ) :
    SpecializesSeries (twoSidedFlow a b d N k k') (twoSidedFlow a₀ b₀ d N k k') :=
  (chernFlow hb (ha.mul hb) hb₀ (mul_ne_zero ha₀ hb₀)
    (fun l => twoSidedSum ha hb ha₀ hb₀ ha₁ hb₁ d l k') N k).add
  (chernFlow (hb.add .one) ((ha.add .one).mul (hb.add .one)).neg hb₁
    (neg_ne_zero.2 (mul_ne_zero ha₁ hb₁)) (fun l => twoSidedSum ha hb ha₀ hb₀ ha₁ hb₁ d k l) N k')

end SpecializesSeries

end Homfly.TorusKnot
