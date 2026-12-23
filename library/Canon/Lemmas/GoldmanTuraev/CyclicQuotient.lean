/-
Series of cyclic words as the quotient by the closed span of the commutators.
-/
import Canon.Lemmas.GoldmanTuraev.CyclicWords

/-!
# Cyclic words and commutators

For the completed free associative algebra `A` on finitely many letters, the series of cyclic words
are the quotient `|A|` of `A` by the closed span of the commutators.  The span is closed: a series
whose coefficients on every cyclic word add up to zero is a sum of commutators with the letters.

## Main results

* `KV.Ass.ker_cyclicClass`: the classes vanish exactly on the span of the commutators.
* `KV.Ass.closure_span_commutators`: this span is closed.
* `KV.Ass.exists_equiv_cyclicSeries`: the quotient by its closure is the space of series of cyclic
  words.
-/

open Finset

namespace KV

variable {K : Type*} [Field K] {X : Type*}

/-- A function on the words of a cyclic word whose values add up to zero is the difference of a
function and its rotation. -/
theorem exists_rotate_sub [DecidableEq X] {s : List X → K}
    (hs : ∀ c : Cycle X, ∑ w ∈ c.lists.toFinset, s w = 0) :
    ∃ P : List X → K, ∀ w, P (w.rotate 1) = P w + s (w.rotate 1) := by
  let Q (c w : List X) : K := ∑ j ∈ range (sInf {i | c.rotate i = w}), s (c.rotate (j + 1))
  have key (c w : List X) (h : ∃ i, c.rotate i = w) :
      Q c (w.rotate 1) = Q c w + s (w.rotate 1) := by
    set m := sInf {i | c.rotate i = w} with hm
    have hw : c.rotate m = w := Nat.sInf_mem h
    have hmin {i : ℕ} (hi : c.rotate i = w) : m ≤ i := Nat.sInf_le hi
    have hsucc : c.rotate (m + 1) = w.rotate 1 := by rw [← hw, List.rotate_rotate]
    have hinj {i j : ℕ} (h : c.rotate (i + 1) = c.rotate (j + 1)) : c.rotate i = c.rotate j :=
      List.rotate_injective 1 (by simpa only [List.rotate_rotate] using h)
    have hsum : Q c w + s (w.rotate 1) = ∑ j ∈ range (m + 1), s (c.rotate (j + 1)) := by
      rw [sum_range_succ, hsucc]
    rw [hsum]
    by_cases hj : ∃ j ≤ m, c.rotate j = w.rotate 1
    · obtain ⟨j, hjm, hj⟩ := hj
      have hc : c.rotate (m + 1) = c := by
        rcases j with _ | j
        · rw [hsucc, ← hj, List.rotate_zero]
        · exact absurd (hmin ((hinj (hj.trans hsucc.symm)).trans hw)) (by omega)
      have h0 : Q c (w.rotate 1) = 0 := by
        have : sInf {i | c.rotate i = w.rotate 1} = 0 :=
          Nat.le_zero.1 (Nat.sInf_le (by simp [← hsucc, hc]))
        simp only [Q, this, range_zero, sum_empty]
      have hper (q : ℕ) : c.rotate ((m + 1) * q) = c := by
        induction q with
        | zero => simp
        | succ q ih => rw [Nat.mul_succ, ← List.rotate_rotate, ih, hc]
      rw [h0, ← hs ↑c]
      refine (sum_nbij (fun j => c.rotate (j + 1)) (fun j _ => ?_) (fun i hi j hj h => ?_)
        (fun u hu => ?_) fun _ _ => rfl).symm
      · exact Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (coe_rotate c _))
      · have hi := mem_range.1 (mem_coe.1 hi)
        have hj := mem_range.1 (mem_coe.1 hj)
        have hlt {i j : ℕ} (hj : j < m + 1) (h : c.rotate i = c.rotate j) : ¬ i < j := fun hij => by
          have := hmin (i := i + (m - j)) (by
            rw [← List.rotate_rotate, h, List.rotate_rotate, Nat.add_sub_cancel' (by omega), hw])
          omega
        have := hlt hj (hinj h)
        have := hlt hi (hinj h).symm
        omega
      · obtain ⟨k, rfl⟩ := (Cycle.coe_eq_coe.1
          (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 (mem_coe.1 hu)))).symm
        have hk : c.rotate k = c.rotate (k % (m + 1)) := by
          conv_lhs => rw [← Nat.div_add_mod k (m + 1), ← List.rotate_rotate, hper]
        have hlt : k % (m + 1) < m + 1 := Nat.mod_lt k m.succ_pos
        rcases h : k % (m + 1) with _ | j
        · exact ⟨m, by simp, by simp [hk, h, hc]⟩
        · exact ⟨j, by simp; omega, by simp [hk, h]⟩
    · have : sInf {i | c.rotate i = w.rotate 1} = m + 1 :=
        le_antisymm (Nat.sInf_le hsucc) (le_csInf ⟨_, hsucc⟩ fun i hi => by
          by_contra hlt
          exact hj ⟨i, by omega, hi⟩)
      simp only [Q, this]
  refine ⟨fun w => Q (cycleWord ↑w) w, fun w => ?_⟩
  simp only [coe_rotate w 1]
  exact key _ _ (Cycle.coe_eq_coe.1 (coe_cycleWord _))

namespace Ass

variable {n : ℕ}

/-- A series whose coefficients on every cyclic word add up to zero is a sum of commutators with the
letters. -/
theorem exists_sum_commutator {a : Ass K (Fin n)} (ha : cyclicClass a = 0) :
    ∃ b : Fin n → Ass K (Fin n), a = ∑ x, (gen x * b x - b x * gen x) := by
  obtain ⟨P, hP⟩ := exists_rotate_sub (s := fun w => coeff w a) fun c => by
    rw [← cyclicClass_apply, ha, Pi.zero_apply]
  choose b hb using fun x : Fin n => exists_coeff_eq (K := K) fun u => P (x :: u)
  refine ⟨b, ext fun w => ?_⟩
  simp only [map_sum, map_sub, coeff_gen_mul, coeff_mul_gen, hb, sum_sub_distrib]
  rcases List.eq_nil_or_concat w with rfl | ⟨u, z, rfl⟩
  · have h := congrFun ha ↑([] : List (Fin n))
    rw [cyclicClass_apply, sum_eq_single []] at h
    · simpa using h
    · exact fun u hu hne => absurd (List.length_eq_zero_iff.1 (Cycle.coe_eq_coe.1
        (Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hu))).perm.length_eq) hne
    · exact fun h => absurd
        (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 rfl)) h
  · have h₁ : ∑ x, (if (u ++ [z]).head? = some x then P (x :: (u ++ [z]).tail) else 0) =
        P (u ++ [z]) := by
      rcases u with _ | ⟨y, u⟩ <;> simp
    have h₂ : ∑ x, (if (u ++ [z]).getLast? = some x then P (x :: (u ++ [z]).dropLast) else 0) =
        P (z :: u) := by
      simp
    rw [List.concat_eq_append, h₁, h₂]
    exact eq_sub_of_add_eq' (by simpa using (hP (z :: u)).symm)

/-- **The class of a series vanishes exactly if it lies in the span of the commutators**, for
finitely many letters. -/
theorem ker_cyclicClass :
    LinearMap.ker (cyclicClass : Ass K (Fin n) →ₗ[K] CyclicSeries K (Fin n)) =
      Submodule.span K {c | ∃ a b : Ass K (Fin n), c = a * b - b * a} := by
  refine le_antisymm (fun a ha => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨b, rfl⟩ := exists_sum_commutator (LinearMap.mem_ker.1 ha)
    exact Submodule.sum_mem _ fun x _ => Submodule.subset_span ⟨_, _, rfl⟩
  · rintro _ ⟨a, b, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, cyclicClass_mul_comm, sub_self]

/-- With finitely many letters every series of cyclic words is a class. -/
theorem cyclicClass_surjective :
    Function.Surjective (cyclicClass : Ass K (Fin n) → CyclicSeries K (Fin n)) := by
  intro s
  obtain ⟨f, hf⟩ := exists_coeff_eq (X := Fin n)
    fun w => if cycleWord (↑w : Cycle (Fin n)) = w then s ↑w else 0
  refine ⟨f, funext fun c => ?_⟩
  rw [cyclicClass_apply, sum_eq_single (cycleWord c)]
  · rw [hf, coe_cycleWord, if_pos rfl]
  · intro w hw hne
    rw [hf, if_neg]
    rw [Cycle.mem_lists_iff_coe_eq.1 (Multiset.mem_toFinset.1 hw)]
    exact Ne.symm hne
  · exact fun h => absurd
      (Multiset.mem_toFinset.2 (Cycle.mem_lists_iff_coe_eq.2 (coe_cycleWord c))) h

/-- **The span of the commutators is closed** for the convergence of all coefficients: its closure
consists of the series whose class vanishes. -/
theorem closure_span_commutators [TopologicalSpace K] [ContinuousAdd K] [T1Space K]
    [TopologicalSpace (Ass K (Fin n))] (h : ∀ w, Continuous (coeff w : Ass K (Fin n) → K)) :
    closure (Submodule.span K {c | ∃ a b : Ass K (Fin n), c = a * b - b * a} :
      Set (Ass K (Fin n))) = {a | cyclicClass a = 0} := by
  have e : (Submodule.span K {c | ∃ a b : Ass K (Fin n), c = a * b - b * a} :
      Set (Ass K (Fin n))) = {a | cyclicClass a = 0} := by
    rw [← ker_cyclicClass]
    rfl
  rw [e]
  refine IsClosed.closure_eq ?_
  have : {a : Ass K (Fin n) | cyclicClass a = 0} = ⋂ c, {a | cyclicClass a c = 0} := by
    ext a
    simp [funext_iff]
  rw [this]
  refine isClosed_iInter fun c => isClosed_singleton.preimage
    (?_ : Continuous fun a => cyclicClass a c)
  simp only [cyclicClass_apply]
  exact continuous_finsetSum _ fun w _ => h w

/-- **The series of cyclic words are the quotient `|A|`** of the series by the closed span of the
commutators, for finitely many letters and the convergence of all coefficients. -/
theorem exists_equiv_cyclicSeries [TopologicalSpace K] [ContinuousAdd K] [T1Space K]
    [TopologicalSpace (Ass K (Fin n))] [ContinuousAdd (Ass K (Fin n))]
    [ContinuousConstSMul K (Ass K (Fin n))]
    (h : ∀ w, Continuous (coeff w : Ass K (Fin n) → K)) :
    ∃ e : (Ass K (Fin n) ⧸ (Submodule.span K
        {c | ∃ a b : Ass K (Fin n), c = a * b - b * a}).topologicalClosure) ≃ₗ[K]
          CyclicSeries K (Fin n),
      ∀ a, e (Submodule.Quotient.mk a) = cyclicClass a :=
  ⟨Submodule.quotEquivOfEq _ _ (SetLike.coe_injective (closure_span_commutators h)) ≪≫ₗ
    cyclicClass.quotKerEquivOfSurjective cyclicClass_surjective, fun _ => rfl⟩

end Ass

end KV
