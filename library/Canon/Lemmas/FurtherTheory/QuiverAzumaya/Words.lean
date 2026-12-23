/-
Words of bounded length and sorted monomials of bounded degree.
-/
import Canon.Lemmas.ShortProofs.QuiverFinite.Straightening

/-!
# Words of bounded length

If finitely many elements exchange up to terms that are shorter, or as long and heavier, then their
words of length at most `n` are combinations of sorted monomials of degree at most `n`.  The same
holds for a list of such blocks that move linearly past each other.
-/

noncomputable section

namespace FurtherTheory.QuiverAzumaya

open ShortProofs.QuiverFinite

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

section Block

variable {ι : Type*} [Fintype ι]

/-- The length of a sorted word. -/
theorem length_sortedWord (m : ι → ℕ) : (sortedWord m).length = ∑ u, m u := by
  simp [sortedWord, List.length_flatMap]

variable (k) in
/-- The span of the sorted monomials of degree at most `n`. -/
def sortedDegree (x : ι → A) (n : ℕ) : Submodule k A :=
  Submodule.span k {a | ∃ m : ι → ℕ, ∑ u, m u ≤ n ∧ ((sortedWord m).map x).prod = a}

variable {x : ι → A} {g : ι → ℕ}

/-- A word is a combination of sorted monomials of at most its degree. -/
theorem prod_mem_sortedDegree
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ higher k x g 2 (g u + g v)) {n : ℕ}
    (w : List ι) (hw : w.length ≤ n) : (w.map x).prod ∈ sortedDegree k x n := by
  classical
  generalize hN : w.length = N at hw
  induction N using Nat.strong_induction_on generalizing w with
  | _ N ihN =>
    let G := Finset.univ.sup g
    have hG : ∀ w : List ι, (w.map g).sum ≤ w.length * G := fun w => by
      simpa using List.sum_le_card_nsmul (w.map g) G (fun a ha => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 ha
        exact Finset.le_sup (Finset.mem_univ u))
    generalize hd : N * G - (w.map g).sum = d
    induction d using Nat.strong_induction_on generalizing w with
    | _ d ihd =>
      have hperm : w.Perm (sortedWord fun u => w.count u) :=
        List.perm_iff_count.2 fun u => by rw [count_sortedWord]
      obtain ⟨c, hc⟩ := perm_prod hex hperm
      rw [← sub_add_cancel (w.map x).prod (c • _)]
      refine add_mem (Submodule.span_le.2 ?_ hc) (Submodule.smul_mem _ _ (Submodule.subset_span
        ⟨_, ?_, rfl⟩))
      · rintro _ ⟨w', hw', rfl⟩
        rw [hN] at hw'
        rcases hw' with hlt | ⟨heq, hlt⟩
        · exact ihN _ hlt w' rfl (hlt.le.trans hw)
        · refine ihd _ ?_ w' heq rfl
          have := heq ▸ hG w'
          omega
      · rwa [← length_sortedWord, ← hperm.length_eq, hN]

open scoped Pointwise in
/-- The words of length at most `n` are the `n`-th power of the span of the letters and one. -/
theorem pow_le_sortedDegree
    (hex : ∀ u v, ∃ c : k, x u * x v - c • (x v * x u) ∈ higher k x g 2 (g u + g v)) (n : ℕ) :
    Submodule.span k (insert 1 (Set.range x)) ^ n ≤ sortedDegree k x n := by
  have h : ∀ n, ∀ a ∈ insert 1 (Set.range x) ^ n,
      ∃ w : List ι, w.length ≤ n ∧ (w.map x).prod = a := by
    intro n
    induction n with
    | zero => exact fun a ha => ⟨[], le_rfl, (Set.mem_one.1 (by simpa using ha)).symm⟩
    | succ n ih =>
      intro a ha
      rw [pow_succ'] at ha
      obtain ⟨b, hb, a, ha, rfl⟩ := ha
      obtain ⟨w, hw, rfl⟩ := ih a ha
      rcases hb with rfl | ⟨u, rfl⟩
      · exact ⟨w, by omega, by simp⟩
      · exact ⟨u :: w, by simpa using hw, by simp⟩
  rw [Submodule.span_pow, Submodule.span_le]
  intro a ha
  obtain ⟨w, hw, rfl⟩ := h n a ha
  exact prod_mem_sortedDegree hex w hw

end Block

/-- If `W V ⊆ V W`, then the words of length `n` in both are combinations of those in which `V`
comes first. -/
theorem sup_pow_le {V W : Submodule k A} (h : W * V ≤ V * W) {P : ℕ → Submodule k A}
    (hP : ∀ i j, V ^ i * W ^ j ≤ P (i + j)) (n : ℕ) : (V ⊔ W) ^ n ≤ P n := by
  have hW : ∀ i, W * V ^ i ≤ V ^ i * W := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      calc W * V ^ (i + 1) = W * V ^ i * V := by rw [pow_succ, mul_assoc]
        _ ≤ V ^ i * W * V := mul_le_mul' ih le_rfl
        _ ≤ V ^ i * (V * W) := (mul_assoc _ _ _).le.trans (mul_le_mul' le_rfl h)
        _ = V ^ (i + 1) * W := by rw [pow_succ, mul_assoc]
  have key : ∀ n i j, (V ⊔ W) ^ n * (V ^ i * W ^ j) ≤ P (n + (i + j)) := by
    intro n
    induction n with
    | zero => exact fun i j => by simpa using hP i j
    | succ n ih =>
      intro i j
      rw [pow_succ, mul_assoc, Submodule.sup_mul, Submodule.mul_sup]
      refine sup_le ?_ ?_
      · rw [← mul_assoc V, ← pow_succ']
        exact (ih (i + 1) j).trans_eq (congrArg P (by omega))
      · rw [← mul_assoc W]
        refine (mul_le_mul' le_rfl (mul_le_mul' (hW i) le_rfl)).trans ?_
        rw [mul_assoc, ← pow_succ']
        exact (ih i (j + 1)).trans_eq (congrArg P (by omega))
  simpa using key n 0 0

section List

variable {β : Type*} {ι : β → Type*} [∀ b, Fintype (ι b)]

/-- The product over a list of blocks of their sorted monomials. -/
def blockMonomial (x : ∀ b, ι b → A) (l : List β) (m : ∀ b, ι b → ℕ) : A :=
  (l.map fun b => ((sortedWord (m b)).map (x b)).prod).prod

variable (k) in
/-- The span of the products of sorted monomials of degree at most `n`. -/
def blockDegree (x : ∀ b, ι b → A) (l : List β) (n : ℕ) : Submodule k A :=
  Submodule.span k {a | ∃ m : ∀ b, ι b → ℕ,
    (l.map fun b => ∑ u, m b u).sum ≤ n ∧ blockMonomial x l m = a}

/-- **Words in a list of blocks**, each later one moving linearly past each earlier one: those of
length at most `n` are combinations of products of sorted monomials of degree at most `n`. -/
theorem pow_le_blockMonomial {x : ∀ b, ι b → A} {g : ∀ b, ι b → ℕ}
    (hex : ∀ b u v, ∃ c : k,
      x b u * x b v - c • (x b v * x b u) ∈ higher k (x b) (g b) 2 (g b u + g b v))
    (l : List β) (hl : l.Nodup)
    (hcross : l.Pairwise fun b c => ∀ v u, x c v * x b u ∈
      Submodule.span k (insert 1 (Set.range (x b))) * Submodule.span k (insert 1 (Set.range (x c))))
    (n : ℕ) :
    Submodule.span k (insert 1 (⋃ b ∈ l, Set.range (x b))) ^ n ≤ blockDegree k x l n := by
  classical
  induction l generalizing n with
  | nil =>
    have h1 : Submodule.span k (insert (1 : A) (⋃ b ∈ ([] : List β), Set.range (x b))) = 1 := by
      simp [Submodule.one_eq_span]
    rw [h1, one_pow, Submodule.one_eq_span]
    exact Submodule.span_mono (Set.singleton_subset_iff.2 ⟨fun _ _ => 0, by simp, by
      simp [blockMonomial]⟩)
  | cons b l ih =>
    obtain ⟨hb, hl⟩ := List.nodup_cons.1 hl
    obtain ⟨hbl, hcross⟩ := List.pairwise_cons.1 hcross
    set V := Submodule.span k (insert 1 (Set.range (x b)))
    set W := Submodule.span k (insert 1 (⋃ c ∈ l, Set.range (x c)))
    have hVW : Submodule.span k (insert 1 (⋃ c ∈ b :: l, Set.range (x c))) = V ⊔ W := by
      rw [← Submodule.span_union]
      congr 1
      ext a
      simp
      tauto
    rw [hVW]
    refine sup_pow_le (P := blockDegree k x (b :: l)) ?_ (fun i j => ?_) n
    · have h1V : (1 : A) ∈ V := Submodule.subset_span (Set.mem_insert _ _)
      have h1W : (1 : A) ∈ W := Submodule.subset_span (Set.mem_insert _ _)
      rw [show W * V = _ from Submodule.span_mul_span k _ _, Submodule.span_le]
      rintro _ ⟨w, hw, v, hv, rfl⟩
      rcases hw with rfl | hw
      · simpa using Submodule.mul_mem_mul (Submodule.subset_span hv : v ∈ V) h1W
      rcases hv with rfl | ⟨u, rfl⟩
      · simpa using Submodule.mul_mem_mul h1V
          (Submodule.subset_span (Set.mem_insert_of_mem _ hw) : w ∈ W)
      obtain ⟨c, hc, v, rfl⟩ := Set.mem_iUnion₂.1 hw
      exact mul_le_mul' le_rfl (Submodule.span_mono (Set.insert_subset_insert
        (Set.subset_biUnion_of_mem (u := fun c => Set.range (x c)) hc))) (hbl c hc v u)
    · refine (mul_le_mul' (pow_le_sortedDegree (hex b) i) (ih hl hcross j)).trans ?_
      rw [sortedDegree, blockDegree, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨e, he, rfl⟩, _, ⟨m, hm, rfl⟩, rfl⟩
      have hm' : ∀ c ∈ l, Function.update m b e c = m c := fun c hc =>
        Function.update_of_ne (fun h : c = b => hb (h ▸ hc)) _ _
      refine Submodule.subset_span ⟨Function.update m b e, ?_, ?_⟩
      · rw [List.map_cons, List.sum_cons, Function.update_self,
          List.map_congr_left fun c hc => by rw [hm' c hc]]
        exact add_le_add he hm
      · rw [blockMonomial, List.map_cons, List.prod_cons, Function.update_self]
        exact congrArg (_ * ·) (congrArg List.prod (List.map_congr_left fun c hc => by
          rw [hm' c hc]))

end List

end FurtherTheory.QuiverAzumaya

end
