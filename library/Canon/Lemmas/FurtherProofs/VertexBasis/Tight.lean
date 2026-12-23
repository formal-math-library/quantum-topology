/-
Vertex bases for the families with a breakable tight vector.
-/
import Canon.Lemmas.Greene.BergeList.TightFamilies
import Canon.Lemmas.Greene.Tight.Bridge
import Canon.Lemmas.Greene.VertexBasis.TightVectors
import Canon.Lemmas.FurtherProofs.VertexBasis.Basis

/-!
# The families with a breakable tight vector

A changemaker lattice that is linear and whose standard basis has the shape of one of
Propositions 8.6-8.8 has a vertex basis with parameters on the Berge list, of type III, IV or V.  A
family is given by the standard vectors; the last vector of norm at least three may be absent, and
then the tail is empty.

## Main statements

* `FurtherProofs.VertexBasis.hasBergeBasis_of_isBreakableShape₁`, `₂`, `₃`.
-/

namespace FurtherProofs.VertexBasis

open Finset Greene Greene.Gappy Greene.Tight Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

/-- **Proposition 8.6(1): a Berge basis**, with `m = a + 4`. -/
theorem hasBergeBasis_of_tight_first_fst (h : IsChangemaker σ) {a b : ℕ} (hn : n = a + 3 + b)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1) (e2 : stdVec σ 2 = seg 0 2 - unit 2)
    (e3 : stdVec σ 3 = unit 0 + seg 2 3 - unit 3)
    (hstep : ∀ i, 4 ≤ i → i ≤ n → i ≠ a + 4 → stdVec σ i = stepVec i)
    (em : 0 < b → stdVec σ (a + 4) = seg 2 (a + 4) - unit (a + 4)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + 3 + b + 1) → ℤ) :=
    (unit 0 + seg 2 3 - unit 3) :: (stepRun 4 a ++ (unit 0 - unit 1 - unit 2 + unit (a + 3)) ::
      ((seg 0 2 - unit 2) :: tailList (seg 2 (a + 4) - unit (a + 4)) (a + 4) b).map (-·))
  let d : List (ℤ × ℤ) := (3, 1) :: (List.replicate a (2, 0) ++
    (4, 1) :: (3, -1) :: (tailTwos ((a : ℤ) + 3) b).map fun y => (y, (0 : ℤ)))
  obtain ⟨hl, h1'⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 1 - unit 1 ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases b with
    | zero => exact ⟨isVertexChain a a a (by rfl), mem_span_of_sum a a a [1, 1, 1] (by rfl)⟩
    | succ b => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h3, hrun, -, h2m, hx, htl⟩ := hg
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ (4 ≤ j ∧ j < a + 4) ∨ j = a + 4 ∨ a + 4 < j by omega)
      with rfl | rfl | rfl | hj | rfl | hj
    · exact e1 ▸ h1'
    · exact e2 ▸ h2m
    · exact e3 ▸ h3
    · exact hstep j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hstep j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_first_fst a b using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      ring

/-- **Proposition 8.6(2): a Berge basis**, with `m = a + 5`. -/
theorem hasBergeBasis_of_tight_first_snd (h : IsChangemaker σ) {a b : ℕ} (hn : n = a + 4 + b)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1) (e2 : stdVec σ 2 = seg 0 2 - unit 2)
    (e3 : stdVec σ 3 = unit 0 + seg 2 3 - unit 3) (e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4)
    (hstep : ∀ i, 5 ≤ i → i ≤ n → i ≠ a + 5 → stdVec σ i = stepVec i)
    (em : 0 < b → stdVec σ (a + 5) = seg 2 (a + 5) - unit (a + 5)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + 4 + b + 1) → ℤ) :=
    (unit 0 + seg 2 3 - unit 3) :: (unit (a + 4) - unit 1 - unit 2) :: ((stepRun 5 a).reverse ++
      (unit 0 + seg 3 4 - unit 4) ::
        ((seg 0 2 - unit 2) :: tailList (seg 2 (a + 5) - unit (a + 5)) (a + 5) b).map (-·))
  let d : List (ℤ × ℤ) := (3, 1) :: (3, 0) :: (List.replicate a (2, 0) ++
    (3, 1) :: (3, -1) :: (tailTwos ((a : ℤ) + 4) b).map fun y => (y, (0 : ℤ)))
  obtain ⟨hl, h1'⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 1 - unit 1 ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases b with
    | zero => exact ⟨isVertexChain a a a (by rfl), mem_span_of_sum a a a [1, 1, 1, 1] (by rfl)⟩
    | succ b => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [1, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      List.mem_reverse, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h3, -, hrun, h4, h2', hx, htl⟩ := hg
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ (5 ≤ j ∧ j < a + 5) ∨ j = a + 5 ∨ a + 5 < j by
      omega) with rfl | rfl | rfl | rfl | hj | rfl | hj
    · exact e1 ▸ h1'
    · exact e2 ▸ h2'
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hstep j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hstep j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_first_snd a b using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      ring

/-- **Proposition 8.7(1): a Berge basis**, with `m = a + 5`. -/
theorem hasBergeBasis_of_tight_second_fst (h : IsChangemaker σ) {a b : ℕ} (hn : n = a + 4 + b)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1) (e2 : stdVec σ 2 = stepVec 2)
    (e3 : stdVec σ 3 = unit 0 + seg 2 3 - unit 3) (e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4)
    (hhigh : ∀ i, 5 ≤ i → i ≤ n → i ≠ a + 5 → stdVec σ i = stepVec i)
    (em : 0 < b → stdVec σ (a + 5) = seg 2 (a + 5) - unit (a + 5)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + 4 + b + 1) → ℤ) :=
    (unit 0 + seg 3 4 - unit 4) :: (stepRun 5 a ++ (unit (a + 4) - unit 1 - unit 2) ::
      (unit 0 + seg 2 3 - unit 3) :: stepVec 2 ::
        tailList (seg 2 (a + 5) - unit (a + 5)) (a + 5) b)
  let d : List (ℤ × ℤ) := (3, 1) :: (List.replicate a (2, 0) ++
    (3, 0) :: (3, 1) :: (2, 0) :: (tailTwos ((a : ℤ) + 4) b).map fun y => (y, (0 : ℤ)))
  obtain ⟨hl, h1'⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 1 - unit 1 ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases b with
    | zero => exact ⟨isVertexChain a a a (by rfl), mem_span_of_sum a a a [1, 1, 1, 1] (by rfl)⟩
    | succ b => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [1, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_tailList] at hg
    obtain ⟨h4, hrun, -, h3, h2', hx, htl⟩ := hg
    rcases (show j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ (5 ≤ j ∧ j < a + 5) ∨ j = a + 5 ∨ a + 5 < j by
      omega) with rfl | rfl | rfl | rfl | hj | rfl | hj
    · exact e1 ▸ h1'
    · exact e2 ▸ h2'
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_second_fst a b using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]

/-- **Proposition 8.7(2): a Berge basis**, with `s = a + 2` and `m = s + b + 2`. -/
theorem hasBergeBasis_of_tight_second_snd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 3 + c)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1)
    (hlow : ∀ i, 2 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (es : stdVec σ (a + 2) = seg 1 (a + 2) - unit (a + 2))
    (et : stdVec σ (a + 3) = unit 0 + seg (a + 2) (a + 3) - unit (a + 3))
    (hhigh : ∀ i, a + 4 ≤ i → i ≤ n → i ≠ a + b + 4 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 4) = seg (a + 2) (a + b + 4) - unit (a + b + 4)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + b + 3 + c + 1) → ℤ) :=
    (stepRun 2 a).reverse ++ (unit 0 - unit 1 - unit (a + 2) + unit (a + b + 3)) ::
      ((stepRun (a + 4) b).reverse ++ (unit 0 + seg (a + 2) (a + 3) - unit (a + 3)) ::
        (seg 1 (a + 2) - unit (a + 2)) ::
          tailList (seg (a + 2) (a + b + 4) - unit (a + b + 4)) (a + b + 4) c)
  let d : List (ℤ × ℤ) := List.replicate a (2, 0) ++ (4, 1) :: (List.replicate b (2, 0) ++
    (3, 1) :: ((a : ℤ) + 2, 0) :: (tailTwos ((b : ℤ) + 3) c).map fun y => (y, (0 : ℤ)))
  obtain ⟨hl, h1'⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 1 - unit 1 ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases c with
    | zero => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [0, 1, 1, 1] (by rfl)⟩
    | succ c => exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [0, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.mem_reverse,
      forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨hlo, -, hrun, ht, hs, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨
      (a + 4 ≤ j ∧ j < a + b + 4) ∨ j = a + b + 4 ∨ a + b + 4 < j by omega) with
      rfl | hj | rfl | rfl | hj | rfl | hj
    · exact e1 ▸ h1'
    · exact hlow j hj.1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact es ▸ hs
    · exact et ▸ ht
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_second_snd a b c using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]

/-- **Proposition 8.7(3): a Berge basis**, with `s = a + 2` and `m = s + b + 2`. -/
theorem hasBergeBasis_of_tight_second_thd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 3 + c)
    (e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1)
    (hlow : ∀ i, 2 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (es : stdVec σ (a + 2) = seg 1 (a + 2) - unit (a + 2))
    (et : stdVec σ (a + 3) = unit 0 + seg (a + 2) (a + 3) - unit (a + 3))
    (hhigh : ∀ i, a + 4 ≤ i → i ≤ n → i ≠ a + b + 4 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 4) = seg (a + 1) (a + b + 4) - unit (a + b + 4)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + b + 3 + c + 1) → ℤ) :=
    (seg 1 (a + 2) - unit (a + 2)) :: (unit 0 + seg (a + 2) (a + 3) - unit (a + 3)) ::
      (stepRun (a + 4) b ++ (unit 0 - unit 1 - unit (a + 2) + unit (a + b + 3)) ::
        (stepRun 2 a ++ tailList (seg (a + 1) (a + b + 4) - unit (a + b + 4)) (a + b + 4) c))
  let d : List (ℤ × ℤ) := ((a : ℤ) + 2, 0) :: (3, 1) :: (List.replicate b (2, 0) ++ (4, 1) ::
    (List.replicate a (2, 0) ++ (tailTwos ((b : ℤ) + 4) c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, h1'⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 1 - unit 1 ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases c with
    | zero => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [0, 1, 1, 1] (by rfl)⟩
    | succ c => exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [0, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_tailList] at hg
    obtain ⟨hs, ht, hrun, -, hlo, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨
      (a + 4 ≤ j ∧ j < a + b + 4) ∨ j = a + b + 4 ∨ a + b + 4 < j by omega) with
      rfl | hj | rfl | rfl | hj | rfl | hj
    · exact e1 ▸ h1'
    · exact hlow j hj.1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact es ▸ hs
    · exact et ▸ ht
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_second_thd a b c using 2
    · simp [d, Function.comp_def]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]

/-- **Proposition 8.8(1): a Berge basis**, with `t = a + 2` and `m = t + b + 4`. -/
theorem hasBergeBasis_of_tight_third_fst (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 5 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = stepVec (a + 3))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (e5 : stdVec σ (a + 5) = unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5))
    (hhigh : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 6) = seg (a + 3) (a + b + 6) - unit (a + b + 6)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    stepVec 1 :: (stepRun 2 a ++ (unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5)) ::
      (stepRun (a + 6) b ++ (unit (a + b + 5) - unit (a + 2) - unit (a + 3)) ::
        (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) :: stepVec (a + 3) ::
          tailList (seg (a + 3) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c))
  let d : List (ℤ × ℤ) := (2, 1) :: (List.replicate a (2, 0) ++ (3, 0) ::
    (List.replicate b (2, 0) ++ (3, 0) :: ((a : ℤ) + 4, 1) :: (2, 0) ::
      (tailTwos ((b : ℤ) + 4) c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, ht⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 (a + 2) - unit (a + 2) ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases c with
    | zero =>
      exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [1, 1, 1, 1, 1, 1] (by rfl)⟩
    | succ c =>
      exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [1, 1, 1, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inl ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, forall_mem_stepRun,
      forall_mem_tailList] at hg
    obtain ⟨h1', hlo, h5, hrun, -, h4, h3, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 ∨
      (a + 6 ≤ j ∧ j < a + b + 6) ∨ j = a + b + 6 ∨ a + b + 6 < j by omega) with
      rfl | hj | rfl | rfl | rfl | rfl | hj | rfl | hj
    · exact hlow 1 le_rfl (by omega) ▸ h1'
    · exact hlow j h1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact et ▸ ht
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact e5 ▸ h5
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_third_fst a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ]

/-- **Proposition 8.8(2): a Berge basis**, with `t = a + 2` and `m = t + b + 4`. -/
theorem hasBergeBasis_of_tight_third_snd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 5 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = seg (a + 1) (a + 3) - unit (a + 3))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (e5 : stdVec σ (a + 5) = unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5))
    (hhigh : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 6) = seg (a + 3) (a + b + 6) - unit (a + b + 6)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + b + 5 + c + 1) → ℤ) :=
    (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) ::
      (unit (a + b + 5) - unit (a + 2) - unit (a + 3)) ::
        ((stepRun (a + 6) b).reverse ++ (unit 0 + unit (a + 4) - unit (a + 5)) ::
          (stepVec 1 :: (stepRun 2 a ++ (seg (a + 1) (a + 3) - unit (a + 3)) ::
            tailList (seg (a + 3) (a + b + 6) - unit (a + b + 6)) (a + b + 6) c)).map (-·))
  let d : List (ℤ × ℤ) := ((a : ℤ) + 4, 1) :: (3, 0) :: (List.replicate b (2, 0) ++ (3, 1) ::
    (2, -1) :: (List.replicate a (2, 0) ++ (3, 0) ::
      (tailTwos ((b : ℤ) + 4) c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, ht, h5⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 (a + 2) - unit (a + 2) ∈ Submodule.span ℤ {x | x ∈ l} ∧
      unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5) ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases c with
    | zero =>
      exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [1, 1, 1, 1] (by rfl),
        mem_span_of_sum a b b [0, 0, 0, 1, 1, 1] (by rfl)⟩
    | succ c =>
      exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [1, 1, 1, 1] (by rfl),
        mem_span_of_sum a b c [0, 0, 0, 1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      List.mem_reverse, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h4, -, hrun, -, h1', hlo, h3, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨ j = a + 5 ∨
      (a + 6 ≤ j ∧ j < a + b + 6) ∨ j = a + b + 6 ∨ a + b + 6 < j by omega) with
      rfl | hj | rfl | rfl | rfl | rfl | hj | rfl | hj
    · exact hlow 1 le_rfl (by omega) ▸ h1'
    · exact hlow j h1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact et ▸ ht
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact e5 ▸ h5
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_third_snd a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      ring

/-- **Proposition 8.8(3): a Berge basis**, with `t = a + 2` and `m = t + b + 3`. -/
theorem hasBergeBasis_of_tight_third_thd (h : IsChangemaker σ) {a b c : ℕ} (hn : n = a + b + 4 + c)
    (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = stepVec (a + 3))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (hhigh : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 5) = seg (a + 3) (a + b + 5) - unit (a + b + 5)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + b + 4 + c + 1) → ℤ) :=
    (stepRun 2 a).reverse ++ stepVec 1 :: ((unit 0 - unit (a + 2) - unit (a + 3) +
      unit (a + b + 4)) :: ((stepRun (a + 5) b).reverse ++
        (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) :: stepVec (a + 3) ::
          tailList (seg (a + 3) (a + b + 5) - unit (a + b + 5)) (a + b + 5) c)).map (-·)
  let d : List (ℤ × ℤ) := List.replicate a (2, 0) ++ (2, 1) :: (4, -1) ::
    (List.replicate b (2, 0) ++ ((a : ℤ) + 4, -1) :: (2, 0) ::
      (tailTwos ((b : ℤ) + 3) c).map fun y => (y, (0 : ℤ)))
  obtain ⟨hl, ht⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 (a + 2) - unit (a + 2) ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases c with
    | zero =>
      exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [0, 0, -1, -1, -1] (by rfl)⟩
    | succ c =>
      exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [0, 0, -1, -1, -1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      List.mem_reverse, forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨hlo, h1', -, hrun, h4, h3, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨
      (a + 5 ≤ j ∧ j < a + b + 5) ∨ j = a + b + 5 ∨ a + b + 5 < j by omega) with
      rfl | hj | rfl | rfl | rfl | hj | rfl | hj
    · exact hlow 1 le_rfl (by omega) ▸ h1'
    · exact hlow j h1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact et ▸ ht
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_third_thd a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ', List.append_assoc]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero, List.replicate_succ',
        List.append_assoc]
      ring

/-- **Proposition 8.8(4): a Berge basis**, with `t = a + 2` and `m = t + b + 3`. -/
theorem hasBergeBasis_of_tight_third_fourth (h : IsChangemaker σ) {a b c : ℕ}
    (hn : n = a + b + 4 + c) (hlow : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i)
    (et : stdVec σ (a + 2) = unit 0 + seg 0 (a + 2) - unit (a + 2))
    (e3 : stdVec σ (a + 3) = seg (a + 1) (a + 3) - unit (a + 3))
    (e4 : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4))
    (hhigh : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stdVec σ i = stepVec i)
    (em : 0 < c → stdVec σ (a + b + 5) = seg (a + 3) (a + b + 5) - unit (a + b + 5)) :
    HasBergeBasis σ := by
  subst hn
  let l : List (Fin (a + b + 4 + c + 1) → ℤ) :=
    (unit (a + 3) + seg 0 (a + 2) - unit (a + 4)) :: (stepRun (a + 5) b ++
      (unit 0 - unit (a + 2) - unit (a + 3) + unit (a + b + 4)) ::
        (stepVec 1 :: (stepRun 2 a ++ (seg (a + 1) (a + 3) - unit (a + 3)) ::
          tailList (seg (a + 3) (a + b + 5) - unit (a + b + 5)) (a + b + 5) c)).map (-·))
  let d : List (ℤ × ℤ) := ((a : ℤ) + 4, 1) :: (List.replicate b (2, 0) ++ (4, 1) :: (2, -1) ::
    (List.replicate a (2, 0) ++ (3, 0) :: (tailTwos ((b : ℤ) + 3) c).map fun y => (y, (0 : ℤ))))
  obtain ⟨hl, ht⟩ : IsVertexChain l d ∧
      unit 0 + seg 0 (a + 2) - unit (a + 2) ∈ Submodule.span ℤ {x | x ∈ l} := by
    cases c with
    | zero => exact ⟨isVertexChain a b b (by rfl), mem_span_of_sum a b b [1, 1, 1] (by rfl)⟩
    | succ c => exact ⟨isVertexChain a b c (by rfl), mem_span_of_sum a b c [1, 1, 1] (by rfl)⟩
  refine hl.hasBergeBasis h (fun j h1 h2 => ?_) (Or.inr ?_)
  · have hg : ∀ z ∈ l, z ∈ Submodule.span ℤ {z | z ∈ l} := fun z hz => Submodule.subset_span hz
    simp only [l, List.forall_mem_cons, List.forall_mem_append, List.forall_mem_map, neg_mem_iff,
      forall_mem_stepRun, forall_mem_tailList] at hg
    obtain ⟨h4, hrun, -, h1', hlo, h3, hx, htl⟩ := hg
    rcases (show j = 1 ∨ (2 ≤ j ∧ j ≤ a + 1) ∨ j = a + 2 ∨ j = a + 3 ∨ j = a + 4 ∨
      (a + 5 ≤ j ∧ j < a + b + 5) ∨ j = a + b + 5 ∨ a + b + 5 < j by omega) with
      rfl | hj | rfl | rfl | rfl | hj | rfl | hj
    · exact hlow 1 le_rfl (by omega) ▸ h1'
    · exact hlow j h1 hj.2 ▸ hlo j hj.1 (by omega)
    · exact et ▸ ht
    · exact e3 ▸ h3
    · exact e4 ▸ h4
    · exact hhigh j hj.1 h2 (by omega) ▸ hrun j hj.1 (by omega)
    · exact (em (by omega)) ▸ hx (by omega)
    · exact hhigh j (by omega) h2 (by omega) ▸ htl j hj (by omega)
  · convert isBergeParameter_tight_third_fourth a b c using 2
    · simp [d, Function.comp_def, List.replicate_succ]
    · simp [d, weightSum_append, weightSum_cons, weightSum_eq_zero]
      ring

variable {T : Idx n}

/-- The index of norm at least three in a tail, taken beyond `n` if there is none. -/
theorem exists_index_of_hasTail {supp : ℕ → Finset ℕ} {k g : ℕ} (hT : HasTail supp n k g)
    (hg : g ≤ n) :
    ∃ m, g < m ∧ m ≤ n + 1 ∧ (∀ i, g < i → i ≤ n → i ≠ m → supp i = {i - 1}) ∧
      (m ≤ n → supp m = Ico k m) := by
  obtain ⟨m, hm⟩ := hT
  by_cases hc : g < m ∧ m ≤ n ∧ supp m = Ico k m
  · exact ⟨m, hc.1, by omega, fun i h1 h2 hne => (hm i h1 h2).resolve_right fun e => hne e.1,
      fun _ => hc.2.2⟩
  · refine ⟨n + 1, by omega, le_rfl, fun i h1 h2 _ => (hm i h1 h2).resolve_right ?_,
      fun e => absurd e (by omega)⟩
    rintro ⟨rfl, e⟩
    exact hc ⟨h1, h2, e⟩

variable (M : LinearModel σ) (h : IsChangemaker σ) (hT : IsTightAt σ T)
include M h hT

/-- Another standard vector whose support is an interval. -/
theorem stdVec_Ico {j a : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j)
    (hs : supports σ j = Ico a j) : stdVec σ j = seg a j - unit j :=
  stdVec_eq_of_supports hj.2.1 (not_isTightAt_idx M h hT hj).2 hs

/-- Another standard vector whose support has one index. -/
theorem stdVec_singleton {j : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j)
    (hs : supports σ j = {j - 1}) : stdVec σ j = stepVec j := by
  have h1 := hj.1
  rw [stdVec_Ico M h hT hj (a := j - 1) (hs.trans (by ext x; simp; omega)), stepVec,
    ← seg_self_succ (j - 1), Nat.sub_add_cancel h1]

/-- Another standard vector whose support is an index and the preceding one. -/
theorem stdVec_pair {j c : ℕ} (hj : Other ((T : Fin (n + 1)) : ℕ) n j) (hc : c + 1 < j)
    (hs : supports σ j = {c, j - 1}) : stdVec σ j = unit c + seg (j - 1) j - unit j :=
  stdVec_eq_of_supports_insert hj.2.1 (Or.inl (by omega)) (not_isTightAt_idx M h hT hj).2
    (hs.trans (by ext x; simp; omega))

/-- **Proposition 8.6: a Berge basis.** -/
theorem hasBergeBasis_of_isBreakableShape₁
    (hS : IsBreakableShape₁ (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  obtain ⟨ht, hn, h2, h3, hcase⟩ := hS
  have hoth : ∀ j, 2 ≤ j → j ≤ n → Other ((T : Fin (n + 1)) : ℕ) n j := fun j h1 h2 =>
    ⟨by omega, h2, by omega⟩
  have e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1 := by
    have := stdVec_tight hT
    rwa [ht] at this
  have e2 : stdVec σ 2 = seg 0 2 - unit 2 :=
    stdVec_Ico M h hT (hoth 2 le_rfl (by omega)) (h2.trans (by ext x; simp; omega))
  have e3 : stdVec σ 3 = unit 0 + seg 2 3 - unit 3 :=
    stdVec_pair M h hT (hoth 3 (by omega) hn) (by omega) h3
  rcases hcase with htail | ⟨hn4, h4, htail⟩
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail hn
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 4 := ⟨m - 4, by omega⟩
    exact hasBergeBasis_of_tight_first_fst h (a := a) (b := n - (a + 3)) (by omega) e1 e2 e3
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hb => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))
  · have e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4 :=
      stdVec_pair M h hT (hoth 4 (by omega) hn4) (by omega) h4
    obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail hn4
    obtain ⟨a, rfl⟩ : ∃ a, m = a + 5 := ⟨m - 5, by omega⟩
    exact hasBergeBasis_of_tight_first_snd h (a := a) (b := n - (a + 4)) (by omega) e1 e2 e3 e4
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hb => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))

/-- **Proposition 8.7: a Berge basis.** -/
theorem hasBergeBasis_of_isBreakableShape₂
    (hS : IsBreakableShape₂ (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  obtain ⟨s, ht, hs, hsn, hlow, hes, het, hcase⟩ := hS
  have hoth : ∀ j, 2 ≤ j → j ≤ n → Other ((T : Fin (n + 1)) : ℕ) n j := fun j h1 h2 =>
    ⟨by omega, h2, by omega⟩
  have e1 : stdVec σ 1 = unit 0 + seg 0 1 - unit 1 := by
    have := stdVec_tight hT
    rwa [ht] at this
  obtain ⟨a, rfl⟩ : ∃ a, s = a + 2 := ⟨s - 2, by omega⟩
  have hs' : stdVec σ (a + 2) = seg 1 (a + 2) - unit (a + 2) :=
    stdVec_Ico M h hT (hoth _ hs (by omega)) hes
  have ht' : stdVec σ (a + 3) = unit 0 + seg (a + 2) (a + 3) - unit (a + 3) :=
    stdVec_pair M h hT (hoth _ (by omega) hsn) (by omega) het
  have hlow' : ∀ i, 2 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    stdVec_singleton M h hT (hoth i h1 (by omega)) (hlow i h1 (by omega))
  rcases hcase with htail | htail | ⟨ha, hn4, h4, htail⟩
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail hsn
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 4 := ⟨m - (a + 4), by omega⟩
    exact hasBergeBasis_of_tight_second_snd h (a := a) (b := b) (c := n - (a + b + 3)) (by omega)
      e1 hlow' hs' ht'
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hc => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail hsn
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 4 := ⟨m - (a + 4), by omega⟩
    exact hasBergeBasis_of_tight_second_thd h (a := a) (b := b) (c := n - (a + b + 3)) (by omega)
      e1 hlow' hs' ht'
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hc => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))
  · obtain rfl : a = 0 := by omega
    have e2 : stdVec σ 2 = stepVec 2 :=
      stdVec_singleton M h hT (hoth 2 le_rfl (by omega)) (hes.trans (by ext x; simp))
    have e4 : stdVec σ 4 = unit 0 + seg 3 4 - unit 4 :=
      stdVec_pair M h hT (hoth 4 (by omega) hn4) (by omega) h4
    obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail hn4
    obtain ⟨b, rfl⟩ : ∃ b, m = b + 5 := ⟨m - 5, by omega⟩
    exact hasBergeBasis_of_tight_second_fst h (a := b) (b := n - (b + 4)) (by omega) e1 e2 ht' e4
      (fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2)
        (hsmall i (by omega) h2 h3))
      fun hc => stdVec_Ico M h hT (hoth _ (by omega) (by omega)) (hheavy (by omega))

/-- **Proposition 8.8: a Berge basis.** -/
theorem hasBergeBasis_of_isBreakableShape₃
    (hS : IsBreakableShape₃ (supports σ) ((T : Fin (n + 1)) : ℕ) n) : HasBergeBasis σ := by
  obtain ⟨ht, htn, hlow, hfst, hsnd, hcase⟩ := hS
  have hTv := stdVec_tight hT
  obtain ⟨a, hat⟩ : ∃ a, ((T : Fin (n + 1)) : ℕ) = a + 2 :=
    ⟨((T : Fin (n + 1)) : ℕ) - 2, by omega⟩
  rw [hat] at ht htn hlow hfst hsnd hcase hTv
  simp only [Nat.add_assoc, Nat.reduceAdd] at htn hfst hsnd hcase
  have hoth : ∀ j, 1 ≤ j → j ≤ n → j ≠ a + 2 → Other ((T : Fin (n + 1)) : ℕ) n j :=
    fun j h1 h2 h3 => ⟨h1, h2, by omega⟩
  have hlow' : ∀ i, 1 ≤ i → i ≤ a + 1 → stdVec σ i = stepVec i := fun i h1 h2 =>
    stdVec_singleton M h hT (hoth i h1 (by omega) (by omega)) (hlow i h1 (by omega))
  have h4' : stdVec σ (a + 4) = unit (a + 3) + seg 0 (a + 2) - unit (a + 4) :=
    stdVec_eq_of_supports_insert htn (Or.inr (by omega))
      (not_isTightAt_idx M h hT (hoth _ (by omega) htn (by omega))).2
      (hsnd.trans (by rw [range_eq_Ico]))
  have hoth3 : Other ((T : Fin (n + 1)) : ℕ) n (a + 3) := hoth _ (by omega) (by omega) (by omega)
  rcases hcase with htail | ⟨hn5, h5, htail⟩
  · obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail htn
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 5 := ⟨m - (a + 5), by omega⟩
    have hhigh : ∀ i, a + 5 ≤ i → i ≤ n → i ≠ a + b + 5 → stdVec σ i = stepVec i :=
      fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2 (by omega))
        (hsmall i (by omega) h2 h3)
    have hem : 0 < n - (a + b + 4) →
        stdVec σ (a + b + 5) = seg (a + 3) (a + b + 5) - unit (a + b + 5) := fun hc =>
      stdVec_Ico M h hT (hoth _ (by omega) (by omega) (by omega)) (hheavy (by omega))
    rcases hfst with e | e
    · exact hasBergeBasis_of_tight_third_thd h (by omega) hlow' hTv
        (stdVec_singleton M h hT hoth3 e) h4' hhigh hem
    · exact hasBergeBasis_of_tight_third_fourth h (by omega) hlow' hTv
        (stdVec_Ico M h hT hoth3 (e.trans (by ext x; simp; omega))) h4' hhigh hem
  · have h5' : stdVec σ (a + 5) = unit (a + 1) + seg (a + 4) (a + 5) - unit (a + 5) :=
      stdVec_pair M h hT (hoth _ (by omega) hn5 (by omega)) (by omega) h5
    obtain ⟨m, hm, hmn, hsmall, hheavy⟩ := exists_index_of_hasTail htail hn5
    obtain ⟨b, rfl⟩ : ∃ b, m = a + b + 6 := ⟨m - (a + 6), by omega⟩
    have hhigh : ∀ i, a + 6 ≤ i → i ≤ n → i ≠ a + b + 6 → stdVec σ i = stepVec i :=
      fun i h1 h2 h3 => stdVec_singleton M h hT (hoth i (by omega) h2 (by omega))
        (hsmall i (by omega) h2 h3)
    have hem : 0 < n - (a + b + 5) →
        stdVec σ (a + b + 6) = seg (a + 3) (a + b + 6) - unit (a + b + 6) := fun hc =>
      stdVec_Ico M h hT (hoth _ (by omega) (by omega) (by omega)) (hheavy (by omega))
    rcases hfst with e | e
    · exact hasBergeBasis_of_tight_third_fst h (by omega) hlow' hTv
        (stdVec_singleton M h hT hoth3 e) h4' h5' hhigh hem
    · exact hasBergeBasis_of_tight_third_snd h (by omega) hlow' hTv
        (stdVec_Ico M h hT hoth3 (e.trans (by ext x; simp; omega))) h4' h5' hhigh hem

end FurtherProofs.VertexBasis
