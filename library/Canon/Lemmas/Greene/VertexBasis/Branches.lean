/-
A Berge basis from a start and its expansions.
-/
import Canon.Lemmas.Greene.VertexBasis.Augmented
import Canon.Lemmas.Greene.VertexBasis.Standard

/-!
# A Berge basis from a start and its expansions

An augmented pair of branches whose fixed ends form a chain across, followed by expansions, gives
a Berge basis when the strings it leads to have parameters on the list.

## Main statements

* `Greene.IsAugmented.hasBergeBasis`.
-/

namespace Greene

open Matrix

variable {n : ℕ} {σ : Fin (n + 1) → ℤ} {low : ℕ → ℕ}

/-- Reversing keeps the entries of the norms. -/
theorem forall_mem_norms_reverse {l : List (Fin (n + 1) → ℤ)} {p : ℤ → Prop} :
    (∀ a ∈ norms l.reverse, p a) ↔ ∀ a ∈ norms l, p a := by
  simp

namespace IsAugmented

variable {N k : ℕ} {ε δ : ℤ} {P Q E F : List (Fin (n + 1) → ℤ)} {α β : List ℤ}

/-- **A Berge basis from a start and its expansions.** -/
theorem hasBergeBasis (hA : IsAugmented N k ε δ P Q E F α β) (h : IsChangemaker σ)
    (hbig : JustRight.Big low (k + 1)) (hrun : ∀ i, k + 1 < i → i ≤ N → low i + 1 = i)
    (hexp : ∀ j, N < j → j ≤ n → JustRight.IsExpansion low j)
    (hvec : ∀ j, N < j → j ≤ n → stdVec σ j = seg (low j) j - unit j)
    (hE : E ≠ []) (hF : F ≠ []) (hEF : IsChainList (E ++ F.reverse))
    (hmem : ∀ x ∈ P ++ Q ++ (E ++ F),
      x ∈ Submodule.span ℤ {y | ∃ j, 1 ≤ j ∧ j ≤ n ∧ y = stdVec σ j})
    (hspan : ∀ j, 1 ≤ j → j ≤ N →
      stdVec σ j ∈ Submodule.span ℤ {x | x ∈ P ++ Q ++ (E ++ F)})
    (hk : ∀ k' ε' δ' P' Q' E' F' α' β', IsAugmented n k' ε' δ' P' Q' E' F' α' β' →
      ((E' = E ∧ F' = F ∧ α' = α ∧ β' = β) ∨ (E' = F ∧ F' = E ∧ α' = β ∧ β' = α)) →
      (∀ a ∈ norms (P' ++ E' ++ (Q' ++ F').reverse), 2 ≤ a) ∧
        ∃ ys, (ys = P' ++ E' ++ (Q' ++ F').reverse ∨
            ys = (P' ++ E' ++ (Q' ++ F').reverse).reverse) ∧
          (IsBergeParameter (num (norms ys)) (weightSum [] (decoration ys)) ∨
            IsBergeParameter (num (norms ys)) (-weightSum [] (decoration ys)))) :
    HasBergeBasis σ := by
  obtain ⟨k', ε', δ', P', Q', E', F', α', β', hA', -, -, -, hends, hold, hback, hnew⟩ :=
    hA.exists_of_isExpansion hbig hrun n hA.le_n le_rfl hexp
  obtain ⟨h2, ys, hys, hpar⟩ := hk k' ε' δ' P' Q' E' F' α' β' hA' hends
  have hc : IsChainList (P' ++ E' ++ (Q' ++ F').reverse) := by
    refine hA'.isChainList_join ?_ ?_ ?_ <;>
      rcases hends with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      first | assumption | simpa [List.reverse_append] using hEF.reverse
  have hlist : ∀ x, x ∈ ys ↔ x ∈ P' ++ Q' ∨ x ∈ E ++ F := fun x => by
    rcases hys with rfl | rfl <;> rcases hends with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;>
      simp only [List.mem_append, List.mem_reverse] <;> tauto
  refine HasBergeBasis.of_chain h ?_ ?_ (fun x hx => ?_) (fun j h1 hjn => ?_) hpar
  · rcases hys with rfl | rfl
    exacts [hc, hc.reverse]
  · rcases hys with rfl | rfl
    exacts [h2, forall_mem_norms_reverse.2 h2]
  · rcases (hlist x).1 hx with hx | hx
    · rcases hback x hx with hx | ⟨j, c, hj, hjn, rfl⟩
      · exact hmem x (List.mem_append_left _ hx)
      · exact Submodule.smul_mem _ _ (Submodule.subset_span
          ⟨j, by have := hA.k_lt; omega, hjn, (hvec j hj hjn).symm⟩)
    · exact hmem x (List.mem_append_right _ hx)
  · rcases Nat.lt_or_ge N j with hj | hj
    · obtain ⟨c, hc, hx⟩ := hnew j hj hjn
      have := Submodule.smul_mem _ c (Submodule.subset_span (R := ℤ)
        (show c • (seg (low j) j - unit j) ∈ {x | x ∈ ys} from (hlist _).2 (Or.inl hx)))
      rwa [smul_smul, hc, one_smul, ← hvec j hj hjn] at this
    · refine Submodule.span_mono (fun x hx => (hlist x).2 ?_) (hspan j h1 hj)
      rcases List.mem_append.1 hx with hx | hx
      exacts [Or.inl (hold x hx), Or.inr hx]

end IsAugmented

end Greene
