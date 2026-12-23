/-
An amalgamated product of groups without torsion has no torsion.
-/
import Canon.Lemmas.GroupTheory.PushoutCentre

/-!
# Elements of finite order in an amalgamated product

Let `φ i : H →* G i` be injective.  A non-empty product of letters outside the amalgamated group,
neighbours from different groups, is conjugate either to a shorter one or to one whose two ends
come from different groups, and then none of its positive powers is `1`.  So if no `G i` has an
element of finite order other than `1`, neither has the amalgamated product.

## Main results

* `Monoid.PushoutI.listProd_pow_ne_one`
* `Monoid.PushoutI.eq_one_of_pow_eq_one`
-/

open Function

namespace Monoid.PushoutI

variable {ι : Type*} {G : ι → Type*} {H : Type*} [∀ i, Group (G i)] [Group H] {φ : ∀ i, H →* G i}

omit [∀ i, Group (G i)] in
/-- The copies of a chain one after the other form a chain when its ends differ. -/
theorem isChain_flatten_replicate {L : List (Σ i, G i)} (hne : L ≠ [])
    (hchain : L.IsChain fun l l' => l.1 ≠ l'.1)
    (hends : (L.getLast hne).1 ≠ (L.head hne).1) :
    ∀ n, (List.replicate n L).flatten.IsChain fun l l' => l.1 ≠ l'.1
  | 0 => by simp
  | n + 1 => by
    rw [List.replicate_succ, List.flatten_cons, List.isChain_append]
    refine ⟨hchain, isChain_flatten_replicate hne hchain hends n, fun x hx y hy => ?_⟩
    rw [List.getLast?_eq_some_getLast hne, Option.mem_some] at hx
    cases n with
    | zero => simp at hy
    | succ n =>
      rw [List.replicate_succ, List.flatten_cons, List.head?_append_of_ne_nil _ hne,
        List.head?_eq_some_head hne, Option.mem_some] at hy
      exact hx ▸ hy ▸ hends

/-- No positive power of a non-empty product of letters outside the base group, neighbours from
different groups, is `1`, if the groups have no elements of finite order but `1`. -/
theorem listProd_pow_ne_one (hφ : ∀ i, Injective (φ i))
    (htf : ∀ i (g : G i) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) :
    ∀ (k : ℕ) (L : List (Σ i, G i)), L.length = k → L ≠ [] →
      (∀ l ∈ L, l.2 ∉ (φ l.1).range) → (L.IsChain fun l l' => l.1 ≠ l'.1) →
      ∀ n : ℕ, n ≠ 0 → ((L.map fun l => of (φ := φ) l.1 l.2).prod) ^ n ≠ 1 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro L hk hne hout hchain n hn h
    set f : (Σ i, G i) → PushoutI φ := fun l => of (φ := φ) l.1 l.2 with hf
    obtain ⟨⟨i, a⟩, T, rfl⟩ := List.exists_cons_of_ne_nil hne
    rcases List.eq_nil_or_concat' T with rfl | ⟨M, ⟨j, b⟩, rfl⟩
    · have h1 : a ^ n = 1 := of_injective hφ i (by simpa [hf] using h)
      exact hout ⟨i, a⟩ (by simp) (show a ∈ (φ i).range by rw [htf i a n hn h1]; exact one_mem _)
    by_cases hij : j = i
    swap
    · refine listProd_ne_one hφ (L := (List.replicate n (⟨i, a⟩ :: (M ++ [⟨j, b⟩]))).flatten)
        (by simp [hn]) (fun l hl => ?_) (isChain_flatten_replicate hne hchain (by simpa using hij) n)
        ?_
      · simp only [List.mem_flatten, List.mem_replicate] at hl
        obtain ⟨_, ⟨-, rfl⟩, hl⟩ := hl
        exact hout l hl
      · rw [List.map_flatten, List.prod_flatten, List.map_replicate, List.map_replicate,
          List.prod_replicate]
        exact h
    subst hij
    have hc := List.isChain_cons.1 hchain
    have hc' := List.isChain_append.1 hc.2
    have houtM : ∀ l ∈ M, l.2 ∉ (φ l.1).range := fun l hl => hout l (by simp [hl])
    have hlast : ∀ l ∈ M.getLast?, l.1 ≠ j := fun l hl => hc'.2.2 l hl ⟨j, b⟩ (by simp)
    -- the conjugate by the first letter is a power one of the shortened product
    have hconj : ((M.map f).prod * of j (b * a)) ^ n = 1 := by
      have h' := congrArg (MulAut.conj (f ⟨j, a⟩)⁻¹) h
      rw [map_pow, map_one] at h'
      simpa [hf, MulAut.conj_apply, mul_assoc] using h'
    by_cases hba : b * a ∈ (φ j).range
    · obtain ⟨x, hx⟩ := hba
      rcases List.eq_nil_or_concat' M with rfl | ⟨N, ⟨m, c⟩, rfl⟩
      · exact hc.1 ⟨j, b⟩ (by simp) rfl
      refine ih _ (by simp at hk ⊢; omega) (N ++ [⟨m, c * φ m x⟩]) rfl (by simp) ?_ ?_ n hn ?_
      · intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact houtM l (by simp [hl])
        · obtain rfl := List.mem_singleton.1 hl
          exact fun h' => houtM ⟨m, c⟩ (by simp)
            ((Subgroup.mul_mem_cancel_right _ (MonoidHom.mem_range.2 ⟨x, rfl⟩)).1 h')
      · have hN := List.isChain_append.1 hc'.1
        exact List.isChain_append.2 ⟨hN.1, List.isChain_singleton _, fun l hl y hy => by
          simp only [List.head?_cons, Option.mem_some] at hy
          subst hy
          exact hN.2.2 l hl ⟨m, c⟩ (by simp)⟩
      · simpa [hf, ← hx, of_apply_eq_base, mul_assoc] using hconj
    · refine ih _ (by simp at hk ⊢; omega) (M ++ [⟨j, b * a⟩]) rfl (by simp) ?_ ?_ n hn ?_
      · intro l hl
        rcases List.mem_append.1 hl with hl | hl
        · exact houtM l hl
        · obtain rfl := List.mem_singleton.1 hl
          exact hba
      · exact List.isChain_append.2 ⟨hc'.1, List.isChain_singleton _, fun l hl y hy => by
          simp only [List.head?_cons, Option.mem_some] at hy
          exact hy ▸ hlast l hl⟩
      · simpa [hf, mul_assoc] using hconj

/-- An amalgamated product of groups without elements of finite order but `1` has none either. -/
theorem eq_one_of_pow_eq_one [Nonempty ι] (hφ : ∀ i, Injective (φ i))
    (htf : ∀ i (g : G i) (n : ℕ), n ≠ 0 → g ^ n = 1 → g = 1) {z : PushoutI φ} {n : ℕ}
    (hn : n ≠ 0) (hz : z ^ n = 1) : z = 1 := by
  by_cases hzB : z ∈ (base φ).range
  · obtain ⟨x, rfl⟩ := hzB
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    rw [← of_apply_eq_base φ i] at hz ⊢
    rw [htf i (φ i x) n hn (of_injective hφ i (by rw [map_pow, hz, map_one])), map_one]
  · obtain ⟨L, hne, hout, hchain, rfl⟩ := exists_list_of_notMem_range hφ hzB
    exact absurd hz (listProd_pow_ne_one hφ htf _ L rfl hne hout hchain n hn)

end Monoid.PushoutI
