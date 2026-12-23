/-
Closed tangles whose words with curls at chosen maxima agree have isotopic links.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.WordIsotopy

/-!
# The numbering of the components of two diagrams of one link

Two closed tangles read, with marks, as words that give one morphism for every choice of the
numbers of curls below their maxima.  The curls can be chosen so large and so different on the
components that the renumbering of the components is forced: the links are isotopic component by
component.

## Main statements

* `Kontsevich.Plat.isotopicB_circleLink_of_marks`.
-/

open Autonomous.WordCat TangleB

namespace Kontsevich

namespace Plat

/-- **Isotopy component by component.** Let two closed tangles read with marks as words that
depend on numbers `N j` for `j < n`, with sums of multiplicities that on the component `κ` are,
up to a constant, the sum of the `N j` with `comp j = κ`.  If the two words always give one
morphism and `comp` reaches every component, then the links are isotopic component by
component. -/
theorem isotopicB_circleLink_of_marks {k n l l' : ℕ} {T T' : TangleB 0 k}
    (V V' : (ℕ → ℤ) → List (Slab RibbonCat.sig)) (comp : ℕ → Fin k)
    (hcomp : ∀ κ, ∃ j < n, comp j = κ)
    (hT : ∀ N, ∃ M : List (Mark 0 k), M.Nodup ∧ T.IsWordIn 0 T.width 0 T.height M (V N) ∧
      ∀ κ, |markSum M (Sum.inr κ) - ∑ j ∈ Finset.range n, if comp j = κ then N j else 0| ≤ (l : ℤ))
    (hT' : ∀ N, ∃ M : List (Mark 0 k), M.Nodup ∧ T'.IsWordIn 0 T'.width 0 T'.height M (V' N) ∧
      ∀ κ,
        |markSum M (Sum.inr κ) - ∑ j ∈ Finset.range n, if comp j = κ then N j else 0| ≤ (l' : ℤ))
    (hp : ∀ N, IsPath [] (V N) []) (hp' : ∀ N, IsPath [] (V' N) [])
    (e : ∀ N, RibbonCat.ofWord (V N) (hp N) = RibbonCat.ofWord (V' N) (hp' N)) :
    T.circleLink.IsotopicB T'.circleLink := by
  -- one maximum of each component carries the number of the component, scaled
  choose j₀ hlt hj₀ using hcomp
  obtain ⟨K, hK⟩ : ∃ K : ℤ, ∑ κ, |boardNumber T (Sum.inr κ)| +
      ∑ κ, |boardNumber T' (Sum.inr κ)| + l + l' < K := exists_int_gt _
  let N : ℕ → ℤ := fun j => ∑ κ : Fin k, if j = j₀ κ then K * ((κ : ℕ) + 1) else 0
  have hsum : ∀ κ : Fin k, (∑ j ∈ Finset.range n, if comp j = κ then N j else 0) =
      K * ((κ : ℕ) + 1) := by
    intro κ
    rw [← Finset.sum_filter]
    simp only [N]
    rw [Finset.sum_comm, Finset.sum_eq_single κ]
    · rw [Finset.sum_ite_eq' (s := (Finset.range n).filter fun j => comp j = κ) (a := j₀ κ),
        if_pos (by simp [hlt, hj₀])]
    · intro κ' _ hne
      refine Finset.sum_eq_zero fun j hj => if_neg fun hjκ => hne ?_
      rw [← (Finset.mem_filter.1 hj).2, hjκ, hj₀]
    · simp
  obtain ⟨M, hnd, hread, hM⟩ := hT N
  obtain ⟨M', hnd', hread', hM'⟩ := hT' N
  obtain ⟨τ, hτ, hiso⟩ := exists_perm_of_ofWord_eq hnd hnd' hread hread' (hp N) (hp' N) (e N)
  suffices hid : τ = 1 by
    subst hid
    rwa [show Equiv.symm (1 : Equiv.Perm (Fin k)) = 1 from rfl, Knot.Link.reindex_one] at hiso
  refine Equiv.ext fun κ => ?_
  rw [Equiv.Perm.one_apply]
  by_contra hne
  have h1 := hM κ
  have h2 := hM' (τ κ)
  rw [hsum] at h1 h2
  have h1' : |(markSum M (Sum.inr κ) : ℝ) - K * (((κ : ℕ) : ℝ) + 1)| ≤ l := by exact_mod_cast h1
  have h2' : |(markSum M' (Sum.inr (τ κ)) : ℝ) - K * (((τ κ : ℕ) : ℝ) + 1)| ≤ l' := by
    exact_mod_cast h2
  have hb : |boardNumber T (Sum.inr κ)| ≤ ∑ j, |boardNumber T (Sum.inr j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (boardNumber T (Sum.inr j))) (Finset.mem_univ κ)
  have hb' : |boardNumber T' (Sum.inr (τ κ))| ≤ ∑ j, |boardNumber T' (Sum.inr j)| :=
    Finset.single_le_sum (fun j _ => abs_nonneg (boardNumber T' (Sum.inr j)))
      (Finset.mem_univ (τ κ))
  have heq := hτ κ
  obtain ⟨hb0, hb1⟩ := abs_le.1 hb
  obtain ⟨hb0', hb1'⟩ := abs_le.1 hb'
  obtain ⟨h10, h11⟩ := abs_le.1 h1'
  obtain ⟨h20, h21⟩ := abs_le.1 h2'
  have hKpos : (0 : ℝ) ≤ K := by
    linarith [abs_nonneg (boardNumber T (Sum.inr κ)), abs_nonneg (boardNumber T' (Sum.inr (τ κ))),
      Nat.cast_nonneg (α := ℝ) l, Nat.cast_nonneg (α := ℝ) l']
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hd | hd
  · have : ((τ κ : ℕ) : ℝ) + 1 ≤ ((κ : ℕ) : ℝ) := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_left this hKpos]
  · have : ((κ : ℕ) : ℝ) + 1 ≤ ((τ κ : ℕ) : ℝ) := by exact_mod_cast hd
    linarith [mul_le_mul_of_nonneg_left this hKpos]

end Plat

end Kontsevich
