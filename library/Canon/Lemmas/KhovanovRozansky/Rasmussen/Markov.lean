import Canon.Lemmas.KhovanovRozansky.Rasmussen.SoergelSide
import Canon.Lemmas.Soergel.Rasmussen.Stabilisation
import Canon.Lemmas.Soergel.Rasmussen.TraceBalanced
import Canon.Lemmas.Soergel.LinkInvariance
import Canon.Lemmas.Braid.ExponentSum

/-!
# The Soergel side of Rasmussen's complex depends only on the closure

For a braid word `w` on `m` strands, `KhovanovRozansky.Rasmussen.rouquierBFC n w` is the bigraded
filtered complex of the Rouquier complex of `w`, with the shifts of Rasmussen's statement. This
file shows that two words whose braids have isotopic closures have complexes joined by a zigzag
of maps of filtered complexes that are isomorphisms on the second page
(`KhovanovRozansky.Rasmussen.BFC.E2Equiv`).

By Markov's theorem it is enough to treat three moves: two words of the same braid have
homotopy equivalent Rouquier complexes and the same writhe; exchanging the two factors of a
concatenation is the trace property of the filtered complexes; and adding a strand with a
crossing of the last two strands is the stabilisation, where the writhe and the number of
strands change and the shifts of the statement make up for the change of the degrees.

## Main results

* `KhovanovRozansky.Rasmussen.e2Equiv_rouquierBFC_of_mk_eq`: words of the same braid.
* `KhovanovRozansky.Rasmussen.e2Equiv_rouquierBFC_append_comm`: conjugation.
* `KhovanovRozansky.Rasmussen.e2Equiv_rouquierBFC_stabilisation`: stabilisation, for both signs
  of the new crossing.
* `KhovanovRozansky.Rasmussen.e2Equiv_rouquierBFC_of_isotopic`: words whose braids have isotopic
  closures.
-/

namespace KhovanovRozansky.Rasmussen

open Soergel Soergel.BimoduleComplex

/-- The writhe of a braid word is the exponent sum of its braid. -/
theorem writhe_eq_toAdd_exponentSum {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    writhe w = Multiplicative.toAdd (Braid.BraidGroup.exponentSum m
      (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  rw [Braid.BraidGroup.toAdd_exponentSum_mk, writhe]
  congr 2
  · exact List.countP_congr fun x _ => by simp
  · exact List.countP_congr fun x _ => by simp

/-- The writhe of a concatenation of two braid words is the sum of their writhes. -/
theorem writhe_append {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool)) :
    writhe (w₁ ++ w₂) = writhe w₁ + writhe w₂ := by
  simp only [writhe, List.countP_append]
  push_cast
  ring

/-- The writhe of a braid word does not change when a strand is added. -/
theorem writhe_map_extend {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    writhe (w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 - 1)), x.2)) = writhe w := by
  simp only [writhe, List.countP_map]
  rfl

/-- Two words of the same braid have bigraded filtered complexes joined by a map that is an
isomorphism on the second page: their Rouquier complexes are homotopy equivalent and their
writhes agree. -/
theorem e2Equiv_rouquierBFC_of_mk_eq (n : ℕ) {m : ℕ} (w w' : List (Fin (m - 1) × Bool))
    (h : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    BFC.E2Equiv (rouquierBFC n w) (rouquierBFC n w') := by
  have hw : writhe w = writhe w' := by
    rw [writhe_eq_toAdd_exponentSum, writhe_eq_toAdd_exponentSum, h]
  unfold rouquierBFC
  rw [hw]
  exact (homotopyEquivalent_rouquierEH_of_mk_eq ℚ m w w' h).e2Equiv_rasBFC n _ _ _ _ _

/-- **Conjugation.** The bigraded filtered complexes of the words `w₁ w₂` and `w₂ w₁` are joined
by a zigzag of maps that are isomorphisms on the second page: the Rouquier complex of a
concatenation is the tensor product of the models of the two words, which are free as right
modules, and the filtered complex of such a tensor product does not depend on the order of the
factors. -/
theorem e2Equiv_rouquierBFC_append_comm (n : ℕ) {m : ℕ} (w₁ w₂ : List (Fin (m - 1) × Bool)) :
    BFC.E2Equiv (rouquierBFC n (w₁ ++ w₂)) (rouquierBFC n (w₂ ++ w₁)) := by
  have hw : writhe (w₂ ++ w₁) = writhe (w₁ ++ w₂) := by
    rw [writhe_append, writhe_append, add_comm]
  have hB₁ := isBalanced_rouquierModel ℚ m w₁ n
  have hB₂ := isBalanced_rouquierModel ℚ m w₂ n
  have h₁ : HtpyEquiv (rouquierEH ℚ m (w₁ ++ w₂))
      ((rouquierModel ℚ m w₁).tensor (rouquierModel ℚ m w₂)) :=
    (htpyEquiv_rouquierEH_append w₁ w₂).trans
      ((rouquierEH_htpyEquiv_rouquierModel w₁).tensor (rouquierEH_htpyEquiv_rouquierModel w₂))
  have h₂ : HtpyEquiv (rouquierEH ℚ m (w₂ ++ w₁))
      ((rouquierModel ℚ m w₂).tensor (rouquierModel ℚ m w₁)) :=
    (htpyEquiv_rouquierEH_append w₂ w₁).trans
      ((rouquierEH_htpyEquiv_rouquierModel w₂).tensor (rouquierEH_htpyEquiv_rouquierModel w₁))
  unfold rouquierBFC
  rw [hw]
  exact ((h₁.homotopyEquivalent.e2Equiv_rasBFC n _ (hB₁.tensor hB₂) _ _ _).trans
    (e2Equiv_rasBFC_tensor_comm _ _ (rightFree_rouquierModel w₁) (rightFree_rouquierModel w₂) n
      hB₁ hB₂ _ _ _)).trans (h₂.homotopyEquivalent.e2Equiv_rasBFC n _ (hB₂.tensor hB₁) _ _ _).symm

/-- **Stabilisation.** Adding a strand to a braid word on `m` strands, together with a crossing
of the last two strands of either sign, gives a bigraded filtered complex joined to that of the
word by a zigzag of maps that are isomorphisms on the second page. The Rouquier complex of the
new word is the model of the crossing on the Rouquier complex of the old word with a variable
added; the change of the writhe and of the number of strands in the shifts of the statement
makes up for the shifts of the model. -/
theorem e2Equiv_rouquierBFC_stabilisation (n : ℕ) {m : ℕ} (hm : 0 < m)
    (w : List (Fin (m - 1) × Bool)) (e : Bool) :
    BFC.E2Equiv (rouquierBFC n (m := m + 1) (((⟨m - 1, by omega⟩ : Fin (m + 1 - 1)), e) ::
      w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 - 1)), x.2))) (rouquierBFC n w) := by
  obtain ⟨m, rfl⟩ : ∃ m₀, m = m₀ + 1 := ⟨m - 1, by omega⟩
  have hM := isBalanced_rouquierEH ℚ (m + 1) w n
  have hne : (Fin.last m).castSucc ≠ Fin.last (m + 1) := (Fin.castSucc_lt_last _).ne
  cases e
  · have hw : writhe (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), false) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)) = writhe w - 1 := by
      have h := writhe_map_extend w
      simp only [writhe, List.countP_cons] at h ⊢
      simp only [Bool.false_eq_true, if_false, Bool.not_false, if_true, add_zero]
      push_cast
      linarith
    have h₁ := (htpyEquiv_negativeEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
      (htpyEquiv_rouquierEH_map_extend ℚ (m + 1) w)).homotopyEquivalent
    have hP : (Fm (Fin.last m).castSucc (Fin.last (m + 1))
        (rouquierEH ℚ (m + 1) w).extend).IsBalanced n := hM.extend.Fm hne
    have h₂ := e2Equiv_rasBFC_Fm_extend (rouquierEH ℚ (m + 1) w) n hM hP
      (writhe w + (m + 1 : ℕ)) (-((m + 1 : ℕ) : ℤ) - n * (writhe w + (m + 1 : ℕ)))
      (writhe w + (m + 1 : ℕ))
    unfold rouquierBFC
    rw [hw]
    have h₃ := h₁.e2Equiv_rasBFC n
      ((isBalanced_negativeEH ℚ _ _ n).tensor (isBalanced_rouquierEH ℚ _ _ n)) hP
      (writhe w + (m + 1 : ℕ)) (-((m + 1 : ℕ) : ℤ) - n * (writhe w + (m + 1 : ℕ)) - 1)
      (writhe w + (m + 1 : ℕ))
    convert h₃.trans h₂ using 2
    · rfl
    all_goals (push_cast; ring)
  · have hw : writhe (((⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1)), true) ::
        w.map fun x => ((⟨x.1.val, by omega⟩ : Fin (m + 1 + 1 - 1)), x.2)) = writhe w + 1 := by
      have h := writhe_map_extend w
      simp only [writhe, List.countP_cons] at h ⊢
      simp only [if_true, Bool.not_true, Bool.false_eq_true, if_false, add_zero]
      push_cast
      linarith
    have h₁ := (htpyEquiv_positiveEH_tensor_of (⟨m + 1 - 1, by omega⟩ : Fin (m + 1 + 1 - 1))
      (htpyEquiv_rouquierEH_map_extend ℚ (m + 1) w)).homotopyEquivalent
    have hP : (Fp (Fin.last m).castSucc (Fin.last (m + 1))
        (rouquierEH ℚ (m + 1) w).extend).IsBalanced n := hM.extend.Fp hne
    have h₂ := e2Equiv_rasBFC_Fp_extend (rouquierEH ℚ (m + 1) w) n hM hP
      (writhe w + (m + 1 : ℕ)) (-((m + 1 : ℕ) : ℤ) - n * (writhe w + (m + 1 : ℕ)))
      (writhe w + (m + 1 : ℕ))
    unfold rouquierBFC
    rw [hw]
    have h₃ := h₁.e2Equiv_rasBFC n
      ((isBalanced_positiveEH ℚ _ _ n).tensor (isBalanced_rouquierEH ℚ _ _ n)) hP
      (writhe w + (m + 1 : ℕ) + 2)
      (-((m + 1 : ℕ) : ℤ) - n * (writhe w + (m + 1 : ℕ)) - 1 - 2 * n)
      (writhe w + (m + 1 : ℕ) + 2)
    convert h₃.trans h₂ using 2
    · rfl
    all_goals (push_cast; ring)

open scoped Manifold in
/-- **The Soergel side depends only on the closure.** Two braid words whose braids close to
isotopic links have bigraded filtered complexes joined by a zigzag of maps of filtered complexes
that are isomorphisms on the second page: by Markov's theorem the words are related by braid
relations, conjugations and stabilisations. -/
theorem e2Equiv_rouquierBFC_of_isotopic (n m m' c : ℕ)
    (w : List (Fin (m - 1) × Bool)) (w' : List (Fin (m' - 1) × Bool))
    (L L' : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c)
    (hL : Braid.IsClosure (Braid.BraidGroup.mk m (FreeGroup.mk w)) L)
    (hL' : Braid.IsClosure (Braid.BraidGroup.mk m' (FreeGroup.mk w')) L')
    (h : L.IsotopicB L') :
    BFC.E2Equiv (rouquierBFC n w) (rouquierBFC n w') := by
  let R : (Σ n, List (Fin (n - 1) × Bool)) → (Σ n, List (Fin (n - 1) × Bool)) → Prop :=
    fun x y => BFC.E2Equiv (rouquierBFC n x.2) (rouquierBFC n y.2)
  have hR : Equivalence R :=
    ⟨fun x => BFC.E2Equiv.refl _, fun hxy => hxy.symm, fun hxy hyz => hxy.trans hyz⟩
  -- the number of components is zero exactly when there are no strands
  have hcomp : ∀ {q : ℕ} (u : List (Fin (q - 1) × Bool))
      {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) c},
      Braid.IsClosure (Braid.BraidGroup.mk q (FreeGroup.mk u)) K → (q = 0 ↔ c = 0) := by
    intro q u K hK
    obtain ⟨v, K₀, -, ⟨f, hf, -⟩, -⟩ := hK
    constructor
    · intro hq
      rcases Nat.eq_zero_or_pos c with hc | hc
      · exact hc
      · exact absurd (f ⟨0, hc⟩).pos (by omega)
    · intro hc
      rcases Nat.eq_zero_or_pos q with hq | hq
      · exact hq
      · obtain ⟨c', -⟩ := hf ⟨0, hq⟩
        exact absurd c'.pos (by omega)
  rcases Nat.eq_zero_or_pos m with hm | hm
  · have hm' : m' = 0 := (hcomp w' hL').2 ((hcomp w hL).1 hm)
    subst hm hm'
    have hw : w = [] := by
      cases w with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    have hw' : w' = [] := by
      cases w' with
      | nil => rfl
      | cons x _ => exact x.1.elim0
    subst hw hw'
    exact BFC.E2Equiv.refl _
  · have hm' : 0 < m' := by
      rcases Nat.eq_zero_or_pos m' with hm' | hm'
      · exact absurd ((hcomp w hL).2 ((hcomp w' hL').1 hm')) (by omega)
      · exact hm'
    exact Braid.rel_of_markovEquiv R hR
      (fun q u u' huu' => e2Equiv_rouquierBFC_of_mk_eq n u u' huu')
      (fun q u₁ u₂ => e2Equiv_rouquierBFC_append_comm n u₁ u₂)
      (fun q hq u e => e2Equiv_rouquierBFC_stabilisation n hq u e) w w'
      (Braid.markovEquiv_of_equivalent_closures hm hm' hL hL' h.equivalent)

end KhovanovRozansky.Rasmussen
