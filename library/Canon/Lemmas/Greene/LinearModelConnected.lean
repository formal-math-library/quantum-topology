/-
The pairing graph of a changemaker lattice isometric to one linear lattice is connected.
-/
import Canon.Lemmas.Greene.DecomposableBasis
import Canon.Lemmas.Greene.JustRight

/-!
# Indecomposability of a linear lattice

A linear lattice is not an orthogonal sum, so the standard basis of a changemaker lattice
isometric to one has connected pairing graph; with Section 6 of Greene's paper this classifies the
standard bases all of whose vectors are just right.

## Main statements

* `Greene.LinearModel.pairingConnected`: connectedness.
* `Greene.IsJustRightUpTo.justRightShape`: Propositions 6.2, 6.4, 6.5 for a standard basis.
-/

open Finset

namespace Greene

variable {n : ℕ} {σ : Fin (n + 1) → ℤ}

namespace LinearModel

/-- **A changemaker lattice isometric to a single linear lattice has connected pairing graph.** -/
theorem pairingConnected (M : LinearModel σ) (h : IsChangemaker σ)
    (hgap : ∀ p, 0 < p → p < M.data.length → ¬ M.data.gap p) :
    IsChangemaker.PairingConnected σ n := by
  intro i₀ j₀ _ _
  by_contra hr
  let SA : Set (perp σ) :=
    (fun x : Idx n => h.standard x.2) '' {x | IsChangemaker.PairReach σ n i₀ x}
  let SB : Set (perp σ) :=
    (fun x : Idx n => h.standard x.2) '' {x | ¬ IsChangemaker.PairReach σ n i₀ x}
  have horth : ∀ a ∈ Submodule.span ℤ SA, ∀ b ∈ Submodule.span ℤ SB, perpForm σ a b = 0 := by
    intro a ha b hb
    induction ha using Submodule.span_induction with
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | mem b hb =>
        obtain ⟨u, hu, rfl⟩ := ha
        obtain ⟨v, hv, rfl⟩ := hb
        show perpForm σ (h.standard u.2) (h.standard v.2) = 0
        rw [perpForm_standard]
        by_contra hne
        exact hv (hu.trans (.single ⟨hne, fun e => hv (e ▸ hu), by omega, by omega⟩))
      | zero => simp
      | add b b' _ _ e e' => rw [map_add, e, e', add_zero]
      | smul c b _ e => rw [map_smul, e, smul_zero]
    | zero => simp
    | add a a' _ _ e e' => rw [map_add, LinearMap.add_apply, e, e', add_zero]
    | smul c a _ e => rw [map_smul, LinearMap.smul_apply, e, smul_zero]
  have htop : ∀ z : perp σ, z ∈ Submodule.span ℤ SA ⊔ Submodule.span ℤ SB := fun z => by
    have hz := h.standardBasis.mem_span z
    rw [← Submodule.span_union]
    refine Submodule.span_mono ?_ hz
    rintro _ ⟨i, rfl⟩
    rw [h.standardBasis_apply]
    by_cases hi : IsChangemaker.PairReach σ n i₀ ⟨i.succ, Fin.succ_ne_zero i⟩
    · exact Or.inl ⟨_, hi, rfl⟩
    · exact Or.inr ⟨_, hi, rfl⟩
  have hirr : ∀ z : perp σ, ¬ IsReducible (perpForm σ) z →
      z ∈ Submodule.span ℤ SA ∨ z ∈ Submodule.span ℤ SB := fun z hz => by
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (htop z)
    rcases not_isReducible_iff.1 hz a (by simp [horth a ha b hb]) with e | e
    · exact Or.inr (by simpa [e] using hb)
    · exact Or.inl (by rw [← e]; exact ha)
  -- the vertices
  have hI : ∀ p, 0 < p → p < M.data.length → M.data.IsInterval p (p + 1) := fun p hp hpl =>
    ⟨Nat.lt_succ_self p, hpl, fun q h1 h2 => hgap q (by omega) (by omega)⟩
  have hvirr : ∀ p (hp : 0 < p) (hpl : p < M.data.length),
      ¬ IsReducible (perpForm σ) (M.equiv.symm (hI p hp hpl).vec) := fun p hp hpl => by
    rw [← isReducible_map_iff M.equiv M.form_eq, LinearEquiv.apply_symm_apply]
    exact (hI p hp hpl).not_isReducible
  -- every vector is in the span of the vertices
  have hall : ∀ S : Submodule ℤ (perp σ),
      (∀ p (hp : 0 < p) (hpl : p < M.data.length), M.equiv.symm (hI p hp hpl).vec ∈ S) →
      ∀ z, z ∈ S := by
    intro S hS
    suffices hx : ∀ (m : ℕ) (x : M.data.lattice), (∀ q, m ≤ q → (x : ℕ → ℤ) q = 0) →
        M.equiv.symm x ∈ S by
      intro z
      simpa using hx M.data.length (M.equiv z) fun q hq => M.data.apply_of_length_le _ hq
    intro m
    induction m with
    | zero =>
      intro x hx
      rw [show x = 0 from Subtype.ext (funext fun q => hx q (Nat.zero_le _)), map_zero]
      exact S.zero_mem
    | succ m ih =>
      intro x hx
      by_cases hm : 0 < m ∧ m < M.data.length
      · have := ih (x - (x : ℕ → ℤ) m • (hI m hm.1 hm.2).vec) fun q hq => by
          simp only [Submodule.coe_sub, SetLike.val_smul, Pi.sub_apply, Pi.smul_apply,
            smul_eq_mul, LinearLatticeData.IsInterval.vec, LinearLatticeData.indicator]
          by_cases hqm : q = m
          · subst hqm
            simp
          · rw [hx q (by omega), if_neg (by omega), mul_zero, sub_zero]
        rw [map_sub, map_smul] at this
        simpa using S.add_mem this (S.smul_mem ((x : ℕ → ℤ) m) (hS m hm.1 hm.2))
      · refine ih x fun q hq => ?_
        by_cases hqm : q = m
        · subst hqm
          rcases Nat.eq_zero_or_pos q with rfl | hp
          · exact M.data.apply_zero x
          · exact M.data.apply_of_length_le x (by omega)
        · exact hx q (by omega)
  -- neighbouring vertices pair to `-1`, so lie on one side
  have hstep : ∀ p (hp : 0 < p) (hpl : p + 1 < M.data.length),
      perpForm σ (M.equiv.symm (hI p hp (by omega)).vec)
        (M.equiv.symm (hI (p + 1) (by omega) hpl).vec) ≠ 0 := fun p hp hpl => by
    rw [← M.form_eq, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply,
      LinearLatticeData.IsInterval.form_vec, Ico_eq_empty (by omega), sum_empty]
    split_ifs <;> omega
  have hsame : ∀ p (hp : 0 < p) (hpl : p < M.data.length),
      (M.equiv.symm (hI p hp hpl).vec ∈ Submodule.span ℤ SA ↔
        M.equiv.symm (hI 1 one_pos (by omega)).vec ∈ Submodule.span ℤ SA) := by
    intro p hp hpl
    induction p with
    | zero => omega
    | succ p ih =>
      rcases Nat.eq_zero_or_pos p with rfl | hp'
      · exact Iff.rfl
      refine Iff.trans ?_ (ih hp' (by omega))
      constructor <;> intro hmem
      · rcases hirr _ (hvirr p hp' (by omega)) with e | e
        · exact e
        · exact absurd (by
            rw [perpForm_apply, dotProduct_comm, ← perpForm_apply]; exact horth _ hmem _ e)
            (hstep p hp' hpl)
      · rcases hirr _ (hvirr (p + 1) hp hpl) with e | e
        · exact e
        · exact absurd (horth _ hmem _ e) (hstep p hp' hpl)
  have hnz : ∀ x : Idx n, ¬ perpForm σ (h.standard x.2) (h.standard x.2) = 0 := fun x => by
    rw [perpForm_standard]
    have := h.two_le_dotProduct_self x.2
    omega
  have memA : h.standard i₀.2 ∈ Submodule.span ℤ SA :=
    Submodule.subset_span ⟨i₀, Relation.ReflTransGen.refl, rfl⟩
  have memB : h.standard j₀.2 ∈ Submodule.span ℤ SB := Submodule.subset_span ⟨j₀, hr, rfl⟩
  by_cases hone : 1 < M.data.length ∧ ∀ hl : 1 < M.data.length,
      M.equiv.symm (hI 1 one_pos hl).vec ∈ Submodule.span ℤ SA
  · exact hnz j₀ (horth _ (hall _ (fun p hp hpl => (hsame p hp hpl).2 (hone.2 hone.1)) _) _ memB)
  · refine hnz i₀ (horth _ memA _ (hall _ (fun p hp hpl => ?_) _))
    refine (hirr _ (hvirr p hp hpl)).resolve_left fun e => hone ⟨by omega, fun hl => ?_⟩
    exact (hsame p hp hpl).1 e

end LinearModel

/-- **Greene, Section 6.** The standard basis of a changemaker lattice isometric to a single linear
lattice, all of whose vectors are just right, is in one of eleven families. -/
theorem IsJustRightUpTo.justRightShape {low : ℕ → ℕ} (hR : IsJustRightUpTo σ low n)
    (M : LinearModel σ) (h : IsChangemaker σ)
    (hgap : ∀ p, 0 < p → p < M.data.length → ¬ M.data.gap p) :
    ((JustRight.IsTriangleShape₁ low n ∨ JustRight.IsTriangleShape₂ low n ∨
        JustRight.IsTriangleShape₃ low n) ∨
      (JustRight.IsJoinShape₁ low n ∨ JustRight.IsJoinShape₂ low n ∨
        JustRight.IsJoinShape₃ low n ∨ JustRight.IsJoinShape₄ low n ∨
        JustRight.IsJoinShape₅ low n)) ∨
      ((∀ j, 1 ≤ j → j ≤ n → low j + 1 = j) ∨ JustRight.IsTailShape low n ∨
        JustRight.IsExpandedShape low n) :=
  (hR.isIntersectionGraph M h).justRightShape fun a b ha han hb hbn =>
    hR.reach_of_pairReach M h le_rfl
      (M.pairingConnected h hgap (hR.idx a ⟨ha, han⟩) (hR.idx b ⟨hb, hbn⟩) han hbn)

end Greene
