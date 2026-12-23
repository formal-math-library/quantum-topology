/-
Cluster families of diagrams of knots are the classes of the hat complex.
-/
import Canon.Lemmas.Grid.Concordance.TopClass

/-!
# The ends of a movie of cluster families

For a grid diagram of a knot a cluster family of level `k + 1` with one cluster is a class of
`Ĉ(G)` of level `k`: by uniqueness every class has the coefficient one at the top state, and the
part of Maslov grading zero of a class, with the multiplier of its boundary, is a family.

## Main results

* `Grid.Diagram.topCoeff_eq_one_of_hatClass`: every class of `Ĉ(G)` has coefficient one.
* `Grid.Diagram.hasHatCycle_iff_hasClusterFamily`: classes and families of a knot.
-/

open Finset MvPolynomial

namespace Grid

namespace Diagram

variable {m : ℕ}

/-- For a diagram of a knot the Alexander filtration is that of the total Alexander function. -/
theorem mem_alexanderFiltration_iff_mem_totalLevel (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) {K : ℤ}
    {c : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)} :
    c ∈ G.alexanderFiltration (ZMod 2) (fun _ => (K : ℚ)) ↔ c ∈ G.totalLevel K := by
  have hsub : ∀ a b : G.Component, a = b := fun a b => by
    obtain ⟨i, rfl⟩ := G.comp_surjective a
    obtain ⟨j, rfl⟩ := G.comp_surjective b
    exact hG i j
  rw [G.mem_alexanderFiltration_iff (ZMod 2), G.mem_totalLevel_iff]
  refine forall₃_congr fun x a _ => ?_
  have key : ∀ comp, G.alexander x comp - ∑ i ∈ G.columns comp, (a i : ℚ) =
      ((G.totalAlexander x - ∑ i, (a i : ℤ) : ℤ) : ℚ) := by
    intro comp
    rw [G.columns_eq_univ_of_forall_comp_eq hG comp, Int.cast_sub, totalAlexander_cast,
      Int.cast_sum, Finset.sum_eq_single comp (fun c' _ h => absurd (hsub c' comp) h) (by simp)]
    simp only [Int.cast_natCast]
  constructor
  · intro h
    exact_mod_cast (key (G.comp 0)).symm.trans_le (h (G.comp 0))
  · intro h comp
    rw [key comp]
    exact_mod_cast h

/-- **Every class of `Ĉ(G)` has coefficient one at the top state.** -/
theorem topCoeff_eq_one_of_hatClass (G : Diagram (m + 2)) (i : Fin (m + 2))
    {c f : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)}
    (hc : G.differential (ZMod 2) (fun _ => 1) c =
      (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) • f)
    (hne : ∀ e g, c - G.differential (ZMod 2) (fun _ => 1) e ≠
      (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) • g) : G.topCoeff c = 1 := by
  obtain ⟨z, -, hz, hz1⟩ := G.exists_cycle_topCoeff_eq_one
  obtain ⟨e, g, he⟩ := G.hasUniqueHatClass i hc (hz.trans (smul_zero _).symm) hne fun e g h => by
    have := congrArg G.topCoeff h
    rw [map_sub, hz1, topCoeff_differential, topCoeff_X_smul, sub_zero] at this
    exact one_ne_zero this
  have := congrArg G.topCoeff he
  rw [map_sub, map_sub, hz1, topCoeff_differential, topCoeff_X_smul, sub_zero, sub_eq_zero] at this
  exact this

/-- A family with one marked component gives a class of the level one lower. -/
theorem HasClusterFamily.hasHatCycle {G : Diagram (m + 2)} (hG : ∀ i j, G.comp i = G.comp j)
    {μ : Fin 1 → Fin (m + 2)} {cl : Fin 1 → ℕ} {L : ℤ} (h : G.HasClusterFamily μ cl L) :
    G.HasHatCycle (μ 0) (L - 1) := by
  obtain ⟨v, hd, hl, -, htop⟩ := h
  have h1 : G.topCoeff (v {0}) = 1 :=
    (htop {0}).1 fun i => ⟨0, by simp [Subsingleton.elim i 0], fun t _ => Subsingleton.elim t 0⟩
  refine ⟨v {0}, (G.mem_alexanderFiltration_iff_mem_totalLevel hG).2 (by simpa using hl {0}),
    ⟨v ∅, by simpa using hd {0}⟩, fun e g he => ?_⟩
  have := congrArg G.topCoeff he
  rw [map_sub, h1, topCoeff_differential, topCoeff_X_smul, sub_zero] at this
  exact one_ne_zero this

/-- **A class of `Ĉ(G)` of level `k` of a diagram of a knot is a cluster family of level
`k + 1`.** -/
theorem hasHatCycle_iff_hasClusterFamily (G : Diagram (m + 2))
    (hG : ∀ i j, G.comp i = G.comp j) (i : Fin (m + 2)) (k : ℤ) :
    G.HasHatCycle i k ↔
      G.HasClusterFamily (fun _ : Fin 1 => i) (fun _ => 0) (k + 1) := by
  refine ⟨fun ⟨c, hc, ⟨f, hf⟩, hne⟩ => ?_, fun h => by simpa using h.hasHatCycle hG⟩
  have h1 := G.topCoeff_eq_one_of_hatClass i hf hne
  have hC := G.isFilteredComplex_of_comp_eq_zero (ZMod 2) (fun _ => 1)
    (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1)
  have hfl : f ∈ G.alexanderFiltration (ZMod 2) fun _ => ((k + 1 : ℤ) : ℚ) := by
    have h2 := G.mem_alexanderFiltration_of_X_smul_mem (ZMod 2) i
      (hf ▸ G.differential_mem_alexanderFiltration (ZMod 2) (fun _ => 1) hc)
    refine G.alexanderFiltration_mono (ZMod 2) (fun comp => ?_) h2
    obtain ⟨j, rfl⟩ := G.comp_surjective comp
    rw [Pi.add_apply, hG j i, Pi.single_eq_same]
    push_cast
    exact le_rfl
  obtain ⟨c₀, hc₀, hc₀d, r, -, hre, hcr⟩ := hC.exists_add_of_mem_level hc 0
  obtain ⟨f₁, hf₁, hf₁d, r', -, hr'e, hfr⟩ := hC.exists_add_of_mem_level hfl 1
  have htop : ∀ {y : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)},
      y ∈ ⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), (G.maslovPiece (ZMod 2) j).toAddSubgroup →
        G.topCoeff y = 0 := fun hy =>
    (iSup₂_le fun j hj x hx => G.topCoeff_eq_zero_of_ne (m := m + 1) hj hx :
      (⨆ j, ⨆ (_ : j ≠ (0 : ℤ)), (G.maslovPiece (ZMod 2) j).toAddSubgroup) ≤ G.topCoeff.ker) hy
  have h0 : G.topCoeff c₀ = 1 := by
    rw [← hcr, map_add, htop hre, add_zero] at h1
    exact h1
  have hXr : ∀ {y : Equiv.Perm (Fin (m + 2)) →₀ MvPolynomial (Fin (m + 2)) (ZMod 2)},
      y ∈ ⨆ j, ⨆ (_ : j ≠ (1 : ℤ)), (G.maslovPiece (ZMod 2) j).toAddSubgroup →
        (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) • y ∈
          ⨆ j, ⨆ (_ : j ≠ (-1 : ℤ)), (G.maslovPiece (ZMod 2) j).toAddSubgroup := fun hy => by
    refine (iSup₂_le fun j hj x hx => ?_ :
      (⨆ j, ⨆ (_ : j ≠ (1 : ℤ)), (G.maslovPiece (ZMod 2) j).toAddSubgroup) ≤
      (⨆ j, ⨆ (_ : j ≠ (-1 : ℤ)), (G.maslovPiece (ZMod 2) j).toAddSubgroup).comap
        (DistribSMul.toAddMonoidHom _
          (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)))) hy
    exact le_iSup₂ (f := fun j (_ : j ≠ (-1 : ℤ)) => (G.maslovPiece (ZMod 2) j).toAddSubgroup)
      (j - 2) (by omega) (G.X_smul_mem_maslovPiece (ZMod 2) i hx)
  have hd : G.differential (ZMod 2) (fun _ => 1) c₀ =
      (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) • f₁ := by
    have ha := G.differential_mem_maslovPiece (ZMod 2) (fun _ => 1) hc₀d
    have hb := G.X_smul_mem_maslovPiece (ZMod 2) i hf₁d
    rw [zero_sub] at ha
    rw [show (1 : ℤ) - 2 = -1 from rfl] at hb
    rw [← hcr, ← hfr, map_add, smul_add] at hf
    have hrest := sub_mem (hXr hr'e) (by simpa using hC.d_mem_iSup_ne hre)
    have hkey : G.differential (ZMod 2) (fun _ => 1) c₀ -
        (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) • f₁ =
        (MvPolynomial.X i : MvPolynomial (Fin (m + 2)) (ZMod 2)) • r' -
          G.differential (ZMod 2) (fun _ => 1) r := by
      linear_combination (norm := abel) hf
    have hind := ((GradedModule.isInternal_addSubgroup_iff _).1 hC.grade_isInternal).1 (-1)
    exact sub_eq_zero.1 (AddSubgroup.mem_bot.1
      (hind.le_bot (AddSubgroup.mem_inf.2 ⟨sub_mem ha hb, hkey ▸ hrest⟩)))
  have hdd : G.differential (ZMod 2) (fun _ => 1) f₁ = 0 :=
    eq_zero_of_X_smul_eq_zero (ZMod 2) i (by
      rw [← map_smul, ← hd]
      exact LinearMap.congr_fun
        (G.differential_comp_differential_of_two_eq_zero (ZMod 2) rfl fun _ => 1) c₀)
  refine ⟨fun T => if T = ∅ then f₁ else c₀, ⟨fun T => ?_, fun T => ?_, fun T => ?_, fun T => ?_⟩⟩
  all_goals
    have hT : T = ∅ ∨ T = {0} := by
      rcases T.eq_empty_or_nonempty with h | ⟨t, ht⟩
      · exact Or.inl h
      · exact Or.inr (Finset.eq_singleton_iff_unique_mem.2
          ⟨Subsingleton.elim t 0 ▸ ht, fun u _ => Subsingleton.elim u 0⟩)
    rcases hT with rfl | rfl
  · simp [hdd]
  · simp [hd]
  · simpa using (G.mem_alexanderFiltration_iff_mem_totalLevel hG).1 hf₁
  · simpa using (G.mem_alexanderFiltration_iff_mem_totalLevel hG).1 hc₀
  · simpa [numClusters] using hf₁d
  · simpa [numClusters] using hc₀d
  · refine ⟨fun h => ?_, fun _ => ?_⟩
    swap
    · simpa using G.topCoeff_eq_zero_of_ne (m := m + 1) one_ne_zero hf₁d
    obtain ⟨t, ⟨ht, -⟩, -⟩ := h 0
    simp at ht
  · refine ⟨fun _ => by simpa using h0, fun h => absurd ?_ h⟩
    exact fun j => ⟨0, by simp, fun t _ => Subsingleton.elim t 0⟩

end Diagram

end Grid
