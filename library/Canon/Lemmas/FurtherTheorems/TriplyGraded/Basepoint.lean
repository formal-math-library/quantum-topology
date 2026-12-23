import Canon.Lemmas.Homology.IteratedTransport
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Expansion
import Canon.Lemmas.FurtherTheorems.TriplyGraded.KoszulMatrix
import Canon.Lemmas.FurtherTheorems.TriplyGraded.Reduced
import Canon.Lemmas.Soergel.Crossing
import Canon.Lemmas.Soergel.ExtendHomology
import Canon.Lemmas.Soergel.Yified.ReducedRanks

/-!
# The reduced homology of a braid word at a base point

The reduced homology of Khovanov and Rozansky is the triply graded homology of the Rouquier complex
over the differences of the variables.  `Soergel.reducedPiece` is made of the Rouquier complex over
all the variables by dividing out the variable of a base point.  The two have the same ranks, since
both turn into the triply graded homology of the word when one variable is added.

## Main results

* `FurtherTheorems.TriplyGraded.IsExpansion.nonempty_tripleHomology_extend`: the homology of a complex
  that consists of the polynomials in the mean of the variables.
* `FurtherTheorems.TriplyGraded.nonempty_reducedHomology_linearEquiv_reducedPiece`: the comparison of
  the two reduced homologies.
-/

open Soergel Soergel.BimoduleComplex
open KhovanovRozansky.Rasmussen (writhe)

noncomputable section

namespace FurtherTheorems.TriplyGraded

variable {k : Type} [Field k] [CharZero k]

/-- A complex `M` that consists of the polynomials in one variable with coefficients in a complex
`D` over the differences has the triply graded homology of `D` with one more variable, provided that
the sum of the variables acts on both sides of `M` in the same way. -/
theorem IsExpansion.nonempty_tripleHomology_extend {N : ℕ} {M : BimoduleComplex k (N + 1)}
    {D : BimoduleComplex k N} {e : M.carrier →ₗ[k] ℕ →₀ D.carrier} (h : IsExpansion k M D e)
    (hM : ∑ p, M.theta p = 0) (i p b : ℤ) :
    Nonempty (tripleHomology M i p b ≃ₗ[k] tripleHomology D.extend i p b) := by
  obtain ⟨Φ, hΦ, hΦg, hΦP⟩ := transportsKoszul_of_det_ne_zero M.carrier
    (det_differenceMatrix_ne_zero (k := k) (n := N))
  let E : M.carrier ≃ₗ[k] D.extend.carrier := LinearEquiv.ofBijective e h.bijective
  have hEmem (a c : ℤ) (u : M.carrier) : E u ∈ D.extend.piece a c ↔ u ∈ M.piece a c := by
    have h1 : ∀ a c, ∀ u ∈ M.piece a c, E u ∈ D.extend.piece a c := h.mem
    refine ⟨fun hu => ?_, h1 a c u⟩
    have := symm_mem_of_equiv (fun p : ℤ × ℤ => M.piece p.1 p.2)
      (fun p : ℤ × ℤ => D.extend.piece p.1 p.2) M.isInternal D.extend.isInternal E
      (fun p => h1 p.1 p.2) (a, c) _ hu
    rwa [E.symm_apply_apply] at this
  let Ψ : (Finset (Fin (N + 1)) → M.carrier) ≃ₗ[k] (Finset (Fin (N + 1)) → D.extend.carrier) :=
    Φ.trans (LinearEquiv.piCongrRight fun _ => E)
  have hΨ (f : Finset (Fin (N + 1)) → M.carrier) :
      Ψ f = E.toLinearMap.compLeft (Finset (Fin (N + 1))) (Φ f) := rfl
  have hP (b : ℤ) : (M.koszulChains i p b).map Ψ.toLinearMap = D.extend.koszulChains i p b := by
    have hP' (f : Finset (Fin (N + 1)) → M.carrier) :
        Ψ f ∈ D.extend.koszulChains i p b ↔ f ∈ M.koszulChains i p b := by
      have h1 := hΦP (fun c => if (c : ℤ) = i then M.piece p b else ⊥) f
      simp only [koszulChains, Submodule.mem_pi, Set.mem_univ, true_imp_iff]
      rw [h1]
      refine forall_congr' fun I => ?_
      split_ifs
      · exact hEmem p b _
      · exact E.map_eq_zero_iff
    ext g
    constructor
    · rintro ⟨f, hf, rfl⟩
      exact (hP' f).2 hf
    · intro hg
      refine ⟨Ψ.symm g, (hP' _).1 ?_, Ψ.apply_symm_apply g⟩
      rwa [Ψ.apply_symm_apply]
  have hD (f : Finset (Fin (N + 1)) → M.carrier) :
      Ψ (M.hochschildDiff f) = D.extend.hochschildDiff (Ψ f) := by
    have h1 : Φ (M.hochschildDiff f) =
        koszulDiff (fun i => ∑ j, differenceMatrix k N i j • M.theta j) (Φ f) :=
      hΦ M.theta (fun i j => LinearMap.ext fun m => M.theta_comm_apply i j m) f
    rw [hΨ, hΨ, h1]
    refine (koszulDiff_compLeft_of_comm _ _ _ (fun j v => ?_) _).symm
    induction j using Fin.lastCases with
    | last =>
      rw [sum_differenceMatrix_last, hM, D.extend_xl_last_eq_xr_last, sub_self]
      exact map_zero _
    | cast q =>
      rw [sum_differenceMatrix_castSucc, extend_xl_castSucc, extend_xr_castSucc]
      refine Finsupp.ext fun m => ?_
      have h2 : D.xl q (e v m) - D.xr q (e v m) =
          e ((M.theta q.castSucc - M.theta q.succ) v) m := by
        have h3 := h.xl q v m
        have h4 := h.xr q v m
        rw [← h3, ← h4]
        simp only [theta_apply, LinearMap.sub_apply, map_sub, Finsupp.sub_apply]
        change _ = e (M.xl (lo (N + 1) q) v) m - e (M.xr (lo (N + 1) q) v) m -
          (e (M.xl (hi (N + 1) q) v) m - e (M.xr (hi (N + 1) q) v) m)
        abel
      exact h2.symm
  have hV (f : Finset (Fin (N + 1)) → M.carrier) : Ψ (M.vert f) = D.extend.vert (Ψ f) := by
    rw [hΨ, hΨ]
    change E.toLinearMap.compLeft _ (Φ (M.d.compLeft _ f)) = _
    rw [hΦg]
    refine funext fun I => Finsupp.ext fun m => ?_
    exact h.d _ m
  obtain ⟨e₁⟩ := nonempty_iterHomology_linearEquiv_tripleHomology M i p b
  obtain ⟨e₂⟩ := nonempty_iterHomology_linearEquiv_tripleHomology D.extend i p b
  obtain ⟨e₃⟩ := nonempty_iterHomology_linearEquiv_of_linearEquiv M.hochschildDiff M.vert
    D.extend.hochschildDiff D.extend.vert _ _ _ _ Ψ hD (fun v _ => hV v) (hP (b - 1)) (hP b)
  exact ⟨(e₁.symm.trans e₃).trans e₂⟩

section Ranks

variable (N : ℕ) (w : List (Fin (N + 1 - 1) × Bool))

/-- The triply graded homology of a braid word is that of its Rouquier complex over the differences
with one more variable, which acts on both sides in the same way. -/
theorem nonempty_HHH_rouquierEH_extend (a j b : ℤ) :
    Nonempty (HHH (rouquierEH k (N + 1) w) a j b ≃ₗ[k]
      HHH (BimoduleComplex.extend (n := N) (diffModel k (N + 1) w)) a j b) := by
  obtain ⟨e, h⟩ := exists_isExpansion_rouquierModel k N w
  obtain ⟨e₁⟩ := tripleHomology_equiv_of_homotopyEquivalent
    (rouquierEH_htpyEquiv_rouquierModel (k := k) w).homotopyEquivalent (((N + 1 : ℕ) : ℤ) - j)
      (a + 2 * j) b
  obtain ⟨e₂⟩ := h.nonempty_tripleHomology_extend (sum_theta_rouquierModel k w)
    (((N + 1 : ℕ) : ℤ) - j) (a + 2 * j) b
  exact ⟨(((HHH.equivTripleHomology _ a j b).trans e₁).trans e₂).trans
    (HHH.equivTripleHomology _ a j b).symm⟩

/-- The homology over the differences is finite-dimensional, and two of its ranks add up to a first
difference of the ranks of the triply graded homology of the word. -/
theorem finrank_HHH_diffModel_add (a j b : ℤ) :
    Module.Finite k (HHH (diffModel k (N + 1) w) a j b) ∧
      (Module.finrank k (HHH (rouquierEH k (N + 1) w) a j b) : ℤ) -
          Module.finrank k (HHH (rouquierEH k (N + 1) w) (a - 2) j b) =
        (Module.finrank k (HHH (diffModel k (N + 1) w) a j b) : ℤ) +
          Module.finrank k (HHH (diffModel k (N + 1) w) (a + 2) (j - 1) b) := by
  set D : BimoduleComplex k N := diffModel k (N + 1) w
  have hθ : D.extend.theta (Fin.last N) = 0 := by
    rw [theta, D.extend_xl_last_eq_xr_last, sub_self]
  have hsplit (a j b : ℤ) : Nonempty (HHH (rouquierEH k (N + 1) w) a j b ≃ₗ[k]
      HHH D.extendInit a j b × HHH D.extendInit (a + 2) (j - 1) b) := by
    obtain ⟨e⟩ := nonempty_HHH_rouquierEH_extend (k := k) N w a j b
    obtain ⟨e'⟩ := HHH.nonempty_linearEquiv_prod_of_theta_last D.extend hθ a j b
    exact ⟨e.trans e'⟩
  have hX (a j b : ℤ) : Module.Finite k (HHH D.extendInit a j b) := by
    have := moduleFinite_HHH_rouquierEH (k := k) w a j b
    obtain ⟨e⟩ := hsplit a j b
    exact Module.Finite.of_surjective (LinearMap.fst k (HHH D.extendInit a j b)
      (HHH D.extendInit (a + 2) (j - 1) b) ∘ₗ e.toLinearMap)
        (Prod.fst_surjective.comp e.surjective)
  have hD (a j b : ℤ) : Module.Finite k (HHH D a j b) := by
    have := hX a j b
    obtain ⟨e⟩ := HHH.nonempty_linearEquiv_prod_extendInit D a j b
    exact Module.Finite.of_surjective (LinearMap.fst k (HHH D a j b)
      (HHH D.extendInit (a - 2) j b) ∘ₗ e.toLinearMap)
        (Prod.fst_surjective.comp e.surjective)
  have h1 (a j b : ℤ) : Module.finrank k (HHH (rouquierEH k (N + 1) w) a j b) =
      Module.finrank k (HHH D.extendInit a j b) +
        Module.finrank k (HHH D.extendInit (a + 2) (j - 1) b) := by
    obtain ⟨e⟩ := hsplit a j b
    rw [e.finrank_eq, Module.finrank_prod]
  have h2 (a j b : ℤ) : Module.finrank k (HHH D.extendInit a j b) =
      Module.finrank k (HHH D a j b) + Module.finrank k (HHH D.extendInit (a - 2) j b) := by
    obtain ⟨e⟩ := HHH.nonempty_linearEquiv_prod_extendInit D a j b
    rw [e.finrank_eq, Module.finrank_prod]
  refine ⟨hD a j b, ?_⟩
  have h3 := h2 a j b
  have h4 := h2 (a + 2) (j - 1) b
  rw [h1, h1, h3, h4, add_sub_cancel_right, sub_add_cancel]
  push_cast
  ring

/-- The piece of reduced homology at a base point has the rank of the triply graded homology over
the differences. -/
theorem finrank_basepointPiece_eq (r : Fin (N + 1)) (a j b : ℤ) :
    Module.finrank k ↥((rouquierEH k (N + 1) w).basepointPiece (Finset.univ.erase r) r a j b) =
      Module.finrank k (HHH (diffModel k (N + 1) w) a j b) := by
  -- both ranks are zero in negative Hochschild degrees
  have hneg (j : ℤ) (hj : j < 0) (a : ℤ) :
      Module.finrank k
          ↥((rouquierEH k (N + 1) w).basepointPiece (Finset.univ.erase r) r a j b) = 0 ∧
        Module.finrank k (HHH (diffModel k (N + 1) w) a j b) = 0 := by
    have h1 (n : ℕ) (M : BimoduleComplex k n) : Subsingleton (HHH M a j b) :=
      Crossing.HHH_subsingleton_of_cochain M (hochschildCochain_eq_bot_of_neg _ a hj b)
    constructor
    · by_contra h
      have h2 := nontrivial_tripleHomology_of_basepointPiece_ne_bot w r (k := k) (a := a) (j := j)
        (b := b) fun h0 => h (by rw [h0, finrank_bot])
      have := h1 _ (rouquierEH k (N + 1) w)
      exact not_subsingleton _
        (HHH.equivTripleHomology (rouquierEH k (N + 1) w) a j b).symm.toEquiv.subsingleton
    · have := h1 _ (diffModel k (N + 1) w)
      exact Module.finrank_zero_of_subsingleton
  have key (m : ℕ) : ∀ a j : ℤ, j < m →
      Module.finrank k ↥((rouquierEH k (N + 1) w).basepointPiece (Finset.univ.erase r) r a j b) =
        Module.finrank k (HHH (diffModel k (N + 1) w) a j b) := by
    induction m with
    | zero => exact fun a j hj => (hneg j (by omega) a).1.trans (hneg j (by omega) a).2.symm
    | succ m ih =>
      intro a j hj
      have h1 := finrank_basepointPiece_sub_eq (k := k) w r a j b
      have h2 := (finrank_HHH_diffModel_add (k := k) N w a j b).2
      have h3 := ih (a + 2) (j - 1) (by omega)
      rw [(HHH.equivTripleHomology _ a j b).finrank_eq,
        (HHH.equivTripleHomology _ (a - 2) j b).finrank_eq,
        show a - 2 + 2 * j = a + 2 * j - 2 by ring] at h2
      omega
  exact key (j + 1).toNat a j (by omega)

end Ranks

/-- The reduced homology of a braid word is `Soergel.reducedPiece` at any base point, in other
degrees.  There the letters of a word stand for the inverse crossings. -/
theorem nonempty_reducedHomology_linearEquiv_reducedPiece {m : ℕ} (σ : List (Fin (m - 1) × Bool))
    (r : Fin m) (i j k : ℤ) :
    Nonempty (reducedHomology m σ i j k ≃ₗ[ℚ]
      reducedPiece ℚ m (σ.map fun l => (l.1, !l.2)) r (m + 2 * i + 1 - writhe σ)
        (i + j + m - 1 - writhe σ) (m + i - k - writhe σ)) := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_add_of_le' r.pos
  set w : List (Fin (N + 1 - 1) × Bool) := σ.map fun l => (l.1, !l.2) with hw
  have hwr : writhe w = -writhe σ := by
    simp [hw, writhe, List.countP_map, Function.comp_def]
  have hexp : Multiplicative.toAdd (Braid.BraidGroup.exponentSum (N + 1)
      (Braid.BraidGroup.mk (N + 1) (FreeGroup.mk w))) = -writhe σ := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk, ← hwr, writhe]
    simp
  -- the degrees of the triply graded homology over the differences
  set j' : ℤ := (N + 1 : ℕ) + i with hj'
  set a : ℤ := i + j + writhe w - 2 * j' with ha
  obtain ⟨e₁⟩ := nonempty_homology_linearEquiv_reducedHomology σ i j k
  obtain ⟨e₂⟩ := nonempty_homology_linearEquiv_tripleHomology w (-1 - i) (i + j) k
  have e₃ := HHH.equivTripleHomology (diffModel ℚ (N + 1) w) a j' k
  rw [show ((N + 1 - 1 : ℕ) : ℤ) - j' = -1 - i by rw [hj', Nat.add_sub_cancel]; push_cast; ring,
    show a + 2 * j' = i + j + writhe w by rw [ha]; ring] at e₃
  rw [sub_sub_cancel, show i + j + (-1 - i) + 1 = j by ring] at e₂
  have := moduleFinite_basepointPiece_erase (k := ℚ) w r a j' k
  have := (finrank_HHH_diffModel_add (k := ℚ) N w a j' k).1
  rw [reducedPiece_eq_basepointPiece r hexp (a' := a) (j := j') (b := k)
    (by rw [hj']; push_cast; ring) (by rw [ha, hwr, hj']; push_cast; ring)
    (by rw [hj']; push_cast; ring)]
  exact ⟨((e₁.symm.trans e₂).trans e₃.symm).trans
    (LinearEquiv.ofFinrankEq _ _ (finrank_basepointPiece_eq (k := ℚ) N w r a j' k).symm)⟩

end FurtherTheorems.TriplyGraded
