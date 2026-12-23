/-
The homology of a separated winged weighted grid extended by pairs of scalars.
-/
import Canon.Lemmas.Dowlin.CommuteEquiv
import Canon.Lemmas.Dowlin.Vertex
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedDeletion
import Canon.Lemmas.FloerLinks.GrigsbyNi.Slice.WingedPicks

/-!
# The vertices of the cut cube: separated winged grids

Let the cells of a separated winged grid of degrees `d` carry homogeneous polynomials of those
degrees, units where the degree is zero, the corner zero, and let pairs of scalars be given, as
many as there are more variables than columns other than the first, so that the potential plus
the products of the pairs is zero, the relations away from the corner generate with the entries
of the pairs the preimage `P` of the squares of `|C|` circles, and no weight of degree one of a
part without ends lies in `P`.  Then, whatever the degree asked for the generator, the weighted
complex extended by the pairs has cyclic homology with annihilator `P`
(`Grid.IsWinged.hasPairsHomology`).  Gradings are not used.

## Main results

* `Grid.IsWinged.hasPairsHomology`.
-/

open Finset MvPolynomial Dowlin

namespace Dowlin

/-- An extension of the grading with one degree has one degree. -/
theorem pairProj_id {M : Type*} [AddCommGroup M] (j : ℤ) :
    pairProj j (fun _ => AddMonoidHom.id M) = fun _ => AddMonoidHom.id (M × M) :=
  funext fun _ => AddMonoidHom.ext fun _ => rfl

end Dowlin

namespace Grid

variable {σ : Type} [Fintype σ] {K : Type} [Field K] [CharZero K] {C : Type*} [Fintype C]
  [DecidableEq C] (φ : MvPolynomial σ K →ₐ[K] MvPolynomial C K)
  (hφ : ∀ s, (φ (X s)).IsHomogeneous 1) (hsurj : Function.Surjective φ)

include hφ hsurj in
/-- **The corner alone**: the pairs. -/
theorem hasPairsHomology_corner (S : SignAssignment 1) (w : Fin 1 × Fin 1 → MvPolynomial σ K)
    {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hlen : l.length = Fintype.card σ)
    (hsum : potential w + (l.map fun p => p.1 * p.2.1).sum = 0)
    (hP : Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} ⊔ wingRelationIdeal w =
      (variableSquaresIdeal K C).comap φ) (e : ℤ) :
    HasPairsHomology l (weightedBoundary S w) (fun _ => AddMonoidHom.id _) ⊥
      ((variableSquaresIdeal K C).comap φ) e := by
  have hI : wingRelationIdeal w = ⊥ := Ideal.span_eq_bot.2 (by
    rintro _ ⟨v, hv, rfl⟩
    exact absurd (Prod.ext (Subsingleton.elim (α := Fin 1) _ _)
      (Subsingleton.elim (α := Fin 1) _ _)) hv)
  rw [hI, sup_bot_eq] at hP
  rw [show potential w = 0 by simp [potential], zero_add] at hsum
  obtain ⟨L, hperm, hreg, hpick⟩ := exists_regular_picks_squares φ hφ hsurj hdeg hP hlen hsum
  have h : HasPairsHomology l (0 : MvPolynomial σ K →ₗ[MvPolynomial σ K] MvPolynomial σ K)
      (fun _ => AddMonoidHom.id _) ⊥ ((variableSquaresIdeal K C).comap φ) e := by
    refine HasPairsHomology.perm ?_ hperm
    rw [← sub_add_cancel e (L.map pickShift).sum]
    refine hasPairsHomology_of_picks (y := 1) hreg (by simp) (by simp) (fun _ _ => rfl) (by simp)
      (fun p _ => ⟨fun _ _ => rfl, fun _ _ => rfl⟩) (fun v => ?_) rfl ?_
    · have h := (hperm.map fun p => p.1 * p.2.1).sum_eq
      rw [hsum, List.map_map] at h
      simp [Function.comp_def] at h
      simp [h]
    · rw [hpick]
      refine ⟨by simp, fun v _ => ⟨v, by simp⟩, fun r => ?_⟩
      simp [LinearMap.range_zero]
  have : IsEmpty (EmptyRectB 1) := ⟨fun r => r.rect.left_ne_right (Subsingleton.elim _ _)⟩
  have hD : weightedBoundary S w = 0 :=
    Finsupp.lhom_ext' fun x => LinearMap.ext_ring (by simp [weightedBoundary, rectCount_single])
  let u : MvPolynomial σ K ≃ₗ[MvPolynomial σ K] (Equiv.Perm (Fin 1) →₀ MvPolynomial σ K) :=
    (Finsupp.uniqueLinearEquiv _ _ (1 : Equiv.Perm (Fin 1))).symm
  exact h.of_homotopyEquivalence
    { toMap := u.toLinearMap
      invMap := u.symm.toLinearMap
      homotopy := 0
      homotopy' := 0
      toMap_comm := by simp [hD]
      invMap_comm := by simp [hD]
      invMap_toMap := by simp
      toMap_invMap := by simp [hD] } fun _ _ => rfl

include hφ hsurj in
/-- **The homology of a separated winged weighted grid extended by pairs.** -/
theorem IsWinged.hasPairsHomology {N : ℕ} {d : Fin (N + 1) × Fin (N + 1) → ℕ}
    (hd : IsWinged d) (w : Fin (N + 1) × Fin (N + 1) → MvPolynomial σ K)
    (S : SignAssignment (N + 1)) (hw : ∀ p, (w p).IsHomogeneous (d p))
    (hu : ∀ p, d p = 0 → IsUnit (w p)) (hw0 : w (0, Fin.last N) = 0) (hsep : IsSeparated d)
    (hone : ∀ T, IsWingPart d T → (∀ v ∈ T, v.1 ≠ 0 ∧ v.2 ≠ Fin.last N) →
      ∀ v ∈ T, d v = 1 → φ (w v) ∉ variableSquaresIdeal K C)
    {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)}
    (hdeg : ∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
      p.2.1.IsHomogeneous (2 - i))
    (hlen : l.length + N = Fintype.card σ)
    (hsum : potential w + (l.map fun p => p.1 * p.2.1).sum = 0)
    (hP : Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} ⊔ wingRelationIdeal w =
      (variableSquaresIdeal K C).comap φ) (e : ℤ) :
    HasPairsHomology l (weightedBoundary S w) (fun _ => AddMonoidHom.id _) ⊥
      ((variableSquaresIdeal K C).comap φ) e := by
  induction N generalizing l with
  | zero => exact hasPairsHomology_corner φ hφ hsurj S w hdeg (by omega) hsum hP e
  | succ n ih =>
    revert w S l hsep
    refine IsWinged.induction_on (P := fun d => ∀ w S, (∀ p, (w p).IsHomogeneous (d p)) →
      (∀ p, d p = 0 → IsUnit (w p)) → w (0, Fin.last (n + 1)) = 0 → IsSeparated d →
      (∀ T, IsWingPart d T → (∀ v ∈ T, v.1 ≠ 0 ∧ v.2 ≠ Fin.last (n + 1)) →
        ∀ v ∈ T, d v = 1 → φ (w v) ∉ variableSquaresIdeal K C) →
      ∀ {l : List (MvPolynomial σ K × MvPolynomial σ K × ℤ)},
      (∀ p ∈ l, ∃ i : ℕ, i ≤ 2 ∧ p.2.2 = i ∧ p.1.IsHomogeneous i ∧
        p.2.1.IsHomogeneous (2 - i)) →
      l.length + (n + 1) = Fintype.card σ →
      potential w + (l.map fun p => p.1 * p.2.1).sum = 0 →
      Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} ⊔ wingRelationIdeal w =
        (variableSquaresIdeal K C).comap φ →
      HasPairsHomology l (weightedBoundary S w) (fun _ => AddMonoidHom.id _) ⊥
        ((variableSquaresIdeal K C).comap φ) e) ?_ ?_ ?_ hd
    · intro d hd ⟨c, r, hrl, hr⟩ w S hw hu hw0 hsep hone l hdeg hlen hsum hP
      obtain ⟨j, up, rfl⟩ : ∃ (j : Fin (n + 1)) (up : Bool), r = blockRow j up :=
        ⟨⟨r, Fin.val_lt_last hrl⟩, false, rfl⟩
      obtain ⟨zi, hz⟩ : ∃ zi, zi * rowProd (c.succ, j.succ) w (blockRow j up) = 1 :=
        isUnit_iff_exists_inv'.1 (hd.isUnit_rowProd hrl hr hu)
      have hzi : IsUnit zi := IsUnit.of_mul_eq_one _ hz
      set jd := d (blockCol c up, blockRow j up) with hjd
      have hpair : jd + d (blockCol c (!up), blockRow j up) = 2 := by
        rw [hjd, ← hr]
        cases up <;> simp [blockCol, add_comm]
      set f := cutFirst c j w up with hf
      set g := cutSecond c j w up zi with hg
      have hone' : ∀ T, IsWingPart d T → (∀ v ∈ T, v.1 ≠ 0 ∧ v.2 ≠ Fin.last (n + 1)) →
          ∀ v ∈ T, d v = 1 → w v ∉ (variableSquaresIdeal K C).comap φ := hone
      have hle : wingRelationIdeal w ≤ (variableSquaresIdeal K C).comap φ := hP ▸ le_sup_right
      have hfdeg : f.IsHomogeneous jd := by
        rw [hf, cutFirst_eq_potentialDerivative,
          show jd = 2 - d (blockCol c (!up), blockRow j up) by omega]
        exact hd.isHomogeneous_potentialDerivative hw hw0 hrl
      have hgdeg : g.IsHomogeneous (2 - jd) := by
        rw [hg, cutSecond_eq_potentialDerivative hz]
        simpa using (isHomogeneous_of_isUnit hzi).mul
          (hd.isHomogeneous_potentialDerivative hw hw0 (v := (blockCol c up, blockRow j up)) hrl)
      obtain ⟨T, E, -⟩ := exists_destabEquiv c j S w hz
      have hH := ih (hd.deleteRowDegree hrl hr) (deletedWeight c j w up zi) T
        (hd.isHomogeneous_deletedWeight hrl hr hu hz hw)
        (hd.isUnit_deletedWeight hrl hr hu hzi) (deletedWeight_corner hrl hw0)
        (hsep.deleteRowDegree hd hrl hr)
        (fun T hT hin v hv h1 => hd.deletedWeight_notMem hrl hr hu hz hone' hT hin hv h1)
        (l := (f, g, (jd : ℤ)) :: l)
        (by
          intro p hp
          rcases List.mem_cons.1 hp with rfl | hp
          · exact ⟨jd, by omega, rfl, hfdeg, hgdeg⟩
          · exact hdeg p hp)
        (by simp only [List.length_cons]; omega)
        (by
          rw [List.map_cons, List.sum_cons]
          linear_combination hsum - potential_eq_add_cutFirst_mul w hz)
        (by
          have hpairs : Ideal.span {x | ∃ p ∈ (f, g, (jd : ℤ)) :: l, x = p.1 ∨ x = p.2.1} =
              Ideal.span {f, g} ⊔ Ideal.span {x | ∃ p ∈ l, x = p.1 ∨ x = p.2.1} := by
            rw [← Ideal.span_union]
            congr 1
            ext x
            simp [or_assoc]
          rw [hpairs]
          refine le_antisymm (sup_le (sup_le ?_ (hP ▸ le_sup_left)) ?_) ?_
          · exact (span_pair_le_wingRelationIdeal hrl hz).trans hle
          · exact hd.wingRelationIdeal_deletedWeight_le hrl hr hu hz hone' hsep hle
          · rw [← hP]
            refine sup_le (le_sup_right.trans le_sup_left)
              ((wingRelationIdeal_le_span_sup hrl hw0 hz).trans ?_)
            exact sup_le (le_sup_left.trans le_sup_left) le_sup_right)
      rw [hasPairsHomology_cons, pairProj_id] at hH
      exact hH.of_homotopyEquivalence E fun _ _ => rfl
    · intro d _ x hx hd2 w S _ _ _ hsep
      have := hsep.le_one (v := (x, Fin.last (n + 1))) (fun e => hx (congrArg Prod.fst e))
        (Or.inr rfl)
      omega
    · intro d i j ra rb hd hi hij hab hia hjb _ hP' w S hw hu hw0 hsep hone l hdeg hlen hsum hP
      have hj : j ≠ 0 := fun e => by simp [e] at hij
      have hH := hP' (Grid.swapWeight i j w) S (fun p => hw _) (fun p => hu _)
        (by simpa [Grid.swapWeight, Equiv.swap_apply_of_ne_of_ne hi.symm hj.symm] using hw0)
        (hsep.swapWeight hi hj)
        (fun T hT hin v hv => hone {p | (Equiv.swap i j p.1, p.2) ∈ T}
          (by simpa using hT.swapWeight hi hj)
          (fun p hp => ⟨fun e => (hin _ hp).1 ((swap_eq_zero_iff hi hj p.1).2 e), (hin _ hp).2⟩)
          _ (by simpa using hv))
        hdeg hlen (by rw [potential_swapWeight]; exact hsum)
        (by rw [wingRelationIdeal_swapWeight hi hj]; exact hP)
      have hU : IsUnit (hexWeight (Grid.swapWeight i j w) i j rb ra) := by
        refine isUnit_hexWeight hij hab.symm (fun ρ hρ => ?_) fun ρ hρ => ?_
        · simpa [Grid.swapWeight] using hu _ (hjb ρ hρ)
        · simpa [Grid.swapWeight] using hu _ (hia ρ hρ)
      exact (Grid.swapWeight_swapWeight i j w) ▸ hH.of_homotopyEquivalence
        (weightedBoundarySwapEquiv (T := S) hij hab.symm hU) fun _ _ => rfl

end Grid
