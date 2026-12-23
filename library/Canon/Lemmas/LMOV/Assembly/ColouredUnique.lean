/-
A link has one family of coloured invariants, with the value `1` at the empty colours.
-/
import Canon.Lemmas.LMOV.Cable.Evaluation

/-!
# Uniqueness of the coloured invariants

The values at `a = q ^ N` for large `N` determine an element of `ℚ(a, q)`, so a link has at most
one family of coloured invariants; the value of the word of the link on bundles without strands
is `1`.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

noncomputable section

open Homfly HeckeAlgebraB HeckeAlgebraB.ContentRep LMOV.Configuration LMOV.Cable
open scoped Manifold

namespace LMOV.Assembly

variable {k : ℕ}

/-- The value at a rank is the value under the substitution `a = u ^ N`, `q = u`. -/
theorem specialises_of_hasValueAtRank {n : ℕ} {x : AQField} {y : RatFunc ℚ}
    (h : HasValueAtRank (n + 1) x y) :
    SymColour.Specialises (SymColour.powHom (rankParam ^ (n + 1)) ((n + 1 : ℕ) : ℤ)) x y := by
  have e : atRank (n + 1) = SymColour.powHom (rankParam ^ (n + 1)) ((n + 1 : ℕ) : ℤ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [atRank, SymColour.powHom, MvPolynomial.aeval_X, MvPolynomial.aeval_X, zpow_natCast]
    fin_cases i <;> simp [rankParam, ← pow_mul]
  rw [HasValueAtRank, e] at h
  exact h

/-- A link has at most one family of coloured invariants. -/
theorem isColouredHomfly_eq {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W W' : (Fin k → YoungDiagram) → AQField} (h : IsColouredHomfly L W)
    (h' : IsColouredHomfly L W') : W = W' := by
  funext A
  refine SymColour.eq_of_forall_exists_specialises (L := RatFunc ℚ) fun B => ?_
  obtain ⟨n, ⟨y, hy, hW⟩, ⟨y', hy', hW'⟩, hn⟩ :=
    ((h A).and ((h' A).and (Filter.eventually_ge_atTop B))).exists
  rw [QuantumInvariant.IsLinkValue.unique hy' hy] at hW'
  refine ⟨_, _, _, ?_, ?_, specialises_of_hasValueAtRank hW, specialises_of_hasValueAtRank hW'⟩
  · rw [Units.val_pow_eq_pow_val]
    exact SymColour.transcendental_t.2.pow n.succ_pos
  · simp only [Int.natAbs_natCast]
    omega

/-- The idempotent of the shape without cells is `1`. -/
theorem shapeIdem_eq_one {R : Type*} [CommRing R] {t : Rˣ} (ht : Admissible t) {m : ℕ}
    {A : YoungDiagram} (hA : A.card = m) (hm : m = 0) : Congruence.shapeIdem ht m A = 1 := by
  subst hm
  obtain ⟨U, -, e⟩ := Congruence.exists_shapeIdem_eq ht hA
  have h := sum_matUnit_self ht 0
  rw [Fintype.sum_eq_single U fun V hV => absurd (Subsingleton.elim V U) hV] at h
  rw [e, h]

/-- The value with empty colours is `1`. -/
theorem colouredValue_bot (m : ℕ) (word : List (ℕ × Bool)) (lab : ℕ → ℕ) :
    colouredValue m word lab (fun _ : Fin k => (⊥ : YoungDiagram)) = 1 := by
  set B := colouredBundled m word lab (fun _ : Fin k => (⊥ : YoungDiagram)) with hB
  have hc : ∀ c, colourAt (fun _ : Fin k => (⊥ : YoungDiagram)) c = ⊥ := fun c => by
    rw [colourAt]; split <;> rfl
  have hsize : ∀ c, B.size c = 0 := fun c => by
    show (colourAt (fun _ : Fin k => (⊥ : YoungDiagram)) c).card = 0
    rw [hc]; rfl
  have hz : ∀ p, B.sizes B.classes p = 0 := fun p => by
    rw [Bundled.sizes]; split_ifs <;> simp [hsize]
  have hd : B.decoProd AQField.q (B.strands B.classes) B.classes
      (fun c => Congruence.shapeIdem admissible_q_sq (B.size c)
        (colourAt (fun _ : Fin k => (⊥ : YoungDiagram)) c)) = 1 :=
    List.prod_eq_one fun x hx => by
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 hx
      split_ifs
      · simp only []
        rw [show Congruence.shapeIdem admissible_q_sq (B.size (B.lab p))
          (colourAt (fun _ : Fin k => (⊥ : YoungDiagram)) (B.lab p)) = 1 from
            shapeIdem_eq_one admissible_q_sq (by rw [hc, hsize]; rfl) (hsize _), HeckeAlgebraB.slot]
        split_ifs <;> simp
      · rfl
  rw [colouredValue, Bundled.value, hd, wordBraid_eq_one_of_zero _ _ _ hz, map_one, Units.val_one,
    mul_one, Induced.family_one, mul_one, Bundled.strands, Finset.sum_eq_zero fun p _ => hz p,
    pow_zero]

/-- The invariant coloured by empty partitions is `1`. -/
theorem isColouredHomfly_empty {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) k}
    {W : (Fin k → YoungDiagram) → AQField} (h : IsColouredHomfly L W) :
    W (fun _ => ⊥) = 1 := by
  obtain ⟨m, word, lab, -, -, -, -, hW⟩ := exists_isColouredHomfly_colouredValue L
  rw [isColouredHomfly_eq h hW]
  exact colouredValue_bot m word lab

end LMOV.Assembly
