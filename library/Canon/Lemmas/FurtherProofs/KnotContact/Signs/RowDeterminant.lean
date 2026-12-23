/-
The determinant of a row of discs, each of which hangs at the one before it.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Signs.BlockDeterminant

/-!
# The determinant of a row of discs

The equations of the discs of a row are applied to the symmetries of the first disc, to one more
field and to pairs of fields that only the later discs read.  Their determinant is a product, with a
factor for each disc.

## Main results

* `KnotContact.det_row`

Role: lemma.
-/

namespace KnotContact

variable {Z : Type*} [AddCommGroup Z] [Module ℝ Z] {m : ℕ} {n : Fin (m + 1 + 1) → ℕ}

/-- The first block of a sequence of blocks. -/
theorem finSigmaFinEquiv_zero {m : ℕ} {n : Fin (m + 1) → ℕ} (i : Fin (n 0)) :
    finSigmaFinEquiv (⟨0, i⟩ : Σ i, Fin (n i)) =
      Fin.cast (Fin.sum_univ_succ n).symm (Fin.castAdd _ i) := by
  ext
  simp [finSigmaFinEquiv_apply]

/-- The later blocks of a sequence of blocks. -/
theorem finSigmaFinEquiv_succ {m : ℕ} {n : Fin (m + 1) → ℕ} (k : Fin m) (i : Fin (n k.succ)) :
    finSigmaFinEquiv (⟨k.succ, i⟩ : Σ i, Fin (n i)) = Fin.cast (Fin.sum_univ_succ n).symm
      (Fin.natAdd _ (finSigmaFinEquiv (⟨k, i⟩ : Σ i : Fin m, Fin (n i.succ)))) := by
  ext
  simp only [finSigmaFinEquiv_apply, Fin.val_cast, Fin.val_natAdd, ← add_assoc]
  congr 1
  exact Fin.sum_univ_succ (n := (k : ℕ)) _

/-- **The determinant of a row of discs**, each of which hangs at the one before it, on the fields
`S` and one more, and on pairs of fields that only the later discs read. -/
theorem det_row (h1 : n 1 = 3) (h2 : ∀ i : Fin m, n i.succ.succ = 2)
    (Q : ∀ i, Fin (n i) → Z →ₗ[ℝ] ℝ) (S : Fin (n 0) → Z) (ξ : Z) (Θ : Fin (m + 1) → Fin 2 → Z)
    (x : Fin (n 0) → ℝ)
    (h : ∀ a, Q 0 a (ξ + ∑ l, x l • S l) = 0)
    (h' : ∀ j ε i, i ≤ j.castSucc → ∀ a, Q i a (Θ j ε) = 0)
    (hM : ∑ i, n i = n 0 + 1 + (m + 1) * 2) :
    (Matrix.of fun i j => Q (finSigmaFinEquiv.symm i).1 (finSigmaFinEquiv.symm i).2
      (Fin.append (Fin.snoc (α := fun _ => Z) S ξ) (fun b => Θ b.divNat b.modNat)
        (Fin.cast hM j))).det =
      (Matrix.of fun i j => Q 0 i (S j)).det * ((Matrix.of fun i j => Q 1 i
        (![ξ + ∑ l, x l • S l, Θ 0 0, Θ 0 1] (Fin.cast h1 j))).det * ∏ k : Fin m,
          (Matrix.of fun i j => Q k.succ.succ i (Θ k.succ (Fin.cast (h2 k) j))).det) := by
  let W : ∀ i : Fin (m + 1), Fin (n i.succ) → Z := Fin.cons
    (fun j => ![ξ, Θ 0 0, Θ 0 1] (Fin.cast h1 j)) fun k j => Θ k.succ (Fin.cast (h2 k) j)
  let y (l : Fin (n 0)) : ∀ i : Fin (m + 1), Fin (n i.succ) → ℝ := Fin.cons
    (fun j => if (j : ℕ) = 0 then x l else 0) fun k j => 0
  let P (i : Fin (n 0 + ∑ i : Fin (m + 1), n i.succ)) : Z →ₗ[ℝ] ℝ :=
    let z := finSigmaFinEquiv.symm (Fin.cast (Fin.sum_univ_succ n).symm i)
    Q z.1 z.2
  have hP (i) : P (Fin.castAdd _ i) = Q 0 i := by
    simp only [P]
    rw [← finSigmaFinEquiv_zero, Equiv.symm_apply_apply]
  have hP' (k i) : P (Fin.natAdd _ (finSigmaFinEquiv ⟨k, i⟩)) = Q k.succ i := by
    simp only [P]
    rw [← finSigmaFinEquiv_succ, Equiv.symm_apply_apply]
  let V : ∀ i : Fin (m + 1), Fin (n i.succ) → Z := Fin.cons
    (fun j => ![ξ + ∑ l, x l • S l, Θ 0 0, Θ 0 1] (Fin.cast h1 j))
      fun k j => Θ k.succ (Fin.cast (h2 k) j)
  have hV (k j) : W k j + ∑ l, y l k j • S l = V k j := by
    refine Fin.cases (fun j => ?_) (fun k j => ?_) k j
    · obtain ⟨j, rfl⟩ := (finCongr h1).symm.surjective j
      change ![ξ, Θ 0 0, Θ 0 1] j + ∑ l, (if (j : ℕ) = 0 then x l else 0) • S l =
        ![ξ + ∑ l, x l • S l, Θ 0 0, Θ 0 1] j
      fin_cases j <;> simp
    · exact add_eq_left.2 (Finset.sum_eq_zero fun l _ => zero_smul ℝ (S l))
  have hV' (i k) (hik : i ≤ k.castSucc) (i' j) : Q i i' (V k j) = 0 := by
    revert j hik
    refine Fin.cases (fun hi j => ?_) (fun k hk j => h' _ _ _ hk _) k
    obtain rfl : i = 0 := Fin.le_zero_iff.1 hi
    obtain ⟨j, rfl⟩ := (finCongr h1).symm.surjective j
    fin_cases j
    exacts [h i', h' 0 0 0 le_rfl i', h' 0 1 0 le_rfl i']
  have key := det_append_blocks P S W y (fun i k j => by rw [hV, hP, hV' _ _ (Fin.zero_le _)])
    fun i k hik i' j => by rw [hV, hP', hV' _ _ (Fin.succ_le_castSucc_iff.2 hik)]
  simp only [hP, hP', hV, Fin.prod_univ_succ] at key
  refine .trans ?_ key
  rw [← Matrix.det_submatrix_equiv_self (finCongr (Fin.sum_univ_succ n)).symm]
  congr 1
  ext i j
  simp only [Matrix.of_apply, Matrix.submatrix_apply]
  congr 1
  have hright (c : Fin (m + 1)) (ε : Fin 2) (i : Fin (n 0 + 1 + (m + 1) * 2))
      (hi : (i : ℕ) = n 0 + 1 + (c * 2 + ε)) :
      Fin.append (Fin.snoc (α := fun _ => Z) S ξ) (fun b => Θ b.divNat b.modNat) i = Θ c ε := by
    obtain rfl : i = Fin.natAdd (n 0 + 1) (finProdFinEquiv (c, ε)) := by
      ext
      simp [hi, finProdFinEquiv]
      ring
    have h3 := Prod.mk.inj (finProdFinEquiv.symm_apply_apply (c, ε))
    rw [Fin.append_right, h3.1, h3.2]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) j
  · rw [Fin.append_left]
    exact (Fin.append_left _ _ j.castSucc).trans (Fin.snoc_castSucc ..)
  · obtain ⟨⟨k, j⟩, rfl⟩ := finSigmaFinEquiv.surjective j
    rw [Fin.append_right, Equiv.symm_apply_apply]
    revert j
    refine Fin.cases (fun j => ?_) (fun k j => ?_) k
    · obtain ⟨j, rfl⟩ := (finCongr h1).symm.surjective j
      change _ = ![ξ, Θ 0 0, Θ 0 1] j
      have h3 : (finSigmaFinEquiv (⟨0, (finCongr h1).symm j⟩ :
          Σ i : Fin (m + 1), Fin (n i.succ)) : ℕ) = j :=
        congrArg Fin.val (finSigmaFinEquiv_zero (n := fun i => n i.succ) ((finCongr h1).symm j))
      fin_cases j
      · refine .trans (congrArg _ (Fin.ext ?_)) ((Fin.append_left _ _ (Fin.last (n 0))).trans
          (Fin.snoc_last (α := fun _ => Z) ξ S))
        exact congrArg (n 0 + ·) h3
      · exact hright 0 0 _ (congrArg (n 0 + ·) h3)
      · exact hright 0 1 _ (congrArg (n 0 + ·) h3)
    · refine hright _ _ _ ?_
      have h3 : (finSigmaFinEquiv (⟨k.succ, j⟩ : Σ i : Fin (m + 1), Fin (n i.succ)) : ℕ) =
          3 + (k * 2 + j) := by
        refine (congrArg Fin.val (finSigmaFinEquiv_succ (n := fun i => n i.succ) k j)).trans
          (congrArg₂ (· + ·) h1 ?_)
        rw [finSigmaFinEquiv_apply]
        simp [h2]
      refine (congrArg (n 0 + ·) h3).trans ?_
      simp
      ring

end KnotContact
