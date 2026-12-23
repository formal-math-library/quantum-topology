import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeCoordinates
import Canon.Lemmas.KhovanovRozansky.Rasmussen.CubeTwist
import Canon.Lemmas.KhovanovRozansky.Rasmussen.ExteriorTransport
import Canon.Lemmas.KhovanovRozansky.Rasmussen.MarkOrder
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowPairNormal
import Canon.Lemmas.KhovanovRozansky.Rasmussen.RowSplitting
import Canon.Lemmas.KhovanovRozansky.Rasmussen.SinglesCoordinates

/-!
# The cube of resolutions of the normal form of the level wiring

The tensor product `rowPieces n w` of the normal form of the level wiring of a closed braid is
split over the cube of resolutions.  In coordinates on the subsets of the marks, the summand of
a vertex is the Koszul factorization `wedge a + contract b` of the Koszul pairs `rowPair` of its
resolution, with the gradings of `krPiece`, and the matrix of the differential is the
differential `d_v` of Rasmussen without the sign of the exterior degree.

## Main results

* `KhovanovRozansky.Rasmussen.exists_splitting_rowPieces`: the splitting and the coordinates.
-/

open CategoryTheory MatrixFactorization

namespace KhovanovRozansky

namespace Rasmussen

variable (n : ℕ) {m : ℕ} (w : List (Fin (m - 1) × Bool))

/-- The polynomial `α = u₂` of the `j`-th letter. -/
noncomputable def rowAlpha (j : Fin w.length) : MvPolynomial (Mark w) ℚ :=
  wideEdgeU₂ n (MvPolynomial.X (below w j (rightPos (w.get j).1)))
    (MvPolynomial.X (below w j (leftPos (w.get j).1)))
    (MvPolynomial.X (above w j (leftPos (w.get j).1)))
    (MvPolynomial.X (above w j (rightPos (w.get j).1)))

/-- The polynomial `β = x₁ - x₃` of the `j`-th letter. -/
noncomputable def rowBeta (j : Fin w.length) : MvPolynomial (Mark w) ℚ :=
  MvPolynomial.X (below w j (rightPos (w.get j).1)) -
    MvPolynomial.X (above w j (leftPos (w.get j).1))

/-- The polynomial `γ = x₄ - x₁` of the `j`-th letter. -/
noncomputable def rowGamma (j : Fin w.length) : MvPolynomial (Mark w) ℚ :=
  MvPolynomial.X (above w j (rightPos (w.get j).1)) -
    MvPolynomial.X (below w j (rightPos (w.get j).1))

/-- The complex of two terms of the `j`-th letter, with the splitting into its terms. -/
noncomputable def rowSplit (j : Fin w.length) :
    Σ P : complex.Piece (Mark w) n, Splitting P.2 Bool :=
  ⟨rowPiece n w j,
    koszulRowSplitting n (α := rowAlpha n w j) (β := rowBeta w j) (γ := rowGamma w j)
      (hasDegree_wideEdgeU₂ n _ _ _ _) ((HasDegree.X _).sub (HasDegree.X _))
      ((HasDegree.X _).sub (HasDegree.X _)) (!(w.get j).2)⟩

/-- **The cube of resolutions of the normal form.**  The tensor product of the normal form of
the level wiring is split over the cube; in suitable coordinates the summand of a vertex is the
Koszul factorization `wedge a + contract b` of the Koszul pairs of its resolution, with the
parity `|I|` and the degrees of `krPiece`, and the matrix of the differential is `d_v` without
the sign `(-1)^|I|`. -/
theorem exists_splitting_rowPieces :
    ∃ (S : Splitting (complex.Piece.tensorList (rowPieces n w)).2 (Fin w.length → Bool))
      (Φ : ∀ t, (S.obj t).carrier ≃ₗ[MvPolynomial (Mark w) ℚ]
        (Finset (Mark w) → MvPolynomial (Mark w) ℚ)),
      (∀ t, S.deg t = cubeDegree w (vertexRes w t)) ∧
      (∀ t x, Φ t ((S.obj t).d x) =
        wedge (fun r => (rowPair n w MvPolynomial.X (vertexRes w t) r).1) (Φ t x) +
          contract (fun r => (rowPair n w MvPolynomial.X (vertexRes w t) r).2) (Φ t x)) ∧
      (∀ t (e : ZMod 2) (j : ℤ) x, (S.obj t).IsHomogeneous e j x ↔
        ∀ I : Finset (Mark w), ((I.card : ZMod 2) ≠ e → Φ t x I = 0) ∧
          HasDegree (Φ t x I)
            (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w (vertexRes w t) I)) ∧
      (∀ t t', (∀ j, t j = false → t' ≠ Function.update t j true) → S.mat t t' = 0) ∧
      ∀ t j, t j = false → ∀ x I,
        Φ (Function.update t j true) ((S.mat t (Function.update t j true)).1 x) I =
          (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ vertexRes w t l = true).card *
            (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w MvPolynomial.X j
              else 1) * Φ t x I := by
  classical
  obtain ⟨σ, hσ₁, hσ₂⟩ := exists_markEquiv w
  -- the factors of the marks that are not second marks
  let T₀ : List (Σ p : MvPolynomial (Mark w) ℚ, GradedFactorization (Mark w) n p) :=
    (plainMarks w).map (rowFactor n w fun _ => false)
  have hlen : T₀.length = (plainMarks w).length := List.length_map _
  let pm : Fin T₀.length → Mark w := fun q => (plainMarks w).get (Fin.cast hlen q)
  have hget : ∀ q : Fin T₀.length, T₀.get q = rowFactor n w (fun _ => false) (pm q) := by
    intro q
    show ((plainMarks w).map (rowFactor n w fun _ => false))[q.val] = _
    rw [List.getElem_map]
    rfl
  obtain ⟨S₀, hdeg₀, hC₀⟩ := complex.exists_splitting_singles_coord T₀
    (fun q => (rowPair n w MvPolynomial.X (fun _ => false) (pm q)).1)
    (fun q => (rowPair n w MvPolynomial.X (fun _ => false) (pm q)).2)
    (fun q => n + 1 - (2 * n - wideShift w (fun _ => false) (pm q))) (fun _ => 0)
    (fun q => by
      rw [hget q]
      exact ⟨RankOneCoord.koszulPlain (hasDegree_rowPair_fst n w _ _)
        ((hasDegree_rowPair_snd n w _ _).congr (by ring))⟩)
  have hL₀ : w.length = 0 ∨ T₀.map (fun q => complex.Piece.ofFactorization q.2) ≠ [] := by
    by_cases hw : w = []
    · exact Or.inl (by rw [hw]; rfl)
    · exact Or.inr fun h =>
        plainMarks_ne_nil w hw (List.map_eq_nil_iff.1 (List.map_eq_nil_iff.1 h))
  obtain ⟨S, C, hdeg, hzero, hedge⟩ := complex.exists_splitting_cube_coord
    (T₀.map fun q => complex.Piece.ofFactorization q.2) S₀ hdeg₀ (fun t => (hC₀ t).some)
    w.length (rowSplit n w)
    (fun j b => rowFst (rowAlpha n w j) (rowBeta w j) (!(w.get j).2) b)
    (fun j b => rowSnd (rowBeta w j) (rowGamma w j) (!(w.get j).2) b)
    (fun j b => rowOdd n (!(w.get j).2) b) (fun j b => rowShift n (!(w.get j).2) b)
    (fun j b => koszulRowCoord n _ _ _ (!(w.get j).2) b)
    (fun j => if (!(w.get j).2) = true then rowBeta w j else 1)
    (fun j => if (!(w.get j).2) = true then 1 else rowBeta w j)
    (fun j b b' h => koszulRowSplitting_mat_eq_zero n _ _ _ _ h)
    (fun j x => koszulRowCoord_mat n _ _ _ _ x) hL₀ (rowPieces n w)
    (by
      rw [List.map_map]
      rfl)
  -- the marks in the order of the tensor factors
  have hN : T₀.length + w.length = (plainMarks w).length + w.length := by rw [hlen]
  let σ' : Fin (T₀.length + w.length) ≃ Mark w := (finCongr hN).trans σ
  have hσ'₁ : ∀ i : Fin w.length, σ' (Fin.castLE (Nat.le_add_left _ _) i) = secondMark w i :=
    fun i => hσ₁ i
  have hσ'₂ : ∀ q : Fin T₀.length, σ' ⟨w.length + q, by have := q.isLt; omega⟩ = pm q :=
    fun q => hσ₂ (Fin.cast hlen q)
  have hcases : ∀ r : Mark w,
      (∃ i : Fin w.length, σ'.symm r = Fin.castLE (Nat.le_add_left _ _) i ∧ r = secondMark w i) ∨
      ∃ q : Fin T₀.length, σ'.symm r = ⟨w.length + q, by have := q.isLt; omega⟩ ∧ r = pm q ∧
        ∀ j, r ≠ secondMark w j := by
    intro r
    by_cases hx : (σ'.symm r).val < w.length
    · refine Or.inl ⟨⟨(σ'.symm r).val, hx⟩, Fin.ext rfl, ?_⟩
      rw [← hσ'₁ ⟨(σ'.symm r).val, hx⟩]
      exact (σ'.apply_symm_apply r).symm.trans (congrArg σ' (Fin.ext rfl))
    · have hlt := (σ'.symm r).isLt
      have hq : (σ'.symm r).val - w.length < T₀.length := by omega
      have hr : r = pm ⟨(σ'.symm r).val - w.length, hq⟩ := by
        rw [← hσ'₂ ⟨(σ'.symm r).val - w.length, hq⟩]
        exact (σ'.apply_symm_apply r).symm.trans (congrArg σ' (Fin.ext (by
          show (σ'.symm r).val = w.length + ((σ'.symm r).val - w.length)
          omega)))
      refine Or.inr ⟨⟨(σ'.symm r).val - w.length, hq⟩, Fin.ext (by
        show (σ'.symm r).val = w.length + ((σ'.symm r).val - w.length)
        omega), hr, ?_⟩
      have hmem : r ∈ plainMarks w := by
        rw [hr]
        exact List.get_mem _ _
      exact (mem_plainMarks w).1 hmem
  -- the pairs at the vertices are the Koszul pairs of the resolutions
  have hA : ∀ (t : Fin w.length → Bool) (r : Mark w),
      (if r ∈ orientedMarks w t then
          -complex.cubeVec (fun q => (rowPair n w MvPolynomial.X (fun _ => false) (pm q)).1)
            w.length (fun j b => rowFst (rowAlpha n w j) (rowBeta w j) (!(w.get j).2) b) t
            (σ'.symm r)
        else complex.cubeVec (fun q => (rowPair n w MvPolynomial.X (fun _ => false) (pm q)).1)
          w.length (fun j b => rowFst (rowAlpha n w j) (rowBeta w j) (!(w.get j).2) b) t
          (σ'.symm r)) =
        (rowPair n w MvPolynomial.X (vertexRes w t) r).1 := by
    intro t r
    rcases hcases r with ⟨i, hx, rfl⟩ | ⟨q, hx, hr, hne⟩
    · rw [hx, complex.cubeVec_castLE, rowPair_secondMark_eq_row]
      simp only [secondMark_mem_orientedMarks]
      have hv : vertexRes w t i = (t i == !(w.get i).2) := rfl
      rw [hv]
      unfold rowAlpha rowBeta
      generalize (w.get i).2 = p
      generalize t i = b
      cases p <;> cases b <;> simp [rowFst]
    · rw [if_neg (notMem_orientedMarks w t r hne), hx, complex.cubeVec_add, ← hr]
      exact congrArg Prod.fst (rowPair_eq_of_forall_ne n w _ _ _ r hne)
  have hB : ∀ (t : Fin w.length → Bool) (r : Mark w),
      (if r ∈ orientedMarks w t then
          -complex.cubeVec (fun q => (rowPair n w MvPolynomial.X (fun _ => false) (pm q)).2)
            w.length (fun j b => rowSnd (rowBeta w j) (rowGamma w j) (!(w.get j).2) b) t
            (σ'.symm r)
        else complex.cubeVec (fun q => (rowPair n w MvPolynomial.X (fun _ => false) (pm q)).2)
          w.length (fun j b => rowSnd (rowBeta w j) (rowGamma w j) (!(w.get j).2) b) t
          (σ'.symm r)) =
        (rowPair n w MvPolynomial.X (vertexRes w t) r).2 := by
    intro t r
    rcases hcases r with ⟨i, hx, rfl⟩ | ⟨q, hx, hr, hne⟩
    · rw [hx, complex.cubeVec_castLE, rowPair_secondMark_eq_row]
      simp only [secondMark_mem_orientedMarks]
      have hv : vertexRes w t i = (t i == !(w.get i).2) := rfl
      rw [hv]
      unfold rowBeta rowGamma
      generalize (w.get i).2 = p
      generalize t i = b
      cases p <;> cases b <;> simp [rowSnd]
    · rw [if_neg (notMem_orientedMarks w t r hne), hx, complex.cubeVec_add, ← hr]
      exact congrArg Prod.snd (rowPair_eq_of_forall_ne n w _ _ _ r hne)
  have hK : ∀ (t : Fin w.length → Bool) (r : Mark w),
      complex.cubeVec (fun q => (n : ℤ) + 1 - (2 * n - wideShift w (fun _ => false) (pm q)))
          w.length (fun j b => rowOdd n (!(w.get j).2) b) t (σ'.symm r) =
        1 - n + wideShift w (vertexRes w t) r := by
    intro t r
    rcases hcases r with ⟨i, hx, rfl⟩ | ⟨q, hx, hr, hne⟩
    · rw [hx, complex.cubeVec_castLE, wideShift_secondMark]
      have hv : vertexRes w t i = (t i == !(w.get i).2) := rfl
      rw [hv]
      generalize (w.get i).2 = p
      generalize t i = b
      cases p <;> cases b <;> simp [rowOdd] <;> ring
    · rw [hx, complex.cubeVec_add, ← hr, wideShift_of_forall_ne w _ r fun j => (hne j).symm,
        wideShift_of_forall_ne w _ r fun j => (hne j).symm]
      ring
  have h1 : ∀ t, S.deg t = cubeDegree w (vertexRes w t) := by
    intro t
    rw [hdeg t, cubeDegree_vertexRes]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine (koszulRowSplitting_deg n _ _ _ (!(w.get j).2) (t j)).trans ?_
    generalize (w.get j).2 = p
    generalize t j = b
    cases p <;> cases b <;> simp [rowCohDeg]
  have h2 : ∀ t x, (C t).reindexLin σ' (wideCount w t) (orientedMarks w t) ((S.obj t).d x) =
      wedge (fun r => (rowPair n w MvPolynomial.X (vertexRes w t) r).1)
          ((C t).reindexLin σ' (wideCount w t) (orientedMarks w t) x) +
        contract (fun r => (rowPair n w MvPolynomial.X (vertexRes w t) r).2)
          ((C t).reindexLin σ' (wideCount w t) (orientedMarks w t) x) := by
    intro t x
    rw [ExteriorCoord.reindexLin_d, funext (hA t), funext (hB t)]
  have h3 : ∀ t (e : ZMod 2) (j : ℤ) x, (S.obj t).IsHomogeneous e j x ↔
      ∀ I : Finset (Mark w),
        ((I.card : ZMod 2) ≠ e → (C t).reindexLin σ' (wideCount w t) (orientedMarks w t) x I = 0) ∧
        HasDegree ((C t).reindexLin σ' (wideCount w t) (orientedMarks w t) x I)
          (j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w (vertexRes w t) I) := by
    intro t e j x
    rw [(C t).isHomogeneous_iff_reindexLin σ' (wideCount w t) (orientedMarks w t) e j x]
    refine forall_congr' fun I => ?_
    have hsum : ∑ r ∈ I, complex.cubeVec
          (fun q => (n : ℤ) + 1 - (2 * n - wideShift w (fun _ => false) (pm q)))
          w.length (fun j b => rowOdd n (!(w.get j).2) b) t (σ'.symm r) =
        (1 - n) * (I.card : ℤ) + (qShift w (vertexRes w t) I - qShift w (vertexRes w t) ∅) := by
      rw [Finset.sum_congr rfl fun r _ => hK t r, Finset.sum_add_distrib, Finset.sum_const,
        sum_wideShift, nsmul_eq_mul]
      ring
    have hshift : complex.cubeShift (∑ _q : Fin T₀.length, (0 : ℤ)) w.length
          (fun j b => rowShift n (!(w.get j).2) b) t =
        (n - 1) * writhe w - 2 * ((Finset.univ.filter fun j : Fin w.length =>
          vertexRes w t j = true ∧ (w.get j).2 = false).card : ℤ) := by
      rw [complex.cubeShift_eq, Finset.sum_const_zero, zero_add, ← sum_rowShift]
      refine Finset.sum_congr rfl fun j _ => ?_
      generalize (w.get j).2 = p
      generalize t j = b
      cases p <;> cases b <;> simp [rowShift]
      ring
    have hd : j - complex.cubeShift (∑ _q : Fin T₀.length, (0 : ℤ)) w.length
          (fun j b => rowShift n (!(w.get j).2) b) t -
        ∑ r ∈ I, complex.cubeVec
          (fun q => (n : ℤ) + 1 - (2 * n - wideShift w (fun _ => false) (pm q)))
          w.length (fun j b => rowOdd n (!(w.get j).2) b) t (σ'.symm r) =
        j + m - n * writhe w + (n - 1) * (I.card : ℤ) - qShift w (vertexRes w t) I := by
      rw [hsum, hshift, qShift_empty]
      ring
    rw [hd]
  have h5 : ∀ t j, t j = false → ∀ x I,
      (C (Function.update t j true)).reindexLin σ' (wideCount w (Function.update t j true))
          (orientedMarks w (Function.update t j true))
          ((S.mat t (Function.update t j true)).1 x) I =
        (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ vertexRes w t l = true).card *
          (if decide (secondMark w j ∈ I) = (w.get j).2 then chiFactor w MvPolynomial.X j
            else 1) * (C t).reindexLin σ' (wideCount w t) (orientedMarks w t) x I := by
    intro t j hj x I
    have hmem : Fin.castLE (Nat.le_add_left w.length T₀.length) j ∈ I.map σ'.symm.toEmbedding ↔
        secondMark w j ∈ I := by
      rw [Finset.mem_map_equiv, Equiv.symm_symm, hσ'₁]
    have hsign : (((∑ l ∈ Finset.univ.filter (· < j), (rowSplit n w l).2.deg (t l)).negOnePow :
          ℤ) : MvPolynomial (Mark w) ℚ) =
        (-1) ^ (Finset.univ.filter fun l : Fin w.length => l < j ∧ vertexRes w t l = true).card := by
      rw [← negOnePow_sum_deg_lt]
      congr 3
      refine Finset.sum_congr rfl fun l _ => ?_
      refine (koszulRowSplitting_deg n _ _ _ (!(w.get l).2) (t l)).trans ?_
      generalize (w.get l).2 = p
      generalize t l = b
      cases p <;> cases b <;> simp [rowCohDeg]
    have hchi : chiFactor w MvPolynomial.X j = -rowBeta w j := chiFactor_eq_neg w j
    have htw := twist_edge_sign w (rowBeta w j) t j hj I
    rw [ExteriorCoord.reindexLin_map (C t) (C (Function.update t j true))
      (S.mat t (Function.update t j true)).1
      (fun J => (((∑ l ∈ Finset.univ.filter (· < j), (rowSplit n w l).2.deg (t l)).negOnePow :
          ℤ) : MvPolynomial (Mark w) ℚ) *
        (if Fin.castLE (Nat.le_add_left w.length T₀.length) j ∈ J then
          (if (!(w.get j).2) = true then 1 else rowBeta w j)
        else (if (!(w.get j).2) = true then rowBeta w j else 1)))
      (hedge t j hj) σ' (wideCount w t) (wideCount w (Function.update t j true))
      (orientedMarks w t) (orientedMarks w (Function.update t j true)) x I]
    rw [if_congr hmem rfl rfl, hsign, hchi, ← htw]
    ring
  exact ⟨S, fun t => (C t).reindexLin σ' (wideCount w t) (orientedMarks w t), h1, h2, h3, hzero, h5⟩

end Rasmussen

end KhovanovRozansky
