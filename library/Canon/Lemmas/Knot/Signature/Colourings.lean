/-
Fox colourings and the symmetrised Seifert matrix.
-/
import Canon.Lemmas.Braid.ClosedBraidDeterminant
import Canon.Lemmas.Burau.ColouringHom
import Canon.Lemmas.Knot.BranchedCoverHomology
import Canon.Lemmas.Knot.EquivalentColourings

/-!
# Fox colourings and the symmetrised Seifert matrix

Let `S` be a Seifert matrix of a link `L` of `ℝ³` and `P` a diagram of `L`.  The Fox colourings
of `P` modulo `p` are a constant colouring plus a vector over `ℤ/p` that `S + Sᵀ` kills.  For
`p` prime their number is thus `p ^ (1 + d)`, `d` the nullity of `S + Sᵀ` modulo `p`.

The link is the closed braid of a word.  The colouring group of the braid is the cokernel of
`S + Sᵀ` (`Braid.IsClosedBraidFrom.exists_isPresentationMatrix_addEquiv`), and its homomorphisms
to `ℤ/p` are the colourings that vanish on the first strand
(`Burau.card_addMonoidHom_colouringRelations`).

## Main results

* `Matrix.natCard_addMonoidHom_quotient_range_mulVecLin`: the homomorphisms from the cokernel of
  an integer matrix to `ℤ/p` are the vectors that the transposed matrix kills modulo `p`.
* `Knot.IsSeifertMatrix.numFoxColourings_eq_mul_natCard_ker`: the number of colourings.
-/

open scoped Manifold LaurentPolynomial Matrix
open LaurentPolynomial

namespace Matrix

/-- The homomorphisms from the cokernel of an integer matrix `M` to `ℤ/p` are as many as the
vectors over `ℤ/p` killed by the transpose of `M`. -/
theorem natCard_addMonoidHom_quotient_range_mulVecLin {s r : ℕ} (M : Matrix (Fin s) (Fin r) ℤ)
    (p : ℕ) :
    Nat.card (((Fin s → ℤ) ⧸ LinearMap.range M.mulVecLin) →+ ZMod p) =
      Nat.card {x : Fin s → ZMod p // M.transpose.map Int.cast *ᵥ x = 0} := by
  have key : ∀ f : (Fin s → ℤ) →+ ZMod p,
      (LinearMap.range M.mulVecLin).toAddSubgroup ≤ f.ker ↔
        M.transpose.map Int.cast *ᵥ (fun i => f (Pi.single i 1)) = 0 := by
    intro f
    have hcol : ∀ j, f (M *ᵥ Pi.single j 1) =
        (M.transpose.map Int.cast *ᵥ fun i => f (Pi.single i 1)) j := by
      intro j
      rw [AddMonoidHom.pi_int_apply f, mulVec_single_one]
      simp [mulVec, dotProduct, zsmul_eq_mul]
    constructor
    · intro h
      funext j
      rw [← hcol]
      exact AddMonoidHom.mem_ker.1 (h ⟨Pi.single j 1, rfl⟩)
    · rintro h _ ⟨v, rfl⟩
      show f (M.mulVecLin v) = 0
      have h2 : f (M.mulVecLin v) = ∑ j, v j • f (M.mulVecLin (Pi.single j 1)) :=
        AddMonoidHom.pi_int_apply (f.comp M.mulVecLin.toAddMonoidHom) v
      rw [h2]
      simp only [mulVecLin_apply, hcol, h, Pi.zero_apply, smul_zero, Finset.sum_const_zero]
  refine Nat.card_congr
    { toFun := fun g => ⟨fun i => g (Submodule.Quotient.mk (Pi.single i 1)),
        (key (g.comp (LinearMap.range M.mulVecLin).mkQ.toAddMonoidHom)).1 fun v hv => by
          simp [(Submodule.Quotient.mk_eq_zero _).2 hv]⟩
      invFun := fun x => ((LinearMap.range M.mulVecLin).liftQ
        ((Pi.basisFun ℤ (Fin s)).constr ℤ x.1) fun v hv => LinearMap.mem_ker.2
          (AddMonoidHom.mem_ker.1 ((key
            ((Pi.basisFun ℤ (Fin s)).constr ℤ x.1).toAddMonoidHom).2 (by
              simp only [LinearMap.toAddMonoidHom_coe, Pi.constr_basisFun_single]
              exact x.2) hv))).toAddMonoidHom
      left_inv := fun g => ?_
      right_inv := fun x => ?_ }
  · refine AddMonoidHom.ext fun q => ?_
    obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    have h2 := AddMonoidHom.pi_int_apply
      (g.comp (LinearMap.range M.mulVecLin).mkQ.toAddMonoidHom) v
    simp only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Submodule.mkQ_apply] at h2
    simp only [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply]
    rw [h2, Module.Basis.constr_apply_fintype]
    simp
  · ext i
    simp only [LinearMap.toAddMonoidHom_coe, Submodule.liftQ_apply, Pi.constr_basisFun_single]

end Matrix

namespace Knot

open Diagram

/-- **Fox colourings from a Seifert matrix.**  Every diagram of a link of `ℝ³` with a Seifert
matrix `S` has `p` times as many Fox colourings modulo `p` as there are vectors over `ℤ/p`
killed by `S + Sᵀ`. -/
theorem IsSeifertMatrix.numFoxColourings_eq_mul_natCard_ker {m : ℕ}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) (m + 1)} {r : ℕ} {S : Matrix (Fin r) (Fin r) ℤ}
    (hS : IsSeifertMatrix L S) {P : PD} {o : P.Orientation} (hP : P.IsDiagramOf o L) (p : ℕ) :
    P.numFoxColourings p =
      p * Nat.card {x : Fin r → ZMod p // (S + S.transpose).map Int.cast *ᵥ x = 0} := by
  have hPS : P.IsDiagramOfSphere o L.toSphere := ⟨L, Link.IsotopicB.refl _, hP⟩
  obtain ⟨N, w, L₀, hw, hL₀, hK, hPL, -⟩ :=
    Link.exists_isClosedBraid_isDiagramOf_closureDiagram m.succ_pos hPS
  obtain ⟨F, ν, ⟨hF, hint, hedge, hν, h1, ho⟩, hon⟩ := hS
  have hS₀ : IsSeifertMatrix L₀ S :=
    exists_seifertSurface_of_isotopic (Link.isotopic_toSphere_iff.1 hK) hF hint hedge hν h1 ho hon
  rw [hL₀.numFoxColourings_eq_numFixed hPL, ← Burau.card_addMonoidHom_colouringRelations,
    mul_comm]
  obtain ⟨f, hf⟩ := hL₀
  obtain ⟨y, φ, hφ, hpres, ⟨E⟩⟩ := hf.exists_isPresentationMatrix_addEquiv hw hS₀
  obtain ⟨e⟩ := Alexander.nonempty_addEquiv_quotient_T_add_one hpres
  rw [Alexander.map_eval₂_neg_one_smul_sub_transpose] at e
  congr 1
  rw [Nat.card_congr ((E.trans e).addMonoidHomCongrLeft).toEquiv,
    Matrix.natCard_addMonoidHom_quotient_range_mulVecLin]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun x => ?_)
  have hmap : (-(S + S.transpose)).transpose.map Int.cast =
      -((S + S.transpose).map Int.cast : Matrix (Fin r) (Fin r) (ZMod p)) := by
    ext i j
    simp [add_comm]
  rw [hmap, Matrix.neg_mulVec, neg_eq_zero]

end Knot
