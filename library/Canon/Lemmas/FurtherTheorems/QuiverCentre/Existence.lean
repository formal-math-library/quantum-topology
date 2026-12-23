/-
The quantum Frobenius map of a quiver into the algebra before localisation.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Induction
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.LoopLarge
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.MatrixFibres
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Descent
import Canon.Lemmas.FurtherTheorems.QuiverCentre.Frobenius
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionLastRow

/-!
# The quantum Frobenius map exists

The Frobenius embedding of the localised algebra restricts to `O(M_fr(Q, d))`.  There the factor
`(q - q⁻¹)^ℓ` on the arrows can be removed, so that the coordinates of an arrow between different
vertices and those in the last row of a loop go to `ℓ`-th powers.

* `FurtherTheorems.QuiverCentre.arrowScale`: the change of the factor.
* `FurtherTheorems.QuiverCentre.exists_frobeniusMap`: the map.
-/

noncomputable section

namespace FurtherTheorems.QuiverCentre

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver FurtherTheory.QuiverAzumaya

variable (Q : SourceTargetQuiver.{0, 0}) [DecidableEq Q.I₀] (d : Q.I₀ → ℕ)

/-- The factor of an arrow: `c` if it joins different vertices, in the direction of the quiver. -/
def arrowFactor (c : ℂ) : Q.I₁ ⊕ Q.I₁ → ℂ
  | .inl e => if Q.s e = Q.t e then 1 else c
  | .inr _ => 1

/-- The homomorphism that multiplies the coordinates of the arrows between different vertices
by `c`. -/
def arrowScale (c : ℂ) : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuiverCoordinateRing ℂ Q d :=
  MvPolynomial.aeval (σ := Q.Entry d) (S₁ := QuiverCoordinateRing ℂ Q d) fun e =>
    arrowFactor Q c e.1 • QuiverCoordinateRing.gen ℂ Q d e.1 e.2.1 e.2.2

variable {Q d}

/-- Its values on the coordinates. -/
theorem arrowScale_gen (c : ℂ) (x : Q.I₁ ⊕ Q.I₁) (i : Fin (d (Q.doubledSource x)))
    (j : Fin (d (Q.doubledTarget x))) :
    arrowScale Q d c (QuiverCoordinateRing.gen ℂ Q d x i j) =
      arrowFactor Q c x • QuiverCoordinateRing.gen ℂ Q d x i j :=
  MvPolynomial.aeval_X (R := ℂ) (S₁ := QuiverCoordinateRing ℂ Q d) (fun e : Q.Entry d =>
    arrowFactor Q c e.1 • QuiverCoordinateRing.gen ℂ Q d e.1 e.2.1 e.2.2) ⟨x, (i, j)⟩

/-- Inverse numbers give inverse factors. -/
theorem arrowFactor_mul {c c' : ℂ} (h : c * c' = 1) (x : Q.I₁ ⊕ Q.I₁) :
    arrowFactor Q c x * arrowFactor Q c' x = 1 := by
  rcases x with e | e
  · simp only [arrowFactor]
    split_ifs <;> simp [h]
  · simp [arrowFactor]

/-- Inverse numbers give inverse homomorphisms. -/
theorem arrowScale_arrowScale {c c' : ℂ} (h : c * c' = 1) (f : QuiverCoordinateRing ℂ Q d) :
    arrowScale Q d c (arrowScale Q d c' f) = f := by
  have e : (arrowScale Q d c).comp (arrowScale Q d c') = AlgHom.id ℂ _ :=
    MvPolynomial.algHom_ext fun x => by
      show arrowScale Q d c (arrowScale Q d c' (QuiverCoordinateRing.gen ℂ Q d x.1 x.2.1 x.2.2)) =
        QuiverCoordinateRing.gen ℂ Q d x.1 x.2.1 x.2.2
      rw [arrowScale_gen, map_smul, arrowScale_gen, smul_smul, mul_comm, arrowFactor_mul h,
        one_smul]
  exact DFunLike.congr_fun e f

variable [LinearOrder Q.I₁] {q : ℂˣ} {ℓ : ℕ}

/-- The last row of the matrix of `ℓ`-th powers of a loop. -/
theorem frobMatrix_last (hq : IsPrimitiveRoot (q : ℂ) ℓ) (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    {x : Q.I₁ ⊕ Q.I₁} (hx : Q.doubledSource x = Q.doubledTarget x) {i} (hi : IsTop i) (j) :
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j =
      LocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ := by
  rcases x with e | e
  · have he : Q.s e = Q.t e := hx
    simp only [frobMatrix, dif_pos he]
    exact (congrArg (loopHomLeft q Q d e he) (reflectionCoeff_last hq hℓ hℓ1 hi _)).trans
      ((map_pow _ _ _).trans (congrArg (· ^ ℓ) (reflectionLift_gen _ _ _ _ _)))
  · have he : Q.s e = Q.t e := hx.symm
    simp only [frobMatrix, dif_pos he]
    exact (congrArg (loopHomRight q Q d e he) (reflectionCoeff_last hq hℓ hℓ1
      (i := Fin.cast (congrArg d he.symm) i) (fun m => hi (Fin.cast (congrArg d he) m)) _)).trans
        ((map_pow _ _ _).trans (congrArg (· ^ ℓ) (reflectionLift_gen _ _ _ _ _)))

/-- The matrix of an arrow between different vertices consists of multiples of `ℓ`-th powers. -/
theorem frobMatrix_arrow {x : Q.I₁ ⊕ Q.I₁} (hx : Q.doubledSource x ≠ Q.doubledTarget x) (i j) :
    frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j =
      arrowFactor Q (((q : ℂ) - ↑q⁻¹) ^ ℓ) x •
        LocalizedQuantumQuiverAlgebra.gen q Q d x i j ^ ℓ := by
  rcases x with e | e
  · have he : Q.s e ≠ Q.t e := hx
    simp only [frobMatrix, dif_neg he, Matrix.of_apply, arrowFactor, if_neg he]
  · have he : Q.s e ≠ Q.t e := hx.symm
    simp only [frobMatrix, dif_neg he, Matrix.of_apply, arrowFactor, one_smul]

variable [Fintype Q.I₀] [Fintype Q.I₁]

/-- **The quantum Frobenius map exists.** -/
theorem exists_frobeniusMap (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ∃ Fr : QuiverCoordinateRing ℂ Q d →ₐ[ℂ] QuantumQuiverAlgebra q Q d,
      (∀ x, Q.doubledSource x ≠ Q.doubledTarget x → ∀ i j,
        Fr (QuiverCoordinateRing.gen ℂ Q d x i j) = QuantumQuiverAlgebra.gen q Q d x i j ^ ℓ) ∧
      (∀ x, Q.doubledSource x = Q.doubledTarget x → ∀ i, IsTop i → ∀ j,
        Fr (QuiverCoordinateRing.gen ℂ Q d x i j) = QuantumQuiverAlgebra.gen q Q d x i j ^ ℓ) ∧
      Function.Injective Fr ∧ Fr.range = Subalgebra.center ℂ (QuantumQuiverAlgebra q Q d) ∧
      (∀ x, IsEquivariantMatrix ℓ ((QuiverCoordinateRing.gen ℂ Q d x).map Fr)) ∧
      ∀ f, toDetLocalized Q d q (Fr (arrowScale Q d (((q : ℂ) - ↑q⁻¹) ^ ℓ) f)) =
        frobeniusEmbedding Q d hℓ hℓ1 hq (toFramed f) := by
  have hc : ∀ (z : FramedCoordinateRing ℂ Q d) (a : DetLocalizedQuantumQuiverAlgebra q Q d),
      frobeniusEmbedding Q d hℓ hℓ1 hq z * a = a * frobeniusEmbedding Q d hℓ hℓ1 hq z :=
    fun z a => (Subalgebra.mem_center_iff.1
      (frobeniusEmbedding_mem_center Q d hℓ hℓ1 hq z) a).symm
  have H : HasMatrixFibres hℓ hℓ1 hq hc := hasMatrixFibres_of_hasLargeModules hℓ hℓ1 hq hc
    (hasLargeModules_of_hasLargeLoops hℓ hℓ1 hq (fun N => hasLargeLoops hℓ hℓ1 hq
      (hasLargeEdges_of_isPrimitiveRoot hℓ hℓ1 hq N N)) Q d)
  obtain ⟨Fr, hFr, hinj, hrange⟩ := exists_frobenius H
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  have hL : ∀ a, L (toLocalized q Q d a) = toDetLocalized Q d q a := fun a =>
    DFunLike.congr_fun (quiverAlgHom_ext (φ := L.toAlgHom.comp (toLocalized q Q d)) fun x i j =>
      (congrArg L (toLocalized_gen q Q d x i j)).trans
        ((DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d x i j).trans
          (quiverLift_gen _ _ x i j).symm)) a
  have hloc : Function.Injective (toLocalized q Q d) := fun a b h =>
    H.toDetLocalized_injective ((hL a).symm.trans ((congrArg L h).trans (hL b)))
  have hgen : ∀ x i j, toLocalized q Q d (Fr (QuiverCoordinateRing.gen ℂ Q d x i j)) =
      frobMatrix q Q d ℓ (fun N => reflectionCoeff q N ℓ) x i j := fun x i j =>
    L.injective ((hL _).trans ((hFr _).trans (frobeniusEmbedding_gen hℓ hℓ1 hq x i j)))
  set c : ℂ := ((q : ℂ) - ↑q⁻¹) ^ ℓ
  have hc0 : c ≠ 0 := pow_ne_zero _ (sub_inv_ne_zero_of_odd hℓ hℓ1 hq)
  have hval : ∀ x i j, Fr (arrowScale Q d c⁻¹ (QuiverCoordinateRing.gen ℂ Q d x i j)) =
      arrowFactor Q c⁻¹ x • Fr (QuiverCoordinateRing.gen ℂ Q d x i j) := fun x i j => by
    rw [arrowScale_gen, map_smul]
  refine ⟨Fr.comp (arrowScale Q d c⁻¹), fun x hx i j => hloc ?_, fun x hx i hi j => hloc ?_,
    hinj.comp (Function.LeftInverse.injective (g := arrowScale Q d c)
      (arrowScale_arrowScale (mul_inv_cancel₀ hc0))), ?_, fun x => ?_, fun f => ?_⟩
  · rw [AlgHom.comp_apply, hval, map_smul, hgen, frobMatrix_arrow hx, smul_smul,
      arrowFactor_mul (inv_mul_cancel₀ hc0), one_smul, map_pow, toLocalized_gen]
  · have h1 : arrowFactor Q c⁻¹ x = 1 := by
      rcases x with e | e
      · exact if_pos hx
      · rfl
    rw [AlgHom.comp_apply, hval, h1, one_smul, hgen, frobMatrix_last hq hℓ hℓ1 hx hi, map_pow,
      toLocalized_gen]
  · rw [← hrange]
    refine le_antisymm (AlgHom.range_comp_le_range _ _) ?_
    rintro _ ⟨f, rfl⟩
    exact ⟨arrowScale Q d c f, congrArg Fr (arrowScale_arrowScale (inv_mul_cancel₀ hc0) f)⟩
  · refine isEquivariantMatrix_of_toLocalized hℓ hℓ1 hq hloc (a := arrowFactor Q c⁻¹ x)
      (Matrix.ext fun i j => ?_)
    exact (congrArg _ (hval x i j)).trans ((map_smul _ _ _).trans (congrArg _ (hgen x i j)))
  · rw [AlgHom.comp_apply, arrowScale_arrowScale (inv_mul_cancel₀ hc0), hFr]

end FurtherTheorems.QuiverCentre
