/-
The generators of the capped mirrored code.
-/
import Canon.Lemmas.FloerTheory.DiagonalPiece.Matrix
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Mirror.Code

/-!
# The generators of the capped mirrored code

A generator of the mirrored code, reflected and capped by the diagonal piece, is a generator of the
code with a path from its idempotent, and the structure is that of the free module of the code.

## Main definitions

* `FloerTheory.BorderedUniqueness.Mirror.cappedGenerators`: the generators.

## Main results

* `FloerTheory.BorderedUniqueness.Mirror.typeDMatrix_submatrix_cappedGenerators`: the structure.
-/

noncomputable section

namespace FloerTheory.BorderedUniqueness.Mirror

open BorderedFloer BorderedFloer.LoopExchange BorderedFloer.CodeGluing BorderedFloer.CurveTwist
  BorderedFloer.CurvePairing BorderedFloer.CurveClassification HeegaardFloer
  FloerTheory.DiagonalPiece

variable {m g : ℕ} {p₀ : Fin m} {edge₀ : Fin m × ZMod 4 → Fin m × ZMod 4}
  {P₀ : Finset (Fin m × ZMod 4)} {low₀ : Fin m → Fin g ⊕ Fin 2} {up₀ : Fin m → Fin (g + 1)}
  {N : TypeD (BorderedGenerators p₀ low₀ up₀)}

/-- The row of the crossing of a generator with a path from its idempotent. -/
theorem generatorIdem_exchange_add_one (hi : ∀ x, N.idem x = generatorIdem low₀ x.1)
    (z : FreeGen N) : generatorIdem (exchangeLow low₀) z.1.1.1 + 1 = z.1.2.start := by
  rw [generatorIdem_exchange z.1.1.2, ← z.2, hi]
  generalize generatorIdem low₀ z.1.1.1 = i
  revert i
  decide

/-- A generator with a path from its idempotent as a generator of the capped mirrored code. -/
def cappedBasis (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (z : FreeGen N) :
    BorderedGenerators (oldPoint p₀) (low up₀) (DiagonalPiece.up (exchangeLow low₀)) :=
  ⟨capGenerator z.1.1.1 z.1.2,
    isBorderedGenerator_capGenerator (isBorderedGenerator_exchange.2 z.1.1.2)
      (generatorIdem_exchange_add_one hi z)⟩

/-- They are all generators, each once. -/
theorem bijective_cappedBasis (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) :
    Function.Bijective (cappedBasis hi) := by
  refine ⟨fun z z' e => ?_, fun y => ?_⟩
  · obtain ⟨h₁, h₂⟩ := capGenerator_inj.1 (Subtype.ext_iff.1 e)
    exact Subtype.ext (Prod.ext (Subtype.ext h₁) h₂)
  · obtain ⟨x, q, hx, hq, e⟩ := exists_capGenerator y.2
    have hx' := isBorderedGenerator_exchange.1 hx
    refine ⟨⟨(⟨x, hx'⟩, q), ?_⟩, Subtype.ext e⟩
    show N.idem ⟨x, hx'⟩ = q.start
    rw [hi, ← hq, generatorIdem_exchange hx']
    generalize generatorIdem low₀ x = i
    revert i
    decide

/-- **The generators of the capped mirrored code.** -/
def cappedGenerators (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) :
    FreeGen N ≃
      BorderedGenerators (oldPoint p₀) (low up₀) (DiagonalPiece.up (exchangeLow low₀)) :=
  Equiv.ofBijective (cappedBasis hi) (bijective_cappedBasis hi)

/-- The generators of a capped generator. -/
theorem coe_cappedGenerators (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (z : FreeGen N) :
    (cappedGenerators (p₀ := p₀) hi z).1 = capGenerator z.1.1.1 z.1.2 :=
  rfl

/-- A capped generator has the idempotent at the end of its path. -/
theorem generatorIdem_cappedGenerators (hi : ∀ x, N.idem x = generatorIdem low₀ x.1)
    (z : FreeGen N) :
    generatorIdem (low up₀) (cappedGenerators (p₀ := p₀) hi z).1 = z.1.2.stop :=
  generatorIdem_capGenerator

variable (h : IsLoopCode p₀ edge₀ low₀ P₀)
  (hup : ∀ d, ¬IsAlphaEnd p₀ d → up₀ (edge₀ d).1 = up₀ d.1)
  (hi : ∀ x, N.idem x = generatorIdem low₀ x.1) (hδ : N.δ = typeDMatrix p₀ edge₀ low₀ up₀ P₀)

include h hup hi hδ in
/-- **The structure of the capped mirrored code is that of the free module of the code.** -/
theorem typeDMatrix_submatrix_cappedGenerators :
    (typeDMatrix (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
        (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀)))).submatrix
      (cappedGenerators hi) (cappedGenerators hi) = (freeModule N).typeDδ := by
  obtain ⟨N', hi', hδ', hdi, hdδ⟩ := exists_typeD_exchange h.edge_edge hi hδ
  set x' := exchangeGenerators p₀ low₀ up₀
  have hidem : ∀ x, N.idem x = (CurveTwist.dual N').idem (x'.symm x) := fun x => by
    show _ = N'.idem _ + 1
    rw [hdi, Equiv.apply_symm_apply]
    show _ = N.idem x + 1 + 1
    generalize N.idem x = i
    revert i
    decide
  have hmat : ∀ x y, (CurveTwist.dual N').δ (x'.symm x) (x'.symm y) = N.δ x y := fun x y => by
    refine Subtype.ext (Matrix.ext fun a b => ?_)
    show block (dualMatrix N'.δ) a b (x'.symm x) (x'.symm y) = block N.δ a b x y
    rw [block_dualMatrix, Matrix.transpose_apply, hdδ]
    show block (dualMatrix N.δ) _ _ (x' _) (x' _) = _
    rw [block_dualMatrix, Matrix.transpose_apply, Fin.rev_rev, Fin.rev_rev,
      Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  let r : FreeGen N → FreeGen (CurveTwist.dual N') := fun z =>
    ⟨(x'.symm z.1.1, z.1.2), (hidem z.1.1).symm.trans z.2⟩
  have hr : Function.Bijective r := ⟨fun z z' e => Subtype.ext <| Prod.ext
      (x'.symm.injective (congrArg (fun v : FreeGen (CurveTwist.dual N') => v.1.1) e))
      (congrArg (fun v : FreeGen (CurveTwist.dual N') => v.1.2) e :),
    fun z => ⟨⟨(x' z.1.1, z.1.2), by
      show N.idem (x' z.1.1) = _
      rw [hidem, Equiv.symm_apply_apply]
      exact z.2⟩, Subtype.ext <| Prod.ext (x'.symm_apply_apply _) rfl⟩⟩
  have hcap : ∀ z, cappedGenerators hi z = capEquiv hi' (r z) := fun z => Subtype.ext rfl
  have hleft : (freeLeft (CurveTwist.dual N')).submatrix r r = freeLeft N :=
    Matrix.ext fun z z' => by
      show Path.coeff (r z').1.2 ((CurveTwist.dual N').δ (r z').1.1 (r z).1.1 * (r z).1.2.elem) =
        Path.coeff z'.1.2 (N.δ z'.1.1 z.1.1 * z.1.2.elem)
      exact congrArg (fun c => Path.coeff z'.1.2 (c * z.1.2.elem)) (hmat _ _)
  have hright : ∀ c, (freeRight (CurveTwist.dual N') c).submatrix r r = freeRight N c := fun c =>
    Matrix.ext fun z z' => if_congr x'.symm.injective.eq_iff rfl rfl
  have hmul : ∀ A B : Matrix (FreeGen (CurveTwist.dual N')) (FreeGen (CurveTwist.dual N')) (ZMod 2),
      (A * B).submatrix r r = A.submatrix r r * B.submatrix r r := fun A B =>
    (Matrix.submatrix_mul_equiv A B r (Equiv.ofBijective r hr) r).symm
  have hdAt : ∀ i, ((freeModule (CurveTwist.dual N')).dAt i).submatrix r r =
      (freeModule N).dAt i := fun i => Matrix.ext fun z z' =>
    if_congr Iff.rfl (congrFun (congrFun hleft z) z') rfl
  have key : (typeDMatrix (oldPoint p₀) (edge p₀ (exchangeEdge p₀ edge₀)) (low up₀)
        (DiagonalPiece.up (exchangeLow low₀)) (marked p₀ (P₀.image (exchangeCorner p₀)))).submatrix
      (cappedGenerators hi) (cappedGenerators hi) =
      (freeModule (CurveTwist.dual N')).typeDδ.submatrix r r := by
    rw [← typeDMatrix_submatrix (isLoopCode_exchange h) (up_exchangeEdge hup) hi' hδ']
    exact Matrix.ext fun z z' => by simp only [Matrix.submatrix_apply, hcap]
  have hblock : ∀ a b, block ((freeModule (CurveTwist.dual N')).typeDδ.submatrix r r) a b =
      (block (freeModule (CurveTwist.dual N')).typeDδ a b).submatrix r r := fun _ _ => rfl
  rw [key]
  refine matrix_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> rw [hblock] <;>
    simp only [TorusModule.typeDδ, block_ofParts_00, block_ofParts_11, block_ofParts_01,
      block_ofParts_12, block_ofParts_23, block_ofParts_02, block_ofParts_13, block_ofParts_03,
      hdAt, Matrix.submatrix_zero, Pi.zero_apply, hmul] <;>
    simp only [freeModule, hright]

end FloerTheory.BorderedUniqueness.Mirror
