/-
The weights of the algebras of quantum differential operators on a quiver and quantum Frobenius.
-/
import Canon.Lemmas.FurtherNotions.QuantumQuiver.TotalWeights
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.Assembly
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.PowerGauge
import Canon.Lemmas.FurtherProofs.QuiverAzumaya.QuiverMatrix
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding

/-!
# Quantum Frobenius of a quiver and the weights

The quantum Frobenius embedding takes a coordinate function of weight `x` to a vector of weight
`ℓ x`, before and after localisation.

## Main results

* `FurtherNotions.QuantumQuiver.isWeighted_gen`: the weights of `D_q(Mat(Q, d))`.
* `FurtherNotions.QuantumQuiver.frobeniusEmbedding_gen_mem`, `quiverPowers_mem`: quantum Frobenius.
-/

noncomputable section

open QuantumGroup QuantumGroup.QuiverFrobenius SourceTargetQuiver FurtherProofs.QuiverAzumaya

namespace FurtherNotions.QuantumQuiver

variable {Q : SourceTargetQuiver.{0, 0}} [DecidableEq Q.I₀] [LinearOrder Q.I₁] {d : Q.I₀ → ℕ}
  {q : ℂˣ}

/-- The generators give the weights of `D_q(Mat(Q, d))` for its standard action. -/
theorem isWeighted_gen {ρ : QuantumGlModuleAlgebra q d (QuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (QuantumQuiverAlgebra.gen q Q d) ρ) :
    IsWeighted ρ (QuantumQuiverAlgebra.gen q Q d) ⊥ where
  gauged v x := actionHom_gen hρ v x
  adjoin_eq_top := adjoin_range_entry_gen
  act_mem v h a ha := by
    rw [(Submodule.mem_bot _).1 ha, map_zero]
    exact zero_mem _
  exists_torus t := ⟨torusHom q fun w i => t ⟨w, i⟩, fun e => torusHom_gen q _ e.1 e.2.1 e.2.2,
    fun a ha => by
      rw [(Submodule.mem_bot _).1 ha, map_zero]
      exact zero_mem _⟩

omit [DecidableEq Q.I₀] [LinearOrder Q.I₁] in
/-- The powers of the entries of a diagonal matrix. -/
theorem torusMatrix_map_pow {B : Type*} [Ring B] [Algebra ℂ B] (t : ∀ w, Fin (d w) → ℂˣ) (r : Q.I₀)
    {n : ℕ} (hn : n ≠ 0) :
    (torusMatrix t r : Matrix (Fin (d r)) (Fin (d r)) B).map (· ^ n) = torusMatrix (t ^ n) r := by
  ext i j
  rcases eq_or_ne i j with rfl | h
  · simp [torusMatrix]
  · simp [torusMatrix, h, hn]

variable {ℓ : ℕ}

/-- **The matrices of `ℓ`-th powers have `ℓ` times the weights** of the generators. -/
theorem powerMatrices_mem
    {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (v : Q.I₀) (x i j) :
    DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d (powerMatrices Q d q ℓ x i j) ∈
      vertexPiece (quiverMatrix Q d q) v (ℓ • entryWeight v ⟨x, i, j⟩) := by
  have e : entryWeight v ⟨x, i, j⟩ = vertexPart d v
      (Pi.single ⟨Q.doubledSource x, i⟩ 1 - Pi.single ⟨Q.doubledTarget x, j⟩ 1) := by
    rw [map_sub, vertexPart_single, vertexPart_single]
    rfl
  rw [e]
  refine mem_vertexPiece_of_torus (isWeighted_quiverMatrix hρ) v fun t θ hθ => ?_
  let t' : ∀ w, Fin (d w) → ℂˣ := fun w i => t ⟨w, i⟩
  let L := DetLocalizedQuantumQuiverAlgebra.localizationEquiv q Q d
  have hg := map_frobMatrix_gauge hq hℓ hℓ1 (f := L.toAlgHom) (g := θ.comp L.toAlgHom)
    (isExchangeFamily_torusMatrix t') ?_ (fun y => Matrix.ext fun a b => ?_) x
  · have := congrFun (congrFun hg i) j
    rw [torusMatrix_map_pow t' _ hℓ.pos.ne', torusMatrix_map_pow t'⁻¹ _ hℓ.pos.ne',
      Supplements.torusMatrix_mul_mul_apply] at this
    refine this.trans (congrArg (fun z : ℂˣ => (z : ℂ) • _) ?_)
    rw [mul_pow, inv_pow]
    rfl
  · intro y w a b a' b'
    rcases eq_or_ne a' b' with rfl | h
    · simpa [torusMatrix] using Algebra.commute_algebraMap_right (t' w a' : ℂ) _
    · simp [torusMatrix, h]
  · have e := DetLocalizedQuantumQuiverAlgebra.localizationEquiv_gen q Q d y a b
    rw [Supplements.torusMatrix_mul_mul_apply]
    exact (congrArg θ e).trans ((hθ ⟨.inl y, a, b⟩).trans (congrArg _ e.symm))

/-- **Quantum Frobenius multiplies the weights by `ℓ`.** -/
theorem frobeniusEmbedding_gen_mem [Fintype Q.I₁]
    {ρ : QuantumGlModuleAlgebra q d (DetLocalizedQuantumQuiverAlgebra q Q d)}
    (hρ : IsStandardAction (DetLocalizedQuantumQuiverAlgebra.gen q Q d) ρ)
    (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) (v : Q.I₀) (x i j) :
    frobeniusEmbedding Q d hℓ hℓ1 hq (FramedCoordinateRing.gen ℂ Q d x i j) ∈
      vertexPiece (quiverMatrix Q d q) v (ℓ • entryWeight v ⟨x, i, j⟩) :=
  frobeniusEmbedding_gen hℓ hℓ1 hq x i j ▸ powerMatrices_mem hρ hℓ hℓ1 hq v x i j

/-- The power of a product of entries of a given weight. -/
theorem pow_mem_weightPiece {Λ A κ : Type*} [AddCommGroup Λ] [Ring A] [Algebra ℂ A] {g : κ → A}
    {wt : κ → Λ} {x : Λ} {a : A} (ha : a ∈ weightPiece g wt x) (n : ℕ) :
    a ^ n ∈ weightPiece g wt (n • x) := by
  induction n with
  | zero => simpa using one_mem_weightPiece
  | succ n ih => rw [pow_succ, succ_nsmul]; exact mul_mem_weightPiece ih ha

/-- The `ℓ`-th powers of the generators of `D_q(Mat(Q, d))` have `ℓ` times their weights. -/
theorem quiverPowers_mem (v : Q.I₀) (x i j) : quiverPowers q ℓ Q d x i j ∈
    vertexPiece (QuantumQuiverAlgebra.gen q Q d) v (ℓ • entryWeight v ⟨x, i, j⟩) := by
  have h : ∀ x i j, QuantumQuiverAlgebra.gen q Q d x i j ∈
      vertexPiece (QuantumQuiverAlgebra.gen q Q d) v (entryWeight v ⟨x, i, j⟩) := fun x i j => by
    have := mem_weightPiece (g := letter (QuantumQuiverAlgebra.gen q Q d))
      (wt := fun e => vertexPart d v (letterWeight e)) ⟨x, i, j⟩
    rwa [vertexPart_letterWeight] at this
  rcases x with e | e
  · exact Submodule.smul_mem _ _ (pow_mem_weightPiece (h (.inl e) i j) ℓ)
  · exact pow_mem_weightPiece (h (.inr e) i j) ℓ

end FurtherNotions.QuantumQuiver

end
