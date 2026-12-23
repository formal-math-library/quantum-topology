/-
Points and generators of functions on special linear groups and their cotangent bundles.
-/
import Canon.AlgebraicGeometry.Hamiltonian.Slice
import Canon.AlgebraicGeometry.Hamiltonian.SpecialLinear
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.CotangentBracket
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.Evaluation
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

/-!
# Points of cotangent bundles and generators of `SL_n`

Linear forms separate a symmetric algebra, so the points `(g, ν)` separate the functions on the
trivialised cotangent bundle of `SL_n`.  The entries generate the functions on `SL_n`, so
maps with the rule of Leibniz that agree on the entries agree.

## Main results

* `GarsideBaxter.MooreTachikawa.eq_of_cotangentEval`: the points separate.
* `GarsideBaxter.MooreTachikawa.eq_of_leibniz_entry`: entries determine derivations.
* `GarsideBaxter.MooreTachikawa.surjective_of_entryFunction`: a map onto the entries and the fibre
  coordinates of `T*SL_n` is onto.
-/

noncomputable section

open HopfAlgebra ComplexAlgebraicGroup
open HopfAlgebra.SpecialLinearFunctions (entry)

namespace GarsideBaxter.MooreTachikawa

/-- Linear forms separate a symmetric algebra. -/
theorem eq_of_forall_lift {V : Type*} [AddCommGroup V] [Module ℂ V]
    {x y : SymmetricAlgebra ℂ V}
    (h : ∀ ν : Module.Dual ℂ V, SymmetricAlgebra.lift ν x = SymmetricAlgebra.lift ν y) :
    x = y := by
  let b := Module.Free.chooseBasis ℂ V
  refine (SymmetricAlgebra.equivMvPolynomial b).injective (MvPolynomial.funext fun v ↦ ?_)
  have key : (MvPolynomial.aeval v).comp (SymmetricAlgebra.equivMvPolynomial b).toAlgHom =
      SymmetricAlgebra.lift (b.constr ℂ v) :=
    SymmetricAlgebra.algHom_ext (b.ext fun k ↦ by simp [SymmetricAlgebra.equivMvPolynomial_ι_apply])
  have hx := DFunLike.congr_fun key x
  have hy := DFunLike.congr_fun key y
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, MvPolynomial.aeval_eq_eval] at hx hy
  exact hx.trans ((h (b.constr ℂ v)).trans hy.symm)

/-- Functions on the cotangent bundle of `SL_n` with equal values at all its points are equal. -/
theorem eq_of_cotangentEval {n : ℕ} {x y : (specialLinear n).CotangentFunctions}
    (h : ∀ g ν, cotangentEval g ν x = cotangentEval g ν y) : x = y :=
  haveI : Algebra.Smooth ℂ (specialLinear n).functions := SpecialLinearFunctions.smooth
  restrictFibre_ext fun g ↦ eq_of_forall_lift (h g)

/-- An entry, as a function on `SL_n`. -/
abbrev entryFunction (n : ℕ) (i j : Fin n) : (specialLinear n).functions :=
  entry ℂ n i j

/-- The entries generate the functions on `SL_n`. -/
theorem adjoin_entryFunction (n : ℕ) :
    Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n ↦
      entryFunction n p.1 p.2) = ⊤ := by
  refine Algebra.eq_top_iff.2 fun f ↦ ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective f
  change SpecialLinearFunctions.mk ℂ n q ∈ _
  rw [show SpecialLinearFunctions.mk ℂ n = MvPolynomial.aeval fun p : Fin n × Fin n ↦
      entryFunction n p.1 p.2 from
    MvPolynomial.algHom_ext fun p ↦ Eq.trans rfl
      (MvPolynomial.aeval_X (fun p : Fin n × Fin n ↦
        entryFunction n p.1 p.2) p).symm,
    Algebra.adjoin_range_eq_range_aeval]
  exact ⟨q, rfl⟩

/-- Maps with the rule of Leibniz along an algebra map agree when they agree on the entries. -/
theorem eq_of_leibniz_entry {n : ℕ} {B : Type*} [CommRing B] [Algebra ℂ B]
    (b : (specialLinear n).functions →ₐ[ℂ] B) {D D' : (specialLinear n).functions →ₗ[ℂ] B}
    (hD : ∀ f f', D (f * f') = b f * D f' + b f' * D f)
    (hD' : ∀ f f', D' (f * f') = b f * D' f' + b f' * D' f)
    (h : ∀ i j, D (entryFunction n i j) = D' (entryFunction n i j)) : D = D' := by
  have hone : D 1 = D' 1 := by
    have h1 := hD 1 1
    have h2 := hD' 1 1
    simp only [mul_one, map_one, one_mul] at h1 h2
    rw [left_eq_add.1 h1, left_eq_add.1 h2]
  refine LinearMap.ext fun f ↦ ?_
  have hf : f ∈ Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n ↦
      entryFunction n p.1 p.2) := by
    rw [adjoin_entryFunction]
    exact Algebra.mem_top
  induction hf using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨p, rfl⟩ := hx
    exact h _ _
  | algebraMap c => rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, hone]
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | mul x y _ _ hx hy => rw [hD, hD', hx, hy]

/-- A left-invariant derivative of an entry. -/
theorem leftInvariant_entry {n : ℕ} (η : (specialLinear n).LieAlg) (i j : Fin n) :
    PointDerivation.leftInvariant (k := ℂ) (H := (specialLinear n).functions) η (entry ℂ n i j) =
      ∑ k, SpecialLinearFunctions.tangentMatrix η k j • entryFunction n i k := by
  change TensorProduct.rid ℂ (SpecialLinearFunctions ℂ n)
    ((PointDerivation.toForm ℂ (SpecialLinearFunctions ℂ n) η).lTensor (SpecialLinearFunctions ℂ n)
      (SpecialLinearFunctions.comulAlg ℂ n (entry ℂ n i j))) = _
  simp only [SpecialLinearFunctions.comulAlg_entry, map_sum, LinearMap.lTensor_tmul,
    TensorProduct.rid_tmul]
  rfl

/-- A map onto the entries and the fibre coordinates is onto. -/
theorem surjective_of_entryFunction {n : ℕ} {A : Type*} [CommRing A] [Algebra ℂ A]
    (Φ : A →ₐ[ℂ] (specialLinear n).CotangentFunctions)
    (he : ∀ i j, baseFunction (entryFunction n i j) ∈ Φ.range)
    (hη : ∀ η, fibreFunction η ∈ Φ.range) : Function.Surjective Φ := by
  have hbase : Algebra.adjoin ℂ (Set.range fun p : Fin n × Fin n ↦ entryFunction n p.1 p.2) ≤
      Φ.range.comap Algebra.TensorProduct.includeLeft := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact he i j
  rw [adjoin_entryFunction] at hbase
  rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_cotangentFunctions]
  refine Algebra.adjoin_le ?_
  rintro _ (⟨f, rfl⟩ | ⟨η, rfl⟩)
  · exact hbase (Algebra.mem_top (x := f))
  · exact hη η

end GarsideBaxter.MooreTachikawa

end
