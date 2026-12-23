/-
The enveloping algebra of a Lie bialgebra in a realisation.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.EnvelopingHopf
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.RealisationTensor

/-!
# The enveloping algebra in a realisation

Let `A` be the enveloping algebra of a Lie bialgebra `V` over `k⟦ħ⟧`.  A realisation by modules over
`K` turns `V` into a Lie algebra and `A` into an algebra, and the enveloping algebra of this Lie
algebra maps to this algebra.  The map respects the structure maps.

## Main results

* `FurtherTheorems.EtingofKazhdan.Enveloping.map_comul_realise`,
  `FurtherTheorems.EtingofKazhdan.Enveloping.map_counit_realise`,
  `FurtherTheorems.EtingofKazhdan.Enveloping.map_antipode_realise`,
  `FurtherTheorems.EtingofKazhdan.Enveloping.map_cobracket_realise`: the structure maps.
-/

universe u v t

open CategoryTheory MonoidalCategory FormalHom
open UniversalEnvelopingAlgebra (hopfAlgebra.comul hopfAlgebra.counit hopfAlgebra.antipode)
open scoped TensorProduct MonObj

namespace FurtherTheorems.EtingofKazhdan

attribute [local instance 100] LieRing.ofAssociativeRing

section TensorAlg

variable {C : Type*} [Category* C] [MonoidalCategory C] [BraidedCategory C] [Preadditive C]
  {K : Type t} [CommRing K] (E : Realisation C K) (A B : C) [MonObj A] [MonObj B]

/-- The comparison of tensor products is a homomorphism of algebras. -/
noncomputable def Realisation.tensorAlgHom : E.obj A ⊗[K] E.obj B →ₐ[K] E.obj (A ⊗ B) :=
  Algebra.TensorProduct.algHomOfLinearMapTensorProduct (E.tensorMap A B)
    (fun a a' b b' => by simp [Realisation.pair_mul_pair]) (by simp [Realisation.pair_one_one])

end TensorAlg

namespace Enveloping

variable {k : Type u} [CommRing k] [Algebra ℚ k] {V A : SeriesModule.{u, v} k} [LieBialgObj V]
  [MonObj A] (P : Enveloping V A) {K : Type t} [CommRing K] [Algebra ℚ K]
  (E : Realisation (SeriesModule.{u, v} k) K)

/-- The two legs of the homomorphism. -/
noncomputable def realisePair : UniversalEnvelopingAlgebra K (E.obj V) ⊗[K]
    UniversalEnvelopingAlgebra K (E.obj V) →ₐ[K] E.obj (A ⊗ A) :=
  (E.tensorAlgHom A A).comp (Algebra.TensorProduct.map (P.realise E) (P.realise E))

/-- The two legs of the homomorphism on elements. -/
@[simp]
theorem realisePair_tmul (a b : UniversalEnvelopingAlgebra K (E.obj V)) :
    P.realisePair E (a ⊗ₜ b) = E.pair (P.realise E a) (P.realise E b) :=
  E.tensorMap_tmul _ _

/-- The homomorphism respects the comultiplication. -/
theorem map_comul_realise (a : UniversalEnvelopingAlgebra K (E.obj V)) :
    E.map P.comul (P.realise E a) = P.realisePair E (hopfAlgebra.comul K (E.obj V) a) := by
  refine AlgHom.congr_fun (φ₁ := (E.algHom P.comul).comp (P.realise E))
    (φ₂ := (P.realisePair E).comp (hopfAlgebra.comul K (E.obj V)))
    (UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext K _ fun x => ?_) a
  have h := congrArg (fun f => E.map f x) P.incl_comul
  simp only [Realisation.map_comp, Realisation.map_add, Realisation.map_inl,
    Realisation.map_inr] at h
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Realisation.algHom_apply, realise_ι, h,
    UniversalEnvelopingAlgebra.hopfAlgebra.comul_ι, map_add (P.realisePair E), realisePair_tmul,
    realisePair_tmul, realise_ι, map_one (P.realise E)]

/-- The homomorphism respects the counit. -/
theorem map_counit_realise (a : UniversalEnvelopingAlgebra K (E.obj V)) :
    E.map P.counit (P.realise E a) = hopfAlgebra.counit K (E.obj V) a • E.one := by
  have h1 : (1 : E.obj (𝟙_ (SeriesModule.{u, v} k))) = E.one := E.map_id _
  rw [← h1, ← Algebra.algebraMap_eq_smul_one]
  refine AlgHom.congr_fun (φ₁ := (E.algHom P.counit).comp (P.realise E))
    (φ₂ := (Algebra.ofId K _).comp (hopfAlgebra.counit K (E.obj V)))
    (UniversalEnvelopingAlgebra.hopfAlgebra.algHom_ext K _ fun x => ?_) a
  have h := congrArg (fun f => E.map f x) P.incl_counit
  simp only [Realisation.map_comp] at h
  rw [AlgHom.comp_apply, AlgHom.comp_apply, Realisation.algHom_apply, realise_ι, h,
    UniversalEnvelopingAlgebra.hopfAlgebra.counit_ι, map_zero (Algebra.ofId K _), E.map_zero_apply]

/-- The homomorphism respects the antipode. -/
theorem map_antipode_realise (a : UniversalEnvelopingAlgebra K (E.obj V)) :
    E.map P.antipode (P.realise E a) = P.realise E (hopfAlgebra.antipode K (E.obj V) a) := by
  have h1 : E.map P.antipode 1 = 1 := by
    rw [Realisation.one_def, ← E.map_comp, one_antipode]
  induction a using UniversalEnvelopingAlgebra.hopfAlgebra.induction with
  | hr r =>
    rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul,
      UniversalEnvelopingAlgebra.hopfAlgebra.antipode_one, map_one (P.realise E), h1]
  | hι x =>
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_ι, map_neg, realise_ι, ← E.map_comp,
      incl_antipode, E.map_neg]
  | hmul a b ha hb =>
    rw [UniversalEnvelopingAlgebra.hopfAlgebra.antipode_mul, map_mul (P.realise E),
      map_mul (P.realise E), ← ha, ← hb, Realisation.mul_def, ← E.map_comp, mul_antipode,
      E.map_comp, E.map_braiding, E.map_comp, E.map_tensorHom, Realisation.mul_def]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb, map_add, map_add]

/-- The homomorphism respects the co-Poisson bracket. -/
theorem map_cobracket_realise {D : UniversalEnvelopingAlgebra K (E.obj V) →ₗ[K]
      UniversalEnvelopingAlgebra K (E.obj V) ⊗[K] UniversalEnvelopingAlgebra K (E.obj V)}
    (hD : ∀ a b, D (a * b) = D a * hopfAlgebra.comul K _ b + hopfAlgebra.comul K _ a * D b)
    (hD' : ∀ x, P.realisePair E (D (UniversalEnvelopingAlgebra.ι K x)) =
      E.map (LieBialgObj.cobracket ≫ (P.incl ⊗ₘ P.incl)) x)
    (a : UniversalEnvelopingAlgebra K (E.obj V)) :
    E.map P.cobracket (P.realise E a) = P.realisePair E (D a) := by
  refine LinearMap.congr_fun (env_derivation_ext (φ := (E.algHom P.comul).comp (P.realise E))
    (D := E.map P.cobracket ∘ₗ (P.realise E).toLinearMap)
    (D' := (P.realisePair E).toLinearMap ∘ₗ D) (fun a b => ?_) (fun a b => ?_) fun x => ?_) a
  · have h := congrArg (fun f => E.map f (E.pair (P.realise E a) (P.realise E b))) P.mul_cobracket
    simp only [Realisation.map_comp, Realisation.map_add, Realisation.map_tensorHom, map_add,
      ← Realisation.mul_def] at h
    simpa using h
  · simp [hD, map_comul_realise]
  · have h := congrArg (fun f => E.map f x) P.incl_cobracket
    simp only [Realisation.map_comp] at h
    simp [hD', h, -UniversalEnvelopingAlgebra.ι_apply]

end Enveloping

end FurtherTheorems.EtingofKazhdan
