import Canon.Lemmas.LanglandsSpectral.LS.EvaluationChange
import Canon.Lemmas.LanglandsSpectral.LS.SingularityFibreDual

/-!
# Functionals after an extension of fields

A functional with values in `K` followed by an injective map `γ : K ⟶ K'` has the same point.  If
it pairs a section with deformations over `K`, and pairings over `K` and `K'` correspond along a map
of points over `γ`, then the composite pairs the section over `K'`.

## Main results

* `LanglandsSpectral.exists_functional_map`: the composite and its point.
* `LanglandsSpectral.map_apply_eq_pairing`: its values.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

/-- **The composite of a functional with an injective map** has the same point. -/
theorem exists_functional_map {k : Type u} [CommRing k] {R : CommDGAlgCat.{u} k}
    [Fact (IsSemifree R)] {K K' : Type u}
    [CommRing K] [IsDomain K] [CommRing K'] [IsDomain K'] (γ : K →+* K')
    (hγ : Function.Injective γ) {ev : zeroHomology R →+* K} {ev' : zeroHomology R →+* K'}
    (hev : ∀ r, ev' r = γ (ev r)) (Λ : singularityFunctionals ev) :
    ∃ Λ' : singularityFunctionals ev', (∀ ξ, Λ'.1 ξ = γ (Λ.1 ξ)) ∧
      functionalPoint ev' Λ' = functionalPoint ev Λ := by
  let Λ' : singularityFunctionals ev' :=
    ⟨γ.toAddMonoidHom.comp Λ.1, fun r ξ =>
      (congrArg γ (Λ.2 r ξ)).trans ((map_mul γ _ _).trans (congrArg (· * γ (Λ.1 ξ)) (hev r).symm))⟩
  refine ⟨Λ', fun ξ => rfl, PrimeSpectrum.ext ?_⟩
  let : Algebra (zeroHomology R) K := ev.toAlgebra
  let L : DegreeTwoClass R →ₗ[zeroHomology R] K :=
    { toFun := Λ.1, map_add' := map_add Λ.1, map_smul' := Λ.2 }
  let F : SingularityRing R →+* K := (SymmetricAlgebra.lift L).toRingHom
  have hF : ∀ r, F (algebraMap _ _ r) = ev r := fun r => AlgHom.commutes _ r
  have hι : ∀ ξ, F (SymmetricAlgebra.ι _ _ ξ) = Λ.1 ξ := SymmetricAlgebra.lift_ι_apply L
  let : Algebra (zeroHomology R) K' := ev'.toAlgebra
  let L' : DegreeTwoClass R →ₗ[zeroHomology R] K' :=
    { toFun := Λ'.1, map_add' := map_add Λ'.1, map_smul' := Λ'.2 }
  let γF : SingularityRing R →ₐ[zeroHomology R] K' :=
    { γ.comp F with commutes' := fun r => (congrArg γ (hF r)).trans (hev r).symm }
  have key : SymmetricAlgebra.lift L' = γF := SymmetricAlgebra.algHom_ext (LinearMap.ext fun ξ =>
    (SymmetricAlgebra.lift_ι_apply L' ξ).trans (congrArg γ (hι ξ)).symm)
  ext r
  show SymmetricAlgebra.lift L' r = 0 ↔ F r = 0
  rw [key]
  exact map_eq_zero_iff γ hγ

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K K' : CommAlgCat.{u} k}
  {σ σ' : Y.points _⦋0⦌} {S S' : Type u} [AddCommGroup S] [Module K S] [AddCommGroup S']
  [Module K' S']
  {β : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ → S →ₗ[K] (Fin n → K)}
  {β' : ∀ n : ℕ, ShiftDeformation K' (Fin n → K') σ' → S' →ₗ[K'] (Fin n → K')}
  (γ : K →ₐ[k] K') (m : hoObj σ ⟶ hoObj σ')
  (hm : ∀ {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj σ}
    {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K},
    dgPoints.IsEvaluationAlong h θ₀ → dgPoints.IsEvaluationAlong (h ≫ m) (γ.comp θ₀))

include hm in
/-- **The composite pairs the section over `K'`.** -/
theorem map_apply_eq_pairing (hβ' : IsDeformationPairing β') {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj x.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1) (s : S) (s' : S')
    (hval : ∀ d d', ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d'
      (d.map ≫ m) (resolutionProj _ ≫
        shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1) →
          β' 1 d' s' 0 = γ (β 1 d s 0))
    (Λ : singularityFunctionals (θ : _ →+* K))
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        Λ.1 (homClass f) = β 1 d s 0)
    {f : homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1)}
    {d' : ShiftDeformation K' (Fin 1 → K') σ'}
    (hd' : d'.IsPushforward (h ≫ m)
      (G.shiftMap (γ.comp θ) (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K'))) :
    γ (Λ.1 (homClass f)) = β' 1 d' s' 0 := by
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hh (fun _ : Fin 1 => f)
    (fun _ => (1 : Fin 1 → K))
  obtain ⟨D', hD'⟩ := exists_isPushforward (x := resolvedDGPoint D.point) (h := D.map ≫ m)
    (V := Fin 1 → K') (resolutionProj _ ≫
      shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1)
    ((congrArg (dgPoints.IsEvaluationAlong (D.map ≫ m))
      (CommDGAlgCat.zeroHomology_hom_ext fun z =>
        (shiftBase_toZeroHomology _ z).trans ((fst_extensionMap γ (coordinatewiseMap γ)
          (coordinatewiseMap_smul γ) _).trans
            (congrArg γ (shiftBase_toZeroHomology (resolutionProj _) z).symm)))).mpr
      (hm D.isEvaluation))
  have hD'' := isPushforward_trans hD m hD'
  rw [shiftMap_shiftNat] at hD''
  rw [show (fun i : Fin 1 => coordinatewiseMap γ (1 : Fin 1 → K)) =
    fun _ : Fin 1 => (1 : Fin 1 → K') from funext fun _ => funext fun _ => map_one γ] at hD''
  rw [hΛ f D hD, hβ'.apply_eq_of_rel (rel_of_isPushforward hd' hD'')]
  exact (hval D D' hD').symm

end LanglandsSpectral

end
