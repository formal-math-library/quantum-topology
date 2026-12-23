import Canon.Lemmas.LanglandsSpectral.LS.DeformationPairing
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.CombinationTests
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.DeformationImage

/-!
# Pairings along maps of prestacks

Let `F : Y' ⟶ Y` take `σ'` to `σ`, and let pairings of sections with deformations at the two
points correspond along images of deformations and a map `res` of sections. At a map of affines
over `F` a combination of classes then has on a section the value that the class to which it
combines has on the restriction of the section.

## Main results

* `LanglandsSpectral.sum_mul_apply_eq_of_isRelatedCombination`
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

variable {k : Type u} [Field k] [CharZero k] {Y Y' : Prestack k} {F : Y' ⟶ Y}
  {K : CommAlgCat.{u} k} {σ : Y.points _⦋0⦌} {σ' : Y'.points _⦋0⦌}
  {m : hoObj ((Hom.points F).app _ σ') ⟶ hoObj σ}
  {S S' : Type u} [AddCommGroup S] [Module K S] [AddCommGroup S'] [Module K S']
  {β : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ → S →ₗ[K] (Fin n → K)}
  {β' : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ' → S' →ₗ[K] (Fin n → K)}
  {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {x' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
  {φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
    (algebraOf ((dgPoints.algebra Y').app _ x')).1}
  (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) x ((dgPointsMap F).app _ x'))
  (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge φ).edge)
  {h : hoObj x.1.1 ⟶ hoObj σ} {h' : hoObj x'.1.1 ⟶ hoObj σ'}
  (hEh : edgeClass (E.map (dgPoints.point Y)) ≫ (imageClass (Hom.points F) h' ≫ m) = h)
  {θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1 →ₐ[k] K}
  (hh' : dgPoints.IsEvaluationAlong h' θ')
  (hm : ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (a : hoObj w.1.1 ⟶ hoObj ((Hom.points F).app _ σ'))
    (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K),
      dgPoints.IsEvaluationAlong a θ → dgPoints.IsEvaluationAlong (a ≫ m) θ)
  (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  (G' : FreeGenerators (algebraOf ((dgPoints.algebra Y').app _ x')).1)

include hE hEh hh' hm in
/-- The composite with a map of affines over `F` evaluates by the composite on `H₀`. -/
theorem isEvaluationAlong_comp_map :
    dgPoints.IsEvaluationAlong h (θ'.comp (zeroHomologyMap φ)) := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  subst hEh
  have key : dgPoints.IsEvaluationAlong (w := (dgPointsMap F).app _ x')
      (imageClass (Hom.points F) h' ≫ m) θ' :=
    hm ((dgPointsMap F).app _ x') _ θ' (isEvaluationAlong_map F hh')
  exact isEvaluationAlong_comp_edge (v := x) (w := (dgPointsMap F).app _ x') (σ := σ)
    (a := imageClass (Hom.points F) h' ≫ m) (θ := θ') key (f := φ) E hE

include hE hEh in
/-- Images of pushforwards are pushforwards along a map of affines over `F`. -/
theorem isPushforward_comp_map {V : Type u} [AddCommGroup V] [Module k V] [Module K V]
    [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]
    {d' : ShiftDeformation K V σ'} {d : ShiftDeformation K V σ} (hd : d'.IsImage F m d)
    {T : (algebraOf ((dgPoints.algebra Y').app _ x')).1 ⟶ squareZeroShift k K V 1}
    (hd' : d'.IsPushforward h' T) : d.IsPushforward h (φ ≫ T) := by
  subst hEh
  exact isPushforward_comp_edge (x' := x) (x := (dgPointsMap F).app _ x') (f := φ) E hE
    (F := T) (hd.isPushforward hd')

omit x' φ in
/-- The pairing with the test of a combination from the values on the classes. -/
theorem apply_sum_eq_of_forall (hβ : IsDeformationPairing β) {θ}
    (hh : dgPoints.IsEvaluationAlong h θ) (s : S)
    (Λ : DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1 →+ K)
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        Λ (homClass f) = β 1 d s 0)
    {n : ℕ} (g : Fin n → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1)) (c : Fin n → K)
    (ξ : Fin n → DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1)
    (hg : ∀ l, homClass (g l) = ξ l) {D : ShiftDeformation K (Fin 1 → K) σ}
    (hD : D.IsPushforward h (G.shiftMap θ g fun l => c l • (1 : Fin 1 → K))) :
    β 1 D s 0 = ∑ l, c l * Λ (ξ l) := by
  obtain ⟨val, hval⟩ := hβ.exists_val G hh
  rw [congrFun (hβ.apply_shiftMap G hh hval g _ hD s) 0, Finset.sum_apply]
  refine Finset.sum_congr rfl fun l _ => ?_
  obtain ⟨e, he⟩ := exists_isPushforward_shiftMap G hh (fun _ : Fin 1 => g l)
    (fun _ => (1 : Fin 1 → K))
  rw [← hg l, hΛ _ e he, hval _ e he s]
  simp [mul_comm]

include hE hEh hh' hm in
/-- The test of a class at the upper affine has the test of the combination as its image. -/
theorem exists_isImage_combination {n : ℕ}
    (b : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y').app _ x')).1)
    (g : Fin n → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1))
    (g' : homCycles (differentials (algebraOf ((dgPoints.algebra Y').app _ x')).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y').app _ x')).1.obj) (-1))
    (hrel : IsImageValues G G' φ (𝟙 _)
      (fun i => ∑ l, CommDGAlgCat.toZeroHomology _ (b l) *
        mapZeroHomology φ (classValue G G (g l).1 i)) (classValue G' G' g'.1)) :
    ∃ (d' : ShiftDeformation K (Fin 1 → K) σ') (d D : ShiftDeformation K (Fin 1 → K) σ),
      d'.IsPushforward h' (G'.shiftMap θ' (fun _ : Fin 1 => g') fun _ => (1 : Fin 1 → K)) ∧
        d'.IsImage F m d ∧
        D.IsPushforward h (G.shiftMap (θ'.comp (zeroHomologyMap φ)) g
          fun l => θ' (CommDGAlgCat.toZeroHomology _ (b l)) • (1 : Fin 1 → K)) ∧
        d.Rel D := by
  have hh := isEvaluationAlong_comp_map E hE hEh hh' hm
  obtain ⟨d', hd'⟩ := exists_isPushforward_shiftMap (x := x') G' hh' (fun _ : Fin 1 => g')
    (fun _ => (1 : Fin 1 → K))
  obtain ⟨d, hd⟩ := exists_isImage (F := F) (m := m) hm d'
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hh g
    fun l => θ' (CommDGAlgCat.toZeroHomology _ (b l)) • (1 : Fin 1 → K)
  obtain ⟨H, h₀, h₁⟩ := exists_pathHom_of_isImageValues G G' (ev := θ'.comp (zeroHomologyMap φ))
    θ' φ rfl b g g' hrel (1 : Fin 1 → K)
  exact ⟨d', d, D, hd', hd, hD,
    rel_of_path (isPushforward_comp_map E hE hEh hd hd') hD H h₀ h₁⟩

include hE hEh hh' hm G G' in
/-- **A combination has on a section the value of its class on the restriction.** -/
theorem sum_mul_apply_eq_of_isRelatedCombination (hβ : IsDeformationPairing β) (s : S) (s' : S')
    (hfun : ∀ (d' : ShiftDeformation K (Fin 1 → K) σ') (d : ShiftDeformation K (Fin 1 → K) σ),
      d'.IsImage F m d → β 1 d s = β' 1 d' s')
    (Λ : singularityFunctionals ((θ'.comp (zeroHomologyMap φ)) : _ →+* K))
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap (θ'.comp (zeroHomologyMap φ)) (fun _ : Fin 1 => f)
        fun _ => (1 : Fin 1 → K)) → Λ.1 (homClass f) = β 1 d s 0)
    (Λ' : singularityFunctionals (θ' : _ →+* K))
    (hΛ' : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ'),
      d.IsPushforward h' (G'.shiftMap θ' (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        Λ'.1 (homClass f) = β' 1 d s' 0)
    {n : ℕ} {b : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y').app _ x')).1}
    {ξ : Fin n → DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1}
    {ξ' : DegreeTwoClass (algebraOf ((dgPoints.algebra Y').app _ x')).1}
    (hrel : IsRelatedCombination φ b ξ ξ') :
    ∑ l, θ' (CommDGAlgCat.toZeroHomology _ (b l)) * Λ.1 (ξ l) = Λ'.1 ξ' := by
  obtain ⟨g, g', hg, rfl, hval⟩ := exists_isImageValues_of_isRelatedCombination G G' φ hrel
  obtain ⟨d', d, D, hd', hd, hD, hdD⟩ := exists_isImage_combination E hE hEh hh' hm G G' b g g' hval
  refine (apply_sum_eq_of_forall G hβ (isEvaluationAlong_comp_map E hE hEh hh' hm) s Λ.1 hΛ g _ ξ
    hg hD).symm.trans ?_
  exact (congrFun (LinearMap.congr_fun (hβ.apply_eq_of_rel hdD) s) 0).symm.trans
    ((congrFun (hfun d' d hd) 0).trans (hΛ' g' d' hd').symm)

end LanglandsSpectral

end
