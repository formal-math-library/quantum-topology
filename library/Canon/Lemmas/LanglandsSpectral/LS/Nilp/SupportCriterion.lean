import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ConstantTargets
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.PointValues

/-!
# Sections whose points annihilate images along a map of prestacks

Let a functional over `K` at an affine smooth over `Y` pair a section `s` with deformations of `σ`,
and let `σ_L` be the point over an extension `L` with the section `s_L`.  If `σ_L` receives a point
`τ` of `Y'` at which `s_L` pairs to zero with all images of deformations, the point of the
functional annihilates the image of an affine smooth over `Y'`.  If it annihilates one, then over
some extension `L` there is such a `τ`, and the restriction of `s_L` to it is zero.

## Main results

* `LanglandsSpectral.exists_annihilatesImage_of_extension`;
* `LanglandsSpectral.exists_map_restriction_eq_zero`.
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
  {K L : CommAlgCat.{u} k} {σ σL : Y.points _⦋0⦌}
  {S SL : Type u} [AddCommGroup S] [Module K S] [AddCommGroup SL] [Module L SL]
  {β : ∀ n : ℕ, ShiftDeformation K (Fin n → K) σ → S →ₗ[K] (Fin n → K)}
  {βL : ∀ n : ℕ, ShiftDeformation L (Fin n → L) σL → SL →ₗ[L] (Fin n → L)}
  (γ : K →ₐ[k] L) (μ : hoObj σ ⟶ hoObj σL)
  (hμ : ∀ {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj v.1.1 ⟶ hoObj σ}
    {θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K},
    dgPoints.IsEvaluationAlong h θ₀ → dgPoints.IsEvaluationAlong (h ≫ μ) (γ.comp θ₀))
  (s : S) (sL : SL)
  (hval : ∀ d d', ShiftDeformation.IsPushforward (x := resolvedDGPoint d.point) d'
    (d.map ≫ μ) (resolutionProj _ ≫
      shiftNat γ (coordinatewiseMap γ) (coordinatewiseMap_smul γ) 1) →
        βL 1 d' sL 0 = γ (β 1 d s 0))

include hμ hval in
/-- **A point of `Y'` at which the section pairs to zero gives a point that annihilates an
image.** -/
theorem exists_annihilatesImage_of_extension (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hK : IsField K) (hL : IsField L) (hβL : IsDeformationPairing βL)
    (x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) {h : hoObj x.1.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x.1)).1)
    (Λ : singularityFunctionals (θ : _ →+* K))
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        Λ.1 (homClass f) = β 1 d s 0)
    {τ : Y'.points _⦋0⦌} {m : hoObj ((Hom.points F).app _ τ) ⟶ hoObj σL}
    (hm : ∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
      (a : hoObj v.1.1 ⟶ hoObj ((Hom.points F).app _ τ))
      (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] L),
        dgPoints.IsEvaluationAlong a θ₀ → dgPoints.IsEvaluationAlong (a ≫ m) θ₀)
    (hzero : ∀ (d' : ShiftDeformation L (Fin 1 → L) τ) (d : ShiftDeformation L (Fin 1 → L) σL),
      d'.IsImage F m d → βL 1 d sL = 0)
    (z : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌) {hz : hoObj z.1.1.1 ⟶ hoObj τ}
    {θz : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ z.1)).1 →ₐ[k] L}
    (hhz : dgPoints.IsEvaluationAlong hz θz) :
    haveI : IsDomain K := IsField.isDomain hK
    ∃ (y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge x.1 ((dgPointsMap F).app _ y'.1))
      (φ : (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y').app _ y'.1)).1)
      (q : PrimeSpectrum (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ y'.1)).1)),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge ∧
        AnnihilatesImageAt φ (functionalPoint (θ : _ →+* K) Λ) q := by
  have : IsDomain K := IsField.isDomain hK
  have : IsDomain L := IsField.isDomain hL
  have hinj : Function.Injective γ := let := hK.toField; γ.toRingHom.injective
  obtain ⟨ΛL, hΛL, hpoint⟩ := exists_functional_map (γ : K →+* L) hinj
    (ev' := ((γ.comp θ) : _ →+* L)) (fun _ => rfl) Λ
  rw [← hpoint]
  exact exists_annihilatesImage_of_restriction_eq_zero hm hL hT hβL sL hzero x G (hμ hh) ΛL
    (fun f d hd => (hΛL _).trans (map_apply_eq_pairing γ μ hμ hβL hh G s sL hval Λ hΛ hd)) z hhz

include hμ hval in
/-- **An annihilated image gives a point of `Y'` on which the section restricts to zero.** -/
theorem exists_map_restriction_eq_zero (hT : InfinityCat.IsEquivalence (toAnimated k))
    (hβL : IsDeformationPairing βL) {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)]
    (hqs : IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)))
    {x' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1)]
    (hqs' : IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y').app _ x')))
    (hx' : IsSmoothPoint Y' x'.1.1)
    {φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
      (algebraOf ((dgPoints.algebra Y').app _ x')).1}
    (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) x ((dgPointsMap F).app _ x'))
    (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge φ).edge)
    {h : hoObj x.1.1 ⟶ hoObj σ}
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ)
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1)
    (Λ : singularityFunctionals (θ : _ →+* K))
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        Λ.1 (homClass f) = β 1 d s 0)
    {θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1 →ₐ[k] L}
    {τ : Y'.points _⦋0⦌} {h' : hoObj x'.1.1 ⟶ hoObj τ}
    (hh' : dgPoints.IsEvaluationAlong h' θ') (hcomm : γ.comp θ = θ'.comp (zeroHomologyMap φ))
    (hsum : ∀ (n : ℕ) (b : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y').app _ x')).1)
      (ξ : Fin n → DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (ξ' : DegreeTwoClass (algebraOf ((dgPoints.algebra Y').app _ x')).1),
      IsRelatedCombination φ b ξ ξ' →
        ∑ l, θ' (CommDGAlgCat.toZeroHomology _ (b l)) * γ (Λ.1 (ξ l)) = 0) :
    ∃ m : hoObj ((Hom.points F).app _ τ) ⟶ hoObj σL,
      (∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
        (a : hoObj v.1.1 ⟶ hoObj ((Hom.points F).app _ τ))
        (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] L),
          dgPoints.IsEvaluationAlong a θ₀ → dgPoints.IsEvaluationAlong (a ≫ m) θ₀) ∧
      ∀ {τ' : Y'.points _⦋0⦌} (a : hoObj τ ⟶ hoObj τ'),
        (∀ (v : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌) (b : hoObj v.1.1 ⟶ hoObj τ)
          (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ v)).1 →ₐ[k] L),
            dgPoints.IsEvaluationAlong b θ₀ → dgPoints.IsEvaluationAlong (b ≫ a) θ₀) →
        ∀ (n : hoObj ((Hom.points F).app _ τ') ⟶ hoObj σL), imageClass (Hom.points F) a ≫ n = m →
        (∀ (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
          (b : hoObj v.1.1 ⟶ hoObj ((Hom.points F).app _ τ'))
          (θ₀ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] L),
            dgPoints.IsEvaluationAlong b θ₀ → dgPoints.IsEvaluationAlong (b ≫ n) θ₀) →
        ∀ (S' : Type u) [AddCommGroup S'] [Module L S'] [Module.IsReflexive L S']
          (β' : ∀ i : ℕ, ShiftDeformation L (Fin i → L) τ' → S' →ₗ[L] (Fin i → L)),
          IsDeformationPairing β' → ∀ s' : S',
            (∀ (d' : ShiftDeformation L (Fin 1 → L) τ') (d : ShiftDeformation L (Fin 1 → L) σL),
              d'.IsImage F n d → βL 1 d sL = β' 1 d' s') → s' = 0 := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  have h₁ : dgPoints.IsEvaluationAlong
      (edgeClass (E.map (dgPoints.point Y)) ≫ imageClass (Hom.points F) h') (γ.comp θ) :=
    (congrArg (dgPoints.IsEvaluationAlong _) hcomm.symm).mp
      (isEvaluationAlong_comp_edge (w := (dgPointsMap F).app _ x') (v := x)
        (isEvaluationAlong_map F hh') (f := φ) E hE)
  obtain ⟨m, hme, hm⟩ := exists_comp_eq_over_identity h₁ (hμ hh)
  refine ⟨m, hm, fun {τ'} a ha n hn hn' S' _ _ _ β' hβ' s' hfun => ?_⟩
  have key : ∀ f (d : ShiftDeformation L (Fin 1 → L) σL),
      d.IsPushforward (h ≫ μ) (G.shiftMap (γ.comp θ) (fun _ : Fin 1 => f)
        fun _ => (1 : Fin 1 → L)) → γ (Λ.1 (homClass f)) = βL 1 d sL 0 :=
    fun f d hd => map_apply_eq_pairing γ μ hμ hβL hh G s sL hval Λ hΛ hd
  rw [hcomm] at key
  have := Y'.property.innerFibration
  have : Quasicategory Y'.points := quasicategory_of_innerFibration Y'.proj
  have hEh : edgeClass (E.map (dgPoints.point Y)) ≫
      imageClass (Hom.points F) (h' ≫ a) ≫ n = h ≫ μ := by
    refine (congrArg (fun b => edgeClass (E.map (dgPoints.point Y)) ≫ b ≫ n)
      (imageClass_comp (Hom.points F) h' a)).trans ?_
    refine (congrArg (edgeClass (E.map (dgPoints.point Y)) ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (imageClass (Hom.points F) h' ≫ ·) hn))).trans ?_
    exact (Category.assoc _ _ _).symm.trans hme
  refine restriction_eq_zero_of_sum_eq_zero hn' E hE hEh (ha x' h' θ' hh') hT
    hqs hqs' hx' hβL hβ' sL s' hfun G
    ⟨(γ : K →+* L).toAddMonoidHom.comp Λ.1, fun r ξ => ?_⟩ key hsum
  exact (congrArg γ (Λ.2 r ξ)).trans ((map_mul γ _ _).trans
    (congrArg (· * γ (Λ.1 ξ)) (DFunLike.congr_fun hcomm r)))

end LanglandsSpectral

end
