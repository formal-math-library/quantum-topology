import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ChartsOverCharts
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.FunctionalAnnihilates
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ImagePairing

/-!
# Sections that annihilate images along maps of prestacks

Let pairings of sections with deformations at `σ'` and at `σ` correspond along `F : Y' ⟶ Y`.
A section that restricts to zero has at each chart a point that annihilates the image of an affine
smooth over `Y'`.  Conversely an annihilated point gives over a larger field a point of `Y'` at
which the combinations of classes have value zero, and then the restriction of the section is zero.

## Main results

* `LanglandsSpectral.exists_annihilatesImage_of_restriction_eq_zero`;
* `LanglandsSpectral.exists_point_of_annihilatesImage`;
* `LanglandsSpectral.restriction_eq_zero_of_sum_eq_zero`.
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
  (hm : ∀ (w : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (a : hoObj w.1.1 ⟶ hoObj ((Hom.points F).app _ σ'))
    (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ w)).1 →ₐ[k] K),
      dgPoints.IsEvaluationAlong a θ → dgPoints.IsEvaluationAlong (a ≫ m) θ)

include hm in
/-- **A section that restricts to zero annihilates the image of an affine over `Y'`.** -/
theorem exists_annihilatesImage_of_restriction_eq_zero (hK : IsField K)
    (hT : InfinityCat.IsEquivalence (toAnimated k)) (hβ : IsDeformationPairing β) (s : S)
    (hfun : ∀ (d' : ShiftDeformation K (Fin 1 → K) σ') (d : ShiftDeformation K (Fin 1 → K) σ),
      d'.IsImage F m d → β 1 d s = 0)
    (x : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) {h : hoObj x.1.1.1 ⟶ hoObj σ}
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x.1)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 →ₐ[k] K}
    (hh : dgPoints.IsEvaluationAlong h θ) (Λ : singularityFunctionals (θ : _ →+* K))
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        Λ.1 (homClass f) = β 1 d s 0)
    (z : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌) {hz : hoObj z.1.1.1 ⟶ hoObj σ'}
    {θz : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ z.1)).1 →ₐ[k] K}
    (hhz : dgPoints.IsEvaluationAlong hz θz) :
    haveI : IsDomain K := IsField.isDomain hK
    ∃ (y' : (smoothPoints Y' : SSet.{u + 1}) _⦋0⦌)
      (e : SSet.Edge x.1 ((dgPointsMap F).app _ y'.1))
      (φ : (algebraOf ((dgPoints.algebra Y).app _ x.1)).1 ⟶
        (algebraOf ((dgPoints.algebra Y').app _ y'.1)).1)
      (q : PrimeSpectrum (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ y'.1)).1)),
      (algebraEdge φ).edge = (dgPoints.algebra Y).app _ e.edge ∧
        AnnihilatesImageAt φ (functionalPoint (θ : _ →+* K) Λ) q := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨w, φ, E, h', θ', hE, hh', hEh⟩ := exists_chart_over_chart hT hm x h z hhz
  obtain rfl := eq_of_isEvaluationAlong (x := x.1) hh (isEvaluationAlong_comp_map E hE hEh hh' hm)
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y').app _ w.1)).2
  have : IsDomain K := IsField.isDomain hK
  refine ⟨w, E, φ, _, hE.symm, annihilatesImage_functionalPoint hK
    (θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ w.1)).1 →+* K) rfl Λ
    fun n b ξ ξ' hb => ?_⟩
  exact sum_mul_apply_eq_of_isRelatedCombination E hE hEh hh' hm G G' hβ s (0 : S)
    (β' := fun n _ => (0 : S →ₗ[K] (Fin n → K)))
    (fun d' d hd => (hfun d' d hd).trans (LinearMap.zero_apply _).symm) Λ hΛ 0
    (fun f d _ => rfl) hb

omit [CharZero k] in
/-- The constants of points over one constant algebra are the same. -/
theorem constantEquiv_heq [Algebra ℚ k] {Y₀ : Prestack k} {σ₀ : Y.points _⦋0⦌}
    {τ₀ : Y₀.points _⦋0⦌} (h₀ : Y.proj.app _ σ₀ = constantVertex K)
    (h₁ : Y₀.proj.app _ τ₀ = constantVertex K) (c : K) :
    HEq (constantEquiv h₀ c) (constantEquiv h₁ c) := by
  rw [constantEquiv_apply, constantEquiv_apply]
  exact (cast_heq _ _).trans (cast_heq _ _).symm

omit [CharZero k] in
/-- The values of the map of rings along a lift of an edge to a constant algebra. -/
theorem map_edgeClass_apply_eq [Algebra ℚ k] {v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {τ : Y.points _⦋0⦌} (g : Edge v.1.1 τ) (hτ : Y.proj.app _ τ = constantVertex K)
    {P : (animatedAlgebras k) _⦋0⦌} (hP : P = constantVertex K)
    (b : Edge (Y.proj.app _ v.1.1) P) (hb : Y.proj.app _ g.edge = b.edge)
    {M : pointRing (animatedAlgebras.piZero k) (𝟙 _) (Y.proj.app _ v.1.1) ⟶
      pointRing (animatedAlgebras.piZero k) (𝟙 _) P}
    (z : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1)
    {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K}
    (c₀ : pointRing (animatedAlgebras.piZero k) (𝟙 _) P)
    (hM : M.hom (dgPoints.pointRingEquiv v z) = c₀)
    (hc₀ : HEq c₀ (constantEquiv hτ (θ z)))
    (hbM : edgeMap (animatedAlgebras.piZero k) b = M) :
    ((pointRingFunctor (animatedAlgebras.piZero k) Y.proj).map (edgeClass g)).hom
      (dgPoints.pointRingEquiv v z) = constantEquiv hτ (θ z) := by
  obtain rfl : Y.proj.app _ τ = P := hτ.trans hP.symm
  obtain rfl : g.map Y.proj = b := Edge.ext hb
  subst hbM
  refine (DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (map_edgeClass_eq g)) _).trans ?_
  exact eq_of_heq ((heq_of_eq hM).trans hc₀)

omit [CharZero k] in
/-- A dg point with a value of its functions in an algebra passes through a point over it. -/
theorem exists_point_of_eval [Algebra ℚ k] (v : (dgPoints Y : SSet.{u + 1}) _⦋0⦌)
    (θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ v)).1 →ₐ[k] K) :
    ∃ (τ : Y.points _⦋0⦌) (h : hoObj v.1.1 ⟶ hoObj τ), dgPoints.IsEvaluationAlong h θ := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨M, hM, -⟩ := exists_hom_of_algEquiv (dgPoints.pointRingEquiv v) θ
    (constantEquiv (Y := point k) (σ := constantVertex K) rfl)
  obtain ⟨b, hb⟩ := exists_edgeMap_eq_constant (a := Y.proj.app _ v.1.1) rfl M
  obtain ⟨l, hl₁, hl⟩ := leftFibrations.exists_lift_edge Y.property v.1.1 b.edge b.src_eq
  let g : Edge v.1.1 (Y.points.δ 0 l) := Edge.mk l hl₁ rfl
  have hτ : Y.proj.app _ (Y.points.δ 0 l) = constantVertex K :=
    (δ_naturality_apply Y.proj 0 l).trans ((congrArg _ hl).trans b.tgt_eq)
  refine ⟨_, edgeClass g, (isEvaluationAlong_iff hτ).2 fun z => ?_⟩
  exact map_edgeClass_apply_eq g hτ rfl b hl z _ (hM z)
    (constantEquiv_heq (Y := point k) rfl hτ (θ z)) hb

/-- **An annihilated point gives a point of `Y'` over a larger field.** -/
theorem exists_point_of_annihilatesImage (hK : IsField K)
    (y' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌) {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    {φ : R ⟶ (algebraOf ((dgPoints.algebra Y').app _ y')).1}
    {θ : zeroHomology R →ₐ[k] K} (Λ : singularityFunctionals (θ : _ →+* K))
    {q : PrimeSpectrum (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ y')).1)}
    (h : haveI : IsDomain K := IsField.isDomain hK
      AnnihilatesImageAt φ (functionalPoint (θ : _ →+* K) Λ) q) :
    ∃ (L : CommAlgCat.{u} k) (_ : IsField L) (γ : K →ₐ[k] L)
      (θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ y')).1 →ₐ[k] L)
      (τ : Y'.points _⦋0⦌) (h' : hoObj y'.1.1 ⟶ hoObj τ),
      dgPoints.IsEvaluationAlong h' θ' ∧ γ.comp θ = θ'.comp (zeroHomologyMap φ) ∧
        ∀ (n : ℕ) (b : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y').app _ y')).1)
          (ξ : Fin n → DegreeTwoClass R)
          (ξ' : DegreeTwoClass (algebraOf ((dgPoints.algebra Y').app _ y')).1),
          IsRelatedCombination φ b ξ ξ' →
            ∑ l, θ' (CommDGAlgCat.toZeroHomology _ (b l)) * γ (Λ.1 (ξ l)) = 0 := by
  have : IsDomain K := IsField.isDomain hK
  obtain ⟨L, _, γ, θ', -, hcomm, hsum⟩ := exists_field_of_annihilatesImage hK Λ h
  let : Algebra k L := (γ.comp (algebraMap k K)).toAlgebra
  let θa : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ y')).1 →ₐ[k] L :=
    { θ' with
      commutes' := fun c => by
        show θ' (algebraMap k _ c) = γ (algebraMap k K c)
        rw [← AlgHom.commutes (zeroHomologyMap φ) c, ← AlgHom.commutes θ c]
        exact (DFunLike.congr_fun hcomm (algebraMap k _ c)).symm }
  obtain ⟨τ, h', hh'⟩ := exists_point_of_eval (K := CommAlgCat.of k L) y' θa
  exact ⟨CommAlgCat.of k L, Field.toIsField L, { γ with commutes' := fun _ => rfl }, θa, τ, h',
    hh', AlgHom.ext fun r => DFunLike.congr_fun hcomm r, hsum⟩

omit [CharZero k] in
/-- A vector whose image in a space of functionals vanishes on every argument is zero. -/
theorem eq_zero_of_forall_apply_eq_zero {L M N : Type u} [CommRing L] [AddCommGroup M] [Module L M]
    [AddCommGroup N] {P : Submodule L (N →+ L)} (Φ : M ≃ₗ[L] P) {v : M}
    (h : ∀ ξ, (Φ v).1 ξ = 0) : v = 0 :=
  Φ.map_eq_zero_iff.1 (Subtype.ext (AddMonoidHom.ext h))

variable {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {x' : (dgPoints Y' : SSet.{u + 1}) _⦋0⦌}
  {φ : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶
    (algebraOf ((dgPoints.algebra Y').app _ x')).1}
  (E : SSet.Edge (X := (dgPoints Y : SSet.{u + 1})) x ((dgPointsMap F).app _ x'))
  (hE : (dgPoints.algebra Y).app _ E.edge = (algebraEdge φ).edge)
  {h : hoObj x.1.1 ⟶ hoObj σ} {h' : hoObj x'.1.1 ⟶ hoObj σ'}
  (hEh : edgeClass (E.map (dgPoints.point Y)) ≫ (imageClass (Hom.points F) h' ≫ m) = h)
  {θ' : zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1 →ₐ[k] K}
  (hh' : dgPoints.IsEvaluationAlong h' θ')

include hm hE hEh hh' in
/-- **A section whose combinations vanish restricts to zero.** -/
theorem restriction_eq_zero_of_sum_eq_zero (hT : InfinityCat.IsEquivalence (toAnimated k))
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)]
    (hqs : IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)))
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y').app _ x')).1)]
    (hqs' : IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y').app _ x')))
    (hx' : IsSmoothPoint Y' x'.1.1) (hβ : IsDeformationPairing β)
    (hβ' : IsDeformationPairing β') [Module.IsReflexive K S'] (s : S) (s' : S')
    (hfun : ∀ (d' : ShiftDeformation K (Fin 1 → K) σ') (d : ShiftDeformation K (Fin 1 → K) σ),
      d'.IsImage F m d → β 1 d s = β' 1 d' s')
    (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1)
    (Λ : singularityFunctionals ((θ'.comp (zeroHomologyMap φ)) : _ →+* K))
    (hΛ : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap (θ'.comp (zeroHomologyMap φ)) (fun _ : Fin 1 => f)
        fun _ => (1 : Fin 1 → K)) → Λ.1 (homClass f) = β 1 d s 0)
    (hsum : ∀ (n : ℕ) (b : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y').app _ x')).1)
      (ξ : Fin n → DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (ξ' : DegreeTwoClass (algebraOf ((dgPoints.algebra Y').app _ x')).1),
      IsRelatedCombination φ b ξ ξ' →
        ∑ l, θ' (CommDGAlgCat.toZeroHomology _ (b l)) * Λ.1 (ξ l) = 0) : s' = 0 := by
  obtain ⟨G'⟩ := FreeGenerators.nonempty_of_isSemifree
    (algebraOf ((dgPoints.algebra Y').app _ x')).2
  obtain ⟨Φ, hΦ⟩ := exists_linearEquiv_singularityFunctionals G' hh' hT hx' hqs' hβ'
  refine eq_zero_of_forall_apply_eq_zero Φ fun ξ' => ?_
  obtain ⟨n, b, ξ, hrel⟩ := exists_isRelatedCombination (algebraOf ((dgPoints.algebra Y).app _ x)).2
    (algebraOf ((dgPoints.algebra Y').app _ x')).2 hqs φ ξ'
  exact (sum_mul_apply_eq_of_isRelatedCombination E hE hEh hh' hm G G' hβ s s' hfun Λ hΛ (Φ s')
    (fun f d hd => hΦ s' f d hd) hrel).symm.trans (hsum n b ξ ξ' hrel)

end LanglandsSpectral

end
