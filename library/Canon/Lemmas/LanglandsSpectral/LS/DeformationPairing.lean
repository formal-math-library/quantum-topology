import Canon.DerivedGeometry.SingularityFunctional
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.PerfectCriterion.Iff
import Canon.Lemmas.LanglandsSpectral.LS.ShiftTests

/-!
# Classes of degree two at a chart as functions on deformations

Let a space `S` of sections pair linearly and naturally with the deformations over `K ⊕ V[1]` of
a point `σ`, perfectly for `V = K`. On a quasi-smooth affine smooth over the stack through `σ`
the functionals on the classes of degree two at the point are then the sections.

## Main definitions and results

* `LanglandsSpectral.IsDeformationPairing`: the hypotheses on the pairing;
* `LanglandsSpectral.exists_linearEquiv_singularityFunctionals`: the functionals are the sections.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat CommDGAlgCat DerivedGeometry
  DerivedGeometry.DG DerivedGeometry.DGModule DerivedGeometry.FreeGenerators
  DerivedGeometry.Prestack
open SSet (hoObj edgeClass)

noncomputable section

namespace LanglandsSpectral

attribute [local instance] FreeGenerators.order

section General

variable {k : Type u} [CommRing k] [Algebra ℚ k] {K : CommAlgCat.{u} k}

/-- The map of split extensions of a linear map of coefficients. -/
abbrev coefficientMap {V W : Type u} [AddCommGroup V] [Module k V] [Module K V] [Module Kᵐᵒᵖ V]
    [IsCentralScalar K V] [IsScalarTower k K V] [AddCommGroup W] [Module k W] [Module K W]
    [Module Kᵐᵒᵖ W] [IsCentralScalar K W] [IsScalarTower k K W] (ψ : V →ₗ[K] W) :
    squareZeroShift k K V 1 ⟶ squareZeroShift k K W 1 :=
  shiftNat (AlgHom.id k K) ψ.toAddMonoidHom ψ.map_smul 1

omit [Algebra ℚ k] in
/-- A linear map of the coefficients keeps the map to `K` on `H₀`. -/
theorem shiftBase_comp_coefficientMap {R : CommDGAlgCat.{u} k} {V W : Type u} [AddCommGroup V]
    [Module k V] [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]
    [AddCommGroup W] [Module k W] [Module K W] [Module Kᵐᵒᵖ W] [IsCentralScalar K W]
    [IsScalarTower k K W] (F : R ⟶ squareZeroShift k K V 1) (ψ : V →ₗ[K] W) :
    shiftBase (F ≫ coefficientMap ψ) = shiftBase F :=
  CommDGAlgCat.zeroHomology_hom_ext fun a =>
    ((shiftBase_toZeroHomology _ a).trans
      (fst_extensionMap (AlgHom.id k K) ψ.toAddMonoidHom ψ.map_smul _)).trans
      (shiftBase_toZeroHomology F a).symm

omit [Algebra ℚ k] in
/-- Evaluation along a class is unique. -/
theorem eq_of_isEvaluationAlong [Algebra ℚ k] {Y : Prestack k} {σ : Y.points _⦋0⦌}
    [Quasicategory Y.points] {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌}
    {h : hoObj x.1.1 ⟶ hoObj σ}
    {θ θ' : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] K}
    (hθ : dgPoints.IsEvaluationAlong h θ) (hθ' : dgPoints.IsEvaluationAlong h θ') : θ = θ' := by
  obtain ⟨hσ, -⟩ := id hθ
  exact AlgHom.ext fun z => (constantEquiv hσ).injective
    (((isEvaluationAlong_iff hσ).1 hθ z).symm.trans ((isEvaluationAlong_iff hσ).1 hθ' z))

omit [Algebra ℚ k] in
/-- A linear image of a derivation over the point is one. -/
theorem isDerivationInto_linearMap_comp {R : CommDGAlgCat.{u} k} {ε : R.obj.carrier →ₐ[k] K}
    {V W : Type u} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
    [AddCommGroup W] [Module k W] [Module K W] [IsScalarTower k K W] (ψ : V →ₗ[K] W)
    {D : R.obj.carrier →ₗ[k] V} {n : ℤ} (hD : IsDerivationInto (fromGround R) ε D n) :
    IsDerivationInto (fromGround R) ε ((ψ.restrictScalars k).comp D) n := by
  refine ⟨fun m hm x hx => ?_, fun r => ?_, fun a b => ?_⟩
  · show ψ (D x) = 0
    rw [hD.eq_zero_of_ne m hm x hx, map_zero]
  · show ψ (D _) = 0
    rw [hD.map_image, map_zero]
  · show ψ (D (a * b)) = ε a • ψ (D b) + ε b • ψ (D a)
    rw [hD.leibniz, map_add, map_smul, map_smul]

/-- A quasi-smooth semifree algebra with `H₀` of finite type has the data of the criterion. -/
theorem exists_classMap_amplitude [IsNoetherianRing k]
    {A : {R : CommDGAlgCat.{u} k // IsSemifree R}} [Algebra.FiniteType k A.1.zeroHomology]
    (G : FreeGenerators A.1) (hqs : DG.IsQuasiSmoothAlgebra A) :
    ∃ (n : ℕ) (c : Fin n → A.1.zeroCycles), Function.Surjective (Presentation.classMap c) ∧
      Amplitude.IsExactAfterTensor G ∧ Amplitude.IsFiniteDegreeOne G :=
  have ⟨n, c, hc⟩ := exists_surjective_classMap (A := A.1)
  ⟨n, c, hc, (isQuasiSmoothAlgebra_iff (hA := A.2) G).1 hqs⟩

omit [Algebra ℚ k] in
/-- A function on spanning functionals that respects their relations is evaluation at a vector. -/
theorem exists_apply_eq_of_relations {ι M : Type u} [AddCommGroup M] [Module K M]
    [Module.IsReflexive K M] (v : ι → Module.Dual K M) (t : ι → K)
    (hspan : ∀ l : Module.Dual K M, ∃ (m : ℕ) (f : Fin m → ι) (b : Fin m → K), ∀ x, l x = ∑ r,
        b r * v (f r) x)
    (hrel : ∀ (m : ℕ) (f : Fin m → ι) (b : Fin m → K),
      (∀ x, ∑ r, b r * v (f r) x = 0) → ∑ r, b r * t (f r) = 0) :
    ∃ x, ∀ i, v i x = t i := by
  let P := Finsupp.linearCombination K v
  let Q := Finsupp.linearCombination K t
  have hP : Function.Surjective P := fun l => by
    obtain ⟨m, f, b, hl⟩ := hspan l
    refine ⟨∑ r, Finsupp.single (f r) (b r), LinearMap.ext fun x => ?_⟩
    simp [P, LinearMap.sum_apply]
    exact (hl x).symm
  have hker : LinearMap.ker P ≤ LinearMap.ker Q := fun z hz => by
    let e := z.support.equivFin.symm
    have e₁ : ∀ {N : Type u} [AddCommMonoid N] (g : ι → K → N),
        z.sum g = ∑ r, g (e r) (z (e r)) := fun g =>
      (z.support.sum_coe_sort fun f => g f (z f)).symm.trans
        (Equiv.sum_comp e fun f : z.support => g f (z f)).symm
    refine LinearMap.mem_ker.2 ((Finsupp.linearCombination_apply K z).trans ?_)
    rw [e₁]
    refine hrel _ (fun r => (e r).1) (fun r => z (e r)) fun x => ?_
    have := LinearMap.congr_fun (LinearMap.mem_ker.1 hz) x
    rw [Finsupp.linearCombination_apply, e₁] at this
    simpa [LinearMap.sum_apply] using this
  refine ⟨(Module.evalEquiv K M).symm ((Submodule.liftQ _ Q hker).comp
    (P.quotKerEquivOfSurjective hP).symm.toLinearMap), fun i => ?_⟩
  rw [Module.apply_evalEquiv_symm_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    show v i = P (Finsupp.single i 1) by simp [P],
    LinearMap.quotKerEquivOfSurjective_symm_apply, Submodule.liftQ_apply]
  simp [Q]

omit [Algebra ℚ k] in
/-- Pairings with classes that are semilinear, span and respect relations identify the sections
with the functionals. -/
theorem exists_linearEquiv_of_pairing {R : CommDGAlgCat.{u} k} [Fact (IsSemifree R)]
    (θ : R.zeroHomology →ₐ[k] K)
    {M : Type u} [AddCommGroup M] [Module K M] [Module.IsReflexive K M]
    (val : homCycles (differentials R) (DGModule.self R.obj) (-1) → Module.Dual K M)
    (hlin : ∀ e f g (a : R.zeroHomology), homClass e = a • homClass f + homClass g →
      ∀ s, val e s = θ a * val f s + val g s)
    (hspan : ∀ l : Module.Dual K M, ∃ (m : ℕ)
      (f : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1)) (b : Fin m → K),
      ∀ s, l s = ∑ r, b r * val (f r) s)
    (hrel : ∀ (m : ℕ) (f : Fin m → homCycles (differentials R) (DGModule.self R.obj) (-1))
      (b : Fin m → K), (∀ s, ∑ r, b r * val (f r) s = 0) →
        ∀ Λ : singularityFunctionals (θ : _ →+* K), ∑ r, b r * Λ.1 (homClass (f r)) = 0) :
    ∃ Φ : M ≃ₗ[K] singularityFunctionals (θ : _ →+* K),
      ∀ s f, (Φ s).1 (homClass f) = val f s := by
  choose rep hrep using fun ξ : DegreeTwoClass R => QuotientAddGroup.mk_surjective ξ
  have hrep' : ∀ ξ, homClass (rep ξ) = ξ := hrep
  have hzero : ∀ s, val (rep 0) s = 0 := fun s => by
    have e := hlin (rep 0) (rep 0) (rep 0) 1 (by rw [one_smul, hrep', add_zero]) s
    rw [map_one, one_mul] at e
    exact add_eq_left.1 e.symm
  have hwd : ∀ f s, val (rep (homClass f)) s = val f s := fun f s => by
    rw [hlin (rep (homClass f)) f (rep 0) 1 (by rw [one_smul, hrep', hrep', add_zero]) s,
      map_one, one_mul, hzero, add_zero]
  let Φ : M →ₗ[K] singularityFunctionals (θ : _ →+* K) :=
    { toFun := fun s => ⟨AddMonoidHom.mk' (fun ξ => val (rep ξ) s) (fun ξ η => by
          rw [hlin (rep (ξ + η)) (rep ξ) (rep η) 1 (by rw [one_smul, hrep', hrep', hrep']) s,
            map_one, one_mul]), fun r ξ => by
          show val (rep (r • ξ)) s = θ r * val (rep ξ) s
          rw [hlin (rep (r • ξ)) (rep ξ) (rep 0) r (by rw [hrep', hrep', hrep', add_zero]) s, hzero,
            add_zero]⟩
      map_add' := fun s t => Subtype.ext (AddMonoidHom.ext fun ξ => map_add (val (rep ξ)) s t)
      map_smul' := fun a s => Subtype.ext (AddMonoidHom.ext fun ξ => map_smul (val (rep ξ)) a s) }
  have hΦ : ∀ s f, (Φ s).1 (homClass f) = val f s := fun s f => hwd f s
  refine ⟨LinearEquiv.ofBijective Φ ⟨(injective_iff_map_eq_zero _).2 fun s hs => ?_,
    fun Λ => ?_⟩, hΦ⟩
  · refine (Module.evalEquiv K M).injective ((LinearMap.ext fun l => ?_).trans (map_zero _).symm)
    obtain ⟨m, f, b, hl⟩ := hspan l
    show l s = 0
    rw [hl]
    refine Finset.sum_eq_zero fun r _ => ?_
    rw [← hΦ, hs]
    exact mul_zero _
  · obtain ⟨s, hs⟩ := exists_apply_eq_of_relations val (fun f => Λ.1 (homClass f)) hspan
      fun m f b hb => hrel m f b hb Λ
    refine ⟨s, Subtype.ext (AddMonoidHom.ext fun ξ => ?_)⟩
    obtain ⟨f, rfl⟩ := QuotientAddGroup.mk_surjective ξ
    exact (hΦ s f).trans (hs f)

end General

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {K : CommAlgCat.{u} k}
  {σ : Y.points _⦋0⦌} {S : Type u} [AddCommGroup S] [Module K S]

/-- A pairing of sections with deformations over `K ⊕ Kᵐ[1]`: it is invariant under isomorphism,
natural in the coefficients and perfect for `m = 1`. -/
structure IsDeformationPairing
    (β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K)) : Prop where
  /-- Invariance. -/
  apply_eq_of_rel : ∀ {m : ℕ} {d d' : ShiftDeformation K (Fin m → K) σ},
    d.Rel d' → β m d = β m d'
  /-- Naturality in the coefficients. -/
  apply_pushforward : ∀ {m n : ℕ} (ψ : (Fin m → K) →ₗ[K] (Fin n → K))
    {d : ShiftDeformation K (Fin m → K) σ} {d' : ShiftDeformation K (Fin n → K) σ},
    d'.IsPushforward (x := resolvedDGPoint d.point) d.map
      (resolutionProj _ ≫ coefficientMap ψ) → β n d' = ψ.comp (β m d)
  /-- Every functional is a deformation. -/
  exists_apply_eq : ∀ l : S →ₗ[K] K,
    ∃ d : ShiftDeformation K (Fin 1 → K) σ, ∀ s, β 1 d s 0 = l s
  /-- Deformations with one functional are isomorphic. -/
  rel_of_apply_eq : ∀ {d d' : ShiftDeformation K (Fin 1 → K) σ}, β 1 d = β 1 d' → d.Rel d'

variable {x : (dgPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj x.1.1 ⟶ hoObj σ}

/-- Pushforwards along one map are isomorphic. -/
theorem rel_of_isPushforward {V : Type u} [AddCommGroup V] [Module k V]
    [Module K V] [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V]
    {d d' : ShiftDeformation K V σ}
    {F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K V 1}
    (hd : d.IsPushforward h F) (hd' : d'.IsPushforward h F) : d.Rel d' :=
  rel_of_path hd hd' (F ≫ PathForms.const _)
    (hom_ext_apply fun _ => PathForms.eval_const (S := squareZeroShift k K V 1) 0 _)
    (hom_ext_apply fun _ => PathForms.eval_const (S := squareZeroShift k K V 1) 1 _)

variable {β : ∀ m : ℕ, ShiftDeformation K (Fin m → K) σ → S →ₗ[K] (Fin m → K)}

/-- The pairing turns a composite with a map of coefficients into a composite. -/
theorem IsDeformationPairing.apply_comp (hβ : IsDeformationPairing β) {m n : ℕ}
    (ψ : (Fin m → K) →ₗ[K] (Fin n → K)) {d : ShiftDeformation K (Fin m → K) σ}
    {d' : ShiftDeformation K (Fin n → K) σ}
    {F : (algebraOf ((dgPoints.algebra Y).app _ x)).1 ⟶ squareZeroShift k K (Fin m → K) 1}
    (hd : d.IsPushforward h F) (hd' : d'.IsPushforward h (F ≫ coefficientMap ψ)) :
    β n d' = ψ.comp (β m d) := by
  obtain ⟨e, he⟩ := exists_isPushforward (x := resolvedDGPoint d.point) (h := d.map)
    (V := Fin n → K) (resolutionProj _ ≫ coefficientMap ψ)
    ((congrArg (dgPoints.IsEvaluationAlong d.map)
      (shiftBase_comp_coefficientMap (resolutionProj _) ψ)).mpr d.isEvaluation)
  have he' : e.IsPushforward (x := resolvedDGPoint d.point) (d.map ≫ 𝟙 (hoObj σ))
      (resolutionProj _ ≫ coefficientMap ψ) :=
    (congrArg (fun a => e.IsPushforward (x := resolvedDGPoint d.point) a _)
      (Category.comp_id d.map)).mpr he
  have := isPushforward_trans hd (𝟙 (hoObj σ)) he'
  rw [Category.comp_id] at this
  exact (hβ.apply_eq_of_rel (rel_of_isPushforward hd' this)).trans (hβ.apply_pushforward ψ he)

variable (G : FreeGenerators (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  {θ : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1 →ₐ[k] K}
  (hh : dgPoints.IsEvaluationAlong h θ)
  {val : homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1) → S →ₗ[K] K}
  (hval : ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
    d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
      ∀ s, β 1 d s 0 = val f s)

include hh in
/-- The test of a combination has a pushforward. -/
theorem exists_isPushforward_shiftMap {V : Type u} [AddCommGroup V] [Module k V] [Module K V]
    [Module Kᵐᵒᵖ V] [IsCentralScalar K V] [IsScalarTower k K V] {ι : Type*} [Fintype ι]
    (f : ι → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1))
    (v : ι → V) : ∃ d : ShiftDeformation K V σ, d.IsPushforward h (G.shiftMap θ f v) :=
  exists_isPushforward _
    ((congrArg (dgPoints.IsEvaluationAlong h) (shiftBase_shiftMap G θ f v)).mpr hh)

include hh hval in
/-- **The pairing with the test of a combination** is the combination of the pairings. -/
theorem IsDeformationPairing.apply_shiftMap (hβ : IsDeformationPairing β) {m n : ℕ}
    (f : Fin m → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1))
    (v : Fin m → Fin n → K) {d : ShiftDeformation K (Fin n → K) σ}
    (hd : d.IsPushforward h (G.shiftMap θ f v)) (s : S) :
    β n d s = ∑ r, val (f r) s • v r := by
  classical
  let e : Fin m → Fin m → K := fun r => Pi.single r 1
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hh f e
  have hDs : ∀ r, β m D s r = val (f r) s := fun r => by
    obtain ⟨d₁, hd₁⟩ := exists_isPushforward_shiftMap G hh (fun _ : Fin 1 => f r)
      (fun _ => (1 : Fin 1 → K))
    let p : (Fin m → K) →ₗ[K] (Fin 1 → K) := LinearMap.pi fun _ => LinearMap.proj r
    have hp : G.shiftMap θ f e ≫ coefficientMap p =
        G.shiftMap θ (fun _ : Fin 1 => f r) fun _ => (1 : Fin 1 → K) := by
      refine (shiftMap_shiftNat G θ (AlgHom.id k K) p.toAddMonoidHom p.map_smul f e).trans ?_
      refine hom_ext_apply fun a => ?_
      rw [AlgHom.id_comp, shiftMap_apply, shiftMap_apply]
      refine congrArg (fun y => TrivSqZeroExt.inl _ + TrivSqZeroExt.inr y) (funext fun i => ?_)
      simp [p, e, Finset.sum_apply, Pi.single_apply]
    rw [← hval (f r) d₁ hd₁ s, hβ.apply_comp p hD (hp.symm ▸ hd₁)]
    rfl
  have hv : G.shiftMap θ f e ≫ coefficientMap (Fintype.linearCombination K v) =
      G.shiftMap θ f v := by
    refine (shiftMap_shiftNat G θ (AlgHom.id k K)
      (Fintype.linearCombination K v).toAddMonoidHom (Fintype.linearCombination K v).map_smul
      f e).trans ?_
    refine congrArg (G.shiftMap θ f) (funext fun r => ?_)
    simp [e, Fintype.linearCombination_apply_single]
  rw [hβ.apply_comp (Fintype.linearCombination K v) hD (hv.symm ▸ hd), LinearMap.comp_apply,
    Fintype.linearCombination_apply]
  exact Finset.sum_congr rfl fun r _ => by rw [hDs r]

include hh hval in
/-- **Relations between classes hold for the pairings.** -/
theorem IsDeformationPairing.sum_mul_eq_zero (hβ : IsDeformationPairing β) {m : ℕ}
    (f : Fin m → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1))
    (b : Fin m → zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)
    (hb : ∑ r, b r • homClass (f r) = 0) (s : S) : ∑ r, θ (b r) * val (f r) s = 0 := by
  obtain ⟨h₁, hh₁, he⟩ := exists_null_of_sum_eq_zero G θ f b hb
  let ψ : K →ₗ[K] (Fin 1 → K) := LinearMap.pi fun _ => LinearMap.id
  obtain ⟨H, hH₀, hH₁⟩ := exists_pathHom_shiftMap G θ f (fun _ => (0 : Fin 1 → K)) f
    (fun r _ => θ (b r)) (isDerivationInto_linearMap_comp ψ hh₁) fun a => by
      refine funext fun i => ?_
      have := he a
      rw [combinedValue_apply] at this
      rw [combinedValue_apply, combinedValue_apply]
      refine (Finset.sum_apply i _ _).trans (this.trans ?_)
      simp only [smul_zero, Finset.sum_const_zero, Pi.add_apply, Pi.zero_apply, zero_add]
      rfl
  obtain ⟨D₀, hD₀⟩ := exists_isPushforward_shiftMap G hh f (fun _ => (0 : Fin 1 → K))
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hh f (fun r (_ : Fin 1) => θ (b r))
  have e := hβ.apply_eq_of_rel (rel_of_path hD₀ hD H hH₀ hH₁)
  have e' := congrFun ((hβ.apply_shiftMap G hh hval f _ hD₀ s).symm.trans
    ((LinearMap.congr_fun e s).trans (hβ.apply_shiftMap G hh hval f _ hD s))) 0
  simp only [smul_zero, Finset.sum_const_zero, Pi.zero_apply, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul] at e'
  exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans e'.symm

variable (hT : InfinityCat.IsEquivalence (toAnimated k)) (hx : IsSmoothPoint Y x.1.1)
  [IsNoetherianRing (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)] {n : ℕ}
  {c : Fin n → zeroCycles (algebraOf ((dgPoints.algebra Y).app _ x)).1}
  (hc : Function.Surjective (Presentation.classMap c)) (hexact : Amplitude.IsExactAfterTensor G)
  (hfin : Amplitude.IsFiniteDegreeOne G)

include hh hval hT hx hc hexact hfin in
/-- **The pairings of classes span the functionals.** -/
theorem IsDeformationPairing.exists_sum_mul_eq (hβ : IsDeformationPairing β) (l : S →ₗ[K] K) :
    ∃ (m : ℕ) (f : Fin m → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1)) (b : Fin m → K),
      ∀ s, l s = ∑ r, b r * val (f r) s := by
  have := animatedAlgebras.quasicategory k
  have := Y.property.innerFibration
  have : Quasicategory Y.points := quasicategory_of_innerFibration Y.proj
  obtain ⟨d, hd⟩ := hβ.exists_apply_eq l
  obtain ⟨F, hF⟩ := exists_isPushforward_of_isSmoothPoint hT hx h d
  have hFθ : shiftBase F = θ := eq_of_isEvaluationAlong hF.isEvaluationAlong hh
  have hfst := fst_eq_pointEval G θ hFθ
  obtain ⟨m, f, v, h₁, hh₁, he⟩ := exists_combinedValue_add_null G θ hc hexact hfin
    (isDerivationInto_sndPart G θ hfst) fun a => sndPart_d F a
  obtain ⟨H, hH₀, hH₁⟩ := exists_pathHom_of_null G θ (fst_shiftMap G θ f v) hfst hh₁
    fun a => by rw [sndPart_shiftMap, he]
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hh f v
  refine ⟨m, f, fun r => v r 0, fun s => ?_⟩
  rw [← hd s, ← hβ.apply_eq_of_rel (rel_of_path hD hF H hH₀ hH₁),
    hβ.apply_shiftMap G hh hval f v hD s, Finset.sum_apply]
  exact Finset.sum_congr rfl fun r _ => mul_comm _ _

include hh hval hT hx hc hexact hfin in
/-- **Relations between pairings hold for semilinear functions of the classes.** -/
theorem IsDeformationPairing.sum_mul_eq_zero_of_pairing (hβ : IsDeformationPairing β) {m : ℕ}
    (f : Fin m → homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1))
    (b : Fin m → K) (hb : ∀ s, ∑ r, b r * val (f r) s = 0)
    (Λ : singularityFunctionals (θ : _ →+* K)) : ∑ r, b r * Λ.1 (homClass (f r)) = 0 := by
  obtain ⟨D₀, hD₀⟩ := exists_isPushforward_shiftMap G hh f (fun _ => (0 : Fin 1 → K))
  obtain ⟨D, hD⟩ := exists_isPushforward_shiftMap G hh f (fun r (_ : Fin 1) => b r)
  have hrel : D₀.Rel D := hβ.rel_of_apply_eq (LinearMap.ext fun s => funext fun i => by
    rw [hβ.apply_shiftMap G hh hval f _ hD₀ s, hβ.apply_shiftMap G hh hval f _ hD s]
    simpa [Finset.sum_apply, mul_comm] using (hb s).symm)
  obtain ⟨H, hH₀, hH₁⟩ := exists_path_of_rel hT hx hD₀ hD hrel
  obtain ⟨h₁, hh₁, he⟩ := exists_null_of_pathHom_shiftMap G θ f _ f _ H hH₀ hH₁
  refine sum_mul_eq_zero_of_null G θ hc hexact hfin f b
    (isDerivationInto_linearMap_comp (LinearMap.proj (0 : Fin 1) : (Fin 1 → K) →ₗ[K] K) hh₁)
    (fun i _ => ?_) Λ.1 Λ.2
  have := congrFun (he (G.gen i)) 0
  rw [combinedValue_apply, combinedValue_apply] at this
  rw [combinedValue_apply]
  refine (Finset.sum_apply (0 : Fin 1) _ _).symm.trans (this.trans ?_)
  simp only [smul_zero, Finset.sum_const_zero, Pi.add_apply, Pi.zero_apply, zero_add]
  rfl

include hh hval in
omit [IsNoetherianRing (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)] in
/-- The pairings are semilinear in the class. -/
theorem IsDeformationPairing.apply_eq_of_homClass_eq (hβ : IsDeformationPairing β)
    {e f g : homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
      (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1)}
    (a : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1) (s : S)
    (he : homClass e = a • homClass f + homClass g) : val e s = θ a * val f s + val g s := by
  have h₀ := hβ.sum_mul_eq_zero G hh hval ![e, f, g] ![1, -a, -1] (by
    rw [Fin.sum_univ_three]
    show (1 : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1) • homClass e +
      -a • homClass f + (-1 : zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1) •
        homClass g = 0
    rw [one_smul, neg_smul, neg_smul, one_smul, he]
    abel) s
  rw [Fin.sum_univ_three] at h₀
  change θ 1 * val e s + θ (-a) * val f s + θ (-1) * val g s = 0 at h₀
  rw [map_neg, map_neg, map_one] at h₀
  linear_combination h₀

include hh in
omit [IsNoetherianRing (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)] in
/-- The pairings with the classes do not depend on the choice of pushforwards. -/
theorem IsDeformationPairing.exists_val (hβ : IsDeformationPairing β) :
    ∃ val : homCycles (differentials (algebraOf ((dgPoints.algebra Y).app _ x)).1)
        (DGModule.self (algebraOf ((dgPoints.algebra Y).app _ x)).1.obj) (-1) → S →ₗ[K] K,
      ∀ f (d : ShiftDeformation K (Fin 1 → K) σ),
        d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
          ∀ s, β 1 d s 0 = val f s := by
  choose D hD using fun f => exists_isPushforward_shiftMap G hh (fun _ : Fin 1 => f)
    (fun _ => (1 : Fin 1 → K))
  exact ⟨fun f => (LinearMap.proj (0 : Fin 1)).comp (β 1 (D f)), fun f d hd s =>
    congrFun (LinearMap.congr_fun (hβ.apply_eq_of_rel (rel_of_isPushforward hd (hD f))) s) 0⟩

include hh hT hx in
omit [IsNoetherianRing (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)] in
/-- **The functionals at a chart are the sections.** -/
theorem exists_linearEquiv_singularityFunctionals
    [Algebra.FiniteType k (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)]
    (hqs : DG.IsQuasiSmoothAlgebra (algebraOf ((dgPoints.algebra Y).app _ x)))
    [Module.IsReflexive K S] (hβ : IsDeformationPairing β) :
    ∃ Φ : S ≃ₗ[K] singularityFunctionals (θ : _ →+* K), ∀ s f
      (d : ShiftDeformation K (Fin 1 → K) σ),
      d.IsPushforward h (G.shiftMap θ (fun _ : Fin 1 => f) fun _ => (1 : Fin 1 → K)) →
        (Φ s).1 (homClass f) = β 1 d s 0 :=
  have := Algebra.FiniteType.isNoetherianRing k
    (zeroHomology (algebraOf ((dgPoints.algebra Y).app _ x)).1)
  (exists_classMap_amplitude G hqs).elim fun _ hn => hn.elim fun _ hp =>
    (hβ.exists_val G hh).elim fun val hval =>
      (exists_linearEquiv_of_pairing θ val
        (fun _ _ _ a he s => hβ.apply_eq_of_homClass_eq G hh hval a s he)
        (hβ.exists_sum_mul_eq G hh hval hT hx hp.1 hp.2.1 hp.2.2)
        (fun _ f b hb Λ => hβ.sum_mul_eq_zero_of_pairing G hh hval hT hx hp.1 hp.2.1 hp.2.2
          f b hb Λ)).elim
        fun Φ hΦ => ⟨Φ, fun s f d hd => (hΦ s f).trans (hval f d hd s).symm⟩

end LanglandsSpectral

end
