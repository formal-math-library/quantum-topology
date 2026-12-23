/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.EuclideanPeriodicity
import Canon.Lemmas.KTheory.Banach.IdempotentOps
import Canon.Lemmas.KTheory.Banach.RestrictTower

/-!
# Periodicity under a change of group

A continuous homomorphism of groups pulls the line of a character back to the line of the pulled
back character, and the Bott element to the Bott element.  So multiplication by the Bott element
commutes with the change of group, and so does periodicity of the suspensions by Euclidean spaces.

## Main results

* `KTheory.restrictMap_k0Product`: products commute with the change of group.
* `KTheory.restrictMap_bottElement`: the Bott element pulls back to the Bott element.
* `KTheory.AlgAction.k0Restrict_bottHom`: multiplication by it commutes with the change of group.
* `KTheory.AlgAction.suspendedRestrict_euclideanPeriodicity`: so does periodicity.
* `KTheory.AlgAction.suspendedRestrict_k0EquivEuclideanEven`: and the groups in even degree.
-/

open Matrix
open scoped ZeroAtInfty OnePoint
open ZeroAtInftyContinuousMap (mapValues continuous_mapValues)

namespace KTheory

variable {G K : Type*} [Group G] [TopologicalSpace G] [Group K] [TopologicalSpace K]
  {ψ : K →* G} (hψ : Continuous ψ)

section Restrict

variable {R S T : Type*} [Semiring R] [Algebra ℂ R] [Semiring S] [Algebra ℂ S] [Semiring T]
  [Algebra ℂ T]

/-- A map after the map of a change of group is the map of the composite. -/
theorem map_restrictMap {σ : G →* (R →ₐ[ℂ] R)} {τ : K →* (S →ₐ[ℂ] S)} {υ : K →* (T →ₐ[ℂ] T)}
    {f : R →ₐ[ℂ] S} (hf : ∀ k r, f (σ (ψ k) r) = τ k (f r)) (f' : S →ₐ[ℂ] T)
    (hf' : ∀ k r, f' (τ k r) = υ k (f' r)) (h : ∀ k r, f'.comp f (σ (ψ k) r) = υ k (f'.comp f r))
    (x : equivariantK0 σ) :
    equivariantK0.map f' hf' (restrictMap hf hψ x) = restrictMap h hψ x :=
  DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (equivariantK0.map f' hf').comp (restrictMap hf hψ)) (ψ := restrictMap h hψ) fun P => by
      simp only [AddMonoidHom.comp_apply, restrictMap_of, equivariantK0.map, equivariantK0.lift_of]
      rfl) x

/-- A change of group after a map is the change of group of the composite. -/
theorem restrictMap_map {σ : G →* (R →ₐ[ℂ] R)} {τ : G →* (S →ₐ[ℂ] S)} {υ : K →* (T →ₐ[ℂ] T)}
    (f : R →ₐ[ℂ] S) (hf : ∀ g r, f (σ g r) = τ g (f r)) {f' : S →ₐ[ℂ] T}
    (hf' : ∀ k r, f' (τ (ψ k) r) = υ k (f' r))
    (h : ∀ k r, f'.comp f (σ (ψ k) r) = υ k (f'.comp f r)) (x : equivariantK0 σ) :
    restrictMap hf' hψ (equivariantK0.map f hf x) = restrictMap h hψ x :=
  DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (restrictMap hf' hψ).comp (equivariantK0.map f hf)) (ψ := restrictMap h hψ) fun P => by
      simp only [AddMonoidHom.comp_apply, restrictMap_of, equivariantK0.map, equivariantK0.lift_of]
      rfl) x

/-- Equal maps give equal changes of group. -/
theorem restrictMap_congr {σ : G →* (R →ₐ[ℂ] R)} {τ : K →* (S →ₐ[ℂ] S)} {f f' : R →ₐ[ℂ] S}
    (e : f = f') (hf : ∀ k r, f (σ (ψ k) r) = τ k (f r))
    (hf' : ∀ k r, f' (σ (ψ k) r) = τ k (f' r)) (x : equivariantK0 σ) :
    restrictMap hf hψ x = restrictMap hf' hψ x := by
  subst e
  rfl

/-- Products commute with the change of group. -/
theorem restrictMap_k0Product {A B A' B' : Type*} [Semiring A] [Algebra ℂ A] [Semiring B]
    [Algebra ℂ B] [Semiring A'] [Algebra ℂ A'] [Semiring B'] [Algebra ℂ B']
    {σA : G →* (A →ₐ[ℂ] A)} {σB : G →* (B →ₐ[ℂ] B)} {σR : G →* (R →ₐ[ℂ] R)}
    {σA' : K →* (A' →ₐ[ℂ] A')} {σB' : K →* (B' →ₐ[ℂ] B')} {σS : K →* (S →ₐ[ℂ] S)}
    {f : A →ₐ[ℂ] R} {g : B →ₐ[ℂ] R} {f' : A' →ₐ[ℂ] S} {g' : B' →ₐ[ℂ] S}
    {h : IsCommutingPair σA σB σR f g} {h' : IsCommutingPair σA' σB' σS f' g'}
    {q : R →ₐ[ℂ] S} (hq : ∀ k r, q (σR (ψ k) r) = σS k (q r))
    {p : A →ₐ[ℂ] A'} (hp : ∀ k a, p (σA (ψ k) a) = σA' k (p a))
    {r : B →ₐ[ℂ] B'} (hr : ∀ k b, r (σB (ψ k) b) = σB' k (r b))
    (hqf : ∀ a, q (f a) = f' (p a)) (hqg : ∀ b, q (g b) = g' (r b))
    (a : equivariantK0 σA) (b : equivariantK0 σB) :
    restrictMap hq hψ (k0Product h a b) =
      k0Product h' (restrictMap hp hψ a) (restrictMap hr hψ b) := by
  revert b
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (restrictMap hq hψ).comp (k0Product h a))
    (ψ := (k0Product h' (restrictMap hp hψ a)).comp (restrictMap hr hψ)) fun Q => ?_)
  revert a
  refine DFunLike.congr_fun (AlgAction.k0_hom_ext
    (φ := (restrictMap hq hψ).comp ((k0Product h).flip (equivariantK0.of Q)))
    (ψ := ((k0Product h').flip (restrictMap hr hψ (equivariantK0.of Q))).comp
      (restrictMap hp hψ)) fun P => ?_)
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.flip_apply, restrictMap_of, k0Product_of,
    tensorClass, restrictMap_idemClass]
  exact idemClass_of_eq _ _ _ _ _ (by ext; simp [mapIdempotent, hqf, hqg])

end Restrict

section Line

variable {χ : G →ₜ* Circle} {χ' : K →ₜ* Circle} (hχ : ∀ k, χ' k = χ (ψ k))

/-- The identification of the lines of two characters. -/
noncomputable def lineIdentification (χ : G →ₜ* Circle) (χ' : K →ₜ* Circle) :
    WeightLine χ' ≃ₜ WeightLine χ :=
  (WeightLine.toComplex χ').trans (WeightLine.toComplex χ).symm

/-- Functions on one compactified line as functions on the other. -/
noncomputable def lineTransfer (χ : G →ₜ* Circle) (χ' : K →ₜ* Circle) (R : Type*) [NormedRing R]
    [NormedAlgebra ℂ R] : C(OnePoint (WeightLine χ), R) →ₐ[ℂ] C(OnePoint (WeightLine χ'), R) :=
  ContinuousMap.compRightAlgHom ℂ R
    ((lineIdentification χ χ').onePointCongr : C(OnePoint (WeightLine χ'), OnePoint (WeightLine χ)))

/-- The values of a transferred function. -/
@[simp]
theorem lineTransfer_apply {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    (F : C(OnePoint (WeightLine χ), R)) (z : OnePoint (WeightLine χ')) :
    lineTransfer χ χ' R F z = F ((lineIdentification χ χ').onePointCongr z) := rfl

include hχ in
/-- The identification is equivariant along the homomorphism. -/
theorem lineIdentification_smul (k : K) (z : WeightLine χ') :
    lineIdentification χ χ' (k • z) = ψ k • lineIdentification χ χ' z :=
  (WeightLine.toComplex χ).injective <| by
    simp [lineIdentification, hχ]

include hχ in
/-- The transfer is equivariant along the homomorphism. -/
theorem lineTransfer_equivariant {R : Type*} [NormedRing R] [NormedAlgebra ℂ R]
    {σ : G →* (R →ₐ[ℂ] R)} {hσ : ∀ g, Continuous (σ g)} {σ' : K →* (R →ₐ[ℂ] R)}
    {hσ' : ∀ k, Continuous (σ' k)} (he : ∀ k r, σ (ψ k) r = σ' k r) (k : K)
    (F : C(OnePoint (WeightLine χ), R)) :
    lineTransfer χ χ' R (lineValuesAction χ σ hσ (ψ k) F) =
      lineValuesAction χ' σ' hσ' k (lineTransfer χ χ' R F) := by
  refine ContinuousMap.ext fun z => ?_
  simp only [lineTransfer_apply, onePointAction_apply, he]
  refine congrArg (fun w => σ' k (F w)) ?_
  induction z using OnePoint.rec with
  | infty => rfl
  | coe x =>
    show (((ψ k)⁻¹ • lineIdentification χ χ' x : WeightLine χ) : OnePoint (WeightLine χ)) =
      ((lineIdentification χ χ' (k⁻¹ • x) : WeightLine χ) : OnePoint (WeightLine χ))
    rw [lineIdentification_smul hχ, map_inv]

include hχ in
/-- The transfer of functions with scalar values is equivariant along the homomorphism. -/
theorem lineTransfer_lineFunctionAction (k : K) (F : C(OnePoint (WeightLine χ), ℂ)) :
    lineTransfer χ χ' ℂ (lineFunctionAction χ (ψ k) F) =
      lineFunctionAction χ' k (lineTransfer χ χ' ℂ F) :=
  lineTransfer_equivariant hχ (fun _ _ => rfl) k F

/-- The Bott element pulls back to the Bott element. -/
theorem restrictMap_bottElement :
    restrictMap (lineTransfer_lineFunctionAction hχ) hψ (bottElement χ) = bottElement χ' := by
  have hrep : ∀ {n : ℕ} (a : Fin n → ℕ) (k : K),
      powersRep χ.toMonoidHom a (ψ k) = powersRep χ'.toMonoidHom a k := fun a k => by
    ext i j
    simp [hχ k]
  rw [bottElement, bottElement, map_sub, restrictMap_idemClass, restrictMap_idemClass]
  congr 1
  · have h : (bottRep χ).comp ψ = bottRep χ' := MonoidHom.ext fun k => hrep _ k
    simp only [h]
    refine idemClass_of_eq _ _ _ _ _ (Matrix.ext fun i j => ContinuousMap.ext fun z => ?_)
    induction z using OnePoint.rec <;> rfl
  · have h : (lineRep χ).comp ψ = lineRep χ' := MonoidHom.ext fun k => hrep _ k
    simp only [h]
    exact idemClass_of_eq _ _ _ _ _ (Matrix.map_one _ (map_zero _) (map_one _))

variable {R : Type*} [NormedRing R] [NormedAlgebra ℂ R] {σ : G →* (R →ₐ[ℂ] R)}
  {hσ : ∀ g, Continuous (σ g)} {σ' : K →* (R →ₐ[ℂ] R)} {hσ' : ∀ k, Continuous (σ' k)}
  (he : ∀ k r, AlgHom.id ℂ R (σ (ψ k) r) = σ' k (AlgHom.id ℂ R r))

/-- Multiplication by the Bott element commutes with the change of group. -/
theorem restrictMap_bottMul (r : equivariantK0 σ) :
    restrictMap (lineTransfer_equivariant (hσ := hσ) (hσ' := hσ') hχ he) hψ (bottMul χ σ hσ r) =
      bottMul χ' σ' hσ' (restrictMap he hψ r) := by
  rw [bottMul, bottMul, ← restrictMap_bottElement hψ hχ]
  exact restrictMap_k0Product (h := isCommutingPair_line χ σ hσ)
    (h' := isCommutingPair_line χ' σ' hσ') hψ (lineTransfer_equivariant hχ he)
    (lineTransfer_lineFunctionAction hχ) he (fun _ => ContinuousMap.ext fun _ => rfl)
    (fun _ => ContinuousMap.ext fun _ => rfl) (bottElement χ) r

end Line

namespace AlgAction

variable {A A' : Type*} [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A]
  [SMulCommClass ℂ A A] [NonUnitalNormedRing A'] [NormedSpace ℂ A'] [IsScalarTower ℂ A' A']
  [SMulCommClass ℂ A' A'] {α : AlgAction G A} {α' : AlgAction K A'}

/-- The class of a map equivariant along a homomorphism after the change of group is the image
under that map. -/
theorem coe_k0Map_k0Restrict {f : A →ₙₐ[ℂ] A'} (hf : (α.comap ψ hψ).IsEquivariant α' f)
    (x : α.k0) :
    (k0Map f hf (α.k0Restrict ψ hψ x) : equivariantK0 α'.unitAction) =
      restrictMap (σ := α.unitAction) (f := unitMap f) (fun k r => hf.unitMap k r) hψ x :=
  DFunLike.congr_fun (k0_hom_ext
    (φ := (unitK0Map f hf).comp (α.unitK0Restrict ψ hψ))
    (ψ := restrictMap (σ := α.unitAction) (f := unitMap f) (fun k r => hf.unitMap k r) hψ)
      fun P => by
        simp only [AddMonoidHom.comp_apply, unitK0Restrict, equivariantK0.lift_of, unitK0Map_of]
        rfl) (x : equivariantK0 α.unitAction)

variable [IsTopologicalGroup G] [IsTopologicalGroup K] {χ : G →ₜ* Circle} {χ' : K →ₜ* Circle}

/-- The transfer of functions vanishing at infinity on the lines. -/
noncomputable def lineTransfer₀ (χ : G →ₜ* Circle) (χ' : K →ₜ* Circle) (A : Type*)
    [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A] :
    C₀(WeightLine χ, A) →ₙₐ[ℂ] C₀(WeightLine χ', A) :=
  ZeroAtInftyContinuousMap.compNonUnitalAlgHom (R := ℂ)
    (lineIdentification χ χ').toCocompactMap

/-- The transfer is equivariant along the homomorphism. -/
theorem isEquivariant_lineTransfer₀
    (hχ : ∀ k, χ' k = χ (ψ k)) :
    ((α.zeroAtInftySpace (WeightLine χ)).comap ψ hψ).IsEquivariant
      ((α.comap ψ hψ).zeroAtInftySpace (WeightLine χ')) (lineTransfer₀ χ χ' A) := fun k F => by
  ext z
  show α.toFun (ψ k) (F ((ψ k)⁻¹ • lineIdentification χ χ' z)) =
    α.toFun (ψ k) (F (lineIdentification χ χ' (k⁻¹ • z)))
  rw [lineIdentification_smul hχ, map_inv]

/-- **Multiplication by the Bott element commutes with the change of group.** -/
theorem k0Restrict_bottHom (hχ : ∀ k, χ' k = χ (ψ k)) (x : α.k0) :
    k0Map (lineTransfer₀ χ χ' A) (isEquivariant_lineTransfer₀ hψ hχ)
        ((α.zeroAtInftySpace (WeightLine χ)).k0Restrict ψ hψ (α.bottHom χ x)) =
      (α.comap ψ hψ).bottHom χ' (α.k0Restrict ψ hψ x) := by
  refine (α.comap ψ hψ).sectionsHom_injective (WeightLine χ') ?_
  rw [sectionsHom_bottHom]
  have he : ∀ k r, AlgHom.id ℂ _ (α.l1Action (ψ k) r) =
      (α.comap ψ hψ).l1Action k (AlgHom.id ℂ _ r) := fun _ _ => rfl
  have hk0 : restrictMap he hψ (α.k0ToL1 x) =
      (α.comap ψ hψ).k0ToL1 (α.k0Restrict ψ hψ x) := by
    refine DFunLike.congr_fun (k0_hom_ext
      (φ := (restrictMap he hψ).comp α.k0ToL1)
      (ψ := (α.comap ψ hψ).k0ToL1.comp (α.unitK0Restrict ψ hψ)) fun P => ?_)
      (x : equivariantK0 α.unitAction)
    simp only [AddMonoidHom.comp_apply, k0ToL1, unitK0Restrict, equivariantK0.map,
      equivariantK0.lift_of, restrictMap_of]
    rfl
  rw [← hk0]
  refine Eq.trans ?_ (restrictMap_bottMul (hσ := α.continuous_l1Action)
    (hσ' := (α.comap ψ hψ).continuous_l1Action) hψ hχ he (α.k0ToL1 x))
  rw [← sectionsHom_bottHom, sectionsHom, sectionsHom, AddMonoidHom.comp_apply,
    AddMonoidHom.comp_apply, AddSubgroup.coe_subtype, AddSubgroup.coe_subtype,
    coe_k0Map_k0Restrict]
  have hsq : ∀ k F, (onePointHom (A := A) (WeightLine χ')).comp
        (unitMap (lineTransfer₀ χ χ' A))
        ((α.zeroAtInftySpace (WeightLine χ)).unitAction (ψ k) F) =
      onePointAction (WeightLine χ') (α.comap ψ hψ).l1Action (α.comap ψ hψ).continuous_l1Action k
        ((onePointHom (A := A) (WeightLine χ')).comp (unitMap (lineTransfer₀ χ χ' A)) F) :=
    fun k F => (congrArg _ ((isEquivariant_lineTransfer₀ (α := α) hψ hχ).unitMap k F)).trans
      ((α.comap ψ hψ).onePointHom_equivariant (WeightLine χ') k _)
  have hcomm : (onePointHom (A := A) (WeightLine χ')).comp (unitMap (lineTransfer₀ χ χ' A)) =
      (lineTransfer χ χ' _).comp (onePointHom (A := A) (WeightLine χ)) := by
    refine AlgHom.ext fun F => ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
    induction z using OnePoint.rec <;>
      simp [ofLp_onePointHom_infty, ofLp_onePointHom_coe]
    rfl
  have hsq' : ∀ k F, (lineTransfer χ χ' _).comp (onePointHom (A := A) (WeightLine χ))
        ((α.zeroAtInftySpace (WeightLine χ)).unitAction (ψ k) F) =
      onePointAction (WeightLine χ') (α.comap ψ hψ).l1Action (α.comap ψ hψ).continuous_l1Action k
        ((lineTransfer χ χ' _).comp (onePointHom (A := A) (WeightLine χ)) F) := fun k F => by
    rw [← hcomm]
    exact hsq k F
  refine (map_restrictMap hψ _ (onePointHom (A := A) (WeightLine χ'))
    ((α.comap ψ hψ).onePointHom_equivariant (WeightLine χ')) hsq _).trans ?_
  refine Eq.trans ?_ (restrictMap_map hψ (onePointHom (A := A) (WeightLine χ))
    (α.onePointHom_equivariant (WeightLine χ)) (lineTransfer_equivariant hχ he) hsq' _).symm
  exact restrictMap_congr hψ hcomm hsq hsq' _

/-- **Periodicity of suspensions commutes with maps equivariant along a homomorphism.** -/
theorem suspendedRestrict_euclideanPeriodicity [CompleteSpace A] [CompleteSpace A']
    {f : A →ₙₐ[ℂ] A'} (hf : (α.comap ψ hψ).IsEquivariant α' f) (hc : Continuous f) (j : ℕ)
    (x : (α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0) :
    α'.euclideanPeriodicity j (suspendedRestrict hf hc (EuclideanSpace ℝ (Fin j)) x) =
      suspendedRestrict hf hc (EuclideanSpace ℝ (Fin (j + 2))) (α.euclideanPeriodicity j x) := by
  refine (euclideanPeriodicity_natural (α := α.comap ψ hψ) j hf hc _).trans (congrArg _ ?_)
  have h := (α.zeroAtInfty (EuclideanSpace ℝ (Fin j))).k0Restrict_bottHom hψ
    (χ := (1 : G →ₜ* Circle)) (χ' := (1 : K →ₜ* Circle)) (fun _ => rfl) x
  refine (euclideanPeriodicity_apply _ _ _).trans ?_
  refine (congrArg (k0Map _ _) h.symm).trans ?_
  refine Eq.trans ?_ (congrArg ((α.zeroAtInfty (EuclideanSpace ℝ (Fin (j + 2)))).k0Restrict ψ hψ)
    (euclideanPeriodicity_apply α j x)).symm
  refine Eq.trans ?_ (k0Restrict_k0Map ψ hψ (α.isEquivariant_fromTrivialLine j) _).symm
  exact (k0Map_k0Map _ _ _).trans (k0Map_congr _ _
    (fun F => ZeroAtInftyContinuousMap.ext fun z => rfl) _)

/-- **The groups of the suspensions in even degree commute with maps equivariant along a
homomorphism.** -/
theorem suspendedRestrict_k0EquivEuclideanEven [CompleteSpace A] [CompleteSpace A']
    {f : A →ₙₐ[ℂ] A'} (hf : (α.comap ψ hψ).IsEquivariant α' f) (hc : Continuous f) :
    ∀ (m : ℕ) (x : α.k0), suspendedRestrict hf hc (EuclideanSpace ℝ (Fin (2 * m)))
      (α.k0EquivEuclideanEven m x) =
      α'.k0EquivEuclideanEven m (k0Map f hf (α.k0Restrict ψ hψ x))
  | 0, x => by
    refine α'.k0EquivEuclideanZero.injective ?_
    refine Eq.trans ?_ (AddEquiv.apply_symm_apply _ _).symm
    refine (k0Map_k0Map _ _ _).trans ?_
    refine (congrArg (k0Map _ _) (k0Restrict_k0Map ψ hψ (β := α.zeroAtInfty _) _ x)).trans ?_
    exact (k0Map_k0Map _ _ _).trans (k0Map_congr _ _ (fun _ => rfl) _)
  | m + 1, x =>
    (suspendedRestrict_euclideanPeriodicity hψ hf hc (2 * m) _).symm.trans
      (congrArg (α'.euclideanPeriodicity (2 * m))
        (suspendedRestrict_k0EquivEuclideanEven hf hc m x))

end AlgAction

end KTheory
