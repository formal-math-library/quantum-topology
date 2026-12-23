import Canon.Lemmas.ClassicalLanglands.GroupDifferentials.Frame

/-!
# Pulling the cotangent space at the identity back along a point

Let `G` be a group scheme over a field `k`, `ε : B₀ → k` the identity in an affine chart and `g` a
point of `G` with values in a `k`-algebra `R`. The universal deformation of `g` over `R ⊕ Ω[R⁄k]`,
translated by `g⁻¹`, is a deformation of the identity, that is a linear map from the cotangent
space at the identity to `Ω[R⁄k]`: it takes a covector to the pullback along `g` of the invariant
form it spans. For commutative `G` it is additive in `g`.

## Main definitions

* `AlgebraicGeometry.cotangentLiftEquiv`: deformations of the identity are linear maps.
* `AlgebraicGeometry.cotangentPullback`: the pullback along a point.

## Main results

* `AlgebraicGeometry.cotangentPullback_mul`: additivity in the point.
* `AlgebraicGeometry.cotangentPullback_comp`: naturality in the algebra.
* `AlgebraicGeometry.span_range_cotangentPullback`: on a chart the pullbacks span the
  differentials.
-/

noncomputable section

open CategoryTheory Opposite CartesianMonoidalCategory MonObj TrivSqZeroExt TensorProduct

universe u

namespace AlgebraicGeometry

/-- A module over a commutative ring as a module over the opposite ring. -/
@[implicit_reducible]
def symmetricModule (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] : Module Rᵐᵒᵖ M :=
  Module.compHom M (RingEquiv.toOpposite R).symm.toRingHom

/-- The two actions agree. -/
theorem isCentralScalar_symmetricModule (R M : Type u) [CommRing R] [AddCommGroup M] [Module R M] :
    letI := symmetricModule R M
    IsCentralScalar R M :=
  letI := symmetricModule R M
  ⟨fun _ _ => rfl⟩

variable {k : Type u} [Field k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀] [Algebra B₀ k]
  [IsScalarTower k B₀ k]

/-- The class of the differential of a function at the point. -/
def cotangentClass (b : B₀) : k ⊗[B₀] Ω[B₀⁄k] :=
  1 ⊗ₜ KaehlerDifferential.D k B₀ b

omit [IsScalarTower k B₀ k] in
/-- A linear map on the cotangent space turns multiples by functions into multiples by their
values. -/
theorem map_one_tmul_smul {M : Type u} [AddCommGroup M] [Module k M]
    (ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) (b : B₀) (w : Ω[B₀⁄k]) :
    ξ ((1 : k) ⊗ₜ (b • w)) = algebraMap B₀ k b • ξ ((1 : k) ⊗ₜ w) := by
  rw [tmul_smul, ← algebraMap_smul k b, map_smul]

omit [IsScalarTower k B₀ k] in
/-- The classes of differentials span the cotangent space. -/
theorem cotangentSpace_ext {M : Type u} [AddCommGroup M] [Module k M]
    {ξ θ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M} (h : ∀ b, ξ (cotangentClass b) = θ (cotangentClass b)) :
    ξ = θ := by
  refine LinearMap.ext fun x => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | tmul c w =>
    have hc : c ⊗ₜ[B₀] w = c • ((1 : k) ⊗ₜ[B₀] w) := by
      rw [smul_tmul', smul_eq_mul, _root_.mul_one]
    rw [hc, map_smul, map_smul]
    clear hc
    congr 1
    have hw : w ∈ Submodule.span B₀ (Set.range (KaehlerDifferential.D k B₀)) := by
      rw [KaehlerDifferential.span_range_derivation]
      trivial
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨b, rfl⟩ := hw
      exact h b
    | zero => simp
    | add w w' _ _ hw hw' => simp [tmul_add, hw, hw']
    | smul b w _ hw => rw [map_one_tmul_smul, map_one_tmul_smul, hw]

section Deformation

variable {A M : Type u} [CommRing A] [Algebra k A] [AddCommGroup M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsCentralScalar A M] [Module k M] [IsScalarTower k A M]

/-- The algebra map `b ↦ ε b + ξ (d b)` of a linear map on the cotangent space. -/
def cotangentHom (ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) : B₀ →ₐ[k] TrivSqZeroExt A M where
  toFun b := inl (algebraMap k A (algebraMap B₀ k b)) + inr (ξ (cotangentClass b))
  map_one' := TrivSqZeroExt.ext (by simp) (by simp [cotangentClass])
  map_mul' b c := TrivSqZeroExt.ext (by simp) (by
    simp only [cotangentClass, Derivation.leibniz, tmul_add, map_add, map_one_tmul_smul, snd_add,
      snd_inl, snd_inr, snd_mul, fst_add, fst_inl, fst_inr, _root_.add_zero, _root_.zero_add,
      op_smul_eq_smul, algebraMap_smul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp [cotangentClass])
  map_add' b c := TrivSqZeroExt.ext (by simp) (by simp [cotangentClass, tmul_add])
  commutes' r := TrivSqZeroExt.ext
    (by simp [algebraMap_eq_inl', ← IsScalarTower.algebraMap_apply k B₀ k])
    (by simp [cotangentClass, algebraMap_eq_inl'])

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

omit [IsOpenImmersion j₀.left] in
include h₀ in
/-- The deformation of the identity of a linear map on the cotangent space. -/
theorem sqZeroIncl_cotangentHom (ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) :
    sqZeroIncl k A M ≫ specMap (cotangentHom ξ) ≫ j₀ = 1 := by
  rw [← Category.assoc, ← specMap_comp, show (fstHom k A M).comp (cotangentHom ξ) =
    (Algebra.ofId k A).comp (IsScalarTower.toAlgHom k B₀ k) from
      AlgHom.ext fun b => by simp [cotangentHom], specMap_comp, Category.assoc]
  rw [show specMap (IsScalarTower.toAlgHom k B₀ k) ≫ j₀ = 1 from h₀, MonObj.comp_one]

include h₀ in
/-- Every deformation of the identity is the one of exactly one linear map. -/
theorem bijective_cotangentHom : Function.Bijective
    fun ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M => (⟨specMap (cotangentHom ξ) ≫ j₀,
      sqZeroIncl_cotangentHom j₀ h₀ ξ⟩ :
        SqZeroLift A M (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ G)) := by
  refine ⟨fun ξ θ h => cotangentSpace_ext fun b => ?_, fun q => ?_⟩
  · have h' : specMap (cotangentHom (A := A) ξ) = specMap (cotangentHom (A := A) θ) :=
      Over.OverMorphism.ext ((cancel_mono j₀.left).1
        (congrArg CommaMorphism.left (congrArg Subtype.val h)))
    have h'' := congrArg (fun g => (g.unop.hom b).snd) (algSpec.fullyFaithful.map_injective h')
    simpa [cotangentHom] using h''
  · let : Algebra B₀ A := ((Algebra.ofId k A).comp (IsScalarTower.toAlgHom k B₀ k)).toRingHom.toAlgebra
    have : IsScalarTower k B₀ A := IsScalarTower.of_algebraMap_eq'
      ((Algebra.ofId k A).comp (IsScalarTower.toAlgHom k B₀ k)).comp_algebraMap.symm
    have : IsScalarTower B₀ k A := IsScalarTower.of_algebraMap_eq' rfl
    let : Module B₀ M := Module.compHom M (algebraMap B₀ k)
    have : IsScalarTower B₀ k M := .of_algebraMap_smul fun _ _ => rfl
    have : IsScalarTower B₀ A M := .of_algebraMap_smul fun b m => by
      change algebraMap k A (algebraMap B₀ k b) • m = algebraMap B₀ k b • m
      exact algebraMap_smul A _ m
    have : IsScalarTower k B₀ M := .of_algebraMap_smul fun r m => by
      change algebraMap B₀ k (algebraMap k B₀ r) • m = r • m
      rw [← IsScalarTower.algebraMap_apply]
      rfl
    obtain ⟨ψ, hψ, hq⟩ := exists_sqZeroLift_eq j₀ q.1 (q.2.trans (chartPoint_eq_one j₀ h₀).symm)
    refine ⟨(derivationOfLift ψ hψ).liftKaehlerDifferential.liftBaseChange k, Subtype.ext ?_⟩
    refine Eq.trans ?_ hq
    have e : cotangentHom (A := A)
        ((derivationOfLift ψ hψ).liftKaehlerDifferential.liftBaseChange k) = ψ :=
      AlgHom.ext fun b => TrivSqZeroExt.ext ((by simp [cotangentHom] :
        _ = algebraMap k A (algebraMap B₀ k b)).trans (hψ b).symm)
        (by simp [cotangentHom, cotangentClass, derivationOfLift])
    exact congrArg (fun φ : B₀ →ₐ[k] TrivSqZeroExt A M => specMap φ ≫ j₀) e

/-- Deformations of the identity are linear maps on the cotangent space. -/
def cotangentLiftEquiv : (k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) ≃
    SqZeroLift A M (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k A)) ⟶ G) :=
  Equiv.ofBijective _ (bijective_cotangentHom j₀ h₀)

/-- The deformation of a linear map. -/
theorem cotangentLiftEquiv_apply (ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) :
    (cotangentLiftEquiv (A := A) j₀ h₀ ξ).1 = specMap (cotangentHom ξ) ≫ j₀ :=
  rfl

/-- The zero map gives the constant deformation. -/
theorem cotangentLiftEquiv_zero :
    (cotangentLiftEquiv (A := A) (M := M) j₀ h₀ 0).1 = 1 := by
  rw [cotangentLiftEquiv_apply, show cotangentHom (A := A) (0 : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) =
    (Algebra.ofId k (TrivSqZeroExt A M)).comp (IsScalarTower.toAlgHom k B₀ k) from
      AlgHom.ext fun b => TrivSqZeroExt.ext (by simp [cotangentHom, algebraMap_eq_inl'])
        (by simp [cotangentHom, algebraMap_eq_inl']), specMap_comp, Category.assoc]
  rw [show specMap (IsScalarTower.toAlgHom k B₀ k) ≫ j₀ = 1 from h₀, MonObj.comp_one]

section Map

variable {A' M' : Type u} [CommRing A'] [Algebra k A'] [AddCommGroup M'] [Module A' M']
  [Module A'ᵐᵒᵖ M'] [IsCentralScalar A' M'] [Module k M'] [IsScalarTower k A' M']

/-- The map of thickenings of an algebra map and a semilinear map of the modules. -/
def thickeningMap (φ : A →ₐ[k] A') (l : M →ₗ[k] M') (hl : ∀ a m, l (a • m) = φ a • l m) :
    TrivSqZeroExt A M →ₐ[k] TrivSqZeroExt A' M' where
  toFun z := inl (φ z.fst) + inr (l z.snd)
  map_one' := TrivSqZeroExt.ext (by simp) (by simp)
  map_mul' z w := TrivSqZeroExt.ext (by simp) (by simp [hl, op_smul_eq_smul])
  map_zero' := TrivSqZeroExt.ext (by simp) (by simp)
  map_add' z w := TrivSqZeroExt.ext (by simp) (by simp)
  commutes' r := TrivSqZeroExt.ext (by simp [algebraMap_eq_inl'])
    (by simp [algebraMap_eq_inl'])

/-- Deformations of the identity are natural in the algebra and the module. -/
theorem thickeningMap_cotangentLift (φ : A →ₐ[k] A') (l : M →ₗ[k] M')
    (hl : ∀ a m, l (a • m) = φ a • l m) (ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) :
    specMap (thickeningMap φ l hl) ≫ (cotangentLiftEquiv (A := A) j₀ h₀ ξ).1 =
      (cotangentLiftEquiv (A := A') j₀ h₀ (l ∘ₗ ξ)).1 := by
  rw [cotangentLiftEquiv_apply, cotangentLiftEquiv_apply, ← Category.assoc, ← specMap_comp]
  congr 4
  exact AlgHom.ext fun b => TrivSqZeroExt.ext (by simp [thickeningMap, cotangentHom])
    (by simp [thickeningMap, cotangentHom])

end Map

/-- The sum of two linear maps gives the product of the deformations. -/
theorem cotangentLiftEquiv_add (ξ θ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] M) :
    (cotangentLiftEquiv (A := A) j₀ h₀ (ξ + θ)).1 =
      (cotangentLiftEquiv (A := A) j₀ h₀ ξ).1 * (cotangentLiftEquiv (A := A) j₀ h₀ θ).1 := by
  let E := fun {N : Type u} [AddCommGroup N] [Module A N] [Module Aᵐᵒᵖ N] [IsCentralScalar A N]
    [Module k N] [IsScalarTower k A N] (ζ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] N) =>
      (cotangentLiftEquiv (A := A) j₀ h₀ ζ).1
  let L := LinearMap.inl k M M ∘ₗ ξ
  let R := LinearMap.inr k M M ∘ₗ θ
  obtain ⟨ζ, hζ⟩ := (cotangentLiftEquiv (A := A) j₀ h₀).surjective ⟨E L * E R, by
    rw [MonObj.comp_mul, (cotangentLiftEquiv j₀ h₀ L).2, (cotangentLiftEquiv j₀ h₀ R).2,
      _root_.mul_one]⟩
  have hζ' : E ζ = E L * E R := congrArg Subtype.val hζ
  have key : ∀ (l : M × M →ₗ[k] M) (hl : ∀ (a : A) m, l (a • m) = AlgHom.id k A a • l m),
      E (l ∘ₗ ζ) = E (l ∘ₗ L) * E (l ∘ₗ R) := fun l hl => by
    simp only [E, ← thickeningMap_cotangentLift j₀ h₀ (AlgHom.id k A) l hl]
    rw [show (cotangentLiftEquiv (A := A) j₀ h₀ ζ).1 = _ from hζ', MonObj.comp_mul]
  have e₁ : LinearMap.fst k M M ∘ₗ ζ = ξ := by
    refine (cotangentLiftEquiv (A := A) j₀ h₀).injective (Subtype.ext ?_)
    refine (key _ fun a m => rfl).trans ?_
    simp only [L, R, E, ← LinearMap.comp_assoc, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
      LinearMap.id_comp, LinearMap.zero_comp, cotangentLiftEquiv_zero, _root_.mul_one]
  have e₂ : LinearMap.snd k M M ∘ₗ ζ = θ := by
    refine (cotangentLiftEquiv (A := A) j₀ h₀).injective (Subtype.ext ?_)
    refine (key _ fun a m => rfl).trans ?_
    simp only [L, R, E, ← LinearMap.comp_assoc, LinearMap.snd_comp_inl, LinearMap.snd_comp_inr,
      LinearMap.id_comp, LinearMap.zero_comp, cotangentLiftEquiv_zero, _root_.one_mul]
  have h := key (LinearMap.fst k M M + LinearMap.snd k M M) fun a m => (smul_add _ _ _).symm
  rw [LinearMap.add_comp, LinearMap.add_comp, LinearMap.add_comp, e₁, e₂] at h
  simpa only [L, R, E, ← LinearMap.comp_assoc, LinearMap.fst_comp_inl, LinearMap.fst_comp_inr,
    LinearMap.snd_comp_inl, LinearMap.snd_comp_inr, LinearMap.id_comp, LinearMap.zero_comp,
    _root_.add_zero, _root_.zero_add] using h

end Deformation

variable {R : Type u} [CommRing R] [Algebra k R]

/-- The universal deformation `r ↦ r + d r`. -/
def universalDeformation (R : Type u) [CommRing R] [Algebra k R] :
    letI := symmetricModule R Ω[R⁄k]
    haveI := isCentralScalar_symmetricModule R Ω[R⁄k]
    R →ₐ[k] TrivSqZeroExt R Ω[R⁄k] :=
  letI := symmetricModule R Ω[R⁄k]
  haveI := isCentralScalar_symmetricModule R Ω[R⁄k]
  derivationLift (A := R) (KaehlerDifferential.D k R)

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ G) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1)

/-- The pullback along `g` of the cotangent space at the identity. -/
def cotangentPullback (g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G) :
    k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] Ω[R⁄k] :=
  letI := symmetricModule R Ω[R⁄k]
  haveI := isCentralScalar_symmetricModule R Ω[R⁄k]
  (cotangentLiftEquiv (A := R) j₀ h₀).symm
    ⟨(sqZeroProj k R Ω[R⁄k] ≫ g⁻¹) * (specMap (universalDeformation R) ≫ g), by
      rw [MonObj.comp_mul, sqZeroIncl_proj_assoc, ← Category.assoc, ← specMap_comp,
        show (fstHom k R Ω[R⁄k]).comp (universalDeformation R) = AlgHom.id k R from
          AlgHom.ext fun r => by simp [universalDeformation, derivationLift],
        show specMap (AlgHom.id k R) = 𝟙 _ from (algSpec (CommRingCat.of k)).map_id _,
        Category.id_comp, inv_mul_cancel]⟩

/-- The universal deformation of a point is the translate of its cotangent pullback. -/
theorem universalDeformation_comp
    (g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G) :
    letI := symmetricModule R Ω[R⁄k]
    haveI := isCentralScalar_symmetricModule R Ω[R⁄k]
    specMap (universalDeformation R) ≫ g = (sqZeroProj k R Ω[R⁄k] ≫ g) *
      (cotangentLiftEquiv (A := R) j₀ h₀ (cotangentPullback j₀ h₀ g)).1 := by
  let := symmetricModule R Ω[R⁄k]
  have := isCentralScalar_symmetricModule R Ω[R⁄k]
  rw [cotangentPullback, Equiv.apply_symm_apply, ← _root_.mul_assoc, ← MonObj.comp_mul,
    mul_inv_cancel, MonObj.comp_one, _root_.one_mul]

/-- The cotangent pullback is determined by the deformation. -/
theorem cotangentPullback_eq
    {g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G}
    {ξ : k ⊗[B₀] Ω[B₀⁄k] →ₗ[k] Ω[R⁄k]}
    (h : letI := symmetricModule R Ω[R⁄k]
      haveI := isCentralScalar_symmetricModule R Ω[R⁄k]
      specMap (universalDeformation R) ≫ g = (sqZeroProj k R Ω[R⁄k] ≫ g) *
        (cotangentLiftEquiv (A := R) j₀ h₀ ξ).1) :
    cotangentPullback j₀ h₀ g = ξ := by
  let := symmetricModule R Ω[R⁄k]
  have := isCentralScalar_symmetricModule R Ω[R⁄k]
  exact (cotangentLiftEquiv (A := R) j₀ h₀).injective (Subtype.ext (mul_left_cancel
    ((universalDeformation_comp j₀ h₀ g).symm.trans h)))

/-- On a commutative group the cotangent pullback of a product is the sum. -/
theorem cotangentPullback_mul [IsCommMonObj G]
    (g h : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G) :
    cotangentPullback j₀ h₀ (g * h) = cotangentPullback j₀ h₀ g + cotangentPullback j₀ h₀ h := by
  refine cotangentPullback_eq j₀ h₀ ?_
  let := symmetricModule R Ω[R⁄k]
  have := isCentralScalar_symmetricModule R Ω[R⁄k]
  rw [MonObj.comp_mul, universalDeformation_comp j₀ h₀ g, universalDeformation_comp j₀ h₀ h,
    cotangentLiftEquiv_add, MonObj.comp_mul, _root_.mul_mul_mul_comm]

/-- The identity pulls every covector back to zero. -/
theorem cotangentPullback_one :
    cotangentPullback j₀ h₀
      (1 : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G) = 0 := by
  refine cotangentPullback_eq j₀ h₀ ?_
  let := symmetricModule R Ω[R⁄k]
  have := isCentralScalar_symmetricModule R Ω[R⁄k]
  rw [MonObj.comp_one, MonObj.comp_one, cotangentLiftEquiv_zero, _root_.one_mul]

/-- The cotangent pullback of a product of points is the sum. -/
theorem cotangentPullback_prod [IsCommMonObj G] {I : Type*} (s : Finset I)
    (g : I → ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G)) :
    cotangentPullback j₀ h₀ (∏ i ∈ s, g i) = ∑ i ∈ s, cotangentPullback j₀ h₀ (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, cotangentPullback_one]
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, cotangentPullback_mul, ih]

/-- The cotangent pullback is natural in the algebra. -/
theorem cotangentPullback_comp {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R']
    (g : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G) :
    cotangentPullback j₀ h₀ (specMap (IsScalarTower.toAlgHom k R R') ≫ g) =
      (KaehlerDifferential.map k k R R').restrictScalars k ∘ₗ cotangentPullback j₀ h₀ g := by
  refine cotangentPullback_eq j₀ h₀ ?_
  let := symmetricModule R Ω[R⁄k]
  have := isCentralScalar_symmetricModule R Ω[R⁄k]
  let := symmetricModule R' Ω[R'⁄k]
  have := isCentralScalar_symmetricModule R' Ω[R'⁄k]
  let φ := IsScalarTower.toAlgHom k R R'
  let l := (KaehlerDifferential.map k k R R').restrictScalars k
  have hl : ∀ (a : R) m, l (a • m) = φ a • l m := fun a m => by
    change KaehlerDifferential.map k k R R' (a • m) = _
    rw [map_smul]
    exact (algebraMap_smul R' a _).symm
  have e₁ : (thickeningMap φ l hl).comp (universalDeformation R) =
      (universalDeformation R').comp φ :=
    AlgHom.ext fun r => TrivSqZeroExt.ext
      (by simp [thickeningMap, universalDeformation, derivationLift])
      (by simp [thickeningMap, universalDeformation, derivationLift, l, φ,
        KaehlerDifferential.map_D])
  have e₂ : (thickeningMap φ l hl).comp (inlAlgHom k R Ω[R⁄k]) =
      (inlAlgHom k R' Ω[R'⁄k]).comp φ :=
    AlgHom.ext fun r => TrivSqZeroExt.ext (by simp [thickeningMap]) (by simp [thickeningMap])
  rw [← Category.assoc, ← specMap_comp, ← e₁, specMap_comp, Category.assoc,
    universalDeformation_comp j₀ h₀ g, MonObj.comp_mul,
    thickeningMap_cotangentLift, ← Category.assoc, ← specMap_comp, e₂, specMap_comp,
    Category.assoc]

/-- On a chart the pullbacks of the covectors span the differentials. -/
theorem span_range_cotangentPullback
    (j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R)) ⟶ G) [IsOpenImmersion j.left] :
    Submodule.span R (Set.range (cotangentPullback j₀ h₀ j)) = ⊤ := by
  set S := Submodule.span R (Set.range (cotangentPullback j₀ h₀ j))
  let := symmetricModule R Ω[R⁄k]
  have := isCentralScalar_symmetricModule R Ω[R⁄k]
  let := symmetricModule R (Ω[R⁄k] ⧸ S)
  have := isCentralScalar_symmetricModule R (Ω[R⁄k] ⧸ S)
  have hl : ∀ (a : R) (m : Ω[R⁄k]), S.mkQ.restrictScalars k (a • m) =
      AlgHom.id k R a • S.mkQ.restrictScalars k m := fun a m => map_smul S.mkQ a m
  let Φ := thickeningMap (AlgHom.id k R) (S.mkQ.restrictScalars k) hl
  have e : specMap (Φ.comp (universalDeformation R)) = specMap (inlAlgHom k R (Ω[R⁄k] ⧸ S)) := by
    refine Over.OverMorphism.ext ((cancel_mono j.left).1 ?_)
    rw [← Over.comp_left, ← Over.comp_left]
    refine congrArg CommaMorphism.left ?_
    have hzero : (S.mkQ.restrictScalars k) ∘ₗ cotangentPullback j₀ h₀ j = 0 :=
      LinearMap.ext fun x => (Submodule.Quotient.mk_eq_zero S).2 (Submodule.subset_span ⟨x, rfl⟩)
    rw [specMap_comp, Category.assoc, universalDeformation_comp j₀ h₀ j, MonObj.comp_mul]
    simp only [Φ]
    rw [thickeningMap_cotangentLift, hzero, cotangentLiftEquiv_zero, _root_.mul_one,
      ← Category.assoc, ← specMap_comp]
    congr 4
    exact AlgHom.ext fun r => TrivSqZeroExt.ext (by simp [thickeningMap]) (by simp [thickeningMap])
  have h : ∀ r, KaehlerDifferential.D k R r ∈ S := fun r => by
    have h' := congrArg (fun g => (g.unop.hom r).snd) (algSpec.fullyFaithful.map_injective e)
    refine (Submodule.Quotient.mk_eq_zero S).1 ?_
    simpa [Φ, thickeningMap, universalDeformation, derivationLift] using h'
  rw [← top_le_iff, ← KaehlerDifferential.span_range_derivation, Submodule.span_le]
  rintro _ ⟨r, rfl⟩
  exact h r

end AlgebraicGeometry

end
