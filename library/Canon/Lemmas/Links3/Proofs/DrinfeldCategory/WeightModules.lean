import Canon.Lemmas.Links3.Proofs.DrinfeldCategory.GaugedAssociator
import Canon.Lemmas.Links3.Proofs.DrinfeldCategory.LinearPresentation

/-!
# Weight representations over the power series as topologically free modules

The proofs about the Drinfeld category act with a series in three legs on weight representations
over `k⟦ℏ⟧` at parameter one. Such a representation is a topologically free module of the Lie
algebra of its root datum, extended by the weights. This gives a fully faithful functor, which takes
the constraint of an invariant series to the official one and is monoidal for the two monoidal
categories of the series.

The finite index sets of the simple roots and of the basis of the weights are taken in `Type`.

## Main definitions

* `Published3.Links.WeightModules.toFormal`: the functor.
* `Published3.Links.WeightModules.tensorIso`: its compatibility with tensor products.

## Main results

* `Published3.Links.WeightModules.seriesAssociator_tensorIso`: the associativity constraints agree.
* `Published3.Links.WeightModules.exists_isDrinfeldMonoidal_iff`: the conditions on a series are the
  same for the two monoidal categories.
* `Published3.Links.WeightModules.exists_monoidal_toFormal`: the monoidal categories agree.
-/

universe u v

open CategoryTheory TopologicallyFreeLieModule Bridge.FormalRep
open Canon (seriesEnd CartanDatum RootDatum WeightRepresentation)
open Canon.WeightRepresentation
open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

namespace Published3.Links.WeightModules

section Module

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {k : Type u} [Field k] [CharZero k] {I : Type} [DecidableEq I] [Fintype I]
  {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {ι : Type} [Fintype ι] (b : Module.Basis ι ℤ X) (hD : D.IsFiniteType)

/-- The vectors over the coefficients whose extension is the module of a weight representation. -/
abbrev Coefficients (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) : Type u :=
  Fin (Module.finrank (PowerSeries k) V.space) → k

/-- The module of a weight representation in a basis. -/
def coordinates (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    PowerSeries k ⊗[k] Coefficients V ≃ₗ[PowerSeries k] V.space :=
  ((Pi.basisFun k (Fin (Module.finrank (PowerSeries k) V.space))).baseChange (PowerSeries k)).equiv
    (Module.finBasis (PowerSeries k) V.space) (Equiv.refl _)

omit [CharZero k] in
theorem seriesEnd_bijective (M : Type*) [AddCommGroup M] [Module k M] [Module.Finite k M] :
    Function.Bijective (seriesEnd k M) := by
  have h : ⇑(seriesEnd k M) = seriesHom ∘ FormalHom.ofSeries :=
    funext fun a => (seriesHom_ofSeries a).symm
  rw [h]
  exact seriesHom_bijective.comp ⟨fun a a' e => PowerSeries.ext fun n => congrFun e n,
    fun f => ⟨PowerSeries.mk f, funext fun n => PowerSeries.coeff_mk n f⟩⟩

/-- The action of the Lie algebra on a weight representation, in a basis. -/
def formalAction (V : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
    D.lieAlgebra k × (ι → k) →ₗ⁅k⁆ PowerSeries (Module.End k (Coefficients V)) :=
  let e := Equiv.ofBijective _ (seriesEnd_bijective (k := k) (Coefficients V))
  have h (x) : seriesEnd k _ (e.symm x) = x := e.apply_symm_apply x
  { toFun := fun x => e.symm ((coordinates V).symm.conj (extendedAction V b hD x))
    map_add' := fun x y => e.injective (by
      change seriesEnd k _ _ = seriesEnd k _ _
      simp only [map_add, h])
    map_smul' := fun c x => e.injective (by
      change seriesEnd k _ _ = seriesEnd k _ _
      simp only [map_smul, h, RingHom.id_apply, endAlgebra_smul]
      exact LinearMap.ext fun y => algebraMap_smul (PowerSeries k) c _)
    map_lie' := fun {x y} => e.injective (by
      change seriesEnd k _ _ = seriesEnd k _ _
      simp only [LieHom.map_lie, LieRing.of_associative_ring_bracket, map_sub, map_mul, h]
      simp only [Module.End.mul_eq_comp, LinearEquiv.conj_comp]) }

variable (U V W : WeightRepresentation R (1 : (PowerSeries k)ˣ))

/-- A weight representation over the power series as a topologically free module of the Lie
algebra that acts on it. -/
def formalModule : TopologicallyFreeLieModule k (D.lieAlgebra k × (ι → k)) :=
  ofFormalAction (Coefficients V) (formalAction b hD V)

instance finite_formalModule : Module.Finite k (formalModule b hD V).V :=
  inferInstanceAs (Module.Finite k (Coefficients V))

/-- The module of a weight representation is the extension of the coefficients. -/
def formalEquiv : PowerSeries k ⊗[k] (formalModule b hD V).V ≃ₗ[PowerSeries k] V.space :=
  coordinates V

theorem isPresentation_formalModule :
    IsPresentation (formalModule b hD V) (formalEquiv b hD V) (extendedAction V b hD) := fun x =>
  (congrArg (seriesEnd k (Coefficients V)) (ρ_ofFormalAction_apply _ _ x)).trans
    ((Equiv.ofBijective _ (seriesEnd_bijective (k := k) (Coefficients V))).apply_symm_apply _)

/-- Weight representations over the power series as topologically free modules. -/
def toFormal : WeightRepresentation R (1 : (PowerSeries k)ˣ) ⥤
    TopologicallyFreeLieModule k (D.lieAlgebra k × (ι → k)) where
  obj := formalModule b hD
  map {V W} f := (isPresentation_formalModule b hD V).hom (isPresentation_formalModule b hD W)
    f.toLinearMap (extendedAction_natural b hD f)
  map_id V := (isPresentation_formalModule b hD V).hom_id
  map_comp {U V W} _ _ := ((isPresentation_formalModule b hD U).hom_comp
    (isPresentation_formalModule b hD V) (isPresentation_formalModule b hD W)
      (isPresentation_formalModule b hD V)).symm

instance full_toFormal : (toFormal (k := k) (R := R) b hD).Full where
  map_surjective {V W} F := by
    obtain ⟨f, hf, h⟩ := (isPresentation_formalModule b hD V).exists_hom
      (isPresentation_formalModule b hD W) F
    exact ⟨homOfExtended b hD f hf, h.symm⟩

instance faithful_toFormal : (toFormal (k := k) (R := R) b hD).Faithful where
  map_injective {V W} f f' h := hom_ext ((isPresentation_formalModule b hD V).hom_injective
    (isPresentation_formalModule b hD W) (hf := extendedAction_natural b hD f)
      (hf' := extendedAction_natural b hD f') h)

theorem isPresentation_tensor :
    IsPresentation
      (TopologicallyFreeLieModule.tensorObj (formalModule b hD V) (formalModule b hD W))
      (tensorEquiv (formalEquiv b hD V) (formalEquiv b hD W))
        (extendedAction (tensor V W) b hD) := fun x =>
  ((isPresentation_formalModule b hD V).tensor (isPresentation_formalModule b hD W) x).trans
    (congrArg _ (extendedAction_tensor V W b hD x).symm)

/-- The tensor product of weight representations is that of topologically free modules. -/
def tensorIso : TopologicallyFreeLieModule.tensorObj (formalModule b hD V) (formalModule b hD W) ≅
    formalModule b hD (tensor V W) :=
  (isPresentation_tensor b hD V W).iso (isPresentation_formalModule b hD (tensor V W))

variable (R) in
theorem isPresentation_weightUnit :
    IsPresentation (TopologicallyFreeLieModule.unit k (D.lieAlgebra k × (ι → k))) (unitEquiv k _)
      (extendedAction (unit R 1) b hD) := fun x =>
  (isPresentation_unit x).trans (congrArg _ (extendedAction_unit R b hD x).symm)

variable (R) in
/-- The unit of the weight representations is that of the topologically free modules. -/
def unitIso : TopologicallyFreeLieModule.unit k (D.lieAlgebra k × (ι → k)) ≅
    formalModule b hD (unit R 1) :=
  (isPresentation_weightUnit R b hD).iso (isPresentation_formalModule b hD (unit R 1))

open Canon.FiniteType in
omit [CharZero k] in
theorem isInvariantSeries_iff {g : Type*} [LieRing g] [LieAlgebra k g] {n : ℕ}
    {u : PowerSeries (EnvelopingPower k g n)} : IsInvariantSeries u ↔
      ∀ i, PowerSeries.coeff i u ∈ UniversalEnvelopingAlgebra.invariants k g n := by
  refine forall_congr' fun i => ?_
  rw [UniversalEnvelopingAlgebra.invariants, Subalgebra.mem_centralizer_iff, Set.forall_mem_range]
  refine forall_congr' fun x => ?_
  have h : UniversalEnvelopingAlgebra.diag k g n x = ∑ i, leg (k := k) i x := by
    rw [UniversalEnvelopingAlgebra.diag, UniversalEnvelopingAlgebra.legSum_apply]
    rfl
  rw [h]
  rfl

variable {U V} in
/-- The isomorphisms of tensor products are natural in the first factor. -/
theorem tensorIso_natural_left (f : U ⟶ V) :
    rTensorHom ((toFormal b hD).map f) (formalModule b hD W) ≫ (tensorIso b hD V W).hom =
      (tensorIso b hD U W).hom ≫ (toFormal b hD).map (tensorHom f (𝟙 W)) := by
  have hU := isPresentation_formalModule b hD U
  have hV := isPresentation_formalModule b hD V
  have hW := isPresentation_formalModule b hD W
  have hUW := isPresentation_formalModule b hD (tensor U W)
  have hVW := isPresentation_formalModule b hD (tensor V W)
  have h := hU.rTensorHom_hom hW hV f.toLinearMap (extendedAction_natural b hD f)
  change rTensorHom (hU.hom hV f.toLinearMap (extendedAction_natural b hD f))
      (formalModule b hD W) ≫ (isPresentation_tensor b hD V W).hom hVW LinearMap.id (fun _ => rfl) =
    (isPresentation_tensor b hD U W).hom hUW LinearMap.id (fun _ => rfl) ≫
      hUW.hom hVW (tensorHom f (𝟙 W)).toLinearMap (extendedAction_natural b hD _)
  rw [h, IsPresentation.hom_comp, IsPresentation.hom_comp]
  exact IsPresentation.hom_congr _ _ _ _ rfl

variable {V W} in
/-- The isomorphisms of tensor products are natural in the second factor. -/
theorem tensorIso_natural_right (f : V ⟶ W) :
    lTensorHom (formalModule b hD U) ((toFormal b hD).map f) ≫ (tensorIso b hD U W).hom =
      (tensorIso b hD U V).hom ≫ (toFormal b hD).map (tensorHom (𝟙 U) f) := by
  have hU := isPresentation_formalModule b hD U
  have hV := isPresentation_formalModule b hD V
  have hW := isPresentation_formalModule b hD W
  have hUW := isPresentation_formalModule b hD (tensor U W)
  have hUV := isPresentation_formalModule b hD (tensor U V)
  have h := hU.lTensorHom_hom hV hW f.toLinearMap (extendedAction_natural b hD f)
  change lTensorHom (formalModule b hD U) (hV.hom hW f.toLinearMap (extendedAction_natural b hD f))
      ≫ (isPresentation_tensor b hD U W).hom hUW LinearMap.id (fun _ => rfl) =
    (isPresentation_tensor b hD U V).hom hUV LinearMap.id (fun _ => rfl) ≫
      hUV.hom hUW (tensorHom (𝟙 U) f).toLinearMap (extendedAction_natural b hD _)
  rw [h, IsPresentation.hom_comp, IsPresentation.hom_comp]
  exact IsPresentation.hom_congr _ _ _ _ rfl

theorem lid_tensorIso :
    (lid (formalModule b hD V)).hom = rTensorHom (unitIso R b hD).hom (formalModule b hD V) ≫
      (tensorIso b hD (unit R 1) V).hom ≫ (toFormal b hD).map (leftUnitor V).hom := by
  have h1 := isPresentation_formalModule b hD (unit R (1 : (PowerSeries k)ˣ))
  have hV := isPresentation_formalModule b hD V
  have hT := isPresentation_formalModule b hD (tensor (unit R 1) V)
  have h := (isPresentation_weightUnit R b hD).rTensorHom_hom hV h1 LinearMap.id fun _ => rfl
  have hl : ∀ x, (TensorProduct.lid (PowerSeries k) V.space).toLinearMap ∘ₗ
      tensorAction 0 (extendedAction V b hD) x = extendedAction V b hD x ∘ₗ
        (TensorProduct.lid (PowerSeries k) V.space).toLinearMap := fun x =>
    TensorProduct.ext' fun r v => by simp [tensorAction]
  rw [hV.lid_hom hl]
  change _ = rTensorHom ((isPresentation_weightUnit R b hD).hom h1 LinearMap.id fun _ => rfl)
    (formalModule b hD V) ≫ (isPresentation_tensor b hD (unit R 1) V).hom hT LinearMap.id
      (fun _ => rfl) ≫ hT.hom hV (leftUnitor V).hom.toLinearMap (extendedAction_natural b hD _)
  rw [h, IsPresentation.hom_comp, IsPresentation.hom_comp]
  refine IsPresentation.hom_congr _ _ _ _ ?_
  rw [LinearMap.rTensor_id]
  rfl

theorem rid_tensorIso :
    (rid (formalModule b hD V)).hom = lTensorHom (formalModule b hD V) (unitIso R b hD).hom ≫
      (tensorIso b hD V (unit R 1)).hom ≫ (toFormal b hD).map (rightUnitor V).hom := by
  have h1 := isPresentation_formalModule b hD (unit R (1 : (PowerSeries k)ˣ))
  have hV := isPresentation_formalModule b hD V
  have hT := isPresentation_formalModule b hD (tensor V (unit R 1))
  have h := hV.lTensorHom_hom (isPresentation_weightUnit R b hD) h1 LinearMap.id fun _ => rfl
  have hr : ∀ x, (TensorProduct.rid (PowerSeries k) V.space).toLinearMap ∘ₗ
      tensorAction (extendedAction V b hD) 0 x = extendedAction V b hD x ∘ₗ
        (TensorProduct.rid (PowerSeries k) V.space).toLinearMap := fun x =>
    TensorProduct.ext' fun v r => by simp [tensorAction]
  rw [hV.rid_hom hr]
  change _ = lTensorHom (formalModule b hD V) ((isPresentation_weightUnit R b hD).hom h1
    LinearMap.id fun _ => rfl) ≫ (isPresentation_tensor b hD V (unit R 1)).hom hT LinearMap.id
      (fun _ => rfl) ≫ hT.hom hV (rightUnitor V).hom.toLinearMap (extendedAction_natural b hD _)
  rw [h, IsPresentation.hom_comp, IsPresentation.hom_comp]
  refine IsPresentation.hom_congr _ _ _ _ ?_
  rw [LinearMap.lTensor_id]
  rfl

open Canon.FiniteType in
/-- **The associativity constraints agree.** -/
theorem seriesAssociator_tensorIso
    (Φ : (PowerSeries (EnvelopingPower k (D.lieAlgebra k × (ι → k)) 3))ˣ)
    (hΦ : IsInvariantSeries Φ.val) :
    rTensorHom (tensorIso b hD U V).hom (formalModule b hD W) ≫
        (tensorIso b hD (tensor U V) W).hom ≫
          (toFormal b hD).map (seriesAssociator b hD U V W Φ hΦ).hom =
      (TopologicallyFreeLieModule.associator Φ.val (formalModule b hD U) (formalModule b hD V)
          (formalModule b hD W)).hom ≫ lTensorHom (formalModule b hD U) (tensorIso b hD V W).hom ≫
        (tensorIso b hD U (tensor V W)).hom := by
  have hU := isPresentation_formalModule b hD U
  have hV := isPresentation_formalModule b hD V
  have hW := isPresentation_formalModule b hD W
  have hUV := isPresentation_formalModule b hD (tensor U V)
  have hVW := isPresentation_formalModule b hD (tensor V W)
  have hT := isPresentation_formalModule b hD (tensor (tensor U V) W)
  have hT' := isPresentation_formalModule b hD (tensor U (tensor V W))
  have e (A B : WeightRepresentation R (1 : (PowerSeries k)ˣ)) :
      ⇑(extendedAction (tensor A B) b hD) =
        tensorAction (extendedAction A b hD) (extendedAction B b hD) :=
    funext fun x => extendedAction_tensor A B b hD x
  have hf : ∀ x, ((TensorProduct.assoc (PowerSeries k) U.space V.space W.space).toLinearMap ∘ₗ
        Canon.adicEval (tripleEval b hD U V W) Φ.val) ∘ₗ tensorAction (tensorAction
          (extendedAction U b hD) (extendedAction V b hD)) (extendedAction W b hD) x =
      tensorAction (extendedAction U b hD) (tensorAction (extendedAction V b hD)
          (extendedAction W b hD)) x ∘ₗ
        (TensorProduct.assoc (PowerSeries k) U.space V.space W.space).toLinearMap ∘ₗ
          Canon.adicEval (tripleEval b hD U V W) Φ.val := fun x => by
    have h := extendedAction_natural b hD (seriesAssociator b hD U V W Φ hΦ).hom x
    rw [e, e, e, e] at h
    exact h
  have h₁ := (isPresentation_tensor b hD U V).rTensorHom_hom hW hUV LinearMap.id fun _ => rfl
  have h₂ := hU.lTensorHom_hom (isPresentation_tensor b hD V W) hVW LinearMap.id fun _ => rfl
  have h₃ := hU.associator_hom hV hW Φ.isUnit (isInvariantSeries_iff.1 hΦ)
    (conj_seriesEnd_actSeries₃ hU hV hW (tripleEval b hD U V W) (tripleEval_leg b hD) Φ.val) hf
  rw [h₃]
  change rTensorHom ((isPresentation_tensor b hD U V).hom hUV LinearMap.id fun _ => rfl)
      (formalModule b hD W) ≫ (isPresentation_tensor b hD (tensor U V) W).hom hT LinearMap.id
        (fun _ => rfl) ≫ hT.hom hT' (seriesAssociator b hD U V W Φ hΦ).hom.toLinearMap
          (extendedAction_natural b hD _) =
    _ ≫ lTensorHom (formalModule b hD U) ((isPresentation_tensor b hD V W).hom hVW LinearMap.id
      fun _ => rfl) ≫ (isPresentation_tensor b hD U (tensor V W)).hom hT' LinearMap.id fun _ => rfl
  rw [h₁, h₂, IsPresentation.hom_comp, IsPresentation.hom_comp, IsPresentation.hom_comp,
    IsPresentation.hom_comp]
  refine IsPresentation.hom_congr _ _ _ _ ?_
  rw [LinearMap.rTensor_id, LinearMap.lTensor_id]
  rfl

open Canon.FiniteType in
omit [CharZero k] in
/-- The conditions on the series are the same for both monoidal categories. -/
theorem exists_isDrinfeldMonoidal_iff {g : Type u} [LieRing g] [LieAlgebra k g]
    (Φ : (PowerSeries (EnvelopingPower k g 3))ˣ) :
    (∃ M, IsDrinfeldMonoidal k g Φ.val M) ↔ IsInvariantSeries Φ.val ∧
      legMapSeries ![some 0, some 2] Φ.val = 1 ∧
      legMapSeries ![none, some 0, some 1, some 2] Φ.val *
          legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
          legMapSeries ![some 0, some 1, some 2, none] Φ.val =
        legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
          legMapSeries ![some 0, some 0, some 1, some 2] Φ.val := by
  have h₁ : EnvelopingPower.legMap (k := k) (g := g) ![none, some 0, some 1, some 2] =
      UniversalEnvelopingAlgebra.legs k g (Fin.succEmb 3) :=
    DrinfeldTwist.legMap_eq_legs _ (by decide)
  have h₂ : EnvelopingPower.legMap (k := k) (g := g) ![some 0, some 1, some 2, none] =
      UniversalEnvelopingAlgebra.legs k g Fin.castSuccEmb :=
    DrinfeldTwist.legMap_eq_legs _ (by decide)
  have h₃ : EnvelopingPower.legMap (k := k) (g := g) ![some 0, some 0, some 1, some 2] =
      UniversalEnvelopingAlgebra.comulAt k g 0 :=
    DrinfeldTwist.legMap_eq_comulAt 0 (by decide)
  have h₄ : EnvelopingPower.legMap (k := k) (g := g) ![some 0, some 1, some 1, some 2] =
      UniversalEnvelopingAlgebra.comulAt k g 1 :=
    DrinfeldTwist.legMap_eq_comulAt 1 (by decide)
  have h₅ : EnvelopingPower.legMap (k := k) (g := g) ![some 0, some 1, some 2, some 2] =
      UniversalEnvelopingAlgebra.comulAt k g 2 :=
    DrinfeldTwist.legMap_eq_comulAt 2 (by decide)
  have h₆ : EnvelopingPower.legMap (k := k) (g := g) ![some 0, some 2] =
      UniversalEnvelopingAlgebra.counitAt k g 1 := by
    rw [DrinfeldTwist.legMap_eq_tensorPowerMap, UniversalEnvelopingAlgebra.counitAt]
    congr 1
    decide
  simp only [legMapSeries, h₁, h₂, h₃, h₄, h₅, h₆, isInvariantSeries_iff]
  exact ⟨fun ⟨_, h⟩ => ⟨h.invariant, h.map_counitAt, h.pentagon⟩,
    fun ⟨hi, hc, hp⟩ => ⟨_, hi, hp, hc, Φ.isUnit, rfl⟩⟩

open Canon.FiniteType in
/-- **The monoidal categories agree.** -/
theorem exists_monoidal_toFormal
    (Φ : (PowerSeries (EnvelopingPower k (D.lieAlgebra k × (ι → k)) 3))ˣ)
    (hΦ : IsInvariantSeries Φ.val) (hε : legMapSeries ![some 0, some 2] Φ.val = 1)
    (hp : legMapSeries ![none, some 0, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 1, some 2] Φ.val *
        legMapSeries ![some 0, some 1, some 2, none] Φ.val =
      legMapSeries ![some 0, some 1, some 2, some 2] Φ.val *
        legMapSeries ![some 0, some 0, some 1, some 2] Φ.val) :
    ∃ M, IsDrinfeldMonoidal k (D.lieAlgebra k × (ι → k)) Φ.val M ∧
      Nonempty (@Functor.Monoidal (WeightRepresentation R (1 : (PowerSeries k)ˣ)) _
        (seriesMonoidal b hD Φ hΦ hε hp) _ _ M (toFormal b hD)) := by
  obtain ⟨M, hM⟩ := (exists_isDrinfeldMonoidal_iff Φ).2 ⟨hΦ, hε, hp⟩
  refine ⟨M, hM, ?_⟩
  obtain ⟨hi, hp', hc, hu, rfl⟩ := hM
  let S := seriesMonoidal (R := R) b hD Φ hΦ hε hp
  let T := monoidalOfPentagon hu hi hp' hc
  exact ⟨@Functor.CoreMonoidal.toMonoidal _ _ S _ _ T _
    (@Functor.CoreMonoidal.mk _ _ S _ _ T _ (unitIso R b hD) (tensorIso b hD)
      (fun f W => tensorIso_natural_left b hD W f) (fun U f => tensorIso_natural_right b hD U f)
      (fun U V W => seriesAssociator_tensorIso b hD U V W Φ hΦ)
      (fun V => lid_tensorIso b hD V) fun V => rid_tensorIso b hD V)⟩

end Module

end Published3.Links.WeightModules
