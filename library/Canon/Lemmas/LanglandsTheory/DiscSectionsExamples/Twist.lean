import Canon.ClassicalLanglands.TorsorBundle
import Canon.Lemmas.ClassicalLanglands.BunG.Automorphism.GlobalPoints

/-!
# Equivariant sections on a torsor with a coordinate in the group

For a point `φ` of `G` with values in an algebra `A` the coaction of a representation `V` gives an
`A`-linear map of `A ⊗ V`, multiplicative in `φ`.  Equivariance is stated with it, so on a torsor
with a map `γ` to `G` that turns the action into right multiplication the equivariant sections are
the twists by `γ⁻¹` of the invariant functions with values in `V`.

## Main definitions

* `LanglandsTheory.coefficientTwist`: the action of a point on `A ⊗ V`.
* `LanglandsTheory.coordinateMap`: the functions of a map to the group.

## Main results

* `LanglandsTheory.coefficientTwist_mul`
* `LanglandsTheory.coefficientTwist_mem_iff`
* `LanglandsTheory.groupMap_mul_actMap_coordinateInv`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
  WithConv HopfAlgebra
open scoped MonObj

open ClassicalLanglands

namespace LanglandsTheory

section Twist

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [Bialgebra k H]
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] (V : FDComod.{u, u} k H)

/-- The action of a point `φ` of the group with values in `A` on `A ⊗ V`. -/
def coefficientTwist (φ : WithConv (H →ₐ[k] A)) : A ⊗[k] V →ₗ[A] A ⊗[k] V :=
  LinearMap.liftBaseChange A
    ((TensorProduct.comm k V A).toLinearMap ∘ₗ φ.ofConv.toLinearMap.lTensor V ∘ₗ V.coact)

theorem coefficientTwist_tmul (φ : WithConv (H →ₐ[k] A)) (a : A) (v : V) :
    coefficientTwist V φ (a ⊗ₜ v) =
      a • TensorProduct.comm k V A (φ.ofConv.toLinearMap.lTensor V (V.coact v)) := by
  simp [coefficientTwist]

/-- The unit fixes everything. -/
theorem coefficientTwist_one : coefficientTwist V (1 : WithConv (H →ₐ[k] A)) = LinearMap.id := by
  refine TensorProduct.AlgebraTensorModule.ext fun a v => ?_
  have h : ∀ z : V ⊗[k] H, TensorProduct.comm k V A
      ((1 : WithConv (H →ₐ[k] A)).ofConv.toLinearMap.lTensor V z) =
        TensorProduct.comm k V A ((Algebra.linearMap k A).lTensor V
          ((Coalgebra.counit (R := k) (A := H)).lTensor V z)) := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul w x => simp
    | add x y hx hy => simp only [map_add, hx, hy]
  rw [coefficientTwist_tmul, h, V.counit_apply]
  simp [TensorProduct.smul_tmul']

/-- The twists by two points compose to that of the product. -/
theorem coefficientTwist_mul (φ ψ : WithConv (H →ₐ[k] A)) (z : A ⊗[k] V) :
    coefficientTwist V φ (coefficientTwist V ψ z) = coefficientTwist V (φ * ψ) z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    let L : V ⊗[k] (H ⊗[k] H) →ₗ[k] A ⊗[k] V :=
      (TensorProduct.comm k V A).toLinearMap ∘ₗ
        (LinearMap.mul' k A ∘ₗ TensorProduct.map φ.ofConv.toLinearMap
          ψ.ofConv.toLinearMap).lTensor V
    have hl : ∀ z : V ⊗[k] H,
        coefficientTwist V φ (TensorProduct.comm k V A (ψ.ofConv.toLinearMap.lTensor V z)) =
          L (TensorProduct.assoc k V H H (V.coact.rTensor H z)) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul w x =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, coefficientTwist_tmul,
          LinearMap.rTensor_tmul]
        generalize V.coact w = c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c c' hc hc' => simp only [map_add, smul_add, add_tmul, hc, hc']
        | tmul u y => simp [L, TensorProduct.smul_tmul', mul_comm]
    have hr : ∀ z : V ⊗[k] H,
        TensorProduct.comm k V A ((φ * ψ).ofConv.toLinearMap.lTensor V z) =
          L ((Coalgebra.comul (R := k) (A := H)).lTensor V z) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | add x y hx hy => simp only [map_add, hx, hy]
      | tmul w x =>
        simp only [LinearMap.lTensor_tmul, TensorProduct.comm_tmul, AlgHom.toLinearMap_apply,
          AlgHom.convMul_apply, L, LinearMap.comp_apply, LinearEquiv.coe_coe]
        congr 1
        generalize Coalgebra.comul (R := k) x = c
        induction c using TensorProduct.induction_on with
        | zero => simp
        | add c c' hc hc' => simp only [map_add, hc, hc']
        | tmul u y => simp
    rw [coefficientTwist_tmul, map_smul, hl, V.coassoc_apply, ← hr, coefficientTwist_tmul]

/-- Twists commute with maps of the coefficients. -/
theorem coefficientTwist_natural (χ : A →ₐ[k] B) (φ : WithConv (H →ₐ[k] A)) (z : A ⊗[k] V) :
    χ.toLinearMap.rTensor V (coefficientTwist V φ z) =
      coefficientTwist V (toConv (χ.comp φ.ofConv)) (χ.toLinearMap.rTensor V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    simp only [coefficientTwist_tmul, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    generalize V.coact v = c
    induction c using TensorProduct.induction_on with
    | zero => simp
    | add c c' hc hc' => simp only [map_add, smul_add, hc, hc']
    | tmul u y => simp [TensorProduct.smul_tmul']

end Twist

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {A : Type u} [CommRing A] [Algebra k A] (V : FDComod.{u, u} k H)

/-- The inverse of a point. -/
def pointInverse (φ : WithConv (H →ₐ[k] A)) : WithConv (H →ₐ[k] A) :=
  ((Points.ofAlgHom k H φ.ofConv)⁻¹).val

theorem pointInverse_mul (φ : WithConv (H →ₐ[k] A)) : pointInverse φ * φ = 1 := by
  have h : (Points.ofAlgHom k H φ.ofConv).val = φ := Points.val_ofAlgHom _
  conv_lhs => arg 2; rw [← h]
  exact Units.inv_mul _

theorem mul_pointInverse (φ : WithConv (H →ₐ[k] A)) : φ * pointInverse φ = 1 := by
  have h : (Points.ofAlgHom k H φ.ofConv).val = φ := Points.val_ofAlgHom _
  conv_lhs => arg 1; rw [← h]
  exact Units.mul_inv _

/-- The inverse of a point moves with maps of the values. -/
theorem comp_pointInverse {B : Type u} [CommRing B] [Algebra k B]
    (χ : A →ₐ[k] B) (φ : WithConv (H →ₐ[k] A)) :
    toConv (χ.comp (pointInverse φ).ofConv) = pointInverse (toConv (χ.comp φ.ofConv)) := by
  have h : toConv (χ.comp (pointInverse φ).ofConv) * toConv (χ.comp φ.ofConv) = 1 := by
    refine Eq.trans (ofConv_injective (AlgHom.comp_convMul_distrib χ _ _)).symm ?_
    rw [pointInverse_mul]
    exact ofConv_injective (AlgHom.ext fun _ => χ.commutes _)
  calc toConv (χ.comp (pointInverse φ).ofConv) =
      toConv (χ.comp (pointInverse φ).ofConv) * (toConv (χ.comp φ.ofConv) *
        pointInverse (toConv (χ.comp φ.ofConv))) := by rw [mul_pointInverse, mul_one]
    _ = _ := by rw [← mul_assoc, h, one_mul]

/-- A twist is bijective. -/
theorem bijective_coefficientTwist (φ : WithConv (H →ₐ[k] A)) :
    Function.Bijective (coefficientTwist V φ) := by
  refine Function.bijective_iff_has_inverse.2 ⟨coefficientTwist V (pointInverse φ),
    fun z => ?_, fun z => ?_⟩
  · rw [coefficientTwist_mul, pointInverse_mul, coefficientTwist_one, LinearMap.id_apply]
  · rw [coefficientTwist_mul, mul_pointInverse, coefficientTwist_one, LinearMap.id_apply]

section Sections

variable {Y P : Scheme.{u}} (f : Y ⟶ Spec (.of k)) (π : P ⟶ Y)
  (α : Limits.pullback (π ≫ f) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ⟶ P)
  (hα : α ≫ π = Limits.pullback.fst _ _ ≫ π) (U : Y.Opens)

omit V in
variable (V : FDComod.{u, u} k H) in
/-- Translation followed by the action is a twist by the coordinate of the group. -/
theorem actTwist_eq_coefficientTwist (z : totalSections f π U ⊗[k] V) :
    actTwist f π α hα V U z = coefficientTwist V (toConv (groupMap (H := H) f π U))
      ((actMap f π α hα U).toLinearMap.rTensor V z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a v =>
    rw [actTwist_tmul, LinearMap.rTensor_tmul, coefficientTwist_tmul]
    rfl

/-- If `ψ` at `p` is `g` times `ψ` at `p g`, the twist by `ψ` of a function with values in `V` is
equivariant exactly when the function is invariant. -/
theorem coefficientTwist_mem_iff {ψ : WithConv (H →ₐ[k] totalSections f π U)}
    (hψ : toConv (groupMap (H := H) f π U) * toConv ((actMap f π α hα U).comp ψ.ofConv) =
      toConv ((projMap f π U).comp ψ.ofConv))
    (z : totalSections f π U ⊗[k] V) :
    coefficientTwist V ψ z ∈ equivariantSections f π α hα V U ↔
      (projMap (H := H) f π U).toLinearMap.rTensor V z =
        (actMap f π α hα U).toLinearMap.rTensor V z := by
  change constTwist f π V U _ = actTwist f π α hα V U _ ↔ _
  rw [actTwist_eq_coefficientTwist, constTwist, coefficientTwist_natural, coefficientTwist_natural,
    coefficientTwist_mul, hψ]
  exact (bijective_coefficientTwist V _).1.eq_iff

end Sections

section Coordinate

variable {Y : Over (Spec (CommRingCat.of k))}
  (P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y)

/-- The functions of a map from the total space to the group. -/
def coordinateMap (γ : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) :
    H →ₐ[k] totalSections Y.hom P.proj.left ⊤ :=
  (overMap γ.left ((Over.w γ).trans (Over.w P.proj).symm) le_top).comp (toSpecSections H)

/-- If a map to the group turns the action into right multiplication, its inverse moves by left
multiplication with the inverse. -/
theorem groupMap_mul_actMap_coordinateInv
    {γ : P.tot ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))}
    (hγ : P.act ≫ γ = fst _ _ ≫ γ * snd _ _) :
    toConv (groupMap (H := H) Y.hom P.proj.left ⊤) *
        toConv ((actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤).comp
          (pointInverse (toConv (coordinateMap P γ))).ofConv) =
      toConv ((projMap Y.hom P.proj.left ⊤).comp
        (pointInverse (toConv (coordinateMap P γ))).ofConv) := by
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  have hcongr : (Limits.pullback.congrHom (Over.w P.proj)
        (rfl : Spec.map (CommRingCat.ofHom (algebraMap k H)) = _)).hom ≫ (P.tot ⊗ G).hom =
      Limits.pullback.fst (P.proj.left ≫ Y.hom) (Spec.map (CommRingCat.ofHom (algebraMap k H))) ≫
        P.proj.left ≫ Y.hom :=
    (Limits.pullback.lift_fst_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (_ ≫ ·) ((Category.id_comp _).trans (Over.w P.proj).symm)))
  let c : globalFunctions (P.tot ⊗ G) →ₐ[k] productSections (H := H) Y.hom P.proj.left ⊤ :=
    overMap (Limits.pullback.congrHom (Over.w P.proj) rfl).hom hcongr le_top
  let J (x : P.tot ⊗ G ⟶ G) : H →ₐ[k] globalFunctions (P.tot ⊗ G) :=
    (globalMap x).comp (toSpecSections H)
  have hJ : ∀ x, globalPointsEquiv (H := H) (P.tot ⊗ G) (toConv (J x)) = x := fun x => by
    have h := comp_globalPointsEquiv x (toConv (toSpecSections (k := k) H))
    rw [globalPointsEquiv_toSpecSections, Category.comp_id] at h
    exact h.symm
  have key : toConv (J (P.act ≫ γ)) = toConv (J (fst _ _ ≫ γ)) * toConv (J (snd P.tot G)) :=
    (globalPointsEquiv (H := H) (P.tot ⊗ G)).injective (by rw [map_mul, hJ, hJ, hJ, hγ])
  have ha : c.comp (J (P.act ≫ γ)) =
      (actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤).comp (coordinateMap P γ) := by
    refine AlgHom.ext fun h => ?_
    change c (globalMap (P.act ≫ γ) (toSpecSections H h)) =
      actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤ (overMap γ.left
        ((Over.w γ).trans (Over.w P.proj).symm) le_top (toSpecSections H h))
    exact (overMap_comp _ _ _ _ le_top le_top _).trans
      ((overMap_congr (Category.assoc _ _ _).symm _ _ _ _ _).trans
        (overMap_comp _ _ _ _ le_top _ _).symm)
  have hp : c.comp (J (fst _ _ ≫ γ)) =
      (projMap Y.hom P.proj.left ⊤).comp (coordinateMap P γ) := by
    refine AlgHom.ext fun h => ?_
    change c (globalMap (fst P.tot G ≫ γ) (toSpecSections H h)) =
      projMap Y.hom P.proj.left ⊤ (overMap γ.left
        ((Over.w γ).trans (Over.w P.proj).symm) le_top (toSpecSections H h))
    exact (overMap_comp _ _ _ _ le_top le_top _).trans
      ((overMap_congr ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ γ.left)
        ((Limits.pullback.lift_fst _ _ _).trans (Category.comp_id _)))) _ _ _ _ _).trans
        (overMap_comp _ _ _ _ le_top _ _).symm)
  have hg : c.comp (J (snd P.tot G)) = groupMap Y.hom P.proj.left ⊤ := by
    refine AlgHom.ext fun h => ?_
    change c (globalMap (snd P.tot G) (toSpecSections H h)) =
      overMap (Limits.pullback.snd _ _) Limits.pullback.condition.symm le_top (toSpecSections H h)
    exact (overMap_comp _ _ _ _ le_top le_top _).trans
      (overMap_congr ((Limits.pullback.lift_snd _ _ _).trans (Category.comp_id _)) _ _ _ _ _)
  let mapConv {R S : CommAlgCat.{u} k} (χ : R →ₐ[k] S) (x : WithConv (H →ₐ[k] R)) :
      WithConv (H →ₐ[k] S) := toConv (χ.comp x.ofConv)
  have hmul : ∀ {R S : CommAlgCat.{u} k} (χ : R →ₐ[k] S) (x y : WithConv (H →ₐ[k] R)),
      mapConv χ (x * y) = mapConv χ x * mapConv χ y :=
    fun χ x y => ofConv_injective (AlgHom.comp_convMul_distrib χ x y)
  have hone : ∀ {R S : CommAlgCat.{u} k} (χ : R →ₐ[k] S), mapConv χ 1 = 1 :=
    fun χ => ofConv_injective (AlgHom.ext fun _ => χ.commutes _)
  set γ₀ := toConv (coordinateMap P γ)
  set act := actMap Y.hom P.proj.left P.schemeAct P.schemeAct_proj ⊤
  set pr := projMap (H := H) Y.hom P.proj.left ⊤
  set grp := toConv (groupMap (H := H) Y.hom P.proj.left ⊤)
  have h₀ : mapConv act γ₀ = mapConv pr γ₀ * grp := by
    have h := congrArg (mapConv c) key
    rw [hmul] at h
    change toConv (c.comp (J (P.act ≫ γ))) =
      toConv (c.comp (J (fst _ _ ≫ γ))) * toConv (c.comp (J (snd P.tot G))) at h
    rw [ha, hp, hg] at h
    exact h
  change grp * mapConv act (pointInverse γ₀) = mapConv pr (pointInverse γ₀)
  have h₁ : mapConv pr (pointInverse γ₀) * mapConv act γ₀ = grp := by
    rw [h₀, ← mul_assoc, ← hmul, pointInverse_mul, hone, one_mul]
  rw [← h₁, mul_assoc, ← hmul, mul_pointInverse, hone, mul_one]

end Coordinate

end LanglandsTheory
