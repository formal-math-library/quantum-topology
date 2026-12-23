/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherNotions.OblomkovRozansky.KoszulComplexUnique

/-!
# Koszul complexes on a subspace

Along the inclusion of a subspace given by a regular sequence, every Koszul complex with values in a
factorization on the subspace is its push-forward.

## Main definitions

* `FurtherTheory.ExtendsOperators`: operators on the cochains of a subspace extend.

## Main results

* `FurtherTheory.isUniversalInclusion_of_gens`: the universal property of the Koszul complexes.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace OblomkovRozansky
open FurtherTheory.EquivariantSplitting
open EquivariantFactorization (IsConstantMap)
open scoped TensorProduct

namespace FurtherTheory

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {Z S U : BorelSpace G R₀ n ℓ}

section Restriction

variable (i : Morphism Z S) {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- The restriction of cochains along a map of spaces. -/
def pullC : S.cochains W →ₗ[ℂ] Z.cochains W where
  toFun m := ⟨fun T z => m.1 T (i.toFun z), fun T => comp_mem_regularMaps _ i.regular (m.2 T)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem comap_eq (m : Finset (Root n ℓ) → S.Point → W) :
    i.comap m = fun T z => m T (i.toFun z) :=
  funext fun T => funext fun z => comap_apply i m T z

theorem pullC_constC (w : W) : pullC i (constC w) = constC w :=
  Subtype.ext (funext fun T => funext fun z => by
    by_cases hT : T = ∅
    · subst hT
      rfl
    · show (constC w : S.cochains W).1 T (i.toFun z) = (constC w : Z.cochains W).1 T z
      simp [Forms.single, hT])

variable {F : S.Point → ℂ} (X : MixedFactorization S F) {Y : MixedFactorization S F}

/-- The restriction of cochains, with values in the restricted factorization. -/
def pullObj : S.cochains X.carrier →ₗ[ℂ] Z.cochains (i.pullbackObj X).carrier :=
  pullC i

theorem pullObj_constC (w : X.carrier) : pullObj i X (constC w) = constC w :=
  pullC_constC i w

theorem pullObj_cochainTotal (m : S.cochains X.carrier) :
    cochainTotal (i.pullbackObj X) (pullObj i X m) = pullObj i X (cochainTotal X m) := by
  refine Subtype.ext ((congrArg (i.pullbackObj X).total (comap_eq i m.1).symm).trans
    ((i.comap_totalOp X.rational X.sign X.diff m.2).trans (comap_eq i _)))

variable {X}

theorem pullObj_cochainMap (f : X ⟶ Y) (m : S.cochains X.carrier) :
    cochainMap (i.pullbackMap f) (pullObj i X m) = pullObj i Y (cochainMap f m) :=
  Subtype.ext ((congrArg (Z.act X.sign Y.sign (i.comap f.field)) (comap_eq i m.1).symm).trans
    ((i.act_comap X.sign Y.sign f.field m.1).trans (comap_eq i _)))

end Restriction

/-- Operators on the cochains of a subspace extend to the whole space. -/
def ExtendsOperators (i : Morphism Z S) : Prop :=
  ∀ ⦃W Y : Type⦄ [AddCommGroup W] [Module ℂ W] [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) Y} {σ' : Y →ₗ[ℂ] Y}, IsParityRep R₀ ρ σ →
    IsParityRep R₀ ρ' σ' → ∀ {p : ℤ} {A : Z.cochains W →ₗ[ℂ] Z.cochains Y},
      IsFormMap ⊤ p ρ σ ρ' σ' A → ∃ B : S.cochains W →ₗ[ℂ] S.cochains Y,
        IsFormMap ⊤ p ρ σ ρ' σ' B ∧ ∀ m, pullC i (B m) = A (pullC i m)

section Universal

variable {i : Morphism Z S} (hi : ExtendsOperators i) {F : S.Point → ℂ} (hF : F ∈ S.ring)
  {M : MixedFactorization Z fun z => F (i.toFun z)} {K : MixedFactorization S F} {ι : Type}
  [Fintype ι] {χ : ι → EquivGroup G n ℓ →* ℂˣ} {g : ι → S.Point → ℂ} (hg : ∀ k, g k ∈ S.ring)
  (hQ : IsKoszulExact i.toFun (fun k => ⟨g k, hg k⟩) fun k s => χ k (strongIncl G n ℓ s))
  {gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier}
  (hρ : ∀ h ω v, K.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
    (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ M.rep h v))
  (hσ : ∀ ω v, K.sign (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ M.sign v))
  (hd : ∀ T z k, ∀ ω ∈ ⋀[ℂ]^k (ι → ℂ), ∀ v, K.diff T z (gens (ω ⊗ₜ v)) -
    (if T = ∅ then gens ((ExteriorAlgebra.ι ℂ (fun k => g k z) * ω) ⊗ₜ v) else 0) ∈
      exteriorLT gens (k + 1))
  (h₁ : ∀ T z v, K.diff T (i.toFun z) (gens (1 ⊗ₜ v)) = gens (1 ⊗ₜ M.diff T z v))

/-- The part of degree zero. -/
def augmentation (gens : ExteriorAlgebra ℂ (ι → ℂ) ⊗[ℂ] M.carrier ≃ₗ[ℂ] K.carrier) :
    K.carrier →ₗ[ℂ] M.carrier :=
  (TensorProduct.lid ℂ M.carrier).toLinearMap ∘ₗ LinearMap.rTensor M.carrier
    (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := ι → ℂ)).toLinearMap ∘ₗ gens.symm.toLinearMap

omit [Fintype ι] in
theorem augmentation_gens (ω v) :
    augmentation gens (gens (ω ⊗ₜ v)) = ExteriorAlgebra.algebraMapInv ω • v := by
  simp [augmentation]

omit [Fintype ι] in
include hρ in
theorem augmentation_rep (h w) : augmentation gens (K.rep h w) = M.rep h (augmentation gens w) := by
  obtain ⟨q, rfl⟩ := gens.surjective w
  induction q with
  | zero => simp
  | tmul ω v =>
    have e : (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := ι → ℂ)).comp (ExteriorAlgebra.map
        (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ))) = ExteriorAlgebra.algebraMapInv :=
      ExteriorAlgebra.hom_ext (LinearMap.ext fun x => by simp [ExteriorAlgebra.algebraMapInv])
    rw [hρ, augmentation_gens, augmentation_gens, map_smul]
    exact congrArg (· • _) (AlgHom.congr_fun e ω)
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype ι] in
include hσ in
theorem augmentation_sign (w) : augmentation gens (K.sign w) = M.sign (augmentation gens w) := by
  obtain ⟨q, rfl⟩ := gens.surjective w
  induction q with
  | zero => simp
  | tmul ω v =>
    have e : (ExteriorAlgebra.algebraMapInv (R := ℂ) (M := ι → ℂ)).comp
        (CliffordAlgebra.involute (Q := 0)) = ExteriorAlgebra.algebraMapInv :=
      ExteriorAlgebra.hom_ext (LinearMap.ext fun x => by
        simp [ExteriorAlgebra.algebraMapInv, ExteriorAlgebra.ι])
    rw [hσ, augmentation_gens, augmentation_gens, map_smul]
    exact congrArg (· • _) (AlgHom.congr_fun e ω)
  | add x y hx hy => simp only [map_add, hx, hy]

omit [Fintype ι] in
/-- The inclusion of the part without generators is a map of factorizations. -/
theorem isConstantMap_gens
    (hρ : ∀ h ω v, K.rep h (gens (ω ⊗ₜ v)) = gens (ExteriorAlgebra.map
      (LinearMap.mulLeft ℂ fun k => (χ k h : ℂ)) ω ⊗ₜ M.rep h v))
    (hσ : ∀ ω v, K.sign (gens (ω ⊗ₜ v)) = gens (CliffordAlgebra.involute ω ⊗ₜ M.sign v))
    (h₁ : ∀ T z v, K.diff T (i.toFun z) (gens (1 ⊗ₜ v)) = gens (1 ⊗ₜ M.diff T z v)) :
    IsConstantMap M (i.pullbackObj K) (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) :=
  isConstantMap_of_diff
    (fun g v => by
      show gens (1 ⊗ₜ M.rep g v) = K.rep (restrictHom _ n i.copies g) (gens (1 ⊗ₜ v))
      rw [restrictHom_copies, hρ, map_one])
    (fun v => by
      show gens (1 ⊗ₜ M.sign v) = K.sign (gens (1 ⊗ₜ v))
      rw [hσ, map_one])
    fun T z v => (h₁ T z v).symm.trans (LinearMap.congr_fun (comap_apply i K.diff T z).symm _)

theorem cochainMap_hom {F₀ : Z.Point → ℂ} {X Y : MixedFactorization Z F₀}
    {L : X.carrier →ₗ[ℂ] Y.carrier} (h : IsConstantMap X Y L) (m : Z.cochains X.carrier) :
    cochainMap h.hom m = valueC L m :=
  Subtype.ext ((h.act_eq m.1).trans (funext fun T => funext fun z => (by simp)))

theorem hom_ext_of_constC {F₀ : Z.Point → ℂ} {X Y : MixedFactorization Z F₀} {f g : X ⟶ Y}
    (h : ∀ v, cochainMap f (constC v) = cochainMap g (constC v)) : f = g :=
  EquivariantFactorization.Hom.ext (field_ext_of_const fun v => congrArg Subtype.val (h v))

theorem pullbackObj_rep (N : MixedFactorization S F) : (i.pullbackObj N).rep = N.rep :=
  MonoidHom.ext fun h => congrArg N.rep (restrictHom_copies i h)

omit [Fintype ι] in
include hi hρ hσ h₁ in
/-- An operator on the zeros extends to the Koszul complex. -/
theorem exists_koszulExtension {N : MixedFactorization S F} {p : ℤ}
    {A : Z.cochains M.carrier →ₗ[ℂ] Z.cochains (i.pullbackObj N).carrier}
    (hA : IsFormMap ⊤ p M.rep M.sign (i.pullbackObj N).rep (i.pullbackObj N).sign A) :
    ∃ B : S.cochains K.carrier →ₗ[ℂ] S.cochains N.carrier,
      IsFormMap ⊤ p K.rep K.sign N.rep N.sign B ∧
      (∀ v, pullObj i N (B (constC (gens (1 ⊗ₜ v)))) = A (constC v)) ∧
      ∀ v, pullObj i N (B (cochainTotal K (constC (gens (1 ⊗ₜ v))))) =
        A (cochainTotal M (constC v)) := by
  have hπ : IsFormMap ⊤ 0 K.rep K.sign M.rep M.sign (valueC (S := Z) (augmentation gens)) :=
    isFormMap_valueC (augmentation_rep hρ) (augmentation_sign hσ)
  have hA' := hA.comp hπ
  rw [pullbackObj_rep, add_zero] at hA'
  obtain ⟨B, hB, eB⟩ := hi (isParityRep_rep K) (isParityRep_rep N) hA'
  have eB' : ∀ m, pullObj i N (B m) = A (valueC (augmentation gens) (pullC i m)) := eB
  have hj : ∀ v, augmentation gens (gens (1 ⊗ₜ v)) = v := fun v => by simp [augmentation_gens]
  refine ⟨B, hB, fun v => ?_, fun v => ?_⟩
  · rw [eB', pullC_constC, Equation.valueC_constC, hj]
  · have hc := isConstantMap_gens hρ hσ h₁
    have e : pullObj i K (cochainTotal K (constC (gens (1 ⊗ₜ v)))) =
        valueC (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) (cochainTotal M (constC v)) := by
      rw [← pullObj_cochainTotal, pullObj_constC]
      have h := cochainMap_cochainTotal hc.hom (constC v)
      rw [cochainMap_hom, cochainMap_hom, Equation.valueC_constC] at h
      exact h.symm
    rw [eB']
    refine congrArg A ((congrArg (valueC (augmentation gens)) e).trans
      (Subtype.ext (funext fun T => funext fun z => ?_)))
    rw [coe_valueC, coe_valueC]
    exact hj _

include hi hF hQ hρ hσ hd h₁ in
/-- Every map from a factorization on a subspace to a restriction comes from exactly one map from
each Koszul complex with values in it, up to homotopy. -/
theorem isUniversalInclusion_of_gens :
    IsUniversalInclusion i M K (gens.toLinearMap ∘ₗ TensorProduct.mk ℂ _ _ 1) := by
  let q : MixedFactorization S F ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  let q' : MixedFactorization Z (fun z => F (i.toFun z)) ⥤ _ :=
    CategoryTheory.Quotient.functor EquivariantFactorization.homotopic
  have hc := isConstantMap_gens hρ hσ h₁
  have hcm : ∀ {N : MixedFactorization S F} (f : K ⟶ N) v,
      cochainMap (hc.hom ≫ i.pullbackMap f) (constC v) =
        pullObj i N (cochainMap f (constC (gens (1 ⊗ₜ v)))) := fun f v => by
    rw [cochainMap_comp, cochainMap_hom, Equation.valueC_constC, ← pullObj_cochainMap,
      pullObj_constC]
    rfl
  refine ⟨hc, fun N => ?_⟩
  obtain ⟨N, rfl⟩ : ∃ N₀ : MixedFactorization S F, q.obj N₀ = N := ⟨N.as, rfl⟩
  refine ⟨fun f f' h => ?_, fun φ => ?_⟩
  · obtain ⟨f, rfl⟩ : ∃ f₀ : K ⟶ N, q.map f₀ = f := q.map_surjective f
    obtain ⟨f', rfl⟩ : ∃ f₀ : K ⟶ N, q.map f₀ = f' := q.map_surjective f'
    have h' : EquivariantFactorization.homotopic (hc.hom ≫ i.pullbackMap f)
        (hc.hom ≫ i.pullbackMap f') := (CategoryTheory.Quotient.functor_map_eq_iff _ _ _).1
      ((q'.map_comp _ _).trans (h.trans (q'.map_comp _ _).symm))
    obtain ⟨A, hA, eA⟩ := (homotopic_iff _ _).1 h'
    obtain ⟨B, hB, e₁, e₂⟩ := exists_koszulExtension hi hρ hσ h₁ hA
    have hD : IsFormMap ⊤ 0 K.rep K.sign N.rep N.sign
        (cochainTotal N ∘ₗ B + B ∘ₗ cochainTotal K) := by
      have h : IsFormMap ⊤ (-1 + 1) K.rep K.sign N.rep N.sign
          (cochainTotal N ∘ₗ B - (-1 : ℂ) ^ (-1 : ℤ) • B ∘ₗ cochainTotal K) :=
        hB.commutator (isParityRep_rep K) (isParityRep_rep N)
          (isHomogeneousFor_top K.homogeneous) (isHomogeneousFor_top N.homogeneous)
      rw [neg_add_cancel] at h
      convert h using 1
      refine LinearMap.ext fun m => ?_
      change cochainTotal N (B m) + B (cochainTotal K m) =
        cochainTotal N (B m) - (-1 : ℂ) ^ (-1 : ℤ) • B (cochainTotal K m)
      rw [show (-1 : ℂ) ^ (-1 : ℤ) = -1 by norm_num]
      module
    let A₀ := cochainMap f + (-1 : ℂ) •
      (cochainMap f' + (cochainTotal N ∘ₗ B + B ∘ₗ cochainTotal K))
    have e : ∀ m, A₀ m = cochainMap f m - (cochainMap f' m +
        (cochainTotal N (B m) + B (cochainTotal K m))) := fun m => by
      rw [sub_eq_add_neg, ← neg_one_smul ℂ]
      rfl
    obtain ⟨H, hH, -, eH⟩ := exists_commutator hg hρ hσ hd hQ hF (A := A₀)
      ((isFormMap_cochainMap f).add (((isFormMap_cochainMap f').add hD).smul _))
      (fun m => by
        rw [e, e, map_sub, map_add, map_add, ← cochainMap_cochainTotal, ← cochainMap_cochainTotal,
          Equation.cochainTotal_sq hF, Equation.cochainTotal_sq hF, hB.map_mul, zpow_zero, one_smul]
        abel)
      fun v T z => by
        have h0 : pullObj i N (A₀ (constC (gens (1 ⊗ₜ v)))) = 0 := by
          have h := eA (constC v)
          rw [hcm, hcm] at h
          rw [e, map_sub, map_add, map_add, ← pullObj_cochainTotal, e₁, e₂, ← h]
          abel
        exact congrFun₂ (congrArg Subtype.val h0) T z
    refine CategoryTheory.Quotient.sound _ ((homotopic_iff f f').2
      ⟨B + H, hB.add (zero_sub (1 : ℤ) ▸ hH), fun m => ?_⟩)
    have h := eH m
    rw [e, zpow_zero, one_smul, sub_eq_iff_eq_add] at h
    rw [h, LinearMap.add_apply, LinearMap.add_apply, map_add]
    abel
  · obtain ⟨φ, rfl⟩ : ∃ φ₀ : M ⟶ i.pullbackObj N, q'.map φ₀ = φ := q'.map_surjective φ
    obtain ⟨B, hB, e₁, e₂⟩ := exists_koszulExtension hi hρ hσ h₁ (isFormMap_cochainMap φ)
    let C := cochainTotal N ∘ₗ B - (-1 : ℂ) ^ (0 : ℤ) • B ∘ₗ cochainTotal K
    have hC : IsFormMap ⊤ (0 + 1) K.rep K.sign N.rep N.sign C :=
      hB.commutator (isParityRep_rep K) (isParityRep_rep N)
        (isHomogeneousFor_top K.homogeneous) (isHomogeneousFor_top N.homogeneous)
    have e : ∀ m, C m = cochainTotal N (B m) - B (cochainTotal K m) := fun m => by
      simp only [C, zpow_zero, one_smul]
      rfl
    obtain ⟨H, hH, hH₀, eH⟩ := exists_commutator hg hρ hσ hd hQ hF (zero_add (1 : ℤ) ▸ hC)
      (fun m => by
        rw [e, e, map_sub, Equation.cochainTotal_sq hF, Equation.cochainTotal_sq hF, hB.map_mul,
          zpow_one]
        module)
      fun v T z => by
        have h0 : pullObj i N (C (constC (gens (1 ⊗ₜ v)))) = 0 := by
          rw [e, map_sub, ← pullObj_cochainTotal, e₁, e₂, cochainMap_cochainTotal φ]
          exact sub_self _
        exact congrFun₂ (congrArg Subtype.val h0) T z
    let f : K ⟶ N := homOfCochainMap (B + (-1 : ℂ) • H)
      (hB.add ((sub_self (1 : ℤ) ▸ hH).smul _)) fun m => by
        have h := eH m
        rw [e, zpow_one, sub_eq_iff_eq_add] at h
        rw [LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply,
          map_add, map_smul, h]
        module
    refine ⟨q.map f, (q'.map_comp _ _).symm.trans (congrArg q'.map
      (hom_ext_of_constC (f := hc.hom ≫ i.pullbackMap f) fun v => (hcm f v).trans ?_))⟩
    rw [cochainMap_homOfCochainMap, LinearMap.add_apply, LinearMap.smul_apply, hH₀, smul_zero,
      add_zero, e₁]

end Universal

end FurtherTheory
