/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.Banach.Near
import Canon.Lemmas.KTheory.Banach.SpaceAction
import Mathlib.Topology.Compactification.OnePoint.Basic
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Functions vanishing at infinity inside functions on the one-point compactification

For an action on an algebra `A` and a locally compact Hausdorff space `X` with an action, the
functions vanishing at infinity with a unit adjoined sit among the continuous functions on the
one-point compactification with values in the normed algebra `A` with a unit adjoined.  Two
commuting idempotent endomorphisms of the latter cut out the image: the value at infinity and
the scalar part.

## Main results

* `KTheory.onePointAction`: the action on functions on the one-point compactification.
* `KTheory.AlgAction.onePointHom`: the inclusion of the functions vanishing at infinity.
* `KTheory.AlgAction.inftyEmb`, `KTheory.AlgAction.scalarEmb`: the two endomorphisms.
* `KTheory.AlgAction.exists_map_onePointHom_eq`: the matrices in the image.
-/

open Filter Matrix
open scoped ZeroAtInfty Topology OnePoint

namespace KTheory

section OnePointAction

variable {G : Type*} [Group G] (X : Type*) [TopologicalSpace X] [MulAction G X]
  [ContinuousConstSMul G X] {R S : Type*} [NormedRing R] [NormedAlgebra ℂ R] [NormedRing S]
  [NormedAlgebra ℂ S]

/-- The homeomorphism of the one-point compactification of a translation. -/
def onePointTranslation (g : G) : C(OnePoint X, OnePoint X) :=
  ((Homeomorph.smul g : X ≃ₜ X).onePointCongr : C(OnePoint X, OnePoint X))

/-- A translation fixes the point at infinity. -/
@[simp]
theorem onePointTranslation_infty (g : G) : onePointTranslation X g (∞ : OnePoint X) = ∞ := rfl

/-- A translation acts on the space by the action. -/
@[simp]
theorem onePointTranslation_coe (g : G) (x : X) :
    onePointTranslation X g (x : OnePoint X) = ((g • x : X) : OnePoint X) := rfl

/-- The unit translates by the identity. -/
theorem onePointTranslation_one (z : OnePoint X) : onePointTranslation X (1 : G) z = z := by
  induction z using OnePoint.rec <;> simp

/-- Translations compose. -/
theorem onePointTranslation_mul (g h : G) (z : OnePoint X) :
    onePointTranslation X (g * h) z = onePointTranslation X g (onePointTranslation X h z) := by
  induction z using OnePoint.rec <;> simp [mul_smul]

/-- The action on the functions on the one-point compactification by translation and values. -/
noncomputable def onePointAction (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) :
    G →* (C(OnePoint X, R) →ₐ[ℂ] C(OnePoint X, R)) where
  toFun g := ((σ g).compLeftContinuous ℂ (hσ g)).comp
    (ContinuousMap.compRightAlgHom ℂ R (onePointTranslation X g⁻¹))
  map_one' := by ext F z; simp [onePointTranslation_one]
  map_mul' g h := by ext F z; simp [onePointTranslation_mul]

/-- The values of the action. -/
@[simp]
theorem onePointAction_apply (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (g : G)
    (F : C(OnePoint X, R)) (z : OnePoint X) :
    onePointAction X σ hσ g F z = σ g (F (onePointTranslation X g⁻¹ z)) := rfl

variable {X}

/-- The evaluation at a point of functions on the one-point compactification. -/
noncomputable def evalHom (z : OnePoint X) : C(OnePoint X, R) →ₐ[ℂ] R where
  toFun F := F z
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The values of the evaluation. -/
@[simp]
theorem evalHom_apply (z : OnePoint X) (F : C(OnePoint X, R)) : evalHom z F = F z := rfl

/-- The evaluation at infinity commutes with the actions. -/
theorem evalInfty_onePointAction (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (g : G)
    (F : C(OnePoint X, R)) :
    evalHom (∞ : OnePoint X) (onePointAction X σ hσ g F) =
      σ g (evalHom (∞ : OnePoint X) F) := by
  simp

/-- The constant functions commute with the actions. -/
theorem const_onePointAction (σ : G →* (R →ₐ[ℂ] R)) (hσ : ∀ g, Continuous (σ g)) (g : G)
    (r : R) :
    ContinuousMap.const (OnePoint X) (σ g r) =
      onePointAction X σ hσ g (ContinuousMap.const (OnePoint X) r) := by
  ext z
  simp

/-- A map of the values that commutes with the actions commutes with the actions on functions. -/
theorem compLeft_onePointAction {σ : G →* (R →ₐ[ℂ] R)} {hσ : ∀ g, Continuous (σ g)}
    {τ : G →* (S →ₐ[ℂ] S)} {hτ : ∀ g, Continuous (τ g)} (φ : R →ₐ[ℂ] S) (hφc : Continuous φ)
    (hφ : ∀ g r, φ (σ g r) = τ g (φ r)) (g : G) (F : C(OnePoint X, R)) :
    φ.compLeftContinuous ℂ hφc (onePointAction X σ hσ g F) =
      onePointAction X τ hτ g (φ.compLeftContinuous ℂ hφc F) := by
  ext z
  simp [hφ]

/-- The constant functions, as a map of algebras. -/
noncomputable def constAlgHom : R →ₐ[ℂ] C(OnePoint X, R) where
  toFun := ContinuousMap.const _
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The values of a constant function. -/
@[simp]
theorem constAlgHom_apply (r : R) (z : OnePoint X) : constAlgHom (X := X) r z = r := rfl

end OnePointAction

namespace AlgAction

variable {G : Type*} [Group G] [TopologicalSpace G] {A : Type*}
  [NonUnitalNormedRing A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
  (α : AlgAction G A)

/-- The action on the normed algebra with a unit adjoined. -/
noncomputable def l1Action :
    G →* (WithLp 1 (Unitization ℂ A) →ₐ[ℂ] WithLp 1 (Unitization ℂ A)) where
  toFun g := (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).symm.toAlgHom.comp
    ((α.unitAction g).comp (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).toAlgHom)
  map_one' := by
    refine AlgHom.ext fun x => WithLp.ofLp_injective 1 ?_
    simp
  map_mul' g h := by
    refine AlgHom.ext fun x => WithLp.ofLp_injective 1 ?_
    simp

/-- The values of the action on the normed algebra with a unit adjoined. -/
@[simp]
theorem l1Action_apply (g : G) (x : WithLp 1 (Unitization ℂ A)) :
    α.l1Action g x = WithLp.toLp 1 (α.unitAction g (WithLp.ofLp x)) := rfl

/-- The parts of an element of the normed algebra with a unit adjoined give it continuously. -/
theorem continuous_toLp_unitization {X : Type*} [TopologicalSpace X]
    {F : X → Unitization ℂ A} (hfst : Continuous fun x => (F x).fst)
    (hsnd : Continuous fun x => (F x).snd) :
    Continuous fun x => (WithLp.toLp 1 (F x) : WithLp 1 (Unitization ℂ A)) :=
  (continuous_toL1 (A := A) (F := fun x => Matrix.of fun _ _ : Fin 1 => F x)
    (fun _ _ => hfst) fun _ _ => hsnd).matrix_elem 0 0

/-- The scalar part is continuous. -/
theorem continuous_fst_ofLp :
    Continuous fun x : WithLp 1 (Unitization ℂ A) => (WithLp.ofLp x).fst :=
  (continuous_fst_symm_toL1 (κ := Fin 1) (ι := Fin 1) (A := A) 0 0).comp
    (continuous_matrix fun _ _ => continuous_id : Continuous fun x => Matrix.of fun _ _ => x)

/-- The part in the algebra is continuous. -/
theorem continuous_snd_ofLp :
    Continuous fun x : WithLp 1 (Unitization ℂ A) => (WithLp.ofLp x).snd :=
  (continuous_snd_symm_toL1 (κ := Fin 1) (ι := Fin 1) (A := A) 0 0).comp
    (continuous_matrix fun _ _ => continuous_id : Continuous fun x => Matrix.of fun _ _ => x)

/-- The group acts by continuous maps on the normed algebra with a unit adjoined. -/
theorem continuous_l1Action (g : G) : Continuous (α.l1Action g) := by
  have hg : Continuous (α.toFun g) :=
    α.continuous.comp (continuous_const.prodMk continuous_id)
  refine continuous_toLp_unitization ?_ ?_
  · simpa [unitAction_apply] using continuous_fst_ofLp (A := A)
  · simpa [unitAction_apply, Function.comp_def] using hg.comp (continuous_snd_ofLp (A := A))

/-- The action on the normed algebra with a unit adjoined is jointly continuous. -/
theorem continuous_l1Action_uncurry :
    Continuous fun q : G × WithLp 1 (Unitization ℂ A) => α.l1Action q.1 q.2 := by
  refine continuous_toLp_unitization ?_ ?_
  · simpa [unitAction_apply, Function.comp_def] using
      (continuous_fst_ofLp (A := A)).comp continuous_snd
  · simpa [unitAction_apply, Function.comp_def] using α.continuous.comp
      (continuous_fst.prodMk ((continuous_snd_ofLp (A := A)).comp continuous_snd))

/-- The unit of the normed algebra with a unit adjoined is the unit. -/
@[simp]
theorem ofLp_one_unitization :
    WithLp.ofLp (1 : WithLp 1 (Unitization ℂ A)) = (1 : Unitization ℂ A) := rfl

/-- The scalar part, as a map of algebras on the normed algebra with a unit adjoined. -/
noncomputable def l1Scalar : WithLp 1 (Unitization ℂ A) →ₐ[ℂ] ℂ :=
  (Unitization.fstHom ℂ A).comp (WithLp.unitizationAlgEquiv (𝕜 := ℂ) (A := A) ℂ).toAlgHom

/-- The values of the scalar part. -/
@[simp]
theorem l1Scalar_apply (x : WithLp 1 (Unitization ℂ A)) :
    l1Scalar x = (WithLp.ofLp x).fst := rfl

/-- The scalar part commutes with the action. -/
theorem l1Scalar_l1Action (g : G) (x : WithLp 1 (Unitization ℂ A)) :
    l1Scalar (α.l1Action g x) = (1 : G →* (ℂ →ₐ[ℂ] ℂ)) g (l1Scalar x) := by
  simp [unitAction_apply]

variable (X : Type*) [TopologicalSpace X] [T2Space X]

/-- A function vanishing at infinity, extended by zero at infinity, with values in the normed
algebra with a unit adjoined. -/
noncomputable def extendHom : C₀(X, A) →ₙₐ[ℂ] C(OnePoint X, WithLp 1 (Unitization ℂ A)) where
  toFun f := ⟨fun z => WithLp.toLp 1 (z.elim 0 (fun x => Unitization.inr (f x))), by
    refine (OnePoint.continuous_iff _).2 ⟨?_, ?_⟩
    · rw [coclosedCompact_eq_cocompact]
      have h : Continuous fun a : A => (WithLp.toLp 1 (a : Unitization ℂ A)) :=
        WithLp.unitization_isometry_inr.continuous
      exact (h.tendsto' 0 _ (by simp)).comp (zero_at_infty f)
    · exact WithLp.unitization_isometry_inr.continuous.comp (map_continuous f)⟩
  map_smul' c f := by ext z; induction z using OnePoint.rec <;> simp
  map_zero' := by ext z; induction z using OnePoint.rec <;> simp
  map_add' f f' := by ext z; induction z using OnePoint.rec <;> simp
  map_mul' f f' := by
    ext z
    refine WithLp.ofLp_injective 1 ?_
    induction z using OnePoint.rec <;> simp

/-- The functions vanishing at infinity with a unit adjoined, as continuous functions on the
one-point compactification. -/
noncomputable def onePointHom :
    Unitization ℂ C₀(X, A) →ₐ[ℂ] C(OnePoint X, WithLp 1 (Unitization ℂ A)) :=
  Unitization.lift (extendHom X)

/-- The value at infinity is the scalar part. -/
theorem ofLp_onePointHom_infty (F : Unitization ℂ C₀(X, A)) :
    WithLp.ofLp (onePointHom X F (∞ : OnePoint X)) = Unitization.inl F.fst := by
  simp [onePointHom, extendHom, Algebra.algebraMap_eq_smul_one, ← Unitization.algebraMap_eq_inl]

/-- The value at a point of the space is the evaluation. -/
theorem ofLp_onePointHom_coe (F : Unitization ℂ C₀(X, A)) (x : X) :
    WithLp.ofLp (onePointHom X F (x : OnePoint X)) =
      Unitization.inl F.fst + Unitization.inr (F.snd x) := by
  simp [onePointHom, extendHom, Algebra.algebraMap_eq_smul_one, ← Unitization.algebraMap_eq_inl]

/-- The inclusion is injective. -/
theorem onePointHom_injective : Function.Injective (onePointHom (A := A) X) := by
  intro F F' h
  ext x
  · have := congrArg (fun H => (WithLp.ofLp (H (∞ : OnePoint X))).fst) h
    simpa [ofLp_onePointHom_infty] using this
  · have := congrArg (fun H => (WithLp.ofLp (H (x : OnePoint X))).snd) h
    simpa [ofLp_onePointHom_coe] using this

/-- The functions with constant scalar part and scalar value at infinity are in the image of the
inclusion. -/
theorem exists_onePointHom_eq (H : C(OnePoint X, WithLp 1 (Unitization ℂ A)))
    (hfst : ∀ z, l1Scalar (H z) = l1Scalar (H (∞ : OnePoint X)))
    (hinf : (WithLp.ofLp (H (∞ : OnePoint X))).snd = 0) :
    ∃ F, onePointHom X F = H := by
  have hz : Tendsto (fun x : X => (WithLp.ofLp (H (x : OnePoint X))).snd) (cocompact X) (𝓝 0) := by
    have h := ((OnePoint.continuous_iff _).1 ((continuous_snd_ofLp (A := A)).comp
      (map_continuous H))).1
    rw [coclosedCompact_eq_cocompact] at h
    simpa [Function.comp_def, hinf] using h
  refine ⟨Unitization.inl (l1Scalar (H (∞ : OnePoint X))) + Unitization.inr
    { toFun := fun x => (WithLp.ofLp (H (x : OnePoint X))).snd
      continuous_toFun :=
        (continuous_snd_ofLp (A := A)).comp ((map_continuous H).comp OnePoint.continuous_coe)
      zero_at_infty' := hz }, ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_⟩
  induction z using OnePoint.rec with
  | infty =>
    rw [ofLp_onePointHom_infty]
    ext <;> simp [hinf]
  | coe x =>
    rw [ofLp_onePointHom_coe]
    ext
    · simpa using (hfst (x : OnePoint X)).symm
    · simp

variable [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X]

/-- The inclusion commutes with the actions. -/
theorem onePointHom_equivariant (g : G) (F : Unitization ℂ C₀(X, A)) :
    onePointHom X ((α.zeroAtInftySpace X).unitAction g F) =
      onePointAction X α.l1Action α.continuous_l1Action g (onePointHom X F) := by
  refine ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
  induction z using OnePoint.rec with
  | infty =>
    simp only [onePointAction_apply, l1Action_apply, onePointTranslation_infty,
      ofLp_onePointHom_infty]
    ext <;> simp [unitAction_apply]
  | coe x =>
    simp only [onePointAction_apply, l1Action_apply, onePointTranslation_coe,
      ofLp_onePointHom_coe]
    ext <;> simp [unitAction_apply, zeroAtInftySpace]

variable (A)

/-- The endomorphism that takes the value at infinity, as a constant function. -/
noncomputable def inftyEmb :
    C(OnePoint X, WithLp 1 (Unitization ℂ A)) →ₐ[ℂ] C(OnePoint X, WithLp 1 (Unitization ℂ A)) :=
  (constAlgHom (X := X)).comp (evalHom (∞ : OnePoint X))

/-- The endomorphism that keeps the scalar part of each value. -/
noncomputable def scalarEmb :
    C(OnePoint X, WithLp 1 (Unitization ℂ A)) →ₐ[ℂ] C(OnePoint X, WithLp 1 (Unitization ℂ A)) :=
  ((Algebra.ofId ℂ (WithLp 1 (Unitization ℂ A))).comp l1Scalar).compLeftContinuous ℂ
    ((continuous_algebraMap ℂ _).comp (continuous_fst_ofLp (A := A)))

variable {A}

omit [T2Space X] [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The values of the value at infinity. -/
@[simp]
theorem inftyEmb_apply (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) (z : OnePoint X) :
    inftyEmb A X H z = H (∞ : OnePoint X) := rfl

omit [T2Space X] [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The values of the scalar part. -/
@[simp]
theorem scalarEmb_apply (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) (z : OnePoint X) :
    scalarEmb A X H z = algebraMap ℂ _ (l1Scalar (H z)) := rfl

omit [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The value at infinity of an image is its scalar part. -/
theorem inftyEmb_onePointHom (F : Unitization ℂ C₀(X, A)) :
    inftyEmb A X (onePointHom X F) =
      onePointHom X (Algebra.ofId ℂ _ (Unitization.fstHom ℂ _ F)) := by
  refine ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
  induction z using OnePoint.rec <;>
    simp [ofLp_onePointHom_infty, ofLp_onePointHom_coe, Algebra.ofId_apply,
      Unitization.algebraMap_eq_inl]

omit [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The scalar part of an image is the image of the scalar part. -/
theorem scalarEmb_onePointHom (F : Unitization ℂ C₀(X, A)) :
    scalarEmb A X (onePointHom X F) =
      onePointHom X (Algebra.ofId ℂ _ (Unitization.fstHom ℂ _ F)) := by
  refine ContinuousMap.ext fun z => WithLp.ofLp_injective 1 ?_
  induction z using OnePoint.rec <;>
    simp [ofLp_onePointHom_infty, ofLp_onePointHom_coe, Algebra.ofId_apply,
      Unitization.algebraMap_eq_inl]

omit [T2Space X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The value at infinity commutes with the actions. -/
theorem inftyEmb_equivariant (g : G) (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) :
    inftyEmb A X (onePointAction X α.l1Action α.continuous_l1Action g H) =
      onePointAction X α.l1Action α.continuous_l1Action g (inftyEmb A X H) := by
  ext z
  simp

omit [T2Space X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The scalar part commutes with the actions. -/
theorem scalarEmb_equivariant (g : G) (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) :
    scalarEmb A X (onePointAction X α.l1Action α.continuous_l1Action g H) =
      onePointAction X α.l1Action α.continuous_l1Action g (scalarEmb A X H) := by
  refine ContinuousMap.ext fun z => ?_
  simp only [scalarEmb_apply, onePointAction_apply, AlgHom.commutes, l1Scalar_l1Action]
  simp

omit [T2Space X] [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The value at infinity is idempotent. -/
theorem inftyEmb_inftyEmb (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) :
    inftyEmb A X (inftyEmb A X H) = inftyEmb A X H := rfl

omit [T2Space X] [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The scalar part is idempotent. -/
theorem scalarEmb_scalarEmb (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) :
    scalarEmb A X (scalarEmb A X H) = scalarEmb A X H := by
  refine ContinuousMap.ext fun z => ?_
  simp only [scalarEmb_apply, AlgHom.commutes]
  rfl

omit [T2Space X] [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- The two endomorphisms commute. -/
theorem inftyEmb_scalarEmb (H : C(OnePoint X, WithLp 1 (Unitization ℂ A))) :
    inftyEmb A X (scalarEmb A X H) = scalarEmb A X (inftyEmb A X H) := rfl

omit [MulAction G X] [ContinuousSMul G X] [IsTopologicalGroup G] [LocallyCompactSpace X] in
/-- A matrix whose two endomorphism images are one scalar matrix comes from the functions
vanishing at infinity with a unit adjoined. -/
theorem exists_map_onePointHom_eq {m n : Type*}
    (M : Matrix m n (C(OnePoint X, WithLp 1 (Unitization ℂ A)))) (c : Matrix m n ℂ)
    (hs : M.map (scalarEmb A X) = c.map (algebraMap ℂ _))
    (hi : M.map (inftyEmb A X) = c.map (algebraMap ℂ _)) :
    ∃ W : Matrix m n (Unitization ℂ C₀(X, A)), W.map (onePointHom X) = M := by
  have h : ∀ a b, ∃ F, onePointHom X F = M a b := fun a b => by
    have h₁ : ∀ z, l1Scalar (M a b z) = c a b := fun z => by
      have := congrArg (fun H : C(OnePoint X, WithLp 1 (Unitization ℂ A)) => l1Scalar (H z))
        (congrFun (congrFun hs a) b)
      simp only [Matrix.map_apply, scalarEmb_apply, AlgHom.commutes] at this
      simpa [Algebra.algebraMap_eq_smul_one] using this
    have h₂ : M a b (∞ : OnePoint X) = algebraMap ℂ _ (c a b) := by
      have := congrArg (fun H : C(OnePoint X, WithLp 1 (Unitization ℂ A)) => H (∞ : OnePoint X))
        (congrFun (congrFun hi a) b)
      simpa [Algebra.algebraMap_eq_smul_one] using this
    refine exists_onePointHom_eq X (M a b) (fun z => (h₁ z).trans (h₁ _).symm) ?_
    rw [h₂, WithLp.unitization_algebraMap, Unitization.algebraMap_eq_inl, Unitization.snd_inl]
  choose F hF using h
  exact ⟨Matrix.of F, by ext1 a b; exact hF a b⟩

end AlgAction

end KTheory
