import Canon.Lemmas.LanglandsStatement.Hecke.GlueFlat
import Canon.Lemmas.LanglandsStatement.Hecke.GlueSections
import Canon.Lemmas.LanglandsStatement.Hecke.GlueTorsorSpec

/-!
# Gluing flat algebras along a completion

Let `T` be a completion of `S` along an element `f` that is not a zero divisor.  A flat `S`-algebra
is glued from its localisation at `f` and its base change to `T`: it consists of the agreeing pairs
of elements, and any two flat algebras that agree over `T[1/f]` come from one over `S`.

## Main results

* `FurtherNotions.TorsorGluing.isPullback_of_isPushout`
* `FurtherNotions.TorsorGluing.exists_isPushout`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct BeilinsonDrinfeldGrassmannian CommRingCat

namespace FurtherNotions.TorsorGluing

/-- A cocartesian square of rings as a base change. -/
theorem isBaseChange_of_isPushout {R A B P : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing P] [Algebra R A] [Algebra R B] [Algebra A P] [Algebra R P] [IsScalarTower R A P]
    (q : B →ₐ[R] P) (h : IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R B))
      (ofHom (algebraMap A P)) (ofHom q.toRingHom)) : IsBaseChange A q.toLinearMap := by
  let _ := q.toRingHom.toAlgebra
  have : IsScalarTower R B P := .of_algebraMap_eq fun r => (q.commutes r).symm
  exact (isPushout_iff_isPushout.1 h).out

/-- A base change as a bijection from the tensor product. -/
theorem bijective_liftBaseChange {R A M N : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]
    {q : M →ₗ[R] N} (h : IsBaseChange A q) : Function.Bijective (q.liftBaseChange A) := by
  rw [show q.liftBaseChange A = h.equiv.toLinearMap from
    AlgebraTensorModule.ext fun t a => by simp [IsBaseChange.equiv_tmul]]
  exact h.equiv.bijective

variable {S T S' T' : Type u} [CommRing S] [CommRing T] [CommRing S'] [CommRing T'] [Algebra S T]
  [Algebra S S'] {f : S} [IsLocalization.Away f S'] [Algebra T T']
  [IsLocalization.Away (algebraMap S T f) T']

/-- After inverting `f` over `T`. -/
theorem isLocalizedModule_of_isBaseChange {E F : Type u} [AddCommGroup E] [Module S E] [Module T E]
    [IsScalarTower S T E] [AddCommGroup F] [Module S F] [Module T F] [IsScalarTower S T F]
    [Module T' F] [IsScalarTower T T' F] {φ : E →ₗ[T] F} (h : IsBaseChange T' φ) :
    IsLocalizedModule (Submonoid.powers f) (φ.restrictScalars S) := by
  have h := (isLocalizedModule_iff_isBaseChange (Submonoid.powers (algebraMap S T f)) T' _).2 h
  rw [← Algebra.algebraMapSubmonoid_powers] at h
  exact (IsLocalizedModule.restrictScalars_iff (Submonoid.powers f) _).1 h

/-- Functions on a flat affine scheme over `S` are the agreeing pairs of functions off the divisor
and on the completion. -/
theorem isPullback_of_isPushout (hT : IsPowerCompletion f T) (hf : IsSMulRegular S f)
    {A C E F : CommRingCat.{u}} {α : of S ⟶ A} {γ : of S' ⟶ C} {ε : of T ⟶ E} {φ : of T' ⟶ F}
    {p : A ⟶ C} {q : A ⟶ E} {m₁ : C ⟶ F} {m₂ : E ⟶ F} (hα : α.hom.Flat)
    (hp : IsPushout α (ofHom (algebraMap S S')) p γ) (hq : IsPushout α (ofHom (algebraMap S T)) q ε)
    (hm : IsPushout ε (ofHom (algebraMap T T')) m₂ φ) (w : p ≫ m₁ = q ≫ m₂) :
    IsPullback p q m₁ m₂ := by
  algebraize [α.hom, γ.hom, ε.hom, φ.hom, p.hom.comp α.hom, q.hom.comp α.hom,
    m₂.hom.comp ε.hom, (m₂.hom.comp ε.hom).comp (algebraMap S T)]
  have : IsScalarTower S S' C := .of_algebraMap_eq fun s => congr($(hp.w).hom s)
  have : IsScalarTower S T E := .of_algebraMap_eq fun s => congr($(hq.w).hom s)
  have : IsScalarTower T T' F := .of_algebraMap_eq fun t => congr($(hm.w).hom t)
  let p' : A →ₐ[S] C := { p.hom with commutes' := fun _ => rfl }
  let q' : A →ₐ[S] E := { q.hom with commutes' := fun _ => rfl }
  let m₂' : E →ₐ[T] F := { m₂.hom with commutes' := fun _ => rfl }
  let m₁' : C →ₐ[S] F :=
    { m₁.hom with
      commutes' := fun s => congr($(w).hom (α s)).trans congr(m₂ ($(hq.w).hom s)) }
  have hp' : IsLocalizedModule (Submonoid.powers f) p'.toLinearMap :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S' _).2
      (isBaseChange_of_isPushout p' hp.flip)
  have hm' : IsLocalizedModule (Submonoid.powers f) (m₂'.restrictScalars S).toLinearMap :=
    isLocalizedModule_of_isBaseChange (isBaseChange_of_isPushout m₂' hm.flip)
  have hA : IsSMulRegular A f := Module.Flat.isSMulRegular_of_isRegular (M := A)
    (Commute.isRegular_iff (Commute.all f) |>.2 hf)
  have key := fun a b => hT.existsUnique_mem p'.toLinearMap q'.toLinearMap
    (m₂'.restrictScalars S).toLinearMap m₁'.toLinearMap hA
    (bijective_liftBaseChange (isBaseChange_of_isPushout q' hq.flip))
    (LinearMap.ext fun a => congr($(w).hom a)) a b
  refine IsPullback.of_map (forget CommRingCat) w (Limits.Types.isPullback_iff _ _ _ _ |>.2
    ⟨congr((forget CommRingCat).map $w), fun a b h => ?_, fun a b h => (key a b h).exists⟩)
  exact (key (p a) (q a) congr($(w).hom a)).unique ⟨rfl, rfl⟩ ⟨h.1.symm, h.2.symm⟩

/-- A base change as a cocartesian square of rings. -/
theorem isPushout_of_isBaseChange {R A B P : Type u} [CommRing R] [CommRing A] [CommRing B]
    [CommRing P] [Algebra R A] [Algebra R B] [Algebra A P] [Algebra R P] [IsScalarTower R A P]
    (q : B →ₐ[R] P) (h : IsBaseChange A q.toLinearMap) :
    IsPushout (ofHom (algebraMap R A)) (ofHom (algebraMap R B)) (ofHom (algebraMap A P))
      (ofHom q.toRingHom) := by
  let _ := q.toRingHom.toAlgebra
  have : IsScalarTower R B P := .of_algebraMap_eq fun r => (q.commutes r).symm
  exact isPushout_iff_isPushout.2 ⟨h⟩

/-- Flat algebras off the divisor and on the completion that agree on the punctured completion glue
to a flat algebra. -/
theorem exists_isPushout (hT : IsPowerCompletion f T) (hf : IsSMulRegular S f) [Algebra S' T']
    [Algebra S T'] [IsScalarTower S T T'] [IsScalarTower S S' T']
    {C E F : CommRingCat.{u}} {γ : of S' ⟶ C} {ε : of T ⟶ E} {φ : of T' ⟶ F}
    {m₁ : C ⟶ F} {m₂ : E ⟶ F} (hγ : γ.hom.Flat) (hε : ε.hom.Flat)
    (h₁ : IsPushout γ (ofHom (algebraMap S' T')) m₁ φ)
    (h₂ : IsPushout ε (ofHom (algebraMap T T')) m₂ φ) :
    ∃ (A : CommRingCat.{u}) (α : of S ⟶ A) (p : A ⟶ C) (q : A ⟶ E), α.hom.Flat ∧
      IsPushout α (ofHom (algebraMap S S')) p γ ∧ IsPushout α (ofHom (algebraMap S T)) q ε ∧
      p ≫ m₁ = q ≫ m₂ := by
  algebraize [γ.hom, ε.hom, φ.hom, γ.hom.comp (algebraMap S S'), ε.hom.comp (algebraMap S T),
    φ.hom.comp (algebraMap S' T'), φ.hom.comp (algebraMap T T'), φ.hom.comp (algebraMap S T')]
  have : IsScalarTower S S' F := .of_algebraMap_eq fun s =>
    congrArg (algebraMap T' F) (IsScalarTower.algebraMap_apply S S' T' s)
  have : IsScalarTower S T F := .of_algebraMap_eq fun s =>
    congrArg (algebraMap T' F) (IsScalarTower.algebraMap_apply S T T' s)
  let θ : C →ₐ[S'] F := { m₁.hom with commutes' := fun s => congr($(h₁.w).hom s) }
  let ι : E →ₐ[T] F := { m₂.hom with commutes' := fun s => congr($(h₂.w).hom s) }
  have hfT : IsRegular (algebraMap S T f) := Commute.isRegular_iff (Commute.all _) |>.2
    fun x y hxy => sub_eq_zero.1 (hT.regular _ ((mul_sub _ x y).trans (sub_eq_zero.2 hxy)))
  have hE : IsSMulRegular E f := fun a b hab =>
    Module.Flat.isSMulRegular_of_isRegular (M := E) hfT (by simpa only [algebraMap_smul] using hab)
  have hC : IsUnit (algebraMap S (Module.End S C) f) := by
    obtain ⟨u, hu⟩ : IsUnit (algebraMap S C f) :=
      (IsLocalization.Away.algebraMap_isUnit (S := S') f).map γ.hom
    rw [Module.End.isUnit_iff]
    convert u.mulLeft_bijective using 1
    exact funext fun c => by rw [Module.algebraMap_end_apply, Algebra.smul_def, hu]
  have : IsLocalizedModule (Submonoid.powers f) (ι.toLinearMap.restrictScalars S) :=
    isLocalizedModule_of_isBaseChange (isBaseChange_of_isPushout ι h₂.flip)
  have hbij : Function.Bijective ((θ.restrictScalars S).toLinearMap.liftBaseChange T) :=
    bijective_liftBaseChange_of_away (S' := S') (T' := T') f θ.toLinearMap
      (bijective_liftBaseChange (isBaseChange_of_isPushout θ h₁.flip))
  let A := gluedAlgebra (θ.restrictScalars S) (ι.restrictScalars S)
  let p : A →ₐ[S] C := gluedFst _ _
  let q : A →ₐ[S] E := gluedSnd _ _
  let e : A ≃ₗ[S] gluedModule ι.toLinearMap (θ.restrictScalars S).toLinearMap :=
    LinearEquiv.ofEq (Subalgebra.toSubmodule A) _ (Submodule.ext fun x => by
      rw [LinearMap.mem_ker, LinearMap.coprod_apply, LinearMap.neg_apply, ← sub_eq_add_neg,
        sub_eq_zero]
      rfl)
  have hp : IsLocalizedModule (Submonoid.powers f) p.toLinearMap := by
    have := isLocalizedModule_glue ι.toLinearMap (θ.restrictScalars S).toLinearMap hE hC
    exact IsLocalizedModule.of_linearEquiv_right (Submonoid.powers f) ((LinearMap.fst S C E).comp
      (gluedModule ι.toLinearMap (θ.restrictScalars S).toLinearMap).subtype) e
  have hq : Function.Bijective (q.toLinearMap.liftBaseChange T) := by
    rw [show q.toLinearMap.liftBaseChange T = ((LinearMap.snd S C E).comp
        (gluedModule ι.toLinearMap (θ.restrictScalars S).toLinearMap).subtype).liftBaseChange T ∘ₗ
          e.toLinearMap.baseChange T from AlgebraTensorModule.ext fun t a => by simp; rfl]
    exact (hT.bijective_glue ι.toLinearMap _ hE hC hbij).comp (e.baseChange S T).bijective
  have hA : IsSMulRegular A f := fun a b hab => Subtype.ext <| Prod.ext
    (((Module.End.isUnit_iff _).1 hC).1 (congrArg (fun x : A => (x : C × E).1) hab))
    (hE (congrArg (fun x : A => (x : C × E).2) hab))
  have hflat : Module.Flat S A := by
    obtain ⟨π⟩ := hT.nonempty_algHom_retraction
    have : Module.Flat S S' := IsLocalization.flat S' (Submonoid.powers f)
    have : Module.Flat S C := Module.Flat.trans S S' C
    let _ : Algebra T (S ⧸ Ideal.span {f}) := π.toRingHom.toAlgebra
    have : IsScalarTower S T (S ⧸ Ideal.span {f}) :=
      .of_algebraMap_eq fun s => (π.commutes s).symm
    have : Module.Flat (S ⧸ Ideal.span {f}) ((S ⧸ Ideal.span {f}) ⊗[S] A) :=
      .of_linearEquiv ((AlgebraTensorModule.congr (LinearEquiv.refl _ _)
        (LinearEquiv.ofBijective _ hq).symm).trans
          (AlgebraTensorModule.cancelBaseChange S T (S ⧸ Ideal.span {f}) _ A)).symm
    exact .of_isLocalizedModule_of_quotient hf hA p.toLinearMap
  refine ⟨of A, ofHom (algebraMap S A), ofHom p.toRingHom, ofHom q.toRingHom,
    RingHom.flat_algebraMap_iff.2 hflat, (isPushout_of_isBaseChange p
      ((isLocalizedModule_iff_isBaseChange (Submonoid.powers f) S' _).1 hp)).flip,
    (isPushout_of_isBaseChange q (.of_equiv (LinearEquiv.ofBijective _ hq) fun a => by simp)).flip,
    CommRingCat.hom_ext (RingHom.ext fun a => a.2)⟩

end FurtherNotions.TorsorGluing
