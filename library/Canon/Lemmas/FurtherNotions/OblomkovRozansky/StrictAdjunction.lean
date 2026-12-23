import Canon.Lemmas.FurtherTheory.EquivariantSplitting.Object
import Canon.MatrixFactorization.Equivariant.FibreModule
import Canon.OblomkovRozansky.Descent.Strict
import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# The strict form of a factorization is universal

A factorization has a strict form, whose differential commutes with the group and has no
corrections.  The maps without corrections from a factorization of this kind to the strict form are
the maps to the factorization itself.

## Main definitions

* `FurtherNotions.toStrictForm`: the map to the strict form that a map to a factorization gives.
* `FurtherNotions.strictFormAdjunction`: the strict form is right adjoint to the inclusion of the
  strictly equivariant factorizations.
-/

noncomputable section

open CategoryTheory MatrixFactorization MatrixFactorization.BorelSpace
open FurtherTheory.EquivariantSplitting

namespace FurtherNotions

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

section Orbit

variable {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
  {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
  {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ}

/-- The pull-back of a field of maps along the orbit map of a point. -/
def orbitHom (f : S.Field W W') (z : S.Point) :
    (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).Field W W' :=
  fun T u => f T (u.1 • z)

theorem isHomogeneousFor_orbitHom {f : S.Field W W'} (hf : S.IsHomogeneous ρ σ ρ' σ' p f)
    (z : S.Point) : IsHomogeneousFor (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic) ⊥
      ρ σ ρ' σ' p (orbitHom f z) where
  regular T w := comp_mem_regularMaps (fun u : unipotents G n ℓ => u.1 • z)
    (fun _ ha => orbit_mem_unipotentRing ha z) (hf.regular T w)
  parity T _ w := hf.parity T _ w
  equivariant s hs T u w := by
    obtain rfl := Subgroup.mem_bot.1 hs
    simp

variable (hρ : IsRationalRep R₀ ρ) {f : S.Field W W'}
  (hf : ∀ T w, (fun z => f T z w) ∈ regularMaps S.ring W')
include hρ hf

theorem orbitValue_mem (T : Finset (Root n ℓ)) (w : W) :
    (fun p : S.Point × unipotents G n ℓ => f T (p.2.1 • p.1) (ρ p.2.1 w)) ∈
      regularMaps (prodRing S.ring (unipotentRing G n ℓ)) W' := by
  have hw : (fun p : S.Point × unipotents G n ℓ => ρ p.2.1 w) ∈
      regularMaps (prodRing S.ring (unipotentRing G n ℓ)) W :=
    comp_mem_regularMaps (fun p : S.Point × unipotents G n ℓ => p.2.1)
      (fun _ ha => snd_mem_prodRing (restrict_mem_unipotentRing ha)) (hρ w)
  refine regularMaps_induction (P := fun g => (fun p : S.Point × unipotents G n ℓ =>
    f T (p.2.1 • p.1) (g p)) ∈ regularMaps (prodRing S.ring (unipotentRing G n ℓ)) W') hw
    (fun a ha v => ?_) fun g g' hg hg' => ?_
  · simpa using smul_mem_regularMaps ha (comp_mem_regularMaps
      (fun p : S.Point × unipotents G n ℓ => p.2.1 • p.1) (fun _ hb => orbit_mem_prodRing hb)
        (hf T v))
  · simpa [Pi.add_def] using add_mem hg hg'

/-- The values of a field along the orbit of a point, on the orbit map of a vector. -/
def orbitValue (z : S.Point) :
    W →ₗ[ℂ] (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W' where
  toFun w := ⟨fun T u => f T (u.1 • z) (ρ u.1 w), fun T => comp_mem_regularMaps (fun u => (z, u))
    (fun _ ha => section_mem_of_mem_prodRing ha z) (orbitValue_mem hρ hf T w)⟩
  map_add' v w := Subtype.ext (funext fun T => funext fun u => by simp)
  map_smul' c w := Subtype.ext (funext fun T => funext fun u => by simp)

theorem orbitValue_regular (w : W) : (fun z => orbitValue hρ hf z w) ∈
    regularMaps S.ring ((unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W') := by
  classical
  refine codRestrict_mem_regularMaps
    (U := (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains W')
    (f := fun z => (orbitValue hρ hf z w).1) ?_ _
  exact regularMaps_pi fun T => curry_vec_mem_regularMaps (orbitValue_mem hρ hf T w)

omit hf in
/-- These are the values of the action of the field on the orbit map. -/
theorem actC_orbitHom_orbitC (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (z : S.Point) (w : W) :
    actC σ σ' (orbitHom f z) (isHomogeneousFor_orbitHom hf z).regular (orbitC S.isAlgebraic hρ w) =
      orbitValue hρ hf.regular z w := by
  refine Subtype.ext ?_
  rw [coe_actC, coe_orbitC, act, Forms.mul_single_empty]
  rfl

end Orbit

variable {F : S.Point → ℂ}

/-- The differential of a strictly equivariant factorization on the orbit maps. -/
theorem strictDiff_orbitC (Y : StrictFactorization S F) (z : S.Point) (w : Y.1.carrier) :
    strictDiff Y.1.rational Y.1.sign Y.1.homogeneous.regular z
        (orbitC S.isAlgebraic Y.1.rational w) =
      orbitC S.isAlgebraic Y.1.rational (Y.1.diff ∅ z w) := by
  rw [strictDiff, totalC_apply, ceC_orbitC, zero_add]
  refine (actC_orbitHom_orbitC Y.1.rational Y.1.homogeneous z w).trans (Subtype.ext ?_)
  refine funext fun T => funext fun u => ?_
  show Y.1.diff T (u.1 • z) (Y.1.rep u.1 w) = Forms.single ∅ (fun u : unipotents G n ℓ =>
    Y.1.rep u.1 (Y.1.diff ∅ z w)) T u
  by_cases hT : T = ∅
  · subst hT
    rw [Forms.single_apply_self, EquivariantFactorization.diff_smul_of_strict Y.2, unipotents_snd]
    simp
  · rw [Forms.single_apply_ne hT, Y.2 T hT]
    rfl

variable {X : MixedFactorization S F} {Y : StrictFactorization S F}

/-- The action of a field on cochains restricts to the orbits. -/
theorem actC_orbitHom_orbitPull {W W' : Type} [AddCommGroup W] [Module ℂ W] [AddCommGroup W']
    [Module ℂ W'] {ρ : Representation ℂ (EquivGroup G n ℓ) W} {σ : W →ₗ[ℂ] W}
    {ρ' : Representation ℂ (EquivGroup G n ℓ) W'} {σ' : W' →ₗ[ℂ] W'} {p : ℤ} {f : S.Field W W'}
    (hf : S.IsHomogeneous ρ σ ρ' σ' p f) (z : S.Point) (m : S.cochains W) :
    actC σ σ' (orbitHom f z) (isHomogeneousFor_orbitHom hf z).regular (orbitPull z m) =
      orbitPull z (actC σ σ' f hf.regular m) := by
  have h := act_pullForm (S := S) (Q := unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic)
    (σ := σ) (σ' := σ') (σ₁ := σ) (σ₂ := σ') (f := f) (f' := orbitHom f z)
    (φ := fun u : unipotents G n ℓ => u.1 • z) (b := 1) (κ := fun _ => 1) (L := LinearMap.id)
    (L' := LinearMap.id) (fun _ => rfl) (fun _ => rfl) (fun T u w => by simp [orbitHom]) m.1
  rw [one_smul] at h
  exact Subtype.ext h

/-- The values of a map along an orbit commute with the differentials. -/
theorem actC_orbitHom_comm (f : Y.1 ⟶ X) (z : S.Point) :
    actC Y.1.sign X.sign (orbitHom f.field z) (isHomogeneousFor_orbitHom f.homogeneous z).regular ∘ₗ
        strictDiff Y.1.rational Y.1.sign Y.1.homogeneous.regular z =
      strictDiff X.rational X.sign X.homogeneous.regular z ∘ₗ
        actC Y.1.sign X.sign (orbitHom f.field z)
          (isHomogeneousFor_orbitHom f.homogeneous z).regular := by
  have hY := isParityRep_rep Y.1
  have hX := isParityRep_rep X
  refine (isFormMap_actC hY hX (isHomogeneousFor_orbitHom f.homogeneous z)).comm_of_const hY hX
    (isHomogeneousFor_orbitHom Y.1.homogeneous z) (isHomogeneousFor_orbitHom X.homogeneous z)
      fun w => ?_
  have hw : constC w = orbitPull z (constC w : S.cochains Y.1.carrier) := by
    refine Subtype.ext (funext fun T => funext fun u => ?_)
    rw [coe_orbitPull]
    by_cases hT : T = ∅ <;> simp [Forms.single, hT]
  have e₁ := strictDiff_orbitPull hY (isHomogeneousFor_diff Y.1) z (constC w)
  have e₂ := strictDiff_orbitPull hX (isHomogeneousFor_diff X) z
    (actC Y.1.sign X.sign f.field f.homogeneous.regular (constC w))
  have e₃ : actC Y.1.sign X.sign f.field f.homogeneous.regular
      (totalC hY.rational Y.1.sign (isHomogeneousFor_diff Y.1).regular (constC w)) =
      totalC hX.rational X.sign (isHomogeneousFor_diff X).regular
        (actC Y.1.sign X.sign f.field f.homogeneous.regular (constC w)) :=
    Subtype.ext (f.comm _ (constC w).2)
  rw [hw]
  refine (congrArg (actC Y.1.sign X.sign (orbitHom f.field z)
    (isHomogeneousFor_orbitHom f.homogeneous z).regular) e₁).trans ?_
  rw [actC_orbitHom_orbitPull f.homogeneous, actC_orbitHom_orbitPull f.homogeneous, e₃]
  exact e₂.symm

variable (X) in
/-- The strict form of a factorization. -/
abbrev strictForm : StrictFactorization S F :=
  ⟨strictObject X, fun _ hT => Forms.single_apply_ne hT _⟩

theorem diff_strictForm (z : S.Point) : (strictForm X).1.diff ∅ z =
    strictDiff X.rational X.sign X.homogeneous.regular z :=
  congrFun (Forms.single_apply_self (∅ : Finset (Root n ℓ))
    (strictDiff X.rational X.sign X.homogeneous.regular)) z

theorem orbitValue_rep (f : Y.1 ⟶ X) (g : EquivGroup G n ℓ) (z : S.Point) (w : Y.1.carrier) :
    orbitValue Y.1.rational f.homogeneous.regular (g • z) (Y.1.rep g w) =
      coindRep S.isAlgebraic X.rep g (orbitValue Y.1.rational f.homogeneous.regular z w) := by
  refine Subtype.ext (funext fun T => funext fun u => ?_)
  have e : u.1 * g = torusProj g * (rightMove g u).1 := by
    rw [coe_rightMove, mul_assoc, mul_inv_cancel_left]
  have h := f.homogeneous.equivariant (torusPart g) T ((rightMove g u).1 • z)
    (Y.1.rep (rightMove g u).1 w)
  rw [← SemigroupAction.mul_smul, ← Module.End.mul_apply, ← map_mul] at h
  rw [coindRep_apply, pullForm_apply]
  show f.field T (u.1 • g • z) (Y.1.rep u.1 (Y.1.rep g w)) = _
  rw [← SemigroupAction.mul_smul, ← Module.End.mul_apply, ← map_mul, e]
  refine h.trans ?_
  rw [zpow_zero, mul_one, monomialWeight, MonoidHom.finsetProd_apply, Units.coe_prod]
  rfl

/-- The values along the orbits, as a map to the strict form. -/
def toStrictForm (f : Y.1 ⟶ X) : Y ⟶ strictForm X :=
  ⟨EquivariantFactorization.strictHom Y.2 (strictForm X).2
    (orbitValue Y.1.rational f.homogeneous.regular)
    (orbitValue_regular Y.1.rational f.homogeneous.regular)
    (fun z w => Subtype.ext (funext fun T => funext fun u => by
      show (-1 : ℂ) ^ T.card • X.sign (f.field T (u.1 • z) (Y.1.rep u.1 w)) =
        f.field T (u.1 • z) (Y.1.rep u.1 (Y.1.sign w))
      rw [f.homogeneous.parity, smul_smul, zero_add, zpow_natCast, ← mul_pow, Y.1.sign_rep]
      simp)) (orbitValue_rep f)
    (fun z w => by
      have h := LinearMap.congr_fun (actC_orbitHom_comm f z) (orbitC S.isAlgebraic Y.1.rational w)
      rw [LinearMap.comp_apply, LinearMap.comp_apply, strictDiff_orbitC,
        actC_orbitHom_orbitC Y.1.rational f.homogeneous,
        actC_orbitHom_orbitC Y.1.rational f.homogeneous] at h
      exact h.trans (LinearMap.congr_fun (diff_strictForm z) _).symm),
    fun _ hT => Forms.single_apply_ne hT _⟩

theorem field_toStrictForm (f : Y.1 ⟶ X) (z : S.Point) : (toStrictForm f).1.field ∅ z =
    orbitValue Y.1.rational f.homogeneous.regular z :=
  congrFun (Forms.single_apply_self (∅ : Finset (Root n ℓ))
    (orbitValue Y.1.rational f.homogeneous.regular)) z

/-- The value at the identity of a strict map to the strict form. -/
theorem field_comp_fromStrict (g : Y ⟶ strictForm X) (T : Finset (Root n ℓ)) (z : S.Point)
    (w : Y.1.carrier) : (g.1 ≫ fromStrict X).field T z w =
      (g.1.field ∅ z w).1 T (1 : unipotents G n ℓ) := by
  have hg : g.1.field = Forms.single ∅ (g.1.field ∅) := funext fun T => by
    by_cases hT : T = ∅
    · rw [hT, Forms.single_apply_self]
    · rw [g.2 T hT, Forms.single_apply_ne hT]
  rw [EquivariantFactorization.comp_field, compField, hg, Forms.mul_single_empty,
    Forms.single_apply_self]
  rfl

/-- A map to a factorization is the value at the identity of its values along the orbits. -/
theorem toStrictForm_comp_fromStrict (f : Y.1 ⟶ X) : (toStrictForm f).1 ≫ fromStrict X = f := by
  refine EquivariantFactorization.Hom.ext (funext fun T => funext fun z =>
    LinearMap.ext fun w => ?_)
  rw [field_comp_fromStrict, field_toStrictForm]
  show f.field T ((1 : EquivGroup G n ℓ) • z) (Y.1.rep 1 w) = _
  rw [one_smul, map_one, Module.End.one_apply]

/-- The unipotent radical acts on its forms by right translations. -/
theorem coindRep_apply_one (u : unipotents G n ℓ)
    (m : (unipotentSpace (n := n) (ℓ := ℓ) S.isAlgebraic).cochains X.carrier)
    (T : Finset (Root n ℓ)) :
    (coindRep S.isAlgebraic X.rep u.1 m).1 T (1 : unipotents G n ℓ) = m.1 T u := by
  have hu : rightMove u.1 1 = u := Subtype.ext (by
    rw [coe_rightMove, torusProj, MonoidHom.comp_apply, MonoidHom.mem_ker.1 u.2]
    simp)
  rw [coindRep_apply, pullForm_apply, hu, torusProj, MonoidHom.comp_apply, MonoidHom.mem_ker.1 u.2]
  simp

/-- A strict map to the strict form is given by its values at the identity. -/
theorem toStrictForm_field_comp (g : Y ⟶ strictForm X) : toStrictForm (g.1 ≫ fromStrict X) = g := by
  refine Subtype.ext (EquivariantFactorization.Hom.ext (funext fun T => funext fun z => ?_))
  by_cases hT : T = ∅
  · subst hT
    refine LinearMap.ext fun w => Subtype.ext (funext fun T => funext fun u => ?_)
    rw [field_toStrictForm]
    refine (field_comp_fromStrict g T (u.1 • z) (Y.1.rep u.1 w)).trans ?_
    rw [StrictFactorization.hom_smul]
    exact coindRep_apply_one u (g.1.field ∅ z w) T
  · rw [g.2 T hT, (toStrictForm _).2 T hT]

/-- The maps of a strictly equivariant factorization to a factorization are the strict maps to its
strict form. -/
def strictFormEquiv (Y : StrictFactorization S F) (X : MixedFactorization S F) :
    ((strictForget S F).obj Y ⟶ X) ≃ (Y ⟶ strictForm X) where
  toFun := toStrictForm
  invFun g := g.1 ≫ fromStrict X
  left_inv := toStrictForm_comp_fromStrict
  right_inv := toStrictForm_field_comp

theorem strictFormEquiv_comp (Y' Y : StrictFactorization S F) (X : MixedFactorization S F)
    (f : Y' ⟶ Y) (g : (strictForget S F).obj Y ⟶ X) :
    strictFormEquiv Y' X ((strictForget S F).map f ≫ g) = f ≫ strictFormEquiv Y X g := by
  rw [← Equiv.eq_symm_apply]
  exact (congrArg (f.1 ≫ ·) ((strictFormEquiv Y X).symm_apply_apply g).symm).trans
    (Category.assoc _ _ _).symm

variable (S F) in
/-- **The strict form is right adjoint to the inclusion of the strictly equivariant
factorizations.** -/
def strictFormAdjunction :
    strictForget S F ⊣ Adjunction.rightAdjointOfEquiv strictFormEquiv strictFormEquiv_comp :=
  Adjunction.adjunctionOfEquivRight _ _

theorem strictFormAdjunction_counit_app (X : MixedFactorization S F) :
    (strictFormAdjunction S F).counit.app X = fromStrict X :=
  (Adjunction.adjunctionOfEquivRight_counit_app _ _ _).trans (Category.id_comp (fromStrict X))

end FurtherNotions
