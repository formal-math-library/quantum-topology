/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.OblomkovRozansky.StrictRetract
import Canon.MatrixFactorization.Equivariant.Linear

/-!
# Pointwise retracts of factorizations with corrections

Pointwise linear maps that commute with the group, the parity, the differentials and the
corrections are maps of equivariant factorizations.  A pointwise deformation retract of this kind is
an isomorphism up to homotopy.
-/

noncomputable section

open CategoryTheory

namespace MatrixFactorization

variable {n ℓ : ℕ} {G : Type} [Group G] {R₀ : Subalgebra ℂ (G → ℂ)} {S : BorelSpace G R₀ n ℓ}

/-- A field acts on forms of degree zero pointwise. -/
theorem BorelSpace.act_single_section {W W' : Type*} [AddCommGroup W] [Module ℂ W]
    [AddCommGroup W'] [Module ℂ W'] {σ : W →ₗ[ℂ] W} {σ' : W' →ₗ[ℂ] W'} {f : S.Field W W'}
    (φ : S.Point → W) : S.act σ σ' f (Forms.single ∅ φ) = fun T z => f T z (φ z) := by
  rw [BorelSpace.act, Forms.mul_single_empty]
  rfl

namespace EquivariantFactorization

variable {F : S.Point → ℂ} {X Y : MixedFactorization S F}

/-- Pointwise even linear maps that commute with the torus, the radicals and the differentials. -/
def pointwiseHom (L : S.Point → X.carrier →ₗ[ℂ] Y.carrier)
    (hreg : ∀ w, (fun z => L z w) ∈ regularMaps S.ring Y.carrier)
    (heven : ∀ z w, Y.sign (L z w) = L z (X.sign w))
    (hL : ∀ s z w, L (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) w) =
      Y.rep (strongIncl G n ℓ s) (L z w))
    (hr : ∀ (a : Root n ℓ) t z w, L (rootSubgroup (G := G) a t • z)
      (X.rep (rootSubgroup (G := G) a t) w) = Y.rep (rootSubgroup (G := G) a t) (L z w))
    (hcomm : ∀ T z w, L z (X.diff T z w) = Y.diff T z (L z w)) : X ⟶ Y where
  field := Forms.single ∅ L
  homogeneous := BorelSpace.isHomogeneous_single_empty hreg (by simpa using heven)
    fun s z w => by simpa using hL s z w
  comm := by
    have h := BorelSpace.isHomogeneous_single_empty (p := 0) (ρ := X.rep) (ρ' := Y.rep) hreg
      (by simpa using heven) fun s z w => by simpa using hL s z w
    refine comm_of_const X.rational Y.rational X.sign_sign Y.sign_sign h.regular h.parity
      X.homogeneous.parity Y.homogeneous.parity fun v => ?_
    have hc := BorelSpace.ceOn_pointwise X.rational Y.rational hreg hr Finset.univ
      (BorelSpace.const_mem_cochains v)
    have hs : (fun T z => L z ((Forms.single ∅ fun _ : S.Point => v : Finset (Root n ℓ) → _) T z)) =
        Forms.single ∅ fun z => L z v := funext fun T => by
      by_cases hT : T = ∅
      · subst hT
        simp [Forms.single_apply_self]
      · funext z
        simp [Forms.single_apply_ne hT]
    rw [hs] at hc
    rw [BorelSpace.act_single_empty_of_even X.sign_sign heven,
      BorelSpace.act_single_empty_of_even X.sign_sign heven, hs, BorelSpace.totalOp,
      BorelSpace.totalOp, BorelSpace.ce, BorelSpace.ce, hc, BorelSpace.act_single_section,
      BorelSpace.act_single_section]
    funext T z
    simp [hcomm]

/-- Pointwise maps that compose to the identity at each point do so as maps of factorizations. -/
theorem comp_eq_id_of_pointwise {p : X ⟶ Y} {i : Y ⟶ X} {P : S.Point → X.carrier →ₗ[ℂ] Y.carrier}
    {I : S.Point → Y.carrier →ₗ[ℂ] X.carrier} (hP : p.field = Forms.single ∅ P)
    (hI : i.field = Forms.single ∅ I) (h : ∀ z w, P z (I z w) = w) : i ≫ p = 𝟙 Y :=
  Hom.ext (by
    rw [comp_field, id_field, hP, hI, BorelSpace.compField, Forms.single_empty_mul]
    funext T z
    by_cases hT : T = ∅
    · subst hT
      refine LinearMap.ext fun w => ?_
      simpa [BorelSpace.idField, Forms.single_apply_self] using h z w
    · simp [BorelSpace.idField, Forms.single_apply_ne hT])

/-- A pointwise deformation retract is an isomorphism up to homotopy. -/
theorem nonempty_iso_of_pointwiseRetract (p : X ⟶ Y) (i : Y ⟶ X)
    {P : S.Point → X.carrier →ₗ[ℂ] Y.carrier} {I : S.Point → Y.carrier →ₗ[ℂ] X.carrier}
    (hP : p.field = Forms.single ∅ P) (hI : i.field = Forms.single ∅ I)
    (hPI : ∀ z w, P z (I z w) = w) (h : S.Point → X.carrier →ₗ[ℂ] X.carrier)
    (hreg : ∀ w, (fun z => h z w) ∈ regularMaps S.ring X.carrier)
    (hodd : ∀ z w, X.sign (h z w) = -h z (X.sign w))
    (hh : ∀ s z w, h (strongIncl G n ℓ s • z) (X.rep (strongIncl G n ℓ s) w) =
      (s.2.2.2 : ℂ)⁻¹ • X.rep (strongIncl G n ℓ s) (h z w))
    (hr : ∀ (a : Root n ℓ) t z w, h (rootSubgroup (G := G) a t • z)
      (X.rep (rootSubgroup (G := G) a t) w) = X.rep (rootSubgroup (G := G) a t) (h z w))
    (hIP : ∀ T z w, X.diff T z (h z w) + (-1 : ℂ) ^ T.card • h z (X.diff T z w) =
      if T = ∅ then w - I z (P z w) else 0) :
    Nonempty ((CategoryTheory.Quotient.functor homotopic).obj X ≅
      (CategoryTheory.Quotient.functor homotopic).obj Y) := by
  have hPe : ∀ z w, Y.sign (P z w) = P z (X.sign w) := fun z w => by
    simpa [hP, Forms.single_apply_self] using p.homogeneous.parity ∅ z w
  have hIe : ∀ z w, X.sign (I z w) = I z (Y.sign w) := fun z w => by
    simpa [hI, Forms.single_apply_self] using i.homogeneous.parity ∅ z w
  have hpi := comp_eq_id_of_pointwise hP hI hPI
  have hip : homotopic (𝟙 X) (p ≫ i) := by
    have hk := BorelSpace.isHomogeneous_single_empty (S := S) (p := -1) (ρ := X.rep) (ρ' := X.rep)
      hreg (by simpa using hodd) fun s z w => by
        rw [hh, zpow_neg_one]
    refine ⟨Forms.single ∅ h, hk, homotopy_of_const X.rational X.rational X.sign_sign X.sign_sign
      (fun T z w => ?_) hk.regular hk.parity X.homogeneous.parity X.homogeneous.parity
      fun v => ?_⟩
    · have h1 := (𝟙 X : X ⟶ X).homogeneous.parity T z w
      have h2 := (p ≫ i).homogeneous.parity T z w
      simp only [Pi.sub_apply, LinearMap.sub_apply, map_sub, smul_sub]
      exact congrArg₂ _ h1 h2
    · have hc := BorelSpace.ceOn_signedMap X.rational X.rational hreg hr Finset.univ
        (BorelSpace.const_mem_cochains v)
      have hs : Forms.signedMap (I := Root n ℓ) h (Forms.single ∅ fun _ : S.Point => v) =
          Forms.single ∅ fun z => h z v := by
        funext T z
        by_cases hT : T = ∅
        · subst hT
          simp [Forms.signedMap, Forms.single_apply_self]
        · simp [Forms.signedMap, Forms.single_apply_ne hT]
      rw [hs] at hc
      rw [BorelSpace.sub_act, comp_field, BorelSpace.act_compField Y.sign_sign, id_field,
        BorelSpace.act_idField X.sign_sign, hP, hI,
        BorelSpace.act_single_empty_of_even X.sign_sign hPe,
        BorelSpace.act_single_empty_of_even Y.sign_sign hIe,
        BorelSpace.act_single_empty X.sign_sign hodd, BorelSpace.act_single_empty X.sign_sign hodd,
        hs, BorelSpace.totalOp, BorelSpace.totalOp, BorelSpace.ce, hc, Forms.signedMap_add,
        BorelSpace.act_single_section, BorelSpace.act_single_section]
      funext T z
      have h1 := hIP T z v
      have h2 : ∀ a b c : X.carrier, -a + b + (a + c) = b + c := fun a b c => by abel
      simp only [Pi.sub_apply, Pi.add_apply, Pi.neg_apply, Forms.signedMap, BorelSpace.ce]
      refine Eq.trans ?_ ((h2 _ _ _).trans h1).symm
      by_cases hT : T = ∅
      · subst hT
        simp [Forms.single_apply_self]
      · simp [Forms.single_apply_ne hT, hT]
  exact ⟨⟨(CategoryTheory.Quotient.functor _).map p, (CategoryTheory.Quotient.functor _).map i,
    ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans
      (CategoryTheory.Quotient.sound _ (homotopic_symm hip)),
    ((CategoryTheory.Quotient.functor _).map_comp _ _).symm.trans (congrArg _ hpi)⟩⟩

end EquivariantFactorization

end MatrixFactorization
