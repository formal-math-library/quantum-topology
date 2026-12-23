/-
Intersection forms of closed four-manifolds up to isometry.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Wall.SumForm
import Canon.Lemmas.Manifold.HomologyIntersectionFormMap
import Canon.Lemmas.Manifold.SignatureNeg
import Canon.Lemmas.SingularHomology.HurewiczCovering

/-!
# Isometry classes of intersection forms

Diffeomorphic manifolds have isometric forms, the forms of sums are the sums of the forms, and the
numbers of positive and negative squares of a diagonal form are invariants of its isometry class.

## Main definitions

* `HandleCalculus.Wall.FormsIsometric`: the two forms are isometric and nondegenerate.
* `HandleCalculus.Wall.HasDiagForm`: the form is a sum of `p` squares minus `q` squares.

## Main results

* `HandleCalculus.Wall.FormsIsometric.sum`, `HandleCalculus.Wall.HasDiagForm.sum`.
* `HandleCalculus.Wall.HasDiagForm.eq_and_eq`: inertia.
* `HandleCalculus.Wall.HasDiagForm.reverse`: reversing the orientation exchanges the numbers.
-/

open Set Function Manifold AlgebraicTopology SingularHomology
open scoped Manifold ContDiff Matrix

noncomputable section

namespace HandleCalculus.Wall

/-- The intersection forms of two closed four-manifolds are isometric and nondegenerate. -/
def FormsIsometric (W W' : ClosedFour) : Prop :=
  ∃ (Q : LinearMap.BilinForm ℤ (H₂ W.carrier)) (Q' : LinearMap.BilinForm ℤ (H₂ W'.carrier))
    (φ : H₂ W.carrier ≃ₗ[ℤ] H₂ W'.carrier),
    IsHomologyIntersectionForm W.orientation Q ∧ IsHomologyIntersectionForm W'.orientation Q' ∧
      Injective Q ∧ ∀ x y, Q' (φ x) (φ y) = Q x y

/-- The intersection form is `p` squares minus `q` squares. -/
def HasDiagForm (W : ClosedFour) (p q : ℕ) : Prop :=
  ∃ (Q : LinearMap.BilinForm ℤ (H₂ W.carrier))
    (φ : H₂ W.carrier ≃ₗ[ℤ] (Fin p → ℤ) × (Fin q → ℤ)),
    IsHomologyIntersectionForm W.orientation Q ∧
      ∀ x y, Q x y = (φ x).1 ⬝ᵥ (φ y).1 - (φ x).2 ⬝ᵥ (φ y).2

variable {W W' W'' S S' V V' : ClosedFour} {p q r s : ℕ}

/-- The form of a simply connected closed four-manifold is nondegenerate. -/
theorem form_injective [SimplyConnectedSpace W.carrier]
    {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    (hQ : IsHomologyIntersectionForm W.orientation Q) : Injective Q :=
  (form_bijective (Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace
    ULift.moduleEquiv) hQ).1

/-- An isometry carries nondegeneracy along. -/
private theorem injective_of_isometry {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    {Q' : LinearMap.BilinForm ℤ (H₂ W'.carrier)} (φ : H₂ W.carrier ≃ₗ[ℤ] H₂ W'.carrier)
    (h : ∀ x y, Q' (φ x) (φ y) = Q x y) (hi : Injective Q) : Injective Q' := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨x, rfl⟩ := φ.surjective a
  have hx : Q x = 0 := LinearMap.ext fun y => by rw [← h, ha]; rfl
  rw [hi (hx.trans (map_zero Q).symm), map_zero]

namespace FormsIsometric

/-- The relation is symmetric. -/
theorem symm (h : FormsIsometric W W') : FormsIsometric W' W := by
  obtain ⟨Q, Q', φ, hQ, hQ', hi, h⟩ := h
  exact ⟨Q', Q, φ.symm, hQ', hQ, injective_of_isometry φ h hi, fun x y => by
    rw [← h, φ.apply_symm_apply, φ.apply_symm_apply]⟩

/-- The relation is transitive. -/
theorem trans (h : FormsIsometric W W') (h' : FormsIsometric W' W'') : FormsIsometric W W'' := by
  obtain ⟨Q, Q', φ, hQ, hQ', hi, h⟩ := h
  obtain ⟨R, R', ψ, hR, hR', -, h'⟩ := h'
  have e : R = Q' := (existsUnique_form W'.orientation).unique hR hQ'
  exact ⟨Q, R', φ.trans ψ, hQ, hR', hi, fun x y => (h' _ _).trans (e ▸ h x y)⟩

/-- Manifolds with a positive diffeomorphism have isometric forms. -/
theorem of_diffeomorph [SimplyConnectedSpace W.carrier]
    (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier)
    (hψ : W.orientation.Preserves W'.orientation ψ) : FormsIsometric W W' := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_form W.orientation
  obtain ⟨Q', hQ', -⟩ := existsUnique_form W'.orientation
  exact ⟨Q, Q', singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2
    ψ.toHomeomorph, hQ, hQ', form_injective hQ, hQ.apply_map_diffeomorph hQ' ψ hψ⟩

/-- Equivalent bordisms have isometric forms. -/
theorem of_equiv [SimplyConnectedSpace W.carrier] (h : W.Equiv W') : FormsIsometric W W' :=
  let ⟨ψ, hψ, _⟩ := h
  of_diffeomorph ψ hψ

/-- Sums of manifolds with isometric forms have isometric forms. -/
theorem sum (hV : BordismB.IsInteriorSum S W V) (hV' : BordismB.IsInteriorSum S' W' V')
    (hW : FormsIsometric W W') (hS : FormsIsometric S S') : FormsIsometric V V' := by
  obtain ⟨Q, Q', φ, hQ, hQ', hi, h⟩ := hW
  obtain ⟨P, P', χ, hP, hP', hj, hh⟩ := hS
  obtain ⟨R, hR, -⟩ := existsUnique_form V.orientation
  obtain ⟨R', hR', -⟩ := existsUnique_form V'.orientation
  obtain ⟨Φ, hΦ⟩ := exists_sum_formEquiv hV hQ hP hR hi hj
  obtain ⟨Ψ, hΨ⟩ := exists_sum_formEquiv hV' hQ' hP' hR' (injective_of_isometry φ h hi)
    (injective_of_isometry χ hh hj)
  refine ⟨R, R', ((Φ.toAddEquiv.trans (φ.toAddEquiv.prodCongr χ.toAddEquiv)).trans
    Ψ.symm.toAddEquiv).toIntLinearEquiv, hR, hR', ?_, fun x y => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    apply Φ.injective
    have h1 : Q (Φ x).1 = 0 := LinearMap.ext fun a => by
      have := hΦ x (Φ.symm (a, 0))
      rw [hx, Φ.apply_symm_apply] at this
      simpa using this.symm
    have h2 : P (Φ x).2 = 0 := LinearMap.ext fun b => by
      have := hΦ x (Φ.symm (0, b))
      rw [hx, Φ.apply_symm_apply] at this
      simpa using this.symm
    rw [map_zero]
    exact Prod.ext (hi (h1.trans (map_zero Q).symm)) (hj (h2.trans (map_zero P).symm))
  · simp [hΨ, hΦ, h, hh, AddEquiv.prodCongr]

end FormsIsometric

namespace HasDiagForm

/-- A diagonal form is nondegenerate. -/
theorem injective {Q : LinearMap.BilinForm ℤ (H₂ W.carrier)}
    {φ : H₂ W.carrier ≃ₗ[ℤ] (Fin p → ℤ) × (Fin q → ℤ)}
    (h : ∀ x y, Q x y = (φ x).1 ⬝ᵥ (φ y).1 - (φ x).2 ⬝ᵥ (φ y).2) : Injective Q := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  apply φ.injective
  rw [map_zero]
  have h' : ∀ a b, (φ x).1 ⬝ᵥ a - (φ x).2 ⬝ᵥ b = 0 := fun a b => by
    have := h x (φ.symm (a, b))
    rw [hx, φ.apply_symm_apply] at this
    simpa using this.symm
  refine Prod.ext (dotProduct_self_eq_zero.1 ?_) (dotProduct_self_eq_zero.1 ?_)
  · simpa using h' (φ x).1 0
  · simpa using h' 0 (φ x).2

/-- A diagonal form is carried along an isometry. -/
theorem congr (h : HasDiagForm W p q) (e : FormsIsometric W W') : HasDiagForm W' p q := by
  obtain ⟨Q, φ, hQ, hφ⟩ := h
  obtain ⟨R, R', ψ, hR, hR', -, hψ⟩ := e
  have e' : R = Q := (existsUnique_form W.orientation).unique hR hQ
  exact ⟨R', ψ.symm.trans φ, hR', fun x y => by
    conv_lhs => rw [← ψ.apply_symm_apply x, ← ψ.apply_symm_apply y, hψ, e', hφ]
    rfl⟩

/-- A sum of two diagonal forms is diagonal. -/
private theorem exists_regroup (p q r s : ℕ) :
    ∃ T : (((Fin p → ℤ) × (Fin q → ℤ)) × (Fin r → ℤ) × (Fin s → ℤ)) ≃+
      (Fin (p + r) → ℤ) × (Fin (q + s) → ℤ), ∀ u v,
        (T u).1 ⬝ᵥ (T v).1 - (T u).2 ⬝ᵥ (T v).2 =
          (u.1.1 ⬝ᵥ v.1.1 - u.1.2 ⬝ᵥ v.1.2) + (u.2.1 ⬝ᵥ v.2.1 - u.2.2 ⬝ᵥ v.2.2) := by
  refine ⟨
    { toFun := fun u => (Fin.append u.1.1 u.2.1, Fin.append u.1.2 u.2.2)
      invFun := fun w => ((fun i => w.1 (Fin.castAdd r i), fun i => w.2 (Fin.castAdd s i)),
        fun i => w.1 (Fin.natAdd p i), fun i => w.2 (Fin.natAdd q i))
      left_inv := fun u => by simp
      right_inv := fun w => Prod.ext Fin.append_castAdd_natAdd Fin.append_castAdd_natAdd
      map_add' := fun u v => by
        refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
          induction i using Fin.addCases <;> simp }, fun u v => ?_⟩
  simp only [AddEquiv.coe_mk, Equiv.coe_fn_mk, dotProduct, Fin.sum_univ_add, Fin.append_left,
    Fin.append_right]
  ring

/-- The numbers add in a sum. -/
theorem sum (hV : BordismB.IsInteriorSum S W V) (hW : HasDiagForm W p q)
    (hS : HasDiagForm S r s) : HasDiagForm V (p + r) (q + s) := by
  obtain ⟨Q, φ, hQ, hφ⟩ := hW
  obtain ⟨P, χ, hP, hχ⟩ := hS
  obtain ⟨R, hR, -⟩ := existsUnique_form V.orientation
  obtain ⟨Φ, hΦ⟩ := exists_sum_formEquiv hV hQ hP hR (injective hφ) (injective hχ)
  obtain ⟨T, hT⟩ := exists_regroup p q r s
  refine ⟨R, ((Φ.toAddEquiv.trans (φ.toAddEquiv.prodCongr χ.toAddEquiv)).trans
    T).toIntLinearEquiv, hR, fun x y => ?_⟩
  rw [hΦ, hφ, hχ]
  exact (hT (φ (Φ x).1, χ (Φ x).2) (φ (Φ y).1, χ (Φ y).2)).symm

/-- Positive squares inject. -/
private theorem le_of_isometry (e : ((Fin p → ℤ) × (Fin q → ℤ)) ≃ₗ[ℤ] (Fin r → ℤ) × (Fin s → ℤ))
    (h : ∀ u, (e u).1 ⬝ᵥ (e u).1 - (e u).2 ⬝ᵥ (e u).2 = u.1 ⬝ᵥ u.1 - u.2 ⬝ᵥ u.2) : p ≤ r := by
  have hf : Injective (LinearMap.fst ℤ _ _ ∘ₗ e.toLinearMap ∘ₗ
      LinearMap.inl ℤ (Fin p → ℤ) (Fin q → ℤ)) := by
    rw [injective_iff_map_eq_zero]
    intro a ha
    have h' := h (a, 0)
    rw [show (e (a, 0)).1 = 0 from ha] at h'
    simp only [zero_dotProduct, zero_sub, sub_zero] at h'
    have : 0 ≤ (e (a, 0)).2 ⬝ᵥ (e (a, 0)).2 :=
      Finset.sum_nonneg fun i _ => mul_self_nonneg _
    have hn : 0 ≤ a ⬝ᵥ a := Finset.sum_nonneg fun i _ => mul_self_nonneg _
    exact dotProduct_self_eq_zero.1 (by linarith)
  simpa using LinearMap.finrank_le_finrank_of_injective hf

/-- **Inertia**: the numbers of squares are determined by the form. -/
theorem eq_and_eq (h : HasDiagForm W p q) (h' : HasDiagForm W r s) : p = r ∧ q = s := by
  obtain ⟨Q, φ, hQ, hφ⟩ := h
  obtain ⟨R, ψ, hR, hψ⟩ := h'
  obtain rfl : R = Q := (existsUnique_form W.orientation).unique hR hQ
  have key : ∀ u, (ψ (φ.symm u)).1 ⬝ᵥ (ψ (φ.symm u)).1 - (ψ (φ.symm u)).2 ⬝ᵥ (ψ (φ.symm u)).2 =
      u.1 ⬝ᵥ u.1 - u.2 ⬝ᵥ u.2 := fun u => by
    rw [← hψ, hφ, φ.apply_symm_apply]
  have key' : ∀ u, (φ (ψ.symm u)).1 ⬝ᵥ (φ (ψ.symm u)).1 - (φ (ψ.symm u)).2 ⬝ᵥ (φ (ψ.symm u)).2 =
      u.1 ⬝ᵥ u.1 - u.2 ⬝ᵥ u.2 := fun u => by
    rw [← hφ, hψ, ψ.apply_symm_apply]
  let σ : ∀ a b : ℕ, ((Fin a → ℤ) × (Fin b → ℤ)) ≃ₗ[ℤ] (Fin b → ℤ) × (Fin a → ℤ) :=
    fun a b => LinearEquiv.prodComm ℤ _ _
  refine ⟨le_antisymm (le_of_isometry (φ.symm.trans ψ) key) (le_of_isometry (ψ.symm.trans φ) key'),
    le_antisymm
      (le_of_isometry ((σ q p).trans ((φ.symm.trans ψ).trans (σ r s))) fun u => ?_)
      (le_of_isometry ((σ s r).trans ((ψ.symm.trans φ).trans (σ p q))) fun u => ?_)⟩
  · have := key (u.2, u.1)
    simp [σ, Prod.swap] at this ⊢
    linarith
  · have := key' (u.2, u.1)
    simp [σ, Prod.swap] at this ⊢
    linarith

/-- Reversing the orientation exchanges the numbers. -/
theorem reverse (ψ : W.carrier ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W'.carrier)
    (hψ : W.orientation.Preserves (-W'.orientation) ψ) (h : HasDiagForm W p q) :
    HasDiagForm W' q p := by
  obtain ⟨Q, φ, hQ, hφ⟩ := h
  obtain ⟨Q', hQ', -⟩ := existsUnique_form W'.orientation
  obtain ⟨μ, hμ⟩ := exists_fundamentalCycle W'.orientation
  have hneg : IsHomologyIntersectionForm (-W'.orientation) (-Q') := by
    have hcap : ∀ {ν : singularChain W'.carrier (2 + 2)} {α : singularCochain W'.carrier ℤ 2} {x},
        IsHomologyIntersectionForm.IsCapClass ν α x →
          IsHomologyIntersectionForm.IsCapClass (-ν) α (-x) := by
      rintro ν α x ⟨c, hc, hev⟩
      exact ⟨-c, (map_neg _ c).trans (congrArg Neg.neg hc),
        fun f => by rw [map_neg, map_neg, hev, map_neg]⟩
    refine ⟨⟨-μ, hμ.neg_orientation, fun x => ?_⟩, fun ν α β x y hν hx hy => ?_⟩
    · obtain ⟨α, hα⟩ := exists_isCapClass hμ (-x)
      exact ⟨α, by simpa using hcap hα⟩
    · have hν' : IsFundamentalCycle W'.orientation (-ν) := by
        have h := hν.neg_orientation
        rwa [Manifold.Orientation.neg_neg] at h
      have := hQ'.2 _ α β _ _ hν' (hcap hx) (hcap hy)
      rw [map_neg] at this
      simpa using congrArg Neg.neg this
  let e := singularHomologyLinearEquivOfHomeomorph (ModuleCat.of ℤ (ULift.{0} ℤ)) 2 ψ.toHomeomorph
  refine ⟨Q', (e.symm.trans φ).trans (LinearEquiv.prodComm ℤ _ _), hQ', fun x y => ?_⟩
  have := hQ.apply_map_diffeomorph hneg ψ hψ (e.symm x) (e.symm y)
  rw [hφ] at this
  change (-Q') (e (e.symm x)) (e (e.symm y)) = _ at this
  rw [e.apply_symm_apply, e.apply_symm_apply] at this
  simp at this ⊢
  linarith

end HasDiagForm

end HandleCalculus.Wall
