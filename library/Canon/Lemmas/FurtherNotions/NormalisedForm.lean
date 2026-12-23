/-
The normalisation of invariant forms by long roots, along isomorphisms of Lie algebras and on `sl₂`.
-/
import Canon.Lemmas.Checks.NormalisedForm
import Canon.Lemmas.Lie.Sl2Roots
import Canon.Lemmas.Lie.Sl2TraceForm
import Canon.Lemmas.FurtherProofs.CompactFactors.NormalizedForm
import Canon.Lemmas.StatementNotions.AmpleGeneratorProduct.SimpleEquiv

/-!
# Normalised forms

An isomorphism of Lie algebras carries Cartan subalgebras, roots and their lengths along, so a form
stays normalised.  On `sl₂` the trace form is normalised.

## Main results

* `FurtherNotions.isLongRootNormalized_comap`
* `FurtherNotions.isLongRootNormalized_traceForm`
-/

open Module LieAlgebra FurtherProofs.CompactFactors

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FurtherNotions

/-- The form induced on linear forms does not change along an isomorphism. -/
theorem dualForm_comp {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (f : V ≃ₗ[ℂ] W) {B : LinearMap.BilinForm ℂ W} {B' : LinearMap.BilinForm ℂ V}
    (hB' : ∀ x y, B' x y = B (f x) (f y)) (l m : Dual ℂ W) :
    LinearMap.BilinForm.dualForm B' (l ∘ₗ (f : V →ₗ[ℂ] W)) (m ∘ₗ (f : V →ₗ[ℂ] W)) =
      LinearMap.BilinForm.dualForm B l m := by
  obtain rfl : B' = B.compl₁₂ (f : V →ₗ[ℂ] W) (f : V →ₗ[ℂ] W) := LinearMap.ext₂ hB'
  have h : Function.Bijective (B.compl₁₂ (f : V →ₗ[ℂ] W) (f : V →ₗ[ℂ] W)) ↔ Function.Bijective B :=
    (Function.Bijective.of_comp_iff' f.dualMap.bijective (B ∘ f)).trans
      (Function.Bijective.of_comp_iff B f.bijective)
  by_cases hB : Function.Bijective B
  · obtain ⟨x, rfl⟩ := hB.2 l
    obtain ⟨y, rfl⟩ := hB.2 m
    obtain ⟨x, rfl⟩ := f.surjective x
    obtain ⟨y, rfl⟩ := f.surjective y
    exact (dualForm_apply_apply (h.2 hB) x y).trans (dualForm_apply_apply hB (f x) (f y)).symm
  · have h₁ : LinearMap.BilinForm.dualForm B = 0 := dif_neg hB
    have h₂ : LinearMap.BilinForm.dualForm (B.compl₁₂ (f : V →ₗ[ℂ] W) (f : V →ₗ[ℂ] W)) = 0 :=
      dif_neg (h.not.2 hB)
    exact (LinearMap.congr_fun₂ h₂ _ _).trans (LinearMap.congr_fun₂ h₁ l m).symm

variable {L L₁ : Type*} [LieRing L] [LieAlgebra ℂ L] [LieRing L₁] [LieAlgebra ℂ L₁]

/-- Roots along an isomorphism of Lie algebras. -/
theorem isRootOf_comp {s : L₁ ≃ₗ⁅ℂ⁆ L} {H : LieSubalgebra ℂ L} {H₁ : LieSubalgebra ℂ L₁}
    (f : H₁ ≃ₗ[ℂ] H) (hf : ∀ x, (f x : L) = s x) {I : LieIdeal ℂ L} {I₁ : LieIdeal ℂ L₁}
    (hI : ∀ x, s x ∈ I ↔ x ∈ I₁) (γ : Dual ℂ H) :
    H₁.IsRootOf I₁ (γ ∘ₗ (f : H₁ →ₗ[ℂ] H)) ↔ H.IsRootOf I γ := by
  refine and_congr (not_congr ⟨fun h => LinearMap.ext fun x => ?_, fun h => ?_⟩)
    ⟨fun ⟨x, hx, h0, h⟩ => ⟨s x, (hI x).2 hx, fun h1 => h0 ?_, fun y => ?_⟩,
      fun ⟨x, hx, h0, h⟩ => ⟨s.symm x, (hI _).1 ?_, fun h1 => h0 ?_, fun y => s.injective ?_⟩⟩
  · simpa using LinearMap.congr_fun h (f.symm x)
  · rw [h, LinearMap.zero_comp]
  · exact s.injective (h1.trans (map_zero s).symm)
  · obtain ⟨y, rfl⟩ := f.surjective y
    rw [hf, ← LieEquiv.map_lie, h, map_smul]
    rfl
  · rwa [s.apply_symm_apply]
  · rw [← s.apply_symm_apply x, h1, map_zero]
  · refine (LieEquiv.map_lie s _ _).trans (Eq.trans ?_ (map_smul s _ _).symm)
    rw [s.apply_symm_apply, ← hf]
    exact h (f y)

/-- **The normalisation by long roots** passes along isomorphisms of Lie algebras. -/
theorem isLongRootNormalized_comap [FiniteDimensional ℂ L₁] (s : L₁ ≃ₗ⁅ℂ⁆ L) {H : LieSubalgebra ℂ L}
    {B : LinearMap.BilinForm ℂ L} {B₁ : LinearMap.BilinForm ℂ L₁}
    (hB₁ : ∀ x y, B₁ x y = B (s x) (s y)) (h : H.IsLongRootNormalized B) :
    (H.comap s.toLieHom).IsLongRootNormalized B₁ := by
  obtain ⟨hH, -, hB', hB, h⟩ := h
  let f : H.comap s.toLieHom ≃ₗ⁅ℂ⁆ H :=
    { toFun x := ⟨s x, x.2⟩
      map_add' x y := Subtype.ext (map_add s _ _)
      map_smul' c x := Subtype.ext (map_smul s c _)
      map_lie' {x y} := Subtype.ext (LieEquiv.map_lie s _ _)
      invFun y := ⟨s.symm y, by simp⟩
      left_inv x := Subtype.ext (s.symm_apply_apply _)
      right_inv y := Subtype.ext (s.apply_symm_apply _) }
  have hH₁ : (H.comap s.toLieHom).IsCartanSubalgebra := by
    refine ⟨f.nilpotent_iff_equiv_nilpotent.2 inferInstance,
      le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)⟩
    rw [LieSubalgebra.mem_comap, ← LieSubalgebra.IsCartanSubalgebra.self_normalizing (H := H),
      LieSubalgebra.mem_normalizer_iff]
    intro y hy
    have := (LieSubalgebra.mem_normalizer_iff _ _).1 hx (s.symm y) (by simpa using hy)
    simpa using this
  refine ⟨hH₁, inferInstance, ⟨fun x y => ?_⟩, fun x y z => ?_, fun I hI β hβ hlong => ?_⟩
  · rw [hB₁, hB₁]
    exact hB'.eq _ _
  · rw [hB₁, hB₁, LieEquiv.map_lie, LieEquiv.map_lie]
    exact hB _ _ _
  have hd (γ δ : Dual ℂ H) : (H.comap s.toLieHom).dualForm B₁ (γ ∘ₗ (f.toLinearEquiv : _ →ₗ[ℂ] H))
      (δ ∘ₗ (f.toLinearEquiv : _ →ₗ[ℂ] H)) = H.dualForm B γ δ :=
    dualForm_comp f.toLinearEquiv (fun x y => hB₁ x y) γ δ
  let e : I.comap s.symm.toLieHom ≃ₗ⁅ℂ⁆ I :=
    { toFun x := ⟨s.symm x, x.2⟩
      map_add' x y := Subtype.ext (map_add s.symm _ _)
      map_smul' c x := Subtype.ext (map_smul s.symm c _)
      map_lie' {x y} := Subtype.ext (LieEquiv.map_lie s.symm _ _)
      invFun y := ⟨s y, by simp⟩
      left_inv x := Subtype.ext (s.apply_symm_apply _)
      right_inv y := Subtype.ext (s.symm_apply_apply _) }
  have hroot := isRootOf_comp (H := H) f.toLinearEquiv (fun _ => rfl)
    (I := I.comap s.symm.toLieHom) (I₁ := I) (fun x => by simp)
  obtain ⟨β, rfl⟩ : ∃ γ : Dual ℂ H, γ ∘ₗ (f.toLinearEquiv : _ →ₗ[ℂ] H) = β :=
    ⟨β ∘ₗ (f.symm.toLinearEquiv : H →ₗ[ℂ] _), LinearMap.ext fun x =>
      congrArg β (f.symm_apply_apply x)⟩
  rw [hd]
  refine h _ (isSimple_of_lieEquiv e hI) β ((hroot β).1 hβ) fun γ hγ => ?_
  obtain ⟨r, hr, hγr⟩ := hlong _ ((hroot γ).2 hγ)
  exact ⟨r, hr, by rwa [hd, hd] at hγr⟩

open Sl2Chevalley in
/-- The trace form of `sl₂` is normalised. -/
theorem isLongRootNormalized_traceForm :
    (cartan ℂ).IsLongRootNormalized (traceForm ℂ) := by
  refine ⟨inferInstance, inferInstance, isSymm_traceForm ℂ, lieInvariant_traceForm ℂ,
    fun I hI β hβ _ => ?_⟩
  obtain rfl | rfl := IsSimple.eq_bot_or_eq_top I
  · obtain ⟨-, x, hx, hx0, -⟩ := hβ
    exact absurd ((LieSubmodule.mem_bot x).1 hx) hx0
  have hh (c : ℂ) (y : cartan ℂ) :
      traceForm ℂ (c • hCartan ℂ : cartan ℂ) y = c * 2 * y.1.val 0 0 := by
    change traceForm ℂ (c • h ℂ) y = _
    rw [map_smul, LinearMap.smul_apply, traceForm_apply, (h_val ℂ).1, (h_val ℂ).2.1, (h_val ℂ).2.2,
      smul_eq_mul]
    ring
  have hB : Function.Bijective ((traceForm ℂ).compl₁₂ ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] _)
      ((cartan ℂ).incl : cartan ℂ →ₗ[ℂ] _)) := by
    refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_, fun l =>
      ⟨(l (hCartan ℂ) / 2) • hCartan ℂ, LinearMap.ext fun y => ?_⟩⟩
    · have h0 : traceForm ℂ x (hCartan ℂ) = 0 := LinearMap.congr_fun hx (hCartan ℂ)
      rw [eq_smul_hCartan ℂ x] at h0 ⊢
      rw [hh, hCartan_val, mul_one, mul_eq_zero, or_iff_left two_ne_zero] at h0
      rw [h0, zero_smul]
    · refine (hh _ y).trans ?_
      conv_rhs => rw [eq_smul_hCartan ℂ y, map_smul, smul_eq_mul]
      ring
  obtain ⟨α, hα, rfl⟩ := (Checks.NormalisedForm.isRootOf_top_iff _).1 hβ
  have hx (y : cartan ℂ) :
      traceForm ℂ ((α (hCartan ℂ) / 2) • hCartan ℂ : cartan ℂ) y = (α : cartan ℂ →ₗ[ℂ] ℂ) y := by
    refine (hh _ y).trans ((?_ : _ = _).trans (weight_apply ℂ α y).symm)
    ring
  rw [Checks.NormalisedForm.dualForm_eq hB hx hx, hx]
  change α ((α (hCartan ℂ) / 2) • hCartan ℂ : cartan ℂ) = 2
  rw [weight_apply]
  obtain h | h := root_apply_hCartan ℂ ⟨α, by simpa [LieSubalgebra.root] using hα⟩
  all_goals
    simp only at h
    rw [h]
    simp [hCartan_val]

end FurtherNotions
