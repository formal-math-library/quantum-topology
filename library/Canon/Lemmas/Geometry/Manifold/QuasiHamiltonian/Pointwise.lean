/-
Linear algebra at one point of a quasi-Hamiltonian space.
-/
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Pointwise linear algebra of group-valued moment maps

At a point `x` of a manifold with a two-form `ω` and a map `Φ` to a group, the moment map
axioms only involve the following data: the tangent space `T`, the alternating form `ω` on it,
the Lie algebra `𝔤` with an invariant anisotropic symmetric form `B`, the isometry `A = Ad_(Φ x)`
of `(𝔤, B)`, the linear map `a = θ^L ∘ dΦ : T → 𝔤` and the infinitesimal action `v : 𝔤 → T`.
Equivariance of `Φ` reads `a (v ξ) = A⁻¹ ξ - ξ` and the moment map condition
`ω (v ξ) w = ½ B ξ (a w + A (a w))`.

The non-degeneracy axiom is the description of the kernel of `ω` as the image of `ker (A + 1)`.
This file proves that it is equivalent to `ker ω ∩ ker a = 0` and derives from this the
non-degeneracy statements for conjugacy classes, the double, products and fusion, and the kernel
of the restriction of `ω` to a level set.

## Main results

* `QuasiHamiltonian.ker_iff_of_disjoint`: trivial `ker ω ∩ ker a` gives the kernel description.
* `QuasiHamiltonian.levelKer_iff`: the kernel of `ω` on `ker a` is the image of `ker (A - 1)`.
* `QuasiHamiltonian.existsUnique_skew_form`: the form of a conjugacy class.
* `QuasiHamiltonian.fusion_moment`, `QuasiHamiltonian.fusion_disjoint`: internal fusion.
* `QuasiHamiltonian.double_moment_fst`, `QuasiHamiltonian.double_moment_snd`: the double.
-/

namespace QuasiHamiltonian

variable {𝔤 : Type*} [AddCommGroup 𝔤] [Module ℝ 𝔤] [FiniteDimensional ℝ 𝔤]
  {B : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ} {A : 𝔤 ≃ₗ[ℝ] 𝔤}
  {T : Type*} [AddCommGroup T] [Module ℝ T]
  {ω : T →ₗ[ℝ] T →ₗ[ℝ] ℝ} {a : T →ₗ[ℝ] 𝔤} {v : 𝔤 →ₗ[ℝ] T}

omit [FiniteDimensional ℝ 𝔤] in
/-- The transpose of an isometry is its inverse. -/
theorem isometry_apply_left (hA : ∀ x y, B (A x) (A y) = B x y) (x y : 𝔤) :
    B (A x) y = B x (A.symm y) := by
  rw [← hA x (A.symm y), LinearEquiv.apply_symm_apply]

omit [FiniteDimensional ℝ 𝔤] in
/-- The transpose of the inverse of an isometry is the isometry. -/
theorem isometry_apply_right (hA : ∀ x y, B (A x) (A y) = B x y) (x y : 𝔤) :
    B x (A y) = B (A.symm x) y := by
  rw [← hA (A.symm x) y, LinearEquiv.apply_symm_apply]

/-- For an isometry `A`, a vector orthogonal to `ker (A + 1)` is in the image of `A + 1`. -/
theorem exists_eq_add_apply (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) {y : 𝔤} (hy : ∀ ζ, A ζ = -ζ → B y ζ = 0) :
    ∃ ξ, A ξ + ξ = y := by
  set L : 𝔤 →ₗ[ℝ] 𝔤 := A.toLinearMap + LinearMap.id with hL
  have mem : ∀ z, z ∈ LinearMap.ker L ↔ A z = -z := fun z => by
    simp [hL, add_eq_zero_iff_eq_neg]
  have orth : ∀ z ζ, A ζ = -ζ → B (L z) ζ = 0 := fun z ζ hζ => by
    have hsymm : A.symm ζ = -ζ := by
      rw [LinearEquiv.symm_apply_eq, map_neg, hζ, neg_neg]
    simp [hL, isometry_apply_left hA, hsymm]
  have disj : Disjoint (LinearMap.range L) (LinearMap.ker L) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨z, rfl⟩ hz
    exact hp _ (orth z _ ((mem _).1 hz))
  have sup : LinearMap.range L ⊔ LinearMap.ker L = ⊤ := by
    refine Submodule.eq_top_of_disjoint _ _ ?_ disj
    exact (LinearMap.finrank_range_add_finrank_ker L).ge
  obtain ⟨_, ⟨ξ, rfl⟩, k, hk, hsum⟩ :=
    Submodule.mem_sup.1 (sup ▸ Submodule.mem_top (x := y))
  have hk' := (mem k).1 hk
  have hk0 : k = 0 := by
    refine hp k ?_
    have h := hy k hk'
    rw [← hsum, map_add, LinearMap.add_apply, orth ξ k hk', zero_add] at h
    exact h
  exact ⟨ξ, by rw [← hsum, hk0, add_zero]; simp [hL]⟩

/-- For an isometry `A`, a vector orthogonal to `ker (A + 1)` is in the image of `A⁻¹ + 1`. -/
theorem exists_eq_add_symm_apply (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) {y : 𝔤} (hy : ∀ ζ, A ζ = -ζ → B y ζ = 0) :
    ∃ ξ, A.symm ξ + ξ = y := by
  refine exists_eq_add_apply hp
    (fun x z => by rw [← hA (A.symm x) (A.symm z)]; simp) fun ζ hζ => hy ζ ?_
  conv_lhs => rw [← neg_neg ζ, ← hζ]
  simp

omit [FiniteDimensional ℝ 𝔤] in
/-- The infinitesimal action of `ker (A + 1)` lies in the kernel of `ω`. -/
theorem moment_eq_zero (hA : ∀ x y, B (A x) (A y) = B x y)
    (hm : ∀ ξ w, ω (v ξ) w = 2⁻¹ * B ξ (a w + A (a w))) {ξ : 𝔤} (hξ : A ξ = -ξ) (w : T) :
    ω (v ξ) w = 0 := by
  have h : A.symm ξ = -ξ := by rw [LinearEquiv.symm_apply_eq, map_neg, hξ, neg_neg]
  simp [hm, isometry_apply_right hA, h]

omit [FiniteDimensional ℝ 𝔤] in
/-- If `ker ω ∩ ker a = 0`, then the kernel of `ω` is the image of `ker (A + 1)`. -/
theorem ker_iff_of_disjoint (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) (hω : ω.IsAlt)
    (hm : ∀ ξ w, ω (v ξ) w = 2⁻¹ * B ξ (a w + A (a w)))
    (hv : ∀ ξ, a (v ξ) = A.symm ξ - ξ)
    (hdis : ∀ u, (∀ w, ω u w = 0) → a u = 0 → u = 0) (u : T) :
    (∀ w, ω u w = 0) ↔ ∃ ξ, A ξ = -ξ ∧ v ξ = u := by
  refine ⟨fun hu => ?_, fun ⟨ξ, hξ, e⟩ w => e ▸ moment_eq_zero hA hm hξ w⟩
  have hy : A (a u) = -a u := by
    refine eq_neg_of_add_eq_zero_left ((add_comm _ _).trans (hp _ ?_))
    have h := hm (a u + A (a u)) u
    have h0 : ω (v (a u + A (a u))) u = 0 := by
      rw [← hω.neg, hu, neg_zero]
    rw [h0] at h
    linarith
  have hy' : A.symm (a u) = -a u := by
    rw [LinearEquiv.symm_apply_eq, map_neg, hy, neg_neg]
  refine ⟨-((2 : ℝ)⁻¹ • a u), by simp [hy], ?_⟩
  have h0 : u + v ((2 : ℝ)⁻¹ • a u) = 0 := by
    refine hdis _ (fun w => ?_) ?_
    · rw [map_add, LinearMap.add_apply, hu,
        moment_eq_zero hA hm (by simp [hy]) w, add_zero]
    · rw [map_add, hv]
      simp only [map_smul, hy']
      module
  rw [map_neg]
  exact (eq_neg_of_add_eq_zero_left h0).symm

omit [FiniteDimensional ℝ 𝔤] in
/-- If the kernel of `ω` is the image of `ker (A + 1)`, then `ker ω ∩ ker a = 0`. -/
theorem disjoint_of_ker (hv : ∀ ξ, a (v ξ) = A.symm ξ - ξ)
    (hker : ∀ u, (∀ w, ω u w = 0) → ∃ ξ, A ξ = -ξ ∧ v ξ = u)
    {u : T} (hu : ∀ w, ω u w = 0) (hau : a u = 0) : u = 0 := by
  obtain ⟨ξ, hξ, rfl⟩ := hker u hu
  have h : A.symm ξ = -ξ := by rw [LinearEquiv.symm_apply_eq, map_neg, hξ, neg_neg]
  rw [hv, h] at hau
  have : (-2 : ℝ) • ξ = 0 := by rw [← hau]; module
  rw [(smul_eq_zero.1 this).resolve_left (by norm_num), map_zero]

/-- The `ω`-orthogonal of `ker a` is the image of the infinitesimal action. -/
theorem exists_eq_of_forall_ker (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) (hω : ω.IsAlt)
    (hm : ∀ ξ w, ω (v ξ) w = 2⁻¹ * B ξ (a w + A (a w)))
    (hv : ∀ ξ, a (v ξ) = A.symm ξ - ξ)
    (hker : ∀ u, (∀ w, ω u w = 0) → ∃ ξ, A ξ = -ξ ∧ v ξ = u)
    {u : T} (hu : ∀ w, a w = 0 → ω u w = 0) : ∃ ξ, v ξ = u := by
  have hmem : ω u ∈ LinearMap.range a.dualMap := by
    rw [LinearMap.range_dualMap_eq_dualAnnihilator_ker, Submodule.mem_dualAnnihilator]
    exact fun w hw => hu w hw
  obtain ⟨f, hf⟩ := hmem
  have hB : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => hp x (by simp [hx])
  obtain ⟨y, hy⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (Subspace.dual_finrank_eq (K := ℝ) (V := 𝔤)).symm).1 hB f
  have hfy : ∀ w, ω u w = B y (a w) := fun w => by rw [← hf, hy]; rfl
  obtain ⟨ξ, hξ⟩ := exists_eq_add_symm_apply (A := A) hp hA (y := (2 : ℝ) • y) fun ζ hζ => by
    have h : A.symm ζ = -ζ := by rw [LinearEquiv.symm_apply_eq, map_neg, hζ, neg_neg]
    have h0 : ω u (v ζ) = 0 := by rw [← hω.neg, moment_eq_zero hA hm hζ, neg_zero]
    rw [hfy, hv, h] at h0
    simp only [map_sub, map_neg, map_smul, LinearMap.smul_apply, smul_eq_mul] at h0 ⊢
    linarith
  obtain ⟨κ, -, hκ⟩ := hker (u - v ξ) fun w => by
    have h := congrArg (fun z => B z (a w)) hξ
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h
    rw [map_sub, LinearMap.sub_apply, hfy, hm, map_add, isometry_apply_right hA]
    linarith
  exact ⟨ξ + κ, by rw [map_add, hκ, add_sub_cancel]⟩

/-- On the tangent space `ker a` of a level set, the kernel of `ω` is the image of `ker (A - 1)`,
the infinitesimal orbit of the centraliser. -/
theorem levelKer_iff (hp : ∀ x, B x x = 0 → x = 0)
    (hA : ∀ x y, B (A x) (A y) = B x y) (hω : ω.IsAlt)
    (hm : ∀ ξ w, ω (v ξ) w = 2⁻¹ * B ξ (a w + A (a w)))
    (hv : ∀ ξ, a (v ξ) = A.symm ξ - ξ)
    (hker : ∀ u, (∀ w, ω u w = 0) → ∃ ξ, A ξ = -ξ ∧ v ξ = u) (u : T) :
    a u = 0 ∧ (∀ w, a w = 0 → ω u w = 0) ↔ ∃ ξ, A ξ = ξ ∧ v ξ = u := by
  constructor
  · rintro ⟨hau, hu⟩
    obtain ⟨ξ, rfl⟩ := exists_eq_of_forall_ker hp hA hω hm hv hker hu
    rw [hv, sub_eq_zero, LinearEquiv.symm_apply_eq] at hau
    exact ⟨ξ, hau.symm, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩
    refine ⟨?_, fun w hw => by simp [hm, hw]⟩
    rw [hv, sub_eq_zero, LinearEquiv.symm_apply_eq, hξ]

omit [FiniteDimensional ℝ 𝔤] in
/-- At a point of a conjugacy class the skew bracket of generating vectors is well defined. -/
theorem skew_eq_zero (hs : ∀ x y, B x y = B y x) (hA : ∀ x y, B (A x) (A y) = B x y)
    {ξ : 𝔤} (hξ : A.symm ξ - ξ = 0) (η : 𝔤) : B (A ξ) η - B (A η) ξ = 0 := by
  have h : A ξ = ξ := by
    rw [sub_eq_zero, LinearEquiv.symm_apply_eq] at hξ
    exact hξ.symm
  rw [h, hs (A η) ξ, isometry_apply_right hA, sub_eq_zero]
  rw [show A.symm ξ = ξ from sub_eq_zero.1 hξ]

omit [FiniteDimensional ℝ 𝔤] in
/-- The conjugacy class form on generating vectors satisfies the moment map condition. -/
theorem skew_eq_moment (hA : ∀ x y, B (A x) (A y) = B x y) (hs : ∀ x y, B x y = B y x)
    (ξ η : 𝔤) : 2⁻¹ * (B (A ξ) η - B (A η) ξ) =
      2⁻¹ * B ξ ((A.symm η - η) + A (A.symm η - η)) := by
  simp only [map_sub, map_add, LinearEquiv.apply_symm_apply, hs (A η) ξ,
    isometry_apply_left hA ξ η]
  ring

omit [FiniteDimensional ℝ 𝔤] in
/-- On a homogeneous space the conjugacy class formula on generating vectors defines a unique
alternating form, and that form satisfies the moment map condition. -/
theorem existsUnique_skew_form (hs : ∀ x y, B x y = B y x)
    (hA : ∀ x y, B (A x) (A y) = B x y) (hsurj : Function.Surjective v)
    (hv : ∀ ξ, a (v ξ) = A.symm ξ - ξ) :
    ∃! ω : T →ₗ[ℝ] T →ₗ[ℝ] ℝ, ω.IsAlt ∧
      ∀ ξ η, ω (v ξ) (v η) = 2⁻¹ * (B (A ξ) η - B (A η) ξ) := by
  obtain ⟨s, hs'⟩ := v.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hsurj)
  have hvs : ∀ u, v (s u) = u := fun u => congrArg (fun f => f u) hs'
  let K : 𝔤 →ₗ[ℝ] 𝔤 →ₗ[ℝ] ℝ := (2 : ℝ)⁻¹ • (B.comp A.toLinearMap - (B.comp A.toLinearMap).flip)
  have hK : ∀ ξ η, K ξ η = 2⁻¹ * (B (A ξ) η - B (A η) ξ) := fun ξ η => rfl
  have wd : ∀ ξ η, v ξ = 0 → B (A ξ) η - B (A η) ξ = 0 := fun ξ η h =>
    skew_eq_zero hs hA (by rw [← hv, h, map_zero]) η
  have key : ∀ ξ η, K (s (v ξ)) (s (v η)) = K ξ η := fun ξ η => by
    have h : ∀ z y, K (s (v z)) y = K z y := fun z y => by
      have h0 := wd (s (v z) - z) y (by rw [map_sub, hvs, sub_self])
      simp only [map_sub, LinearMap.sub_apply] at h0
      rw [hK, hK]
      linarith
    have flip : ∀ z y, K z y = -K y z := fun z y => by rw [hK, hK]; ring
    rw [h, flip, h, ← flip]
  refine ⟨(K.comp s).compl₂ s, ⟨fun u => by simp [hK], fun ξ η => ?_⟩, fun ω' hω' => ?_⟩
  · simp [key, hK]
  · refine LinearMap.ext fun u => LinearMap.ext fun w => ?_
    obtain ⟨ξ, rfl⟩ := hsurj u
    obtain ⟨η, rfl⟩ := hsurj w
    simp [key, hK, hω'.2]

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℝ 𝔥]
  {C : 𝔥 →ₗ[ℝ] 𝔥 →ₗ[ℝ] ℝ} {A₁ A₂ : 𝔤 ≃ₗ[ℝ] 𝔤} {A₃ : 𝔥 ≃ₗ[ℝ] 𝔥}
  {a₁ a₂ : T →ₗ[ℝ] 𝔤} {a₃ : T →ₗ[ℝ] 𝔥} {v₁ v₂ : 𝔤 →ₗ[ℝ] T} {v₃ : 𝔥 →ₗ[ℝ] T}
  {ω' : T →ₗ[ℝ] T →ₗ[ℝ] ℝ}

omit [FiniteDimensional ℝ 𝔤] in
/-- The moment map condition for the diagonal action and the fused two-form. The moment map
`Φ₁ Φ₂` has `a = A₂⁻¹ a₁ + a₂` and `A = A₁ A₂`. -/
theorem fusion_moment (hs : ∀ x y, B x y = B y x)
    (hA₁ : ∀ x y, B (A₁ x) (A₁ y) = B x y) (hA₂ : ∀ x y, B (A₂ x) (A₂ y) = B x y)
    (hm₁ : ∀ ξ w, ω (v₁ ξ) w = 2⁻¹ * B ξ (a₁ w + A₁ (a₁ w)))
    (hm₂ : ∀ ξ w, ω (v₂ ξ) w = 2⁻¹ * B ξ (a₂ w + A₂ (a₂ w)))
    (h₁₁ : ∀ ξ, a₁ (v₁ ξ) = A₁.symm ξ - ξ) (h₁₂ : ∀ ξ, a₁ (v₂ ξ) = 0)
    (h₂₁ : ∀ ξ, a₂ (v₁ ξ) = 0) (h₂₂ : ∀ ξ, a₂ (v₂ ξ) = A₂.symm ξ - ξ)
    (hω' : ∀ u w, ω' u w = ω u w + 2⁻¹ * (B (a₁ u) (A₂ (a₂ w)) - B (a₁ w) (A₂ (a₂ u))))
    (ξ : 𝔤) (w : T) : ω' (v₁ ξ + v₂ ξ) w =
      2⁻¹ * B ξ ((A₂.symm (a₁ w) + a₂ w) + A₁ (A₂ (A₂.symm (a₁ w) + a₂ w))) := by
  have e1 : B (A₁.symm ξ) (A₂ (a₂ w)) = B ξ (A₁ (A₂ (a₂ w))) :=
    (isometry_apply_right hA₁ _ _).symm
  have e2 : B (a₁ w) (A₂ ξ) = B ξ (A₂.symm (a₁ w)) := by
    rw [isometry_apply_right hA₂, hs]
  simp only [hω', map_add, LinearMap.add_apply, map_sub, LinearMap.sub_apply, hm₁, hm₂, h₁₁,
    h₁₂, h₂₁, h₂₂, LinearEquiv.apply_symm_apply, map_zero, LinearMap.zero_apply, e1, e2,
    hs (a₁ w) ξ]
  ring

omit [FiniteDimensional ℝ 𝔤] in
/-- The moment map condition of the spectator factor is unchanged by fusion. -/
theorem fusion_moment_other
    (hm₃ : ∀ η w, ω (v₃ η) w = 2⁻¹ * C η (a₃ w + A₃ (a₃ w)))
    (h₁₃ : ∀ η, a₁ (v₃ η) = 0) (h₂₃ : ∀ η, a₂ (v₃ η) = 0)
    (hω' : ∀ u w, ω' u w = ω u w + 2⁻¹ * (B (a₁ u) (A₂ (a₂ w)) - B (a₁ w) (A₂ (a₂ u))))
    (η : 𝔥) (w : T) : ω' (v₃ η) w = 2⁻¹ * C η (a₃ w + A₃ (a₃ w)) := by
  simp [hω', hm₃, h₁₃, h₂₃]

/-- Fusion preserves non-degeneracy: the fused form has no kernel inside the kernel of the
derivative of the fused moment map `(Φ₁ Φ₂, Φ₃)`. -/
theorem fusion_disjoint (hs : ∀ x y, B x y = B y x) (hp : ∀ x, B x x = 0 → x = 0)
    (hA₁ : ∀ x y, B (A₁ x) (A₁ y) = B x y) (hA₂ : ∀ x y, B (A₂ x) (A₂ y) = B x y)
    (hω : ω.IsAlt)
    (hm₁ : ∀ ξ w, ω (v₁ ξ) w = 2⁻¹ * B ξ (a₁ w + A₁ (a₁ w)))
    (hm₂ : ∀ ξ w, ω (v₂ ξ) w = 2⁻¹ * B ξ (a₂ w + A₂ (a₂ w)))
    (h₁₁ : ∀ ξ, a₁ (v₁ ξ) = A₁.symm ξ - ξ) (h₁₂ : ∀ ξ, a₁ (v₂ ξ) = 0)
    (h₂₁ : ∀ ξ, a₂ (v₁ ξ) = 0) (h₂₂ : ∀ ξ, a₂ (v₂ ξ) = A₂.symm ξ - ξ)
    (h₃₁ : ∀ ξ, a₃ (v₁ ξ) = 0) (h₃₂ : ∀ ξ, a₃ (v₂ ξ) = 0)
    (h₃₃ : ∀ η, a₃ (v₃ η) = A₃.symm η - η)
    (hker : ∀ u, (∀ w, ω u w = 0) → ∃ ξ₁ ξ₂ η,
      A₁ ξ₁ = -ξ₁ ∧ A₂ ξ₂ = -ξ₂ ∧ A₃ η = -η ∧ v₁ ξ₁ + v₂ ξ₂ + v₃ η = u)
    (hω' : ∀ u w, ω' u w = ω u w + 2⁻¹ * (B (a₁ u) (A₂ (a₂ w)) - B (a₁ w) (A₂ (a₂ u))))
    {u : T} (hu : ∀ w, ω' u w = 0) (hau : A₂.symm (a₁ u) + a₂ u = 0) (ha₃ : a₃ u = 0) :
    u = 0 := by
  have hz : A₂ (a₂ u) = -a₁ u := by
    have := congrArg A₂ hau
    rw [map_add, LinearEquiv.apply_symm_apply, map_zero] at this
    exact eq_neg_of_add_eq_zero_right this
  have hu' : ∀ w, ω u w = -(2⁻¹ * (B (a₁ u) (A₂ (a₂ w)) + B (a₁ w) (a₁ u))) := fun w => by
    have h := hu w
    rw [hω', hz, map_neg] at h
    linarith
  obtain ⟨ξ₁, hξ₁⟩ := exists_eq_add_symm_apply (A := A₁) hp hA₁ (y := -a₁ u) fun ζ hζ => by
    have h : A₁.symm ζ = -ζ := by rw [LinearEquiv.symm_apply_eq, map_neg, hζ, neg_neg]
    have h' := hu' (v₁ ζ)
    rw [← hω.neg, moment_eq_zero hA₁ hm₁ hζ, h₁₁, h₂₁, h] at h'
    simp only [map_zero, map_sub, map_neg, LinearMap.sub_apply, LinearMap.neg_apply,
      hs ζ (a₁ u)] at h' ⊢
    linarith
  obtain ⟨ξ₂, hξ₂⟩ := exists_eq_add_apply (A := A₂) hp hA₂ (y := -a₁ u) fun ζ hζ => by
    have h : A₂.symm ζ = -ζ := by rw [LinearEquiv.symm_apply_eq, map_neg, hζ, neg_neg]
    have h' := hu' (v₂ ζ)
    rw [← hω.neg, moment_eq_zero hA₂ hm₂ hζ, h₁₂, h₂₂, h] at h'
    simp only [map_zero, map_sub, map_neg, hζ, LinearMap.zero_apply, neg_neg,
      LinearMap.neg_apply] at h' ⊢
    linarith
  obtain ⟨κ₁, κ₂, η, hκ₁, hκ₂, hη, hu₀⟩ := hker (u - (v₁ ξ₁ + v₂ ξ₂)) fun w => by
    have e₁ := congrArg (fun z => B z (a₁ w)) hξ₁
    have e₂ := congrArg (fun z => B z (A₂ (a₂ w))) hξ₂
    simp only [map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply, hA₂] at e₁ e₂
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hm₁, hm₂, hu',
      isometry_apply_right hA₁ ξ₁, hs (a₁ w) (a₁ u)]
    linarith
  have huv : u = v₁ (ξ₁ + κ₁) + v₂ (ξ₂ + κ₂) + v₃ η := by
    simp only [map_add]
    rw [eq_add_of_sub_eq hu₀.symm]
    abel
  have hη0 : η = 0 := by
    have h : A₃.symm η = -η := by rw [LinearEquiv.symm_apply_eq, map_neg, hη, neg_neg]
    rw [huv] at ha₃
    simp only [map_add, h₃₁, h₃₂, h₃₃, h, zero_add, add_zero] at ha₃
    have : (-2 : ℝ) • η = 0 := by rw [← ha₃]; module
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  subst hη0
  have hκ₁' : A₁.symm κ₁ = -κ₁ := by rw [LinearEquiv.symm_apply_eq, map_neg, hκ₁, neg_neg]
  generalize hx : ξ₁ + κ₁ = x, hy : ξ₂ + κ₂ = y at huv
  have ha : a₁ u = A₁.symm x - x := by simp [huv, h₁₁, h₁₂]
  have hb : A₂ (a₂ u) = y - A₂ y := by simp [huv, h₂₁, h₂₂]
  have hx' : A₁.symm x + x = -a₁ u := by
    rw [← hξ₁, ← hx, map_add, hκ₁']; abel
  have hy' : A₂ y + y = -a₁ u := by
    rw [← hξ₂, ← hy, map_add, hκ₂]; abel
  rw [hz] at hb
  have hxy : x = y := by
    have h : (2 : ℝ) • x = (2 : ℝ) • y := by
      rw [two_smul, two_smul]
      calc x + x = (A₁.symm x + x) - (A₁.symm x - x) := by abel
        _ = -a₁ u + -a₁ u := by rw [hx', ← ha, sub_eq_add_neg]
        _ = (A₂ y + y) + (y - A₂ y) := by rw [hy', ← hb]
        _ = y + y := by abel
    exact smul_right_injective 𝔤 (two_ne_zero' ℝ) h
  subst hxy
  have hneg : A₁.symm x = -A₂ x := by
    calc A₁.symm x = (A₁.symm x - x) + x := by abel
      _ = a₁ u + x := by rw [← ha]
      _ = -A₂ x := by rw [neg_eq_iff_eq_neg.1 hy'.symm, neg_add]; abel
  have hA₁₂ : A₁ (A₂ x) = -x := by
    rw [← neg_eq_iff_eq_neg, ← map_neg, ← hneg, LinearEquiv.apply_symm_apply]
  have hfin : (-2 : ℝ) • x = 0 := by
    have hx₀ : A₂.symm (A₁.symm x) = -x := by
      rw [hneg, map_neg, LinearEquiv.symm_apply_apply]
    rw [← hau, huv]
    simp only [map_add, map_sub, h₁₁, h₁₂, h₂₁, h₂₂, map_zero, hx₀, add_zero, zero_add]
    module
  rw [huv, (smul_eq_zero.1 hfin).resolve_left (by norm_num)]
  simp

omit [FiniteDimensional ℝ 𝔤] in
/-- The double at `(g, h)`, with `P = Ad g`, `Q = Ad h` and tangent vectors
`(θ^L g, θ^L h)`: the moment map condition of the first factor, for `Φ₁ = g h`. -/
theorem double_moment_fst {P Q : 𝔤 ≃ₗ[ℝ] 𝔤} (hs : ∀ x y, B x y = B y x)
    (hP : ∀ x y, B (P x) (P y) = B x y) (hQ : ∀ x y, B (Q x) (Q y) = B x y)
    (ξ α' β' : 𝔤) :
    2⁻¹ * (B (P.symm ξ) (Q β') - B α' (Q (-ξ)) + (B (P (P.symm ξ)) β' - B (P α') (-ξ))) =
      2⁻¹ * B ξ ((Q.symm α' + β') + P (Q (Q.symm α' + β'))) := by
  have e1 : B (P.symm ξ) (Q β') = B ξ (P (Q β')) := (isometry_apply_right hP _ _).symm
  have e2 : B α' (Q ξ) = B ξ (Q.symm α') := by rw [isometry_apply_right hQ, hs]
  simp only [map_add, map_neg, LinearEquiv.apply_symm_apply, e1, e2, hs (P α') ξ]
  ring

omit [FiniteDimensional ℝ 𝔤] in
/-- The moment map condition of the second factor of the double, for `Φ₂ = g⁻¹ h⁻¹`. -/
theorem double_moment_snd {P Q : 𝔤 ≃ₗ[ℝ] 𝔤} (hs : ∀ x y, B x y = B y x)
    (hP : ∀ x y, B (P x) (P y) = B x y) (hQ : ∀ x y, B (Q x) (Q y) = B x y)
    (η α' β' : 𝔤) :
    2⁻¹ * (B (-η) (Q β') - B α' (Q (Q.symm η)) + (B (P (-η)) β' - B (P α') (Q.symm η))) =
      2⁻¹ * B η ((-Q (P α') - Q β') + P.symm (Q.symm (-Q (P α') - Q β'))) := by
  have e1 : B (P η) β' = B η (P.symm β') := isometry_apply_left hP _ _
  have e2 : B (P α') (Q.symm η) = B η (Q (P α')) := by
    rw [hs (P α'), ← isometry_apply_right hQ]
  simp only [map_add, map_sub, map_neg, LinearMap.neg_apply, LinearEquiv.apply_symm_apply,
    LinearEquiv.symm_apply_apply, e1, e2, hs α' η]
  ring

end QuasiHamiltonian
