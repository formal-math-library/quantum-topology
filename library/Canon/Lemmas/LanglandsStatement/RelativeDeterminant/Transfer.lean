import Canon.Lemmas.LanglandsStatement.RelativeDeterminant.Extension

/-!
# Maps of determinants of quotients with one kernel

## Main results

* `LanglandsStatement.RelativeDet.exists_correspondence`
-/

noncomputable section

universe u

open scoped TensorProduct

namespace LanglandsStatement.RelativeDet

open ExteriorAlgebra

variable {R : Type u} [CommRing R]

/-- A map of determinants sends an element to another. -/
def SendsTo {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : determinant R M →ₗ[R] determinant R N) (x : ExteriorAlgebra R M)
    (y : ExteriorAlgebra R N) : Prop :=
  ∃ hx : x ∈ determinant R M, (φ ⟨x, hx⟩ : ExteriorAlgebra R N) = y

variable {L M₀ M₁ N₀ N₁ : Type u} [AddCommGroup L] [Module R L] [AddCommGroup M₀] [Module R M₀]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]
  {i₀ : L →ₗ[R] M₀} {q₀ : M₀ →ₗ[R] N₀} {i₁ : L →ₗ[R] M₁} {q₁ : M₁ →ₗ[R] N₁}

variable (i₀ q₀ i₁ q₁) in
/-- Maps of determinants of two quotients with one kernel and of the modules correspond when the
second is the first wedged with the kernel. -/
def Corresponds (φ : determinant R N₀ →ₗ[R] determinant R N₁)
    (ψ : determinant R M₀ →ₗ[R] determinant R M₁) : Prop :=
  ∀ (x : ExteriorAlgebra R M₀) (y : ExteriorAlgebra R M₁), ∀ u ∈ determinant R L,
    SendsTo φ (map q₀ x) (map q₁ y) → SendsTo ψ (x * map i₀ u) (y * map i₁ u)

/-- Each map of determinants corresponds to exactly one, linearly. -/
theorem exists_correspondence [Module.Finite R L] [Module.Projective R L] [Module.Finite R N₀]
    [Module.Projective R N₀] [Module.Finite R N₁] [Module.Projective R N₁]
    (hi₀ : Function.Injective i₀) (h₀ : Function.Exact i₀ q₀) (hq₀ : Function.Surjective q₀)
    (hi₁ : Function.Injective i₁) (h₁ : Function.Exact i₁ q₁) (hq₁ : Function.Surjective q₁) :
    ∃ T : (determinant R N₀ →ₗ[R] determinant R N₁) ≃ₗ[R]
        (determinant R M₀ →ₗ[R] determinant R M₁),
      ∀ φ ψ, Corresponds i₀ q₀ i₁ q₁ φ ψ ↔ ψ = T φ := by
  obtain ⟨μ₀, hμ₀⟩ := exists_wedgeEquiv hi₀ h₀ hq₀
  obtain ⟨μ₁, hμ₁⟩ := exists_wedgeEquiv hi₁ h₁ hq₁
  let e := TensorProduct.comm R _ _ ≪≫ₗ Module.Invertible.linearEquiv R (determinant R L)
  let T := Module.Invertible.rTensorEquiv (determinant R N₀) (determinant R N₁) e ≪≫ₗ
    LinearEquiv.arrowCongr μ₀ μ₁
  have hT φ z u : T φ (μ₀ (z ⊗ₜ u)) = μ₁ (φ z ⊗ₜ u) := by
    change μ₁ (LinearMap.rTensor _ φ (μ₀.symm (μ₀ (z ⊗ₜ u)))) = _
    rw [LinearEquiv.symm_apply_apply, LinearMap.rTensor_tmul]
  refine ⟨T, fun φ ψ => ⟨fun h => ?_, ?_⟩⟩
  · suffices ψ ∘ₗ μ₀.toLinearMap = T φ ∘ₗ μ₀.toLinearMap by
      refine LinearMap.ext fun z => ?_
      rw [← μ₀.apply_symm_apply z]
      exact LinearMap.congr_fun this _
    refine TensorProduct.ext' fun z u => ?_
    obtain ⟨z, hz⟩ := z
    obtain ⟨x, rfl⟩ := map_surjective_iff.2 hq₀ z
    obtain ⟨y, hy⟩ := map_surjective_iff.2 hq₁ (φ ⟨_, hz⟩).1
    obtain ⟨hx', hxy⟩ := h x y u u.2 ⟨hz, hy.symm⟩
    have e₀ : μ₀ (⟨_, hz⟩ ⊗ₜ u) = ⟨_, hx'⟩ := Subtype.ext (hμ₀ x hz u)
    have e₁ : φ ⟨_, hz⟩ = ⟨map q₁ y, hy ▸ (φ ⟨_, hz⟩).2⟩ := Subtype.ext hy.symm
    refine Subtype.ext ?_
    change (ψ (μ₀ _)).1 = (T φ (μ₀ _)).1
    rw [hT, e₀, hxy, e₁, hμ₁]
  · rintro rfl x y u hu ⟨hx, hxy⟩
    have e₀ := hμ₀ x hx ⟨u, hu⟩
    have e₁ : φ ⟨_, hx⟩ = ⟨map q₁ y, hxy ▸ (φ ⟨_, hx⟩).2⟩ := Subtype.ext hxy
    have h := congrArg Subtype.val (hT φ ⟨_, hx⟩ ⟨u, hu⟩)
    rw [e₁, hμ₁] at h
    refine ⟨e₀ ▸ (μ₀ _).2, ?_⟩
    rw [← h]
    exact congrArg (fun z => (T φ z).1) (Subtype.ext e₀.symm)

theorem SendsTo.zero {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (φ : determinant R M →ₗ[R] determinant R N) : SendsTo φ 0 0 :=
  ⟨zero_mem _, congrArg Subtype.val (map_zero φ)⟩

theorem SendsTo.add {M N : Type u} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    {φ : determinant R M →ₗ[R] determinant R N} {x x' : ExteriorAlgebra R M}
    {y y' : ExteriorAlgebra R N} : SendsTo φ x y → SendsTo φ x' y' → SendsTo φ (x + x') (y + y') :=
  fun ⟨hx, h⟩ ⟨hx', h'⟩ => ⟨add_mem hx hx', by
    rw [← h, ← h']
    exact congrArg Subtype.val (map_add φ ⟨x, hx⟩ ⟨x', hx'⟩)⟩

/-- Correspondences compose. -/
theorem Corresponds.trans {L' L'' P₀ P₁ : Type u} [AddCommGroup L'] [Module R L'] [AddCommGroup L'']
    [Module R L''] [AddCommGroup P₀] [Module R P₀] [AddCommGroup P₁] [Module R P₁]
    [Module.Finite R L] [Module.Projective R L] [Module.Finite R L'] [Module.Projective R L']
    {i₀' : L' →ₗ[R] P₀} {q₀' : P₀ →ₗ[R] M₀} {i₁' : L' →ₗ[R] P₁} {q₁' : P₁ →ₗ[R] M₁}
    {i₀'' : L'' →ₗ[R] P₀} {q₀'' : P₀ →ₗ[R] N₀} {i₁'' : L'' →ₗ[R] P₁} {q₁'' : P₁ →ₗ[R] N₁}
    {j : L' →ₗ[R] L''} {r : L'' →ₗ[R] L}
    (hj : Function.Injective j) (hjr : Function.Exact j r) (hr : Function.Surjective r)
    (e₀ : i₀'' ∘ₗ j = i₀') (e₁ : i₁'' ∘ₗ j = i₁') (f₀ : q₀' ∘ₗ i₀'' = i₀ ∘ₗ r)
    (f₁ : q₁' ∘ₗ i₁'' = i₁ ∘ₗ r) (g₀ : q₀ ∘ₗ q₀' = q₀'') (g₁ : q₁ ∘ₗ q₁' = q₁'')
      {φ : determinant R N₀ →ₗ[R] determinant R N₁}
    {ψ : determinant R M₀ →ₗ[R] determinant R M₁} {χ : determinant R P₀ →ₗ[R] determinant R P₁}
    (h : Corresponds i₀ q₀ i₁ q₁ φ ψ) (h' : Corresponds i₀' q₀' i₁' q₁' ψ χ) :
    Corresponds i₀'' q₀'' i₁'' q₁'' φ χ := by
  subst g₀ g₁
  intro x y u hu hxy
  obtain ⟨μ, hμ⟩ := exists_wedgeEquiv hj hjr hr
  obtain ⟨t, ht⟩ := μ.surjective ⟨u, hu⟩
  obtain rfl : (μ t).1 = u := congrArg Subtype.val ht
  clear ht hu
  induction t with
  | zero =>
    rw [map_zero, ZeroMemClass.coe_zero, map_zero, map_zero, mul_zero, mul_zero]
    exact SendsTo.zero χ
  | add a b ha hb =>
    rw [map_add, Submodule.coe_add, map_add, map_add, mul_add, mul_add]
    exact ha.add hb
  | tmul a v =>
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, rfl⟩ := map_surjective_iff.2 hr a
    rw [hμ, map_mul, map_mul, map_map, map_map, e₀, e₁, ← mul_assoc, ← mul_assoc]
    refine h' _ _ v v.2 ?_
    rw [map_mul, map_mul, map_map _ q₀' b, map_map _ q₁' b, f₀, f₁, ← map_map, ← map_map]
    refine h _ _ _ ha ?_
    rwa [map_map, map_map]

end LanglandsStatement.RelativeDet
