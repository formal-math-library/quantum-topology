import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# Cokernels of localisations, localised

If `M → M_f`, `M → M_x` and `M → M_{fx}` are localisations of a module at the powers of `f`, `x`
and `f x`, compatibly, then `M_x → M_{fx}` is the localisation at `f`, and so is the induced map
from a cokernel of `M → M_x` to a cokernel of `M_f → M_{fx}`. So the localisation property of
sections passes to local cohomology one coordinate further.

## Main results

* `Semipurity.isLocalizedModule_powers_of_comp`: the map `M_x → M_{fx}`.
* `Semipurity.isLocalizedModule_cokernel`: the map of cokernels.
* `Semipurity.isSMulRegular_localizedModule`: regularity passes to localisations.
-/

namespace Semipurity

open IsLocalizedModule

variable {A M M₁ M₂ M₁₂ L L' : Type*} [CommRing A] [AddCommGroup M] [Module A M]
  [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₁₂]
  [Module A M₁₂] [AddCommGroup L] [Module A L] [AddCommGroup L'] [Module A L']

/-- An element regular on a module is regular on its localisations. -/
theorem isSMulRegular_localizedModule (S : Submonoid A) (g : M →ₗ[A] M₁) [IsLocalizedModule S g]
    {x : A} (hx : IsSMulRegular M x) : IsSMulRegular M₁ x := by
  intro u v h
  change x • u = x • v at h
  obtain ⟨⟨m, s⟩, hm⟩ := surj S g u
  obtain ⟨⟨n, t⟩, hn⟩ := surj S g v
  simp only [Submonoid.smul_def] at hm hn
  have e : g (x • (t : A) • m) = g (x • (s : A) • n) := by
    rw [map_smul, map_smul, map_smul, map_smul, ← hm, ← hn, smul_comm (t : A) (s : A) u,
      smul_comm x (s : A) ((t : A) • u), smul_comm x (t : A) u, h, smul_comm x (s : A) ((t : A) • v),
      smul_comm x (t : A) v]
  obtain ⟨c, hc⟩ := exists_of_eq (S := S) e
  simp only [Submonoid.smul_def, smul_comm (c : A) x] at hc
  have e' := congrArg g (hx hc)
  simp only [map_smul, ← hm, ← hn] at e'
  apply IsLocalizedModule.smul_injective (S := S) g (c * t * s)
  change ((c : A) * t * s) • u = ((c : A) * t * s) • v
  rw [mul_smul, mul_smul, mul_smul, mul_smul, e', smul_comm (t : A) (s : A) v]

variable {f x : A} (g₁ : M →ₗ[A] M₁) (g₂ : M →ₗ[A] M₂) (g : M →ₗ[A] M₁₂)
  [IsLocalizedModule (Submonoid.powers f) g₁] [IsLocalizedModule (Submonoid.powers x) g₂]
  [IsLocalizedModule (Submonoid.powers (f * x)) g] (h₂ : M₂ →ₗ[A] M₁₂)
  (hh₂ : ∀ m, h₂ (g₂ m) = g m)

include f x g in
/-- Multiplication by a power of the inverted product is injective. -/
theorem pow_mul_pow_smul_injective (a b : ℕ) :
    Function.Injective fun z : M₁₂ => f ^ a • x ^ b • z := fun u v h => by
  apply IsLocalizedModule.smul_injective (S := Submonoid.powers (f * x)) g
    ⟨(f * x) ^ (a + b), a + b, rfl⟩
  change (f * x) ^ (a + b) • u = (f * x) ^ (a + b) • v
  rw [show (f * x) ^ (a + b) = (f ^ b * x ^ a) * (f ^ a * x ^ b) by ring,
    mul_smul (f ^ b * x ^ a) _ u, mul_smul (f ^ b * x ^ a) _ v, mul_smul (f ^ a) (x ^ b) u,
    mul_smul (f ^ a) (x ^ b) v]
  exact congrArg (fun z : M₁₂ => (f ^ b * x ^ a) • z) h

include f x g₂ g hh₂ in
/-- The localisation at `x`, localised further at `f`. -/
theorem isLocalizedModule_powers_of_comp : IsLocalizedModule (Submonoid.powers f) h₂ where
  map_units := by
    rintro ⟨_, a, rfl⟩
    refine (Module.End.isUnit_iff _).2 ⟨fun u v h => ?_, fun z => ?_⟩
    · change f ^ a • u = f ^ a • v at h
      exact pow_mul_pow_smul_injective (f := f) (x := x) g a 0 (by simpa using h)
    · obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).1
        (map_units g (⟨(f * x) ^ a, a, rfl⟩ : Submonoid.powers (f * x)))).2 z
      refine ⟨x ^ a • w, ?_⟩
      change f ^ a • x ^ a • w = z
      rw [smul_smul, ← mul_pow]
      exact hw
  surj z := by
    obtain ⟨⟨m, ⟨_, a, rfl⟩⟩, hm⟩ := surj (Submonoid.powers (f * x)) g z
    obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).1
      (map_units g₂ (⟨x ^ a, a, rfl⟩ : Submonoid.powers x))).2 (g₂ m)
    refine ⟨⟨w, ⟨f ^ a, a, rfl⟩⟩, pow_mul_pow_smul_injective (f := f) (x := x) g 0 a ?_⟩
    change f ^ 0 • x ^ a • f ^ a • z = f ^ 0 • x ^ a • h₂ w
    change x ^ a • w = g₂ m at hw
    change (f * x) ^ a • z = g m at hm
    rw [← map_smul h₂, hw, hh₂, ← hm, smul_smul, smul_smul, smul_smul]
    congr 1
    ring
  exists_of_eq {u v} h := by
    obtain ⟨⟨m, ⟨_, a, rfl⟩⟩, hm⟩ := surj (Submonoid.powers x) g₂ u
    obtain ⟨⟨n, ⟨_, b, rfl⟩⟩, hn⟩ := surj (Submonoid.powers x) g₂ v
    change x ^ a • u = g₂ m at hm
    change x ^ b • v = g₂ n at hn
    have e : g (x ^ b • m) = g (x ^ a • n) := by
      rw [map_smul, map_smul, ← hh₂, ← hh₂, ← hm, ← hn, map_smul, map_smul, h, smul_comm]
    obtain ⟨⟨_, c, rfl⟩, hc⟩ := exists_of_eq (S := Submonoid.powers (f * x)) e
    change (f * x) ^ c • x ^ b • m = (f * x) ^ c • x ^ a • n at hc
    have e' := congrArg g₂ hc
    simp only [map_smul, ← hm, ← hn, smul_smul] at e'
    refine ⟨⟨f ^ c, c, rfl⟩, IsLocalizedModule.smul_injective (S := Submonoid.powers x) g₂
      ⟨x ^ (c + b + a), c + b + a, rfl⟩ ?_⟩
    change x ^ (c + b + a) • f ^ c • u = x ^ (c + b + a) • f ^ c • v
    rw [smul_smul, smul_smul]
    convert e' using 2 <;> ring

variable (h₁ : M₁ →ₗ[A] M₁₂) (hh₁ : ∀ m, h₁ (g₁ m) = g m) (δ : M₂ →ₗ[A] L) (δ' : M₁₂ →ₗ[A] L')
  (ρ : L →ₗ[A] L') (hδ : Function.Surjective δ) (hδg : LinearMap.ker δ = LinearMap.range g₂)
  (hδ' : Function.Surjective δ') (hδh : LinearMap.ker δ' = LinearMap.range h₁)
  (hρ : ∀ z, ρ (δ z) = δ' (h₂ z))

include f x g₁ g₂ g h₂ hh₂ hh₁ hδ hδg hδ' hδh hρ in
/-- The map of cokernels is the localisation at `f`. -/
theorem isLocalizedModule_cokernel : IsLocalizedModule (Submonoid.powers f) ρ := by
  have hf := isLocalizedModule_powers_of_comp (f := f) (x := x) g₂ g h₂ hh₂
  have hz : ∀ z, δ z = 0 ↔ ∃ m, g₂ m = z := fun z => by rw [← LinearMap.mem_ker, hδg]; rfl
  have hz' : ∀ z, δ' z = 0 ↔ ∃ m, h₁ m = z := fun z => by rw [← LinearMap.mem_ker, hδh]; rfl
  constructor
  · rintro ⟨_, a, rfl⟩
    refine (Module.End.isUnit_iff _).2
      ⟨(injective_iff_map_eq_zero _).2 fun l hl => ?_, fun l => ?_⟩
    · change f ^ a • l = 0 at hl
      obtain ⟨z, rfl⟩ := hδ' l
      obtain ⟨m, hm⟩ := (hz' _).1 ((map_smul δ' (f ^ a) z).trans hl)
      obtain ⟨m', hm'⟩ := ((Module.End.isUnit_iff _).1
        (map_units g₁ (⟨f ^ a, a, rfl⟩ : Submonoid.powers f))).2 m
      change f ^ a • m' = m at hm'
      refine (hz' _).2 ⟨m', IsLocalizedModule.smul_injective (S := Submonoid.powers f) h₂
        ⟨f ^ a, a, rfl⟩ ?_⟩
      change f ^ a • h₁ m' = f ^ a • z
      rw [← map_smul, hm', hm]
    · obtain ⟨z, rfl⟩ := hδ' l
      obtain ⟨w, hw⟩ := ((Module.End.isUnit_iff _).1
        (map_units h₂ (⟨f ^ a, a, rfl⟩ : Submonoid.powers f))).2 z
      exact ⟨δ' w, (map_smul δ' (f ^ a) w).symm.trans (congrArg δ' hw)⟩
  · intro l
    obtain ⟨z, rfl⟩ := hδ' l
    obtain ⟨⟨w, s⟩, hw⟩ := surj (Submonoid.powers f) h₂ z
    refine ⟨⟨δ w, s⟩, ?_⟩
    simp only [Submonoid.smul_def] at hw ⊢
    rw [← map_smul, hw, hρ]
  · intro l l' h
    obtain ⟨z, hz₀⟩ := hδ (l - l')
    obtain ⟨m₁, hm₁⟩ := (hz' (h₂ z)).1 (by rw [← hρ, hz₀, map_sub, h, sub_self])
    obtain ⟨⟨m, ⟨_, a, rfl⟩⟩, hm⟩ := surj (Submonoid.powers f) g₁ m₁
    change f ^ a • m₁ = g₁ m at hm
    have e : h₂ (f ^ a • z) = h₂ (g₂ m) := by rw [map_smul, hh₂, ← hh₁, ← hm₁, ← hm, map_smul]
    obtain ⟨⟨_, b, rfl⟩, hb⟩ := exists_of_eq (S := Submonoid.powers f) e
    change f ^ b • f ^ a • z = f ^ b • g₂ m at hb
    refine ⟨⟨f ^ (b + a), b + a, rfl⟩, sub_eq_zero.1 ?_⟩
    change f ^ (b + a) • l - f ^ (b + a) • l' = 0
    rw [← smul_sub, ← hz₀, ← map_smul, hz, pow_add, mul_smul, hb]
    exact ⟨f ^ b • m, map_smul g₂ _ _⟩

end Semipurity
