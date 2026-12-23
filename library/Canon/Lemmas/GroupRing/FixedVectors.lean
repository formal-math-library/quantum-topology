/-
Representations with prescribed fixed vectors.
-/
import Mathlib.RepresentationTheory.Basic

/-!
# Representations with prescribed fixed vectors

* `Representation.exists_injective_fixed`: for commuting elements `m` and `l` of a group such that
  no power of `m` is a nonzero power of `l`, every automorphism of a module is the action of `l` on
  vectors fixed by `m`, in some representation.
-/

namespace Representation

variable {k G W : Type*} [CommRing k] [Group G] [AddCommGroup W] [Module k W]

/-- Let `m` and `l` be commuting elements of a group, and let no power of `m` be a nonzero power of
`l`.  Every module with an automorphism `t` lies in some representation, in such a way that `m`
fixes it and `l` acts on it by `t`. -/
theorem exists_injective_fixed {m l : G} (hml : Commute m l)
    (hinj : ∀ a b : ℤ, m ^ a * l ^ b = 1 → b = 0) (t : W ≃ₗ[k] W) :
    ∃ (V : Submodule k (G → W)) (ρ : Representation k G V) (f : W →ₗ[k] V), Function.Injective f ∧
      (∀ w, ρ m (f w) = f w) ∧ ∀ w, ρ l (f w) = f (t w) := by
  classical
  -- functions that are equivariant for the left translations by `m` and by `l`
  let V : Submodule k (G → W) :=
    { carrier := {h | (∀ g, h (m * g) = h g) ∧ ∀ g, h (l * g) = t (h g)}
      add_mem' := fun ha hb => ⟨fun g => by simp [ha.1, hb.1], fun g => by simp [ha.2, hb.2]⟩
      zero_mem' := by simp
      smul_mem' := fun c _ ha => ⟨fun g => by simp [ha.1], fun g => by simp [ha.2]⟩ }
  let ρ : Representation k G V :=
    { toFun := fun x =>
        { toFun := fun h => ⟨fun g => h.1 (g * x),
            fun g => by simpa [mul_assoc] using h.2.1 (g * x),
            fun g => by simpa [mul_assoc] using h.2.2 (g * x)⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp [mul_assoc] }
  have hmul (a b a' b' : ℤ) : m ^ a * l ^ b * (m ^ a' * l ^ b') = m ^ (a + a') * l ^ (b + b') := by
    rw [zpow_add, zpow_add, mul_assoc, ← mul_assoc (l ^ b), ((hml.zpow_zpow a' b).eq).symm]
    simp only [mul_assoc]
  have hinv (a b : ℤ) : m ^ (-a) * l ^ (-b) * (m ^ a * l ^ b) = 1 := by rw [hmul]; simp
  have hinv' (a b : ℤ) : m ^ a * l ^ b * (m ^ (-a) * l ^ (-b)) = 1 := by rw [hmul]; simp
  have huniq {a b a' b' : ℤ} (h : m ^ a * l ^ b = m ^ a' * l ^ b') : b = b' := by
    have := hinj (a + -a') (b + -b') (by rw [← hmul, h, hinv'])
    omega
  -- the function that is `w` at the neutral element and vanishes off the subgroup
  let F (w : W) (g : G) : W :=
    if H : ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g then (t ^ H.choose.2) w else 0
  have hF (w : W) (a b : ℤ) : F w (m ^ a * l ^ b) = (t ^ b) w := by
    have H : ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = m ^ a * l ^ b := ⟨(a, b), rfl⟩
    simp only [F, dif_pos H, huniq H.choose_spec]
  have hF0 (w : W) (g : G) (H : ¬ ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g) : F w g = 0 := dif_neg H
  have hleft (w : W) (a b : ℤ) (g : G) : F w (m ^ a * l ^ b * g) = (t ^ b) (F w g) := by
    by_cases H : ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g
    · obtain ⟨p, rfl⟩ := H
      rw [hmul, hF, hF, zpow_add, LinearEquiv.mul_apply]
    · have H' : ¬ ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = m ^ a * l ^ b * g := fun ⟨p, hp⟩ =>
        H ⟨(-a + p.1, -b + p.2), by rw [← hmul, hp, ← mul_assoc, hinv, one_mul]⟩
      rw [hF0 w g H, hF0 w _ H', map_zero]
  have hright (w : W) (a b : ℤ) (g : G) : F w (g * (m ^ a * l ^ b)) = F ((t ^ b) w) g := by
    by_cases H : ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g
    · obtain ⟨p, rfl⟩ := H
      rw [hmul, hF, hF, zpow_add, LinearEquiv.mul_apply]
    · have H' : ¬ ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g * (m ^ a * l ^ b) := fun ⟨p, hp⟩ =>
        H ⟨(p.1 + -a, p.2 + -b), by rw [← hmul, hp, mul_assoc, hinv', mul_one]⟩
      rw [hF0 _ g H, hF0 w _ H']
  let f : W →ₗ[k] V :=
    { toFun := fun w => ⟨F w, fun g => by simpa using hleft w 1 0 g, fun g => by
        simpa using hleft w 0 1 g⟩
      map_add' := fun w w' => Subtype.ext <| funext fun g => by
        by_cases H : ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g
        · obtain ⟨p, rfl⟩ := H
          simp [hF]
        · simp [hF0 _ g H]
      map_smul' := fun c w => Subtype.ext <| funext fun g => by
        by_cases H : ∃ p : ℤ × ℤ, m ^ p.1 * l ^ p.2 = g
        · obtain ⟨p, rfl⟩ := H
          simp [hF]
        · simp [hF0 _ g H] }
  refine ⟨V, ρ, f, fun w w' h => ?_, fun w => Subtype.ext <| funext fun g => ?_, fun w =>
    Subtype.ext <| funext fun g => ?_⟩
  · have h1 : F w (m ^ (0 : ℤ) * l ^ (0 : ℤ)) = F w' (m ^ (0 : ℤ) * l ^ (0 : ℤ)) :=
      congrFun (congrArg Subtype.val h) _
    rwa [hF, hF, zpow_zero] at h1
  · have := hright w 1 0 g
    rwa [zpow_one, zpow_zero, mul_one] at this
  · have := hright w 0 1 g
    rwa [zpow_one, zpow_zero, zpow_one, one_mul] at this

end Representation
