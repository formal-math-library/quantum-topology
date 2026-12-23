/-
A surgery triangle makes a complex of three differential groups exact.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Total
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Surgery triangles of differential groups

Let differential groups `A₅, …, A₀` be given with maps `f` that lower the index by one and maps `j`
that lower it by two.  Let `f` anticommute with the differentials, let `f f` be zero up to the
homotopy `j`, and let the three maps `f j + j f`, which lower the index by three, give isomorphisms
of the homologies.  Then the sum of `A₂`, `A₁` and `A₀` with the sum of the differentials, `f` and
`j` has no homology.

Usually `A₅`, `A₄` and `A₃` are `A₂`, `A₁` and `A₀` once more, perhaps with other signs.

## Main definition

* `FurtherProofs.SingularCube.IsHomologyIso d d' ψ`: the map `ψ` gives an isomorphism of the
  homologies of `d` and `d'`.

## Main results

* `FurtherProofs.SingularCube.exists_total_eq`: the kernel is the image.
* `FurtherProofs.SingularCube.isExactOn_triple`: the same for three places of a complex.
-/

open Finset

namespace FurtherProofs.SingularCube

section IsHomologyIso

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- The map `ψ` gives an isomorphism from the homology of `d` to that of `d'`. -/
def IsHomologyIso (d : A →+ A) (d' : B →+ B) (ψ : A →+ B) : Prop :=
  (∀ a b, d a = 0 → d' b = ψ a → ∃ a', d a' = a) ∧
    ∀ b, d' b = 0 → ∃ a b', d a = 0 ∧ ψ a + d' b' = b

/-- The mapping cone of an isomorphism of the homologies is exact. -/
theorem IsHomologyIso.exists_eq {d : A →+ A} {d' : B →+ B} {ψ : A →+ B}
    (h : IsHomologyIso d d' ψ) (hψ : ∀ a, d' (ψ a) = ψ (d a)) {a : A} {b : B} (ha : d a = 0)
    (hb : ψ a + d' b = 0) : ∃ a' b', a + d a' = 0 ∧ ψ a' + d' b' = b := by
  obtain ⟨a₁, rfl⟩ := h.1 a (-b) ha (by rw [map_neg]; exact neg_eq_of_add_eq_zero_left hb)
  obtain ⟨a₂, b', h₁, h₂⟩ := h.2 (b + ψ a₁) (by rw [map_add, hψ, add_comm, hb])
  exact ⟨a₂ - a₁, b', by rw [map_sub, h₁, zero_sub, add_neg_cancel], by
    rw [map_sub, sub_add_eq_add_sub, h₂, add_sub_cancel_right]⟩

end IsHomologyIso

/-- **A surgery triangle is exact**: the sum of three of the groups has no homology. -/
theorem exists_total_eq {A₀ A₁ A₂ A₃ A₄ A₅ : Type*} [AddCommGroup A₀] [AddCommGroup A₁]
    [AddCommGroup A₂] [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    {d₀ : A₀ →+ A₀} {d₁ : A₁ →+ A₁} {d₂ : A₂ →+ A₂} {d₃ : A₃ →+ A₃} {d₄ : A₄ →+ A₄} {d₅ : A₅ →+ A₅}
    {f₀ : A₁ →+ A₀} {f₁ : A₂ →+ A₁} {f₂ : A₃ →+ A₂} {f₃ : A₄ →+ A₃} {f₄ : A₅ →+ A₄}
    {j₀ : A₂ →+ A₀} {j₁ : A₃ →+ A₁} {j₂ : A₄ →+ A₂} {j₃ : A₅ →+ A₃}
    (hf₀ : ∀ x, d₀ (f₀ x) + f₀ (d₁ x) = 0) (hf₁ : ∀ x, d₁ (f₁ x) + f₁ (d₂ x) = 0)
    (hf₂ : ∀ x, d₂ (f₂ x) + f₂ (d₃ x) = 0) (hf₃ : ∀ x, d₃ (f₃ x) + f₃ (d₄ x) = 0)
    (hf₄ : ∀ x, d₄ (f₄ x) + f₄ (d₅ x) = 0)
    (hj₀ : ∀ x, d₀ (j₀ x) + f₀ (f₁ x) + j₀ (d₂ x) = 0)
    (hj₁ : ∀ x, d₁ (j₁ x) + f₁ (f₂ x) + j₁ (d₃ x) = 0)
    (hj₂ : ∀ x, d₂ (j₂ x) + f₂ (f₃ x) + j₂ (d₄ x) = 0)
    (hj₃ : ∀ x, d₃ (j₃ x) + f₃ (f₄ x) + j₃ (d₅ x) = 0)
    (h₀ : IsHomologyIso d₃ d₀ (f₀.comp j₁ + j₀.comp f₂))
    (h₁ : IsHomologyIso d₄ d₁ (f₁.comp j₂ + j₁.comp f₃))
    (h₂ : IsHomologyIso d₅ d₂ (f₂.comp j₃ + j₂.comp f₄))
    {x₀ : A₀} {x₁ : A₁} {x₂ : A₂} (hx₂ : d₂ x₂ = 0) (hx₁ : f₁ x₂ + d₁ x₁ = 0)
    (hx₀ : j₀ x₂ + f₀ x₁ + d₀ x₀ = 0) :
    ∃ y₂ y₁ y₀, d₂ y₂ = x₂ ∧ f₁ y₂ + d₁ y₁ = x₁ ∧ j₀ y₂ + f₀ y₁ + d₀ y₀ = x₀ := by
  obtain ⟨c₅, b₂, hc₅, h₅⟩ := h₂.2 x₂ hx₂
  have e₄ := hf₄ c₅
  have e₃ := hj₃ c₅
  rw [hc₅, map_zero, add_zero] at e₃ e₄
  obtain ⟨c₄, b₁, hc₄, h₄⟩ := h₁.exists_eq (fun a => by
    have e := congrArg f₁ (hj₂ a)
    have e' := congrArg j₁ (hf₃ a)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, map_zero] at e e' ⊢
    linear_combination (norm := module) hf₁ (j₂ a) + hj₁ (f₃ a) - e - e') (a := f₄ c₅)
      (b := x₁ - f₁ b₂ - j₁ (j₃ c₅)) e₄ (by
    have e := congrArg f₁ h₅
    have e' := congrArg j₁ e₃
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, map_sub,
      map_zero] at e e' ⊢
    linear_combination (norm := module) hx₁ + e - hf₁ b₂ - hj₁ (j₃ c₅) + e')
  obtain ⟨c₃, b₀, hc₃, h₃⟩ := h₀.exists_eq (fun a => by
    have e := congrArg f₀ (hj₁ a)
    have e' := congrArg j₀ (hf₂ a)
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, map_zero] at e e' ⊢
    linear_combination (norm := module) hf₀ (j₁ a) + hj₀ (f₂ a) - e - e') (a := j₃ c₅ + f₃ c₄)
      (b := x₀ - f₀ b₁ - j₀ b₂ - j₀ (j₂ c₄)) (by
    have e := congrArg f₃ hc₄
    simp only [map_add, map_zero] at e ⊢
    linear_combination (norm := module) e₃ + hf₃ c₄ - e) (by
    have g := congrArg f₀ h₄
    have g' := congrArg j₀ h₅
    have e := congrArg j₀ (hj₂ c₄)
    have e' := congrArg (j₀ ∘ j₂) hc₄
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, Function.comp_apply, map_add,
      map_sub, map_zero] at g g' e e' ⊢
    linear_combination (norm := module) hx₀ + g + g' - hf₀ b₁ - hj₀ b₂ - hj₀ (j₂ c₄) + e - e')
  refine ⟨f₂ c₃ + j₂ c₄ + b₂, j₁ c₃ + b₁, b₀, ?_, ?_, ?_⟩
  · have e := congrArg f₂ hc₃
    have e' := congrArg j₂ hc₄
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, map_zero] at h₅ e e' ⊢
    linear_combination (norm := module) h₅ + hf₂ c₃ + hj₂ c₄ - e - e'
  · have e := congrArg j₁ hc₃
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add, map_zero] at h₄ e ⊢
    linear_combination (norm := module) h₄ + hj₁ c₃ - e
  · simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, map_add] at h₃ ⊢
    linear_combination (norm := module) h₃

theorem sum_triple {V A : Type*} [DecidableEq V] [AddCommMonoid A] {a b c : V} (hab : a ≠ b)
    (hac : a ≠ c) (hbc : b ≠ c) (F : V → A) : ∑ v ∈ {a, b, c}, F v = F a + F b + F c := by
  rw [sum_insert (by simp [hab, hac]), sum_insert (by simp [hbc]), sum_singleton, add_assoc]

/-- **Three places of a complex** without homology: three more differential groups continue the
complex upwards such that the maps `f j + j f` give isomorphisms of the homologies. -/
theorem isExactOn_triple {V : Type*} [DecidableEq V] {M : V → Type*} [∀ v, AddCommGroup (M v)]
    {f : ∀ v w, M v →+ M w} {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hba : f b a = 0) (hca : f c a = 0) (hcb : f c b = 0) (h : IsComplexOn f {a, b, c})
    {A₃ A₄ A₅ : Type*} [AddCommGroup A₃] [AddCommGroup A₄] [AddCommGroup A₅]
    {d₃ : A₃ →+ A₃} {d₄ : A₄ →+ A₄} {d₅ : A₅ →+ A₅}
    {f₂ : A₃ →+ M a} {f₃ : A₄ →+ A₃} {f₄ : A₅ →+ A₄}
    {j₁ : A₃ →+ M b} {j₂ : A₄ →+ M a} {j₃ : A₅ →+ A₃}
    (hf₂ : ∀ x, f a a (f₂ x) + f₂ (d₃ x) = 0) (hf₃ : ∀ x, d₃ (f₃ x) + f₃ (d₄ x) = 0)
    (hf₄ : ∀ x, d₄ (f₄ x) + f₄ (d₅ x) = 0)
    (hj₁ : ∀ x, f b b (j₁ x) + f a b (f₂ x) + j₁ (d₃ x) = 0)
    (hj₂ : ∀ x, f a a (j₂ x) + f₂ (f₃ x) + j₂ (d₄ x) = 0)
    (hj₃ : ∀ x, d₃ (j₃ x) + f₃ (f₄ x) + j₃ (d₅ x) = 0)
    (h₀ : IsHomologyIso d₃ (f c c) ((f b c).comp j₁ + (f a c).comp f₂))
    (h₁ : IsHomologyIso d₄ (f b b) ((f a b).comp j₂ + j₁.comp f₃))
    (h₂ : IsHomologyIso d₅ (f a a) (f₂.comp j₃ + j₂.comp f₄)) : IsExactOn f {a, b, c} := by
  have ha : a ∈ ({a, b, c} : Finset V) := by simp
  have hb : b ∈ ({a, b, c} : Finset V) := by simp
  have hc : c ∈ ({a, b, c} : Finset V) := by simp
  have ht (x : ∀ v, M v) (w : V) : total f {a, b, c} x w =
      f a w (x a) + f b w (x b) + f c w (x c) := sum_triple hab hac hbc fun v => f v w (x v)
  have hq {v w : V} (hv : v ∈ ({a, b, c} : Finset V)) (hw : w ∈ ({a, b, c} : Finset V)) (x : M v) :
      f a w (f v a x) + f b w (f v b x) + f c w (f v c x) = 0 :=
    (sum_triple hab hac hbc fun u => f u w (f v u x)).symm.trans (h v hv w hw x)
  simp only [IsExactOn, ht]
  intro x hx
  have hxa := hx a ha
  have hxb := hx b hb
  have hxc := hx c hc
  have q₀ := hq hb hc
  have q₁ := hq ha hb
  have q₂ := hq ha hc
  simp only [hba, hca, hcb, AddMonoidHom.zero_apply, map_zero, add_zero,
    zero_add] at hxa hxb hxc q₀ q₁ q₂
  obtain ⟨y₂, y₁, y₀, h₂, h₁, h₀⟩ := exists_total_eq (fun x => (add_comm _ _).trans (q₀ x))
    (fun x => (add_comm _ _).trans (q₁ x)) hf₂ hf₃ hf₄ (j₀ := f a c)
    (fun x => by linear_combination (norm := module) q₂ x) hj₁ hj₂ hj₃
    h₀ h₁ h₂ hxa hxb hxc
  refine ⟨Function.update (Function.update (Function.update 0 c y₀) b y₁) a y₂, fun w hw => ?_⟩
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · simp [hba, hca, h₂]
  · simp [hcb, hab.symm, h₁]
  · simp [hac.symm, hbc.symm, hab.symm, h₀]

end FurtherProofs.SingularCube
