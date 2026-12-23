/-
The shifted filtration of a deformed filtered complex and the acyclicity of its graded pieces.
-/
import Mathlib.Algebra.Module.Submodule.Map
import Mathlib.Algebra.Module.LinearMap.End
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# The shifted filtration of a twisted cube

Let `C` carry a differential `d₀` that keeps a decreasing filtration `H` (the height of a cube of
resolutions), and a first order deformation `d₁` that keeps it and satisfies
`d₀ d₁ + d₁ d₀ = w u ^ 2` for scalars `w`, `u`, with `u` regular modulo every step.  The shifted
filtration has as step `n` the elements of `H n` that `d₀` sends into `H (n + 1)`; for it `d₀`
raises the step by one and `d₁` lowers it by one.

If the first page of `(C, d₀, H)`, doubled by the matrix `[[d, u], [c u, -d]]` with `c + s w = 0`,
is acyclic, then so are the pieces of the shifted filtration modulo `u` under `d₀ + s d₁`.

## Main declarations

* `FloerLinks.Detection.decStep`: the shifted filtration.
* `FloerLinks.Detection.IsDoubledPageAcyclic`: the hypothesis on the first page.
* `FloerLinks.Detection.exists_decStep_primitive`: acyclicity of the pieces modulo `u`.
-/

namespace FloerLinks.Detection

variable {R C : Type*} [CommRing R] [AddCommGroup C] [Module R C]
  (H : ℤ → Submodule R C) (d₀ d₁ : C →ₗ[R] C) (u w s c : R)

/-- The step `n` of the shifted filtration: the elements of `H n` sent by `d₀` into `H (n + 1)`. -/
def decStep (n : ℤ) : Submodule R C :=
  H n ⊓ (H (n + 1)).comap d₀

/-- The cycles and higher terms that vanish on the first page in height `n`. -/
def pageKernel (n : ℤ) : Submodule R C :=
  H (n + 1) ⊔ (H n).map d₀

/-- The doubled first page `[[d, u], [c u, -d]]` is acyclic, said on representatives. -/
def IsDoubledPageAcyclic : Prop :=
  ∀ x y : ℤ → C, (∀ n, x n ∈ decStep H d₀ n) → (∀ n, y n ∈ decStep H d₀ n) →
    (∀ n, d₀ (x (n - 1)) + u • y n ∈ pageKernel H d₀ n) →
    (∀ n, c • u • x n - d₀ (y (n - 1)) ∈ pageKernel H d₀ n) →
      ∃ a b : ℤ → C, (∀ n, a n ∈ decStep H d₀ n) ∧ (∀ n, b n ∈ decStep H d₀ n) ∧
        (∀ n, x n - (d₀ (a (n - 1)) + u • b n) ∈ pageKernel H d₀ n) ∧
        ∀ n, y n - (c • u • a n - d₀ (b (n - 1))) ∈ pageKernel H d₀ n

variable {H d₀ d₁ u}

/-- A step of the shifted filtration lies in the step of the same index. -/
theorem decStep_le (n : ℤ) : decStep H d₀ n ≤ H n :=
  inf_le_left

variable (hanti : ∀ n, H (n + 1) ≤ H n) (h₀ : ∀ n, H n ≤ (H n).comap d₀)

include hanti h₀ in
/-- The next step lies in the shifted step. -/
theorem le_decStep (n : ℤ) : H (n + 1) ≤ decStep H d₀ n :=
  le_inf (hanti n) (h₀ (n + 1))

include hanti h₀ in
/-- The shifted filtration decreases. -/
theorem decStep_succ_le (n : ℤ) : decStep H d₀ (n + 1) ≤ decStep H d₀ n :=
  (decStep_le _).trans (le_decStep hanti h₀ n)

variable (hsq : ∀ x, d₀ (d₀ x) = 0)

include hsq in
/-- The differential raises the shifted step by one. -/
theorem apply_mem_decStep {n : ℤ} {x : C} (hx : x ∈ decStep H d₀ n) :
    d₀ x ∈ decStep H d₀ (n + 1) :=
  ⟨hx.2, by simp [hsq]⟩

variable (h₁ : ∀ n, H n ≤ (H n).comap d₁)

include hanti h₀ h₁ in
/-- The deformation lowers the shifted step by one at most. -/
theorem deform_mem_decStep {n : ℤ} {x : C} (hx : x ∈ decStep H d₀ (n + 1)) :
    d₁ x ∈ decStep H d₀ n :=
  le_decStep hanti h₀ n (h₁ _ (decStep_le _ hx))

variable (hreg : ∀ n x, u • x ∈ H n → x ∈ H n)

include hreg in
/-- The shifted steps are saturated for `u`. -/
theorem mem_decStep_of_smul_mem {n : ℤ} {x : C} (hx : u • x ∈ decStep H d₀ n) :
    x ∈ decStep H d₀ n :=
  ⟨hreg n x hx.1, hreg (n + 1) _ (by simpa using hx.2)⟩

variable {w s c}

include hanti h₀ hsq h₁ hreg in
/-- **The pieces of the shifted filtration modulo `u` are acyclic** when the doubled first page
is. -/
theorem exists_decStep_primitive (hw : ∀ x, d₀ (d₁ x) + d₁ (d₀ x) = w • u • u • x)
    (hc : c + s * w = 0) (hpage : IsDoubledPageAcyclic H d₀ u c) {v : ℤ → C}
    (hv : ∀ n, v n ∈ decStep H d₀ n)
    (hcyc : ∀ n, ∃ y ∈ decStep H d₀ n,
      d₀ (v (n - 1)) + s • d₁ (v (n + 1)) + u • y ∈ decStep H d₀ (n + 1)) :
    ∃ a : ℤ → C, (∀ n, a n ∈ decStep H d₀ n) ∧
      ∀ n, ∃ b ∈ decStep H d₀ n,
        v n - (d₀ (a (n - 1)) + s • d₁ (a (n + 1)) + u • b) ∈ decStep H d₀ (n + 1) := by
  choose y hy hvy using hcyc
  have step₀ : ∀ {z : ℤ → C} (_ : ∀ n, z n ∈ decStep H d₀ n) (n : ℤ),
      d₀ (z (n - 1)) ∈ decStep H d₀ n := fun {z} hz n => by
    simpa using apply_mem_decStep hsq (hz (n - 1))
  have low : ∀ {z : ℤ → C} (_ : ∀ n, z n ∈ decStep H d₀ n) (n : ℤ),
      d₁ (z (n + 1)) ∈ H (n + 1) := fun {z} hz n => h₁ _ (decStep_le _ (hz (n + 1)))
  have kerTerm : ∀ n x, x ∈ decStep H d₀ (n + 1) → x ∈ pageKernel H d₀ n := fun n x hx =>
    Submodule.mem_sup_left (decStep_le _ hx)
  -- the cycle of the doubled page
  have hdy : ∀ n, c • u • v n - (d₀ (y (n - 1)) + s • d₁ (y (n + 1))) ∈
      decStep H d₀ (n + 1) := by
    intro n
    refine mem_decStep_of_smul_mem hreg ?_
    have e₀ := apply_mem_decStep hsq (hvy (n - 1))
    have e₁ := deform_mem_decStep hanti h₀ h₁ (hvy (n + 1))
    have e₂ : d₁ (d₁ (v (n + 2))) ∈ decStep H d₀ (n + 1) :=
      le_decStep hanti h₀ _ (h₁ _ (h₁ _ (decStep_le _ (by simpa [add_assoc] using hv (n + 2)))))
    have hsum := Submodule.sub_mem _ (Submodule.smul_mem _ (s * s) e₂)
      (Submodule.add_mem _ (by simpa using e₀) (Submodule.smul_mem _ s e₁))
    have key : s • (d₀ (d₁ (v n)) + d₁ (d₀ (v n))) = (s * w) • u • u • v n := by
      rw [hw, smul_smul]
    convert hsum using 1
    simp only [map_add, map_smul, hsq, zero_add,
      show n + 1 - 1 = n by ring, show n + 1 + 1 = n + 2 by ring]
    rw [show c = -(s * w) by linear_combination hc, neg_smul]
    linear_combination (norm := module) key
  obtain ⟨a, b, ha, hb, hr₁, hr₂⟩ := hpage v y hv hy
    (fun n => by
      have := Submodule.sub_mem _ (kerTerm n _ (hvy n))
        (Submodule.smul_mem _ s (Submodule.mem_sup_left (low hv n)))
      convert this using 1
      module)
    (fun n => by
      have := Submodule.add_mem _ (kerTerm n _ (hdy n))
        (Submodule.smul_mem _ s (Submodule.mem_sup_left (low hy n)))
      convert this using 1
      module)
  -- the remainder is a boundary modulo `u`
  have hker : ∀ n, v n - (d₀ (a (n - 1)) + s • d₁ (a (n + 1)) + u • b n) ∈ pageKernel H d₀ n :=
    fun n => by
      have := Submodule.sub_mem _ (hr₁ n)
        (Submodule.smul_mem _ s (Submodule.mem_sup_left (low ha n)))
      convert this using 1
      module
  have split : ∀ n, ∃ f ∈ H n,
      v n - (d₀ (a (n - 1)) + s • d₁ (a (n + 1)) + u • b n) - d₀ f ∈ H (n + 1) := fun n => by
    obtain ⟨e, he, _, ⟨f, hf, rfl⟩, hef⟩ := Submodule.mem_sup.1 (hker n)
    exact ⟨f, hf, by rwa [← hef, add_sub_cancel_right]⟩
  choose f hf hrem using split
  have hf' : ∀ n, f (n + 1) ∈ decStep H d₀ n := fun n => le_decStep hanti h₀ n (hf (n + 1))
  let a' : ℤ → C := fun n => a n + f (n + 1)
  have ha' : ∀ n, a' n ∈ decStep H d₀ n := fun n => Submodule.add_mem _ (ha n) (hf' n)
  let p : ℤ → C := fun n => v n - (d₀ (a' (n - 1)) + s • d₁ (a' (n + 1)) + u • b n)
  have hp : ∀ n, p n ∈ H (n + 1) := fun n => by
    have := Submodule.sub_mem _ (hrem n) (Submodule.smul_mem _ s (low hf' n))
    convert this using 1
    simp only [p, a', map_add, show n - 1 + 1 = n by ring]
    module
  -- differentiate the remainder
  have hq : ∀ n, ∃ g ∈ H n, p (n - 1) - u • g ∈ decStep H d₀ n := by
    intro n
    obtain ⟨k, hk, hk'⟩ : ∃ k ∈ pageKernel H d₀ n, d₀ (p (n - 1)) - u • k ∈ H (n + 1) := by
      refine ⟨-y n + (c • u • a' n - d₀ (b (n - 1))), ?_, ?_⟩
      · have h' : c • u • f (n + 1) ∈ pageKernel H d₀ n :=
          Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.mem_sup_left (hf (n + 1))))
        have := Submodule.sub_mem _ h' (hr₂ n)
        convert this using 1
        simp only [a']
        module
      · have e₁ : d₁ (d₀ (a' n)) - w • u • u • a' n + d₀ (d₁ (a' n)) = 0 := by
          rw [sub_add_eq_add_sub, add_comm, hw, sub_self]
        have e₂ : d₁ (d₀ (a' n)) ∈ H (n + 1) := h₁ _ (ha' n).2
        have e₃ : d₀ (v (n - 1)) + u • y n ∈ H (n + 1) := by
          have := Submodule.sub_mem _ (decStep_le _ (hvy n))
            (Submodule.smul_mem _ s (low hv n))
          convert this using 1
          module
        have := Submodule.add_mem _ e₃ (Submodule.smul_mem _ s e₂)
        convert this using 1
        simp only [p, map_sub, map_add, map_smul, hsq, zero_add, show n - 1 + 1 = n by ring]
        rw [show c = -(s * w) by linear_combination hc, neg_smul]
        linear_combination (norm := module) -s • e₁
    obtain ⟨e, he, _, ⟨g, hg, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hk
    refine ⟨g, hg, Submodule.sub_mem _ (by simpa using hp (n - 1))
      (Submodule.smul_mem _ _ hg), ?_⟩
    have := Submodule.add_mem _ hk' (Submodule.smul_mem _ u he)
    show d₀ (p (n - 1) - u • g) ∈ H (n + 1)
    convert this using 1
    simp only [map_sub, map_smul]
    module
  choose g hg hpg using hq
  refine ⟨a', ha', fun n => ⟨b n + g (n + 1),
    Submodule.add_mem _ (hb n) (le_decStep hanti h₀ n (hg (n + 1))), ?_⟩⟩
  have := hpg (n + 1)
  rw [show n + 1 - 1 = n by ring] at this
  convert this using 1
  simp only [p]
  module

end FloerLinks.Detection
