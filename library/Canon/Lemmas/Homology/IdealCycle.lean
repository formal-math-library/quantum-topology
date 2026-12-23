/-
Cycles of tetrahedra with vertices at infinity.
-/
import Canon.Lemmas.Homology.InvariantPrimitive

/-!
# Cycles of tetrahedra with vertices at infinity

A group acts freely on a space `H` and on its points at infinity `B`. Tetrahedra with vertices in
`B` and a point of `H` on each edge are glued in pairs of triangles by the group. The signed sum of
an invariant cocycle `V` of `B` over them is zero if `V`, read in `H` through an equivariant map
`H → B`, is up to sign the coboundary of an invariant function of triples of `H`, where each point
at infinity either has its own set of points in `H`, on which the function vanishes, or has an
infinite cyclic or trivial stabiliser.

## Main results

* `EquivariantChain.sum_ideal_eq_zero`.
-/

namespace EquivariantChain

variable {G H B A : Type*} [Group G] [MulAction G H] [MulAction G B] [AddCommGroup A]

/-- The part of a tetrahedron at one of its triangles, with vertices `x` and points `y` on its
edges: a function of the triangle alone. -/
def triangleValue (α : H → H → H → A) (V : B → B → B → B → A) (θ : H → B) (w : H → H → B → A)
    (x : Fin 3 → B) (y₀₁ y₀₂ y₁₂ : H) : A :=
  α y₀₁ y₀₂ y₁₂ - w y₀₁ y₀₂ (x 0) + w y₀₁ y₁₂ (x 1) - w y₀₂ y₁₂ (x 2) +
    (V (θ y₀₁) (x 0) (x 1) (x 2) - V (θ y₀₁) (θ y₀₁) (θ y₀₂) (x 0) +
      V (θ y₀₁) (θ y₀₁) (θ y₁₂) (x 1) - V (θ y₀₁) (θ y₀₂) (θ y₁₂) (x 2) +
      V (θ y₀₁) (θ y₀₁) (θ y₀₂) (θ y₁₂) - V (θ y₀₁) (θ y₁₂) (x 1) (x 2) +
      V (θ y₀₁) (θ y₀₂) (x 0) (x 2) - V (θ y₀₁) (θ y₀₁) (x 0) (x 1))

/-- **A tetrahedron is the signed sum of its triangles.** -/
theorem ideal_eq_sum {α : H → H → H → A} {V : B → B → B → B → A} {θ : H → B} {w : H → H → B → A}
    (hV : ∀ x₀ x₁ x₂ x₃ x₄, V x₁ x₂ x₃ x₄ - V x₀ x₂ x₃ x₄ + V x₀ x₁ x₃ x₄ - V x₀ x₁ x₂ x₄ +
      V x₀ x₁ x₂ x₃ = 0)
    (hα : ∀ a b c d, α b c d - α a c d + α a b d - α a b c + V (θ a) (θ b) (θ c) (θ d) = 0)
    (hw : ∀ a b c x, α a b c - V (θ a) (θ b) (θ c) x = w b c x - w a c x + w a b x)
    (a : Fin 4 → B) (m : Fin 4 → Fin 4 → H) :
    V (a 0) (a 1) (a 2) (a 3) = ∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) •
      triangleValue α V θ w (a ∘ i.succAbove) (m (i.succAbove 0) (i.succAbove 1))
        (m (i.succAbove 0) (i.succAbove 2)) (m (i.succAbove 1) (i.succAbove 2)) := by
  obtain ⟨v, hv⟩ : ∃ v : B → B → B → A, ∀ x₀ x₁ x₂ x₃,
      V x₀ x₁ x₂ x₃ = v x₁ x₂ x₃ - v x₀ x₂ x₃ + v x₀ x₁ x₃ - v x₀ x₁ x₂ :=
    ⟨V (a 0), fun x₀ x₁ x₂ x₃ => by linear_combination (norm := abel) hV (a 0) x₀ x₁ x₂ x₃⟩
  obtain ⟨κ, hκ⟩ : ∃ κ : H → H → A, ∀ a b c,
      α a b c = κ b c - κ a c + κ a b - v (θ a) (θ b) (θ c) :=
    ⟨fun b c => α (m 0 0) b c + v (θ (m 0 0)) (θ b) (θ c), fun a b c => by
      have := hα (m 0 0) a b c
      rw [hv] at this
      beta_reduce
      linear_combination (norm := abel) this⟩
  have h₀ := hw (m 0 1) (m 0 2) (m 0 3) (a 0)
  have h₁ := hw (m 0 1) (m 1 2) (m 1 3) (a 1)
  have h₂ := hw (m 0 2) (m 1 2) (m 2 3) (a 2)
  have h₃ := hw (m 0 3) (m 1 3) (m 2 3) (a 3)
  simp only [hv, hκ] at h₀ h₁ h₂ h₃
  have e₀ : ∀ j : Fin 3, (0 : Fin 4).succAbove j = ![1, 2, 3] j := by decide
  have e₁ : ∀ j : Fin 3, (1 : Fin 4).succAbove j = ![0, 2, 3] j := by decide
  have e₂ : ∀ j : Fin 3, (2 : Fin 4).succAbove j = ![0, 1, 3] j := by decide
  have e₃ : ∀ j : Fin 3, (3 : Fin 4).succAbove j = ![0, 1, 2] j := by decide
  simp only [Fin.sum_univ_four, triangleValue, Function.comp_apply, e₀, e₁, e₂, e₃, hv, hκ,
    Matrix.cons_val]
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, one_smul, neg_smul, neg_one_sq,
    show ((3 : Fin 4) : ℕ) = 3 from rfl, show (-1 : ℤ) ^ 3 = -1 by norm_num]
  linear_combination (norm := abel) h₀ - h₁ + h₂ - h₃

/-- **Invariant cocycles on cycles of tetrahedra with vertices at infinity.** -/
theorem sum_ideal_eq_zero [Nonempty H] (hfree : ∀ (g : G) (e : H), g • e = e → g = 1)
    (ball : B → Set H) (hball : ∀ (g : G) x e, e ∈ ball x → g • e ∈ ball (g • x))
    (hstab : ∀ x : B, (ball x).Nonempty ∨ ∃ γ : G, γ • x = x ∧ (γ = 1 ∨ ¬ IsOfFinOrder γ) ∧
      ∀ g : G, g • x = x → g ∈ Subgroup.zpowers γ)
    {α : H → H → H → A} (hα : ∀ (g : G) a b c, α (g • a) (g • b) (g • c) = α a b c)
    (hα₀ : ∀ a b c x, a ∈ ball x → b ∈ ball x → c ∈ ball x → α a b c = 0)
    {V : B → B → B → B → A}
    (hV : ∀ (g : G) a b c d, V (g • a) (g • b) (g • c) (g • d) = V a b c d)
    (hV₀ : ∀ x, V x x x x = 0)
    (hVδ : ∀ x₀ x₁ x₂ x₃ x₄, V x₁ x₂ x₃ x₄ - V x₀ x₂ x₃ x₄ + V x₀ x₁ x₃ x₄ - V x₀ x₁ x₂ x₄ +
      V x₀ x₁ x₂ x₃ = 0)
    {θ : H → B} (hθ : ∀ (g : G) y, θ (g • y) = g • θ y) (hθ₀ : ∀ x, ∀ y ∈ ball x, θ y = x)
    (hαV : ∀ a b c d, α b c d - α a c d + α a b d - α a b c + V (θ a) (θ b) (θ c) (θ d) = 0)
    {ι : Type*} [Fintype ι] (ε : ι → ℤ) (pair : ι × Fin 4 → ι × Fin 4)
    (hpair : Function.Involutive pair)
    (hsign : ∀ f, ε (pair f).1 * (-1) ^ ((pair f).2 : ℕ) = -(ε f.1 * (-1) ^ (f.2 : ℕ)))
    (a : ι → Fin 4 → B) (m : ι → Fin 4 → Fin 4 → H)
    (hglue : ∀ f, ∃ g : G,
      (∀ j, g • a f.1 (f.2.succAbove j) = a (pair f).1 ((pair f).2.succAbove j)) ∧
      ∀ j k, j < k → g • m f.1 (f.2.succAbove j) (f.2.succAbove k) =
        m (pair f).1 ((pair f).2.succAbove j) ((pair f).2.succAbove k)) :
    ∑ t, ε t • V (a t 0) (a t 1) (a t 2) (a t 3) = 0 := by
  obtain ⟨w, hw, hw'⟩ := exists_invariant_primitive hfree ball hball hstab
    (fun a b c x => α a b c - V (θ a) (θ b) (θ c) x)
    (fun g a b c x => by rw [hα, hθ, hθ, hθ, hV])
    (fun a b c d x => by linear_combination (norm := abel) hαV a b c d - hVδ (θ a) (θ b) (θ c) (θ d) x)
    (fun a b c x ha hb hc => by
      rw [hα₀ a b c x ha hb hc, hθ₀ x a ha, hθ₀ x b hb, hθ₀ x c hc, hV₀, sub_zero])
  have key := fun t => ideal_eq_sum hVδ hαV hw' (a t) (m t)
  simp only [key, Finset.smul_sum, smul_smul]
  rw [← Fintype.sum_prod_type' (f := fun t (i : Fin 4) => (ε t * (-1) ^ (i : ℕ)) •
    triangleValue α V θ w (a t ∘ i.succAbove) (m t (i.succAbove 0) (i.succAbove 1))
        (m t (i.succAbove 0) (i.succAbove 2)) (m t (i.succAbove 1) (i.succAbove 2)))]
  refine Finset.sum_involution (fun f _ => pair f) (fun f _ => ?_) (fun f _ hne he => hne ?_)
    (fun _ _ => Finset.mem_univ _) fun f _ => hpair f
  · obtain ⟨g, hga, hgm⟩ := hglue f
    rw [hsign f, ← hgm 0 1 (by decide), ← hgm 0 2 (by decide), ← hgm 1 2 (by decide),
      show a (pair f).1 ∘ (pair f).2.succAbove = fun j => g • (a f.1 ∘ f.2.succAbove) j from
        funext fun j => (hga j).symm]
    simp only [triangleValue, hα, hθ, hV, hw, neg_smul, add_neg_cancel]
  · have := hsign f
    rw [he] at this
    rw [show ε f.1 * (-1) ^ (f.2 : ℕ) = 0 by omega, zero_smul]

end EquivariantChain
