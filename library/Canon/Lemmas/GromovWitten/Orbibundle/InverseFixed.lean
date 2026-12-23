/-
Vectors of orbibundles that the unit circle fixes.
-/
import Canon.Lemmas.GromovWitten.Orbibundle.ProductEuler

/-!
# Fixed vectors

Only the zero vectors of an orbibundle are fixed by all scalars of absolute value one.

## Main results

* `GromovWitten.Orbibundle.mem_range_zero_of_scale`: for the action of the scalars.
* `GromovWitten.Orbibundle.mem_range_zero_of_inverseAction`: for the action by a scalar and its
  inverse.
-/

open Set Topology StableMappingClass.Moduli

noncomputable section

namespace GromovWitten.Orbibundle

variable {D v : ℕ} {B : Type} [TopologicalSpace B] {chart : B → OrbifoldChart D B} {w : Fin v → ℕ}

/-- **Only the zero vectors** are fixed by the unit circle. -/
theorem mem_range_zero_of_scale (E : Orbibundle chart w) {x : E.Total}
    (h : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → E.scale t x = x) : x ∈ range E.zero := by
  obtain ⟨y, hy⟩ := E.exists_eq x
  set b := E.proj x with hb
  have h0 := (E.chartAt b).zero_mem
  suffices hy0 : y = 0 by
    rw [← hy, hy0, ← E.zero_apply b 0 h0]
    exact mem_range_self _
  refine funext fun i => by_contra fun hi => ?_
  -- the multiples of the coordinate by the points of the circle are finitely many
  let f (θ : ℝ) : ℂ := (Circle.exp θ : ℂ) ^ w i * y i
  have hf : Continuous f := by fun_prop
  have hfin : (range f).Finite := by
    refine (finite_range fun γ : (chart b).G => (E.chartAt b).rep γ y i).subset ?_
    rintro _ ⟨θ, rfl⟩
    have h1 := h (Circle.toUnits (Circle.exp θ)) (Circle.norm_coe _)
    rw [← hy, E.scale_apply b 0 h0] at h1
    obtain ⟨γ, -, hγ⟩ := ((E.chartAt b).eq_iff 0 h0 0 h0 _ _).1 h1.symm
    exact ⟨γ, congrFun hγ i⟩
  have h1 := hfin.countable.isTotallyDisconnected _ Subset.rfl (isPreconnected_range hf)
    (mem_range_self 0) (mem_range_self (Real.pi / w i))
  have hw : (w i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (E.weight_pos i).ne'
  have h2 : (Circle.exp (Real.pi / w i) : ℂ) ^ w i = -1 := by
    rw [Circle.coe_exp, ← Complex.exp_nat_mul, ← Complex.exp_pi_mul_I]
    congr 1
    push_cast
    field_simp
  have h3 : f 0 = y i := by simp [f]
  have h4 : f (Real.pi / w i) = -y i := by rw [← neg_one_mul, ← h2]
  rw [h3, h4] at h1
  exact hi (self_eq_neg.1 h1)

variable {D' v' : ℕ} {B' : Type} [TopologicalSpace B'] {chart' : B' → OrbifoldChart D' B'}
  {w' : Fin v' → ℕ} {E₀ : Orbibundle chart w} {E₁ : Orbibundle chart' w'}

/-- **Only the zero pairs** are fixed by the unit circle, for the action by a scalar and its
inverse. -/
theorem mem_range_zero_of_inverseAction {x : (E₀.prod E₁).Total}
    (h : ∀ t : ℂˣ, ‖(t : ℂ)‖ = 1 → (inverseAction E₀ E₁).act t x = x) :
    x ∈ range (E₀.prod E₁).zero := by
  obtain ⟨b, hb⟩ := E₀.mem_range_zero_of_scale fun t ht => congrArg Prod.fst (h t ht)
  obtain ⟨b', hb'⟩ := E₁.mem_range_zero_of_scale fun t ht => by
    have h1 := congrArg Prod.snd (h t⁻¹ (by rw [Units.val_inv_eq_inv_val, norm_inv, ht, inv_one]))
    have h2 : E₁.scale ((t⁻¹ ^ (-1 : ℤ) : ℂˣ) : ℂ) x.2 = x.2 := h1
    rwa [zpow_neg_one, inv_inv] at h2
  exact ⟨(b, b'), Prod.ext hb hb'⟩

end GromovWitten.Orbibundle
