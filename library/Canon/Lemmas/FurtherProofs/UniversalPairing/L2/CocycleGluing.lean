/-
Cocycles on an open set that are coboundaries on the overlap extend.
-/
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.SplitGluing
import Canon.Lemmas.FurtherProofs.UniversalPairing.L2.TorusCocycle
import Mathlib.GroupTheory.SemidirectProduct

/-!
# Gluing of cocycles

Let a space be the union of two open sets `U` and `V`.  A cocycle of the fundamental group of `U`
with values in the functions on a group `G`, twisted by a homomorphism `f` of the fundamental
group of the whole space, extends to the whole space as soon as it is a coboundary on the loops
of `U ∩ V`: over `V` one takes the zero cocycle.

## Main results

* `Canon.ProfiniteBoundary.IsCocycle.exists_extension`
-/

open Set FundamentalGroup SemidirectProduct

namespace Canon.ProfiniteBoundary

variable {X G : Type*} [Group X] [Group G]

/-- The right translations of the functions on a group. -/
private def translation : G →* MulAut (G → Multiplicative ℝ) where
  toFun a :=
    { toFun := fun v x => v (x * a)
      invFun := fun v x => v (x * a⁻¹)
      left_inv := fun v => funext fun x => congrArg v (inv_mul_cancel_right x a)
      right_inv := fun v => funext fun x => congrArg v (mul_inv_cancel_right x a)
      map_mul' := fun _ _ => rfl }
  map_one' := MulEquiv.ext fun v => funext fun x => congrArg v (mul_one x)
  map_mul' a b := MulEquiv.ext fun v => funext fun x => congrArg v (mul_assoc x a b).symm

/-- A cocycle as a homomorphism to the semidirect product. -/
private def IsCocycle.toHom {f : X →* G} {z : X → G → ℝ} (hz : IsCocycle f z) :
    X →* (G → Multiplicative ℝ) ⋊[translation] G :=
  MonoidHom.mk' (fun g => ⟨fun x => .ofAdd (z g x), f g⟩) fun g h =>
    SemidirectProduct.ext (funext fun x => congrArg Multiplicative.ofAdd (hz g h x)) (map_mul f g h)

/-- A homomorphism to the semidirect product as a cocycle. -/
private theorem isCocycle_left (ρ : X →* (G → Multiplicative ℝ) ⋊[translation] G) {f : X →* G}
    (hρ : ∀ c, (ρ c).right = f c) : IsCocycle f fun c x => ((ρ c).left x).toAdd := fun g h x => by
  beta_reduce
  rw [map_mul, mul_left, ← hρ]
  rfl

/-- A conjugate by a function. -/
private theorem inl_mul_inr_mul_inv (κ : G → Multiplicative ℝ) (g : G) :
    (inl κ * inr g * (inl κ)⁻¹ : (G → Multiplicative ℝ) ⋊[translation] G) =
      ⟨fun x => κ x * (κ (x * g))⁻¹, g⟩ := by
  rw [← _root_.map_inv]
  refine SemidirectProduct.ext (funext fun x => ?_) ?_
  · rw [mul_left, mul_left, mul_right, left_inl, right_inl, left_inl, left_inr, right_inr, one_mul]
    exact congrArg (· * _) (mul_one (κ x))
  · rw [mul_right, mul_right, right_inl, right_inl, right_inr, one_mul, mul_one]

/-- **Cocycles that are coboundaries on the overlap extend.** -/
theorem IsCocycle.exists_extension {M : Type} [TopologicalSpace M] {U V : Set M} (hU : IsOpen U)
    (hV : IsOpen V) (hUV : U ∪ V = univ) [PathConnectedSpace U] {G : Type} [Group G] {x₀ : U}
    {f : FundamentalGroup M x₀ →* G} {z : FundamentalGroup U x₀ → G → ℝ}
    (hz : IsCocycle (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) z)
    {j : C(↥(U ∩ V), U)} (hj : ∀ w, (j w : M) = w)
    (h : ∀ x, ∃ b, Joined b x ∧ ∃ γ : Path (j b) x₀,
      IsCoboundaryOn (f.comp (map ⟨Subtype.val, continuous_subtype_val⟩ x₀)) z
        (range fun ℓ => fundamentalGroupMulEquivOfPath γ (map j b ℓ))) :
    ∃ z' : FundamentalGroup M x₀ → G → ℝ, IsCocycle f z' ∧
      (∀ c, z' (map ⟨Subtype.val, continuous_subtype_val⟩ x₀ c) = z c) ∧
      ∀ (y : V) (γ : Path (y : M) x₀), IsCoboundaryOn f z' (range fun ℓ =>
        fundamentalGroupMulEquivOfPath γ (map ⟨Subtype.val, continuous_subtype_val⟩ y ℓ)) := by
  obtain ⟨ρ, hρ, hρz, hρV⟩ := exists_lift_of_isOpen_union hU hV hUV (p := rightHom) (s := inr)
    (fun g => rightHom_inr g) x₀ f hz.toHom (fun _ => rfl) hj fun x => by
      obtain ⟨b, hb, γ, u, hu⟩ := h x
      refine ⟨b, hb, γ, inl fun x => .ofAdd (-u x), fun ℓ => ?_⟩
      rw [inl_mul_inr_mul_inv]
      refine SemidirectProduct.ext (funext fun x => ?_) rfl
      refine congrArg Multiplicative.ofAdd (a₂ := -u x + - -u (x * _)) ((hu _ ⟨ℓ, rfl⟩ x).trans ?_)
      rw [neg_neg, neg_add_eq_sub]
      rfl
  refine ⟨_, isCocycle_left ρ hρ, fun c => funext fun x => by rw [hρz]; rfl, fun y γ => ?_⟩
  obtain ⟨k, hk⟩ := hρV y γ
  refine ⟨fun x => -(k.left x).toAdd, fun c hc x => ?_⟩
  have h1 := hk c hc
  have h2 : k.right * f c * k.right⁻¹ = f c :=
    (congrArg SemidirectProduct.right h1).symm.trans (hρ c)
  have h4 : k * inr (f c) * k⁻¹ = inl k.left * inr (f c) * (inl k.left)⁻¹ := by
    conv_lhs => rw [← inl_left_mul_inr_right k]
    conv_rhs => rw [← h2]
    simp only [mul_inv_rev, map_mul, _root_.map_inv, mul_assoc]
  rw [h4, inl_mul_inr_mul_inv] at h1
  beta_reduce
  rw [h1]
  change (k.left x).toAdd + -(k.left (x * f c)).toAdd = _
  ring

end Canon.ProfiniteBoundary
