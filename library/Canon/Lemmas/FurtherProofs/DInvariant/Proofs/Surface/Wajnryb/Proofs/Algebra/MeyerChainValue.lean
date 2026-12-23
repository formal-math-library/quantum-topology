import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Surface.Wajnryb.Proofs.Algebra.MeyerValue
import Canon.Surface.Wajnryb.Proofs.Algebra.SecondHomology

/-!
# The chain value of Meyer's cocycle

Let a group with Wajnryb's relations act on a symplectic space so that the generators `0, …, 6`
are transvections of one sign `s` along the classes of a chain.  Then the chain value of the
pull-back of Meyer's signature cocycle is `4 * s`.

## Main result

* `FurtherProofs.DInvariant.Surface.Wajnryb.Relations.chainValue_meyer`: the value `4 * s`.
-/

open GroupTwoCocycle LinearMap.BilinForm

open FurtherProofs.DInvariant.Surface.Wajnryb.MeyerValue (ActsAs curveVec chainGram)

namespace FurtherProofs.DInvariant.Surface.Wajnryb.Relations

open _root_.Surface.Wajnryb

variable {G : Type} [Group G] {g : ℕ} {x : ℕ → G} (R : Relations g x)
  {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
  {ω : LinearMap.BilinForm ℝ V} {v : Fin 6 → V} {s : ℤ}

/-- **The chain value of Meyer's cocycle** is `4 * s`, for twists that act as transvections of
sign `s` along the classes of the chain. -/
theorem chainValue_meyer (hω : ω.IsAlt) (hnd : ω.Nondegenerate) (ρ : G →* V ≃ₗ[ℝ] V)
    (hρ : ∀ a v w, ω (ρ a v) (ρ a w) = ω v w) (hv : ∀ i j, ω (v i) (v j) = chainGram i j)
    (hs : s = 1 ∨ s = -1) (hx : ∀ i ≤ 6, ActsAs ω v s (curveVec i) (ρ (x i)))
    (c : GroupTwoCocycle G ℤ) (hc : ∀ a b, c a b = meyerFormSig ω (ρ a) (ρ b)) :
    R.chainValue c = 4 * s := by
  have hg := R.three_le
  obtain ⟨X, L⟩ := R.exists_isNormalLift (p := Ext.proj c) Ext.proj_surjective
    Ext.ker_proj_le_center
  have h11 : c 1 1 = 0 := by rw [hc, map_one, meyerFormSig_one_left]
  have hbase : (chainClass X).base = 1 := L.map_chainClass_eq_one R
  rw [R.chainValue_eq L, Ext.fiber, h11, add_zero]
  refine MeyerValue.chainDefect_eq (ρ := ρ.comp (Ext.proj c)) (n := fun e : Ext c => e.val)
    hω hnd (fun e a b => hρ _ a b) (fun e f => ?_) hv hs (y := X) (fun i hi => ?_)
    (fun i h₁ h₂ => L.braid i h₁ (by omega)) L.braid_zero ?_ L.lantern
  · simp only [Ext.mul_val, hc, MonoidHom.comp_apply, Ext.proj_apply]
  · rw [MonoidHom.comp_apply, L.map i (by omega)]
    exact hx i hi
  · show ρ (chainClass X).base = 1
    rw [hbase, map_one]

end FurtherProofs.DInvariant.Surface.Wajnryb.Relations
