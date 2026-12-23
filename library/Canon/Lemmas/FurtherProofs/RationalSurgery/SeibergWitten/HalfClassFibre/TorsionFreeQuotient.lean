/-
Transition classes of a Heegaard splitting have no torsion when first homology has none.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.BDC.SplittingHomology

/-!
# Transition classes without torsion

On a Heegaard splitting, the classes of maps of the surface to the circle, modulo those which
extend over either side, form a copy of the second cohomology of the manifold.  When the first
homology is free they therefore have no torsion.  Here this is proved directly: if `n` times a
class is a sum of two extending classes, these give a homomorphism of the group of the manifold
modulo `n`; an integral lift of it corrects the two classes to multiples of `n`.

Turaev, *A combinatorial formulation for the Seiberg–Witten invariants of 3-manifolds*.

## Main results

* `SeibergWitten.exists_loopPairing_eq`: every character of a handlebody is that of a map to the
  circle.
-/

noncomputable section

open Set Topology Manifold3 FurtherProofs.RationalSurgery.Manifold3 FundamentalGroup Bruschlinsky
  FloerAnalysis FloerAnalysis.BDC FurtherProofs.RationalSurgery.FloerAnalysis.BDC

namespace FurtherProofs.RationalSurgery.SeibergWitten

/-- **Every character of a handlebody** is the winding of a map to the circle. -/
theorem exists_loopPairing_eq {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {g : ℕ}
    (e : X ≃ₜ handlebody g) (x : X)
    (θ : Additive (Abelianization (FundamentalGroup X x)) →+ ℤ) :
    ∃ a : H1 X, loopPairing x a = θ := by
  obtain ⟨u, γ, -, hγ⟩ := Diag.exists_handlebody_circleMaps g
  let u' : Fin g → C(X, Circle) := fun i => (u i).comp (e : C(X, ↥(handlebody g)))
  let γ' : Fin g → C(Circle, X) := fun i => (e.symm : C(↥(handlebody g), X)).comp (γ i)
  have hγ' : ∀ i k, Circle.degree ((u' i).comp (γ' k)) = if i = k then 1 else 0 := fun i k => by
    refine (congrArg Circle.degree ?_).trans (hγ i k)
    exact ContinuousMap.ext fun z => congrArg (u i) (e.apply_symm_apply (γ k z))
  obtain ⟨ψ, -⟩ := exists_isHandleCrossing g
  let w₀ : ↥(handlebody g) := ⟨((⟨0, -(1 / 2)⟩ : ℂ), (0 : ℝ)), base_mem_handlebody g⟩
  let θ₀ : FundamentalGroup ↥(handlebody g) w₀ →* FundamentalGroup X x :=
    (fundamentalGroupMulEquivOfPathConnected (e.symm w₀) x).toMonoidHom.comp
      (FundamentalGroup.map (e.symm : C(↥(handlebody g), X)) w₀)
  have hθ₀ : Function.Surjective θ₀ := by
    rw [MonoidHom.coe_comp]
    exact (MulEquiv.surjective _).comp (FundamentalGroup.map_homeomorph_bijective e.symm w₀).2
  let t : Fin g → Additive (Abelianization (FundamentalGroup X x)) := fun i =>
    Additive.ofMul (Abelianization.of (θ₀ (ψ.symm (FreeGroup.of i))))
  have ht : AddSubgroup.closure (range t) = ⊤ := by
    refine eq_top_iff.2 fun a _ => ?_
    obtain ⟨p, hp⟩ := QuotientGroup.mk_surjective (Additive.toMul a)
    obtain rfl : a = Additive.ofMul (Abelianization.of p) := congrArg Additive.ofMul hp.symm
    obtain ⟨q, rfl⟩ := hθ₀ p
    have hs : Subgroup.closure (range fun i => ψ.symm (FreeGroup.of i)) = ⊤ := by
      rw [show (range fun i => ψ.symm (FreeGroup.of i)) =
          ψ.symm.toMonoidHom '' range FreeGroup.of from range_comp ψ.symm FreeGroup.of,
        ← MonoidHom.map_closure, FreeGroup.closure_range_of,
        Subgroup.map_top_of_surjective _ ψ.symm.surjective]
    exact Subgroup.closure_induction
      (p := fun r _ => Additive.ofMul (Abelianization.of (θ₀ r)) ∈ AddSubgroup.closure (range t))
      (by rintro _ ⟨i, rfl⟩; exact AddSubgroup.subset_closure (mem_range_self i))
      (by simpa only [map_one, ofMul_one] using zero_mem _)
      (fun y z _ _ hy hz => by simpa only [map_mul, ofMul_mul] using add_mem hy hz)
      (fun y _ hy => by simpa only [map_inv, ofMul_inv] using neg_mem hy)
      (show q ∈ Subgroup.closure (range fun i => ψ.symm (FreeGroup.of i)) from
        hs ▸ Subgroup.mem_top q)
  have hinj := injective_of_surjective_of_closure t ht (degreeHom x u')
    (surjective_degreeHom x u' γ' hγ')
  refine ⟨∑ i, θ (loopCls x (γ' i)) • cls (u' i), AddMonoidHom.ext fun z => ?_⟩
  have hz : z = ∑ k, degreeHom x u' z k • loopCls x (γ' k) := hinj <| by
    funext i
    simp [map_sum, map_zsmul, degreeHom_loopCls, Finset.sum_apply, hγ']
  conv_rhs => rw [hz]
  simp only [map_sum, map_zsmul, AddMonoidHom.finsetSum_apply, AddMonoidHom.smul_apply,
    smul_eq_mul, degreeHom, AddMonoidHom.pi_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

end FurtherProofs.RationalSurgery.SeibergWitten
