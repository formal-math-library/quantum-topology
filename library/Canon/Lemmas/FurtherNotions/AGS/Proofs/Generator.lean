import Canon.Lemmas.AGS.GraphPresentation.Proofs.Presentation

/-!
# The matrices of the loops generate the graph algebra

## Main results

* `AGS.exists_algEquiv_generator`: the entries of the matrices `AGS.generator` are the generators of
  the source, up to the values of the square root `κ` of the ribbon element.
-/

open TensorProduct Hopf Hopf.LatticeAlgebra CategoryTheory MonoidalCategory BraidedCategory

noncomputable section

namespace AGS

open GraphPresentation (IsSymmetry object Presented Loop Carrier)

variable {H : Type} [Ring H] [HopfAlgebra ℂ H] [FiniteDimensional ℂ H] [IsSemisimpleRing H]
  [∀ X : FDRep ℂ H, (tensorLeft X).IsLeftAdjoint]
  {ι : Type*} {n : ι → Type} [∀ I, Fintype (n I)] [∀ I, DecidableEq (n I)]
  {D : GaugeData (fun _ : Unit => H) n} {v κ : H} [BraidedCategory (FDRep ℂ H)]

/-- **The generators of the graph algebra.**  Let `H` be a semisimple ribbon Hopf algebra with
representations `τ^I`, one in each class of irreducible ones, and let `κ` be the square root of the
ribbon element, with the values `κ_I`.  The algebra with the generators `M p I a b` of Alekseev and
Schomerus, for the loops `p` of the graph, and with their relations, is the graph algebra, and the
entries of the matrices `generator` at `τ^I` are `κ_I M p I a b`. -/
theorem exists_algEquiv_generator (hD : IsSymmetry D v κ)
    (hβ : ∀ V W : FDRep ℂ H, (β_ V W).hom.1 =
      (TensorProduct.comm ℂ V.V W.V).toLinearMap ∘ₗ FDRep.tensorAction V W (D.rMatrix ()))
    (F : CoendAlgebra (FDRep ℂ H)) (g m : ℕ) {c : ι → ℂ}
    (hc : ∀ I, D.rep () I κ = algebraMap ℂ _ (c I)) :
    ∃ e : Presented D g m ≃ₐ[ℂ] Carrier (graphAlgebra F g m).X, ∀ p I a b,
      (generator (graphPattern g m) F p.position (object D I)).1
          ((LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) ⊗ₜ[ℂ] (Pi.single b 1 : n I → ℂ)) =
        c I • e (GraphPresentation.generator D p I a b) := by
  have hκ : IsUnit κ := (isUnit_pow_iff two_ne_zero).1 <| by
    rw [sq, hD.sq]
    exact hD.isRibbonElement.isUnit_ribbon
  have hinv (V : FDRep ℂ H) (x : V.V) : V.ρ (Ring.inverse κ) (V.ρ κ x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, Ring.inverse_mul_cancel _ hκ, map_one]
    rfl
  have hinv' (V : FDRep ℂ H) (x : V.V) : V.ρ κ (V.ρ (Ring.inverse κ) x) = x := by
    rw [← Module.End.mul_apply, ← map_mul, Ring.mul_inverse_cancel _ hκ, map_one]
    rfl
  let θ : 𝟭 (FDRep ℂ H) ≅ 𝟭 (FDRep ℂ H) := NatIso.ofComponents
    (fun V => FDRep.isoOfLinearEquiv
      (LinearEquiv.ofLinearMap (V.ρ κ) (V.ρ (Ring.inverse κ)) (LinearMap.ext (hinv' V))
        (LinearMap.ext (hinv V))) fun ξ => by
          show V.ρ κ ∘ₗ V.ρ ξ = V.ρ ξ ∘ₗ V.ρ κ
          rw [← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul, ← map_mul,
            hD.central])
    fun f => FDRep.hom_ext (f.2 κ).symm
  have hθ : ∀ V : FDRep ℂ H, (θ.hom.app V).1 = V.ρ κ := fun _ => rfl
  obtain ⟨e, he⟩ := GraphPresentation.exists_algEquiv_graphAlgebra hD hβ hθ F g m
  refine ⟨e, fun p I a b => ?_⟩
  have : Nonempty (n I) := ⟨a⟩
  have h0 : c I ≠ 0 := fun h =>
    not_isUnit_zero (M₀ := Matrix (n I) (n I) ℂ) (by simpa [hc, h] using hκ.map (D.rep () I))
  have ha : (GraphPresentation.basis D I).coord a = (LinearMap.proj a : Module.Dual ℂ (n I → ℂ)) :=
    LinearMap.ext fun x => Pi.basisFun_repr ℂ (n I) x a
  have hb : GraphPresentation.basis D I b = (Pi.single b 1 : n I → ℂ) :=
    Pi.basisFun_apply ℂ (n I) b
  rw [he, GraphPresentation.monodromy_eq hθ (hD.isRibbon hθ hβ) (hc I), Matrix.smul_apply,
    smul_inv_smul₀ h0, ← ha, ← hb]
  rfl

end AGS

end
