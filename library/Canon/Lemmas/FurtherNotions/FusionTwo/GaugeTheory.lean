import Canon.Lemmas.HigherFusion.FusionTwo.MonoidalEquivalenceSymm
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.ConnectedTransfer
import Canon.Lemmas.FurtherNotions.FusionTwo.CentrePoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Boundary.ConnectedModel
import Canon.Lemmas.FurtherProofs.EmergentFermions.LiftHom.Fusion
import Canon.Lemmas.FurtherProofs.EmergentFermions.Orders.Boundary

/-!
# Gauge theories as topological orders

Every fusion 2-category is the boundary of a topological order.  For every finite supergroup there
is a connected one with the representations of the supergroup as the endomorphisms of its unit, and
these are then the point particles of the topological order.

## Main results

* `FurtherNotions.FusionTwo.exists_connected_hasPointParticles`: the fusion 2-category.
* `FurtherNotions.FusionTwo.exists_topologicalOrder_hasPointParticles`: gauge theories.
-/

universe w

open CategoryTheory Bicategory HigherFusion FarTopology.Fusion Limits TensorCat
open FurtherProofs.EmergentFermions

noncomputable section

namespace FurtherNotions.FusionTwo

/-- **The representations of a finite supergroup are the point particles of a connected fusion
2-category.** -/
theorem exists_connected_hasPointParticles (k : Type w) [Field k] [IsAlgClosed k] [CharZero k]
    (S : FiniteSupergroup.{w}) :
    ∃ (C : Type (w + 1)) (_ : Bicategory.{w, w} C) (_ : ∀ a b : C, Preadditive (a ⟶ b))
      (_ : ∀ a b : C, Linear k (a ⟶ b)) (MC : MonoidalBicategory C),
      IsFusionTwoCategory k MC ∧
      (∀ X : C, ¬ IsZero (𝟙 X) → ∃ f : MC.tensorUnit.unit ⟶ X, ¬ IsZero f) ∧
      HasPointParticles k MC S := by
  have : Fact (S.parity ∈ Subgroup.center S.carrier) := ⟨S.parity_mem_center⟩
  have : Fact (S.parity ^ 2 = 1) := ⟨(pow_two _).trans S.parity_mul_self⟩
  have : IsFusion k (FDRep.Super k S.carrier S.parity) := fdRep_isFusion k S.carrier
  obtain ⟨B, _, _, _, _, _, _, G, _, hG, _⟩ :=
    exists_isBraidedEquivalent_small k (FDRep.Super k S.carrier S.parity)
  obtain ⟨C, _, _, _, MC, hC, hconn, Φ, _, _, hΦ, hβ⟩ := exists_connected_of_isFusion k B
  refine ⟨C, _, _, _, MC, hC, hconn, ?_⟩
  obtain ⟨θ⟩ := nonempty_unitorsIso MC
  let _ := UnitBraiding.endSwapBraided MC.tensorUnit θ
  let _ : Φ.asEquivalence.functor.Braided := { toMonoidal := ‹_›, braided := hβ θ }
  let _ := inverseBraided Φ.asEquivalence
  let F := Φ.asEquivalence.inverse ⋙ G
  refine ⟨θ, Φ.asEquivalence.symm.trans G.asEquivalence, inferInstanceAs F.Monoidal, ?_,
    fun X Y => Functor.LaxBraided.braided (F := F) X Y⟩
  have : Φ.asEquivalence.functor.Additive := hΦ.1
  have : Φ.asEquivalence.functor.Linear k := hΦ.2.1
  have := Φ.asEquivalence.inverseLinear k
  have := hG.2.1
  exact inferInstanceAs (F.Linear k)

/-- **Gauge theories**: the representations of every finite supergroup are the point particles of a
topological order. -/
theorem exists_topologicalOrder_hasPointParticles (S : FiniteSupergroup.{0}) :
    ∃ A : TopologicalOrder, HasPointParticles ℂ A.monoidal S := by
  obtain ⟨C, _, _, _, MC, hC, hconn, hS⟩ := exists_connected_hasPointParticles ℂ S
  obtain ⟨D, _, _, _, MD, hD, h⟩ := exists_lift.{1} hC
  have := hC.isLinear.toLocallyLinear
  have := hD.isLinear.toLocallyLinear
  obtain ⟨H, hl, hH⟩ := areMonoidallyEquivalent_symm ℂ h
  have hD' := exists_hom_of_areMonoidallyEquivalent h hconn
  obtain ⟨A, hA⟩ := exists_topologicalOrder hD
  let J := MD.tensorUnit.unit
  have : (H.toPseudofunctor.endFunctor J).IsEquivalence :=
    (Pseudofunctor.IsEquivalence.isBiequivalence hH).2 J J
  have : H.ι.endFunctor.IsEquivalence := endFunctor_isEquivalence H.ι
  exact ⟨A, hasPointParticles_centre hD hD' hA
    (hasPointParticles_of_unitFunctor H hl inferInstance hS)⟩

end FurtherNotions.FusionTwo

end
