/-
Fusion 2-categories with emergent fermions are those with a super-Tannakian Müger centre.
-/
import Canon.HigherFusion.FusionTwo.EmergentFermions.PointParticles
import Canon.Lemmas.FurtherTheory.FusionTwo.DeloopingPoints
import Canon.Lemmas.FurtherProofs.EmergentFermions.Supergroup.Exclusive

/-!
# Emergent fermions and super-Tannakian categories

A symmetric category that is `Rep(G, ε)` for a parity element `ε ≠ 1` is not Tannakian in
characteristic zero.  So a fusion 2-category `B` has emergent fermions exactly if the Müger centre
`Z₂(ΩB)` is super-Tannakian.

* `HigherFusion.hasEmergentFermions_iff_isSuperTannakian`
-/

universe w w' v u

open CategoryTheory Bicategory TensorCat

namespace HigherFusion

/-- **A fusion 2-category has emergent fermions exactly if the Müger centre `Z₂(ΩB)` is
super-Tannakian**, in characteristic zero.  The endomorphisms `ΩB` of the unit are braided by the
interchange, through any identification `θ` of the two unitors of the unit. -/
theorem hasEmergentFermions_iff_isSuperTannakian {k : Type w} [Field k] [CharZero k]
    [NeZero (2 : k)] {B : Type u} [Bicategory.{w', v} B] [∀ a b : B, Preadditive (a ⟶ b)]
    [∀ a b : B, Linear k (a ⟶ b)] {MB : MonoidalBicategory B} (h : IsFusionTwoCategory k MB)
    (θ : MB.tensorUnit.lApp MB.tensorUnit.unit ≅ MB.tensorUnit.rApp MB.tensorUnit.unit)
    (b : BraidedCategory (EndMonoidal MB.tensorUnit.unit))
    (hb : ∀ f g : EndMonoidal MB.tensorUnit.unit, b.braiding f g = MB.tensorUnit.endSwap θ f g) :
    HasEmergentFermions k MB ↔
      IsSuperTannakian k (mugerCenter (EndMonoidal MB.tensorUnit.unit)).FullSubcategory := by
  refine (and_iff_right (Or.inl h)).trans ⟨fun ⟨θ', b', hb', hs, _⟩ => ?_, fun hs =>
    ⟨θ, b, hb, hs, fun ht => ht.not_isSuperTannakian hs⟩⟩
  obtain rfl := (FurtherTheory.eq_endSwapBraided MB.tensorUnit θ' θ b' hb').trans
    (FurtherTheory.eq_endSwapBraided MB.tensorUnit θ θ b hb).symm
  exact hs

end HigherFusion
