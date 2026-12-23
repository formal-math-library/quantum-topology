import Canon.Lemmas.InfinityCat.CatElements.EdgeTransport
import Canon.Lemmas.InfinityCat.CatTransfer.OverFactor
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# The functor of a classified edge under a map over a smaller base

A diagram over `B` classifies `q : X ⟶ B`, and `π` maps `q` to a coCartesian fibration over `K`
along `c : B ⟶ K`, keeping coCartesian edges.  An edge of `B` that `c` sends to a degenerate edge
then gives a functor that commutes with the composites from the two values to the fibration over
`K`, up to natural equivalence over `K`.

## Main results

* `InfinityCat.IsClassifyingEquivalence.areNaturallyEquivalentOver_functor_comp`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SSet

namespace InfinityCat

variable {B K X Y : SSet.{u}}

/-- **Edges that become degenerate give functors over the values of the composites.** -/
theorem IsClassifyingEquivalence.areNaturallyEquivalentOver_functor_comp
    {p : SSet.uliftFunctor.{u + 1, u}.obj B ⟶ CatInfty.{u}} {q : X ⟶ B} {f : catElements p ⟶ X}
    (hf : IsClassifyingEquivalence p q f) {r : Y ⟶ K} (hr : IsCoCartesianFibration r)
    (c : B ⟶ K) (π : X ⟶ Y) (hπ : π ≫ r = q ≫ c)
    (hπc : ∀ a, IsCoCartesianEdge q a → IsCoCartesianEdge r (π.app _ a))
    {s t : B _⦋0⦌} (a : Edge s t) (ha : c.app _ a.edge = K.σ 0 (c.app _ s)) :
    AreNaturallyEquivalentOver r (catElements.inclusion p s ≫ f ≫ π)
      ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj B) (ULift.up a.edge)
        (congrArg ULift.up a.src_eq) (congrArg ULift.up a.tgt_eq)).map p)).hom ≫
          catElements.inclusion p t ≫ f ≫ π) := by
  suffices key : ∀ σ : B _⦋1⦌, c.app _ σ = K.σ 0 (c.app _ (B.δ 1 σ)) →
      AreNaturallyEquivalentOver r (catElements.inclusion p (B.δ 1 σ) ≫ f ≫ π)
        ((CatInfty.functor ((Edge.mk (X := SSet.uliftFunctor.{u + 1, u}.obj B)
          (x₀ := ULift.up (B.δ 1 σ)) (x₁ := ULift.up (B.δ 0 σ)) (ULift.up σ) rfl rfl).map p)).hom ≫
            catElements.inclusion p (B.δ 0 σ) ≫ f ≫ π) by
    obtain ⟨σ, rfl, rfl⟩ := a
    exact key σ ha
  intro σ ha
  have hp := isCoCartesianFibration_catElementsProj p
  obtain ⟨hfq, hfc, -⟩ := CatTransfer.exists_inverse_preserving hp hf.1 hf.2
  let h := edgeTransport p σ ≫ f ≫ π
  have hT := isCoCartesianTransformation_edgeTransport p σ
  have hh : h ≫ r = fst _ _ ≫ SSet.const (c.app _ (B.δ 1 σ)) := by
    have e : edgeTransport p σ ≫ catElements.proj p = snd _ _ ≫ SSet.yonedaEquiv.symm σ := hT.1
    rw [Category.assoc, Category.assoc, hπ, reassoc_of% hfq, reassoc_of% e,
      SSet.yonedaEquiv_symm_comp, ha, ← SSet.yonedaEquiv_const_one, Equiv.symm_apply_apply,
      comp_const, comp_const]
  have h₀ : ι₀ ≫ h = catElements.inclusion p (B.δ 1 σ) ≫ f ≫ π :=
    (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f ≫ π) (ι₀_edgeTransport p σ))
  have h₁ := (Category.assoc _ _ _).symm.trans (congrArg (· ≫ f ≫ π) (ι₁_edgeTransport p σ))
  have hb : (ι₀ ≫ h) ≫ r = SSet.const (c.app _ (B.δ 1 σ)) := by
    rw [Category.assoc, hh, comp_const, comp_const]
  have hv : Straightening.IsVerticalHomotopy r ((ι₀ ≫ h) ≫ r) h := by
    refine ⟨by rw [hb, hh], fun k => ?_⟩
    have := hπc _ (hfc _ (hT.2 k))
    refine (congrArg (IsCoCartesianEdge r) ?_).mp this
    simp only [← SSet.yonedaEquiv_comp, h, Category.assoc]
  have := (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hr).2
    ⟨h, hv, rfl, rfl⟩
  exact (congrArg₂ (AreNaturallyEquivalentOver r) h₀ h₁).mp this

end InfinityCat
