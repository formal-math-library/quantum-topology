import Canon.Lemmas.HigherCat.DeltaPowerMap

/-!
# Powers pushed along maps keeping coCartesian edges

A map over the nerve of pointed finite sets which sends coCartesian edges to coCartesian edges
induces maps between the powers, natural in `Γ`.

## Main definitions and results

* `InfinityCat.deltaPowerPush`
* `InfinityCat.deltaPowerMap_comp_deltaPowerPush`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- Composition of a map with another one, on vertices of simplicial sets of maps. -/
theorem homVertexEquiv_symm_ihom_map {A B C : SSet.{u}} (φ : B ⟶ C)
    (x : ((ihom A).obj B) _⦋0⦌) :
    (homVertexEquiv A C).symm (((ihom A).map φ).app _ x) = (homVertexEquiv A B).symm x ≫ φ := by
  obtain ⟨M, rfl⟩ := (homVertexEquiv A B).surjective x
  rw [Equiv.symm_apply_apply]
  exact (homVertexEquiv A C).symm_apply_eq.2 rfl

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {r : W ⟶ NFin.{u}} {F : V ⟶ W}
  (hF : F ≫ r = q) (hc : ∀ e, IsCoCartesianEdge q e → IsCoCartesianEdge r (F.app _ e))

include hF hc

/-- A map keeping coCartesian edges sends powers to powers. -/
theorem range_deltaPower_ι_comp_ihom_map_le (n : ℕ) (k : HigherCat.SegalGamma) :
    Subcomplex.range ((deltaPower q n k).ι ≫
      (ihom (gammaUnder.{u}.obj (op k))).map F ▷ NDelta.{u} n) ≤ deltaPower r n k := by
  rintro Δ _ ⟨x, rfl⟩
  refine ⟨?_, ?_⟩
  · have h : ((deltaPower q n k).ι ≫ (ihom (gammaUnder.{u}.obj (op k))).map F ▷ NDelta.{u} n) ≫
          fst _ _ ≫ (ihom (gammaUnder.{u}.obj (op k))).map r =
        ((deltaPower q n k).ι ≫ (ihom (gammaUnder.{u}.obj (op k))).map F ▷ NDelta.{u} n) ≫
          snd _ _ ≫ MonoidalClosed.curry (gammaBase.{u} n k) := by
      rw [Category.assoc, Category.assoc, whiskerRight_fst_assoc, whiskerRight_snd_assoc,
        ← CategoryTheory.Functor.map_comp, hF, deltaPower_ι_fst_comp]
    exact congrArg (fun φ : (deltaPower q n k : SSet.{u}) ⟶ _ => φ.app Δ x) h
  · have hle := HigherCat.image_fullSubcomplex_le ((ihom (gammaUnder.{u}.obj (op k))).map F)
      (P := {x | ∀ e : (gammaUnder.{u}.obj (op k)) _⦋1⦌,
        IsCoCartesianEdge q (((homVertexEquiv _ V).symm x).app _ e)})
      (Q := {x | ∀ e : (gammaUnder.{u}.obj (op k)) _⦋1⦌,
        IsCoCartesianEdge r (((homVertexEquiv _ W).symm x).app _ e)})
      (fun y hy e => by
        rw [homVertexEquiv_symm_ihom_map]
        exact hc _ (hy e))
    exact hle Δ ⟨_, x.2.2, rfl⟩

/-- The map between the powers induced by a map keeping coCartesian edges. -/
noncomputable def deltaPowerPush (n : ℕ) (k : HigherCat.SegalGamma) :
    (deltaPower q n k : SSet.{u}) ⟶ (deltaPower r n k : SSet.{u}) :=
  Subcomplex.lift _ (range_deltaPower_ι_comp_ihom_map_le hF hc n k)

/-- The map between the powers, followed by the inclusion. -/
@[reassoc]
theorem deltaPowerPush_ι (n : ℕ) (k : HigherCat.SegalGamma) :
    deltaPowerPush hF hc n k ≫ (deltaPower r n k).ι =
      (deltaPower q n k).ι ≫ (ihom (gammaUnder.{u}.obj (op k))).map F ▷ NDelta.{u} n :=
  rfl

/-- The maps between the powers lie over the base. -/
theorem deltaPowerPush_proj (n : ℕ) (k : HigherCat.SegalGamma) :
    deltaPowerPush hF hc n k ≫ deltaPower.proj r n k = deltaPower.proj q n k := by
  rw [deltaPower.proj, deltaPowerPush_ι_assoc, whiskerRight_snd]
  rfl

/-- The maps between the powers are natural in `Γ`. -/
theorem deltaPowerMap_comp_deltaPowerPush (n : ℕ) {k k' : HigherCat.SegalGamma} (f : k ⟶ k') :
    deltaPowerMap q n f ≫ deltaPowerPush hF hc n k' =
      deltaPowerPush hF hc n k ≫ deltaPowerMap r n f := by
  rw [← cancel_mono (deltaPower r n k').ι, Category.assoc, deltaPowerPush_ι, Category.assoc,
    deltaPowerMap_ι, deltaPowerMap_ι_assoc, deltaPowerPush_ι_assoc, ← comp_whiskerRight,
    ← comp_whiskerRight, MonoidalClosed.pre_comm_ihom_map]

end InfinityCat
