import Canon.InfinityCat.SplitSimplicialObject
import Canon.Lemmas.CobordismGeneral.Localisation.InvertibleExtension
import Canon.Lemmas.InfinityCat.AltSliceConservative
import Canon.Lemmas.InfinityCat.EquivalenceCalculus
import Canon.Lemmas.InfinityCat.NerveSubcomplex

/-!
# Split simplicial objects are invariant under natural equivalence

Adjoining a least element embeds `Δ` in `Δ₋∞`, so a natural equivalence to the restriction of a
map on the nerve of `Δ₋∞ᵒᵖ` extends to one on the whole nerve: a simplicial object of a
quasicategory naturally equivalent to a split one is split.

## Main results

* `InfinityCat.IsSplitSimplicialObject.of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

/-- Adjoining a least element is injective on objects. -/
theorem BotDelta.addBot_obj_injective : Function.Injective BotDelta.addBot.{u}.obj :=
  fun _ _ h => ULift.ext _ _ (funext fun k => SimplexCategory.ext
    (Nat.succ.inj (congrArg (fun Z : BotDelta.{u} => (Z.down k).len) h)))

/-- Adjoining a least element is injective on maps. -/
instance : BotDelta.addBot.{u}.Faithful where
  map_injective h := funext fun k => SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun i => Fin.succ_injective _
      (congrArg (fun φ => (φ.1 k).toOrderHom i.succ) h)))

variable {X : SSet.{u}}

/-- A simplicial object naturally equivalent to a split one is split. -/
theorem IsSplitSimplicialObject.of_areNaturallyEquivalent [Quasicategory X]
    {U U' : SimplicialObjectIn X} (h : IsSplitSimplicialObject U)
    (e : AreNaturallyEquivalent U' U) : IsSplitSimplicialObject U' := by
  obtain ⟨W, rfl⟩ := h
  obtain ⟨H, h₀, h₁, hH⟩ := e
  let f : ∀ _ : PUnit.{1}, NDelta.{u} 1 ⟶ nerve BotDelta.{u}ᵒᵖ :=
    fun _ => nerveMap BotDelta.addBot.op
  have hinj : ∀ l, Function.Injective ((nerveMap BotDelta.addBot.{u}.op).app l) :=
    nerveMap_app_injective _ fun a b h => by
      have := BotDelta.addBot_obj_injective (congrArg Opposite.unop h)
      exact Opposite.unop_injective this
  let h' : ∀ _ : PUnit.{1}, Δ[1] ⊗ NDelta.{u} 1 ⟶ X := fun _ => lift (snd _ _) (fst _ _) ≫ H
  obtain ⟨G, hG, htop, hside⟩ := CobordismGeneral.Localisation.exists_homotopy_extension f h' W
    (fun _ _ l t x y hxy => by
      obtain rfl : x = y := hinj l hxy
      rfl)
    (fun _ l t x ht => by
      obtain rfl : t = endSimplex l 1 := SSet.stdSimplex.ext _ _ fun k => ht k
      exact congrArg (fun φ : NDelta.{u} 1 ⟶ X => φ.app l x) h₁)
    (fun _ z => by
      obtain ⟨I⟩ := IsInvertibleEdge.nonempty_invStruct (hH z)
      exact ⟨I.ofEq rfl⟩)
  refine ⟨ι₀ ≫ lift (snd _ _) (fst _ _) ≫ G, ?_⟩
  rw [← h₀]
  ext l x
  exact congrArg (fun φ : Δ[1] ⊗ NDelta.{u} 1 ⟶ X => φ.app l (endSimplex l 0, x)) (hG PUnit.unit)

end InfinityCat
