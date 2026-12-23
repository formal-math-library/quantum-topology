/-
The braiding of a category of double loops.
-/
import Canon.Lemmas.FurtherTheory.FusionLoops.Chains.LoopExists
import Canon.Lemmas.HigherFusion.GappedBoundary.LoopTransfer
import Canon.Lemmas.FurtherNotions.LoopBraiding.Determined
import Canon.Lemmas.FurtherNotions.LoopBraiding.Replace

/-!
# The endomorphisms of an identity have exactly one braiding

Let a monoidal category `B` be the category of endomorphisms of the identity of an object `x` of a
complete fold Segal space, under composition.  Then there is exactly one braiding of `B` with which
the comparisons extend to composition along `x`: the one of Eckmann and Hilton.  So the braided
category of double loops has no more data than the space and the monoidal category.

* `FurtherNotions.LoopBraiding.existsUnique_braiding`.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat HigherFusion
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal Functor.OplaxMonoidal

noncomputable section

namespace FurtherNotions.LoopBraiding

/-- A braiding is carried along a monoidal equivalence. -/
theorem exists_braiding_of_equivalence {C : Type w} [Category.{v} C] [MonoidalCategory C]
    [BraidedCategory C] {D : Type w'} [Category.{v'} D] [MonoidalCategory D] {H : C ⥤ D}
    [H.Monoidal] (e : C ≌ D) (he : e.functor = H) :
    ∃ _ : BraidedCategory D, ∀ x y : C,
      μ H x y ≫ H.map (β_ x y).hom = (β_ (H.obj x) (H.obj y)).hom ≫ μ H y x := by
  subst he
  let := e.inverseMonoidal
  have : e.IsMonoidal := ⟨rfl, fun _ _ => rfl⟩
  let b : BraidedCategory D := .ofFullyFaithful e.inverse
  let : e.inverse.Braided :=
    { braided := fun x y => by
        simp +instances [b, BraidedCategory.ofFullyFaithful, BraidedCategory.ofFaithful] }
  refine ⟨b, fun x y => e.inverse.map_injective ?_⟩
  have : NatTrans.IsMonoidal e.unitIso.hom := inferInstanceAs (NatTrans.IsMonoidal e.unit)
  let : (e.functor ⋙ e.inverse).LaxBraided := .ofNatIso e.unitIso
  have h := Functor.LaxBraided.braided (F := e.functor ⋙ e.inverse) x y
  change (μ e.inverse _ _ ≫ e.inverse.map (μ e.functor x y)) ≫ e.inverse.map (e.functor.map _) =
    _ ≫ μ e.inverse _ _ ≫ e.inverse.map (μ e.functor y x) at h
  rw [← cancel_epi (μ e.inverse _ _), Functor.map_comp, Functor.map_comp,
    Functor.LaxBraided.braided_assoc, ← Category.assoc]
  exact h

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]

/-- Given comparisons of composition extend to composition along `x` for at most one braiding. -/
theorem braiding_eq (hX : IsCompleteNFoldSegal X)
    {c : EndComparisons (X.homSpace x x) (X.idHom x) B} {b b' : BraidedCategory B}
    (h : ∃ d : @GridComparisons n X x B _ _ b,
      @GridComparisons.toEndComparisons _ X x B _ _ b d = c)
    (h' : ∃ d : @GridComparisons n X x B _ _ b',
      @GridComparisons.toEndComparisons _ X x B _ _ b' d = c) : b = b' := by
  obtain ⟨d, rfl⟩ := h
  obtain ⟨d', hd⟩ := h'
  obtain ⟨α, hα⟩ : ∃ α, IsReadingMap (@GridComparisons.toEndComparisons _ X x B _ _ b d).toReading
      (@GridComparisons.toEndComparisons _ X x B _ _ b' d').toReading (𝟭 B) α := by
    rw [hd]
    exact ⟨_, .id _⟩
  have e : ∀ y z : B, (b.braiding y z).hom = (b'.braiding y z).hom := fun y z => by
    simpa using @map_braiding n X x B _ _ b B _ _ b' d d' hX (𝟭 B) _ α hα y z
  cases b
  cases b'
  congr
  funext y z
  exact Iso.ext (e y z)

/-- **The endomorphisms of an identity have exactly one braiding.** -/
theorem existsUnique_braiding (hX : IsCompleteNFoldSegal X)
    (c : EndComparisons (X.homSpace x x) (X.idHom x) B) :
    ∃! _ : BraidedCategory B, ∃ d : GridComparisons X x B, d.toEndComparisons = c := by
  suffices h : ∃ _ : BraidedCategory B, ∃ d : GridComparisons X x B, d.toEndComparisons = c from
    h.elim fun b hb => ⟨b, hb, fun _ hb' => braiding_eq hX hb' hb⟩
  obtain ⟨B₀, _, _, _, ⟨c₀⟩⟩ := FurtherTheory.FusionLoops.HigherFusion.exists_loopComparisons hX x
  let R₀ := c₀.toEndComparisons.toReading
  have hS : IsSegalChains (X.homSpace x x) (X.idHom x) :=
    isSegalChains _ (PairEquivalence.isCompleteNFoldSegal_homSpace hX x x)
  have : R₀.realize.IsEquivalence := c₀.isEquivalence
  have := c.isEquivalence
  let H := EndReading.functor R₀ c.toReading
  let : H.Monoidal := EndReading.functorMonoidal R₀ c.toReading hS
  have : c₀.realize.IsEquivalence := c₀.isEquivalence
  have : H.IsEquivalence := inferInstanceAs (c₀.realize.inv ⋙ c.realize).IsEquivalence
  have hH : IsReadingMap R₀ c.toReading H (EndReading.functorIso R₀ c.toReading) :=
    EndReading.isReadingMap_functor R₀ c.toReading hS
  obtain ⟨b, hb⟩ := exists_braiding_of_equivalence (H := H) H.asEquivalence rfl
  let : H.Braided := { braided := hb }
  exact ⟨b, replace (c₀.push H) c (EndReading.functorIso R₀ c.toReading)
    fun T => Iso.ext (((_ ⊗ᵢ _).eq_inv_comp).2
      ((hH.tensor T).symm.trans (Category.assoc _ _ _).symm)), rfl⟩

end FurtherNotions.LoopBraiding
