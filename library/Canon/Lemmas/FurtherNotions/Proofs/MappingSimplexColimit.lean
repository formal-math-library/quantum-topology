import Canon.Bridge.Proofs.FactorizationHomology.Finality.MappingSimplexEnlarge
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.Lemmas.HigherCat.MonoWeakEquivalence
import Canon.Lemmas.FurtherNotions.StrictColimit

/-!
# The formula of Bousfield and Kan for simplicial subsets

Let the legs of a cocone of Kan complexes be injective. Then the formula of Bousfield and Kan
consists of the chains of the shape with a simplex of the vertex that lies in the image of the leg
at their first object. This is the mapping simplex of the images.

## Main results

* `FurtherNotions.StrictColimit.isWeakEquivalence_labelledValues_iff_mappingSimplex`
-/

open CategoryTheory Simplicial MonoidalCategory Opposite CoherentNerve InfinityCat HigherCat
  SatakeTheory.AnimatedEquivalence
open CartesianMonoidalCategory (fst snd lift)
open Limits (Cocone)

noncomputable section

universe v

namespace FurtherNotions.StrictColimit

variable {A : Type} [Category.{v} A] {G : A ⥤ Kan.{v}} (c : Cocone G)

/-- The chains of `A` with the simplex of the vertex that a simplex of the value at their first
object gives. -/
def toPairs : shapeValues G (labelledShape (coconeLabelling c)) ⟶ nerve A ⊗ c.pt.obj :=
  lift { app := fun _ => ↾fun z => z.1.1, naturality := fun _ _ _ => rfl }
    (labelledValues (coconeLabelling c))

variable {F : (nerve A) _⦋0⦌ → c.pt.obj.Subcomplex}
  (hF : ∀ t d (x : c.pt.obj.obj d), x ∈ (F t).obj d ↔
    ∃ g, (c.ι.app ((t : ComposableArrows A 0).obj 0)).hom.app d g = x)

include hF in
/-- The pairs that the values give are the mapping simplex of the images of the legs. -/
theorem range_toPairs : SSet.Subcomplex.range (toPairs c) = SSet.mappingSimplex F := by
  refine Subfunctor.ext (funext fun d => Set.ext fun ⟨x, y⟩ => ⟨?_, fun h => ?_⟩)
  · rintro ⟨z, hz⟩ i
    obtain ⟨x', g, rfl⟩ := exists_eq_valueOver z
    obtain rfl : x' = x := congrArg Prod.fst hz
    obtain rfl : (c.ι.app ((x' : ComposableArrows A d.unop.len).obj 0)).hom.app d g = y :=
      congrArg Prod.snd hz
    refine (hF _ _ _).2 ⟨(G.map ((x' : ComposableArrows A d.unop.len).map
      (homOfLE (Fin.zero_le i)))).hom.app d g, ?_⟩
    exact congrArg (fun f => f.hom.app d g) (c.w _)
  · obtain ⟨g, hg⟩ := (hF _ _ _).1 (h 0)
    exact ⟨valueOver (labelledShape (coconeLabelling c)) x g, Prod.ext rfl hg⟩

include hF in
/-- **The formula of Bousfield and Kan for simplicial subsets.** If the legs of a cocone are
injective, then the map out of the formula is a weak equivalence exactly when the mapping simplex
of their images models the vertex. -/
theorem isWeakEquivalence_labelledValues_iff_mappingSimplex
    (hinj : ∀ a d, Function.Injective ((c.ι.app a).hom.app d)) :
    HigherCat.IsWeakEquivalence (labelledValues (coconeLabelling c)) ↔
      Canon.IsWeakEquivalence ((SSet.mappingSimplex F).ι ≫ snd (nerve A) c.pt.obj) := by
  have : Mono (toPairs c) := by
    have : ∀ d, Mono ((toPairs c).app d) := fun d => (mono_iff_injective _).2 fun z z' h => by
      obtain ⟨x, g, rfl⟩ := exists_eq_valueOver z
      obtain ⟨x', g', rfl⟩ := exists_eq_valueOver z'
      obtain rfl : x = x' := congrArg Prod.fst h
      exact congrArg _ (hinj _ _ (congrArg Prod.snd h))
    exact NatTrans.mono_of_mono_app _
  rw [HigherCat.Bridge.isWeakEquivalence_iff, ← range_toPairs c hF]
  have h := isWeakEquivalence_of_isIso (SSet.Subcomplex.toRange (toPairs c))
  exact ⟨fun h' => h.of_comp_left h', h.comp⟩

end FurtherNotions.StrictColimit

end
