/-
The relations of the G2 spider are the linear relations between homomorphisms of modules.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.Surjective

/-!
# The relations of the G2 spider are the right ones

Interpretations of the G2 webs of both kinds of strands by homomorphisms of modules over the quantum
group `U_q(G₂)` exist over `ℂ(q)`, and the relations between webs, with all that follows from them,
are exactly the linear relations that such homomorphisms satisfy.

* `FurtherNotions.G2Spider.mem_relSpan_relations_iff`: the statement.
-/

open CategoryTheory PresentedBicategory QuantumGroup

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature Skein.PlanarWebCategory FurtherTheory.G2Spider

/-- **The relations of the G2 spider are the right ones.**  Over `ℂ(q)` a linear combination of webs
follows from the relations exactly when an interpretation of the webs by homomorphisms between
tensor products of the two fundamental modules of `U_q(G₂)` sends it to zero. -/
theorem mem_relSpan_relations_iff (Φ : SpiderFunctor (genericParameter ℂ) signature)
    {s t : List signature.Colour} {m : signature.Diagram (RatFunc ℂ)}
    (hm : m ∈ webSpan (RatFunc ℂ) s t) :
    m ∈ relSpan (relations (genericParameter ℂ)) s t ↔
      Φ.functor.map (homMk (s := ⟨s⟩) (t := ⟨t⟩) m hm) = 0 := by
  have : Functor.Additive Φ.functor := Φ.additive
  have : (onSpider Φ).Faithful := (full_faithful_essImage Φ).2.1
  have : (toSpider (genericParameter ℂ) ⋙ onSpider Φ).Faithful := inferInstance
  have hΦ : Functor.Faithful Φ.functor := toSpider_comp_onSpider Φ ▸ this
  refine ⟨fun h => ?_, fun h => ?_⟩
  · exact (congrArg Φ.functor.map (Hom₂.mk_eq_zero_iff.2 h)).trans (Φ.functor.map_zero _ _)
  · exact Hom₂.mk_eq_zero_iff.1 (hΦ.map_injective (h.trans (Φ.functor.map_zero _ _).symm))

end FurtherNotions.G2Spider
