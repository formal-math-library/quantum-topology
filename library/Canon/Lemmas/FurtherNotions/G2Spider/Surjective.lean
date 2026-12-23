/-
Every functor on the G2 spider is full and faithful.
-/
import Canon.Lemmas.FurtherNotions.G2Spider.FaceValues
import Canon.Lemmas.Skein.Spider.G2.Assembly
import Canon.Lemmas.Skein.Spider.G2.Classification

/-!
# Webs of both kinds of strands give all invariants

Over `ℂ(q)` every interpretation of the webs of both kinds of strands is a full and faithful functor
on the G2 spider, and its values are the tensor products of the two fundamental modules.  On single
strands this is known, and a double strand is a direct summand of two single ones.

* `FurtherNotions.G2Spider.full_faithful_essImage`: the statement.
-/

open QuantumGroup

namespace FurtherNotions.G2Spider

open Skein Skein.G2 Skein.PlanarWebSignature

/-- Over `ℂ(q)` every interpretation on webs of both kinds of strands is full and faithful on the G2
spider, and the modules isomorphic to its values are those isomorphic to tensor products of `V` and
`V₂`. -/
theorem full_faithful_essImage (Φ : SpiderFunctor (genericParameter ℂ) signature) :
    (onSpider Φ).Full ∧ (onSpider Φ).Faithful ∧
      (onSpider Φ).essImage = isTensorWord (strandRep (genericParameter ℂ) signature) := by
  obtain ⟨a, b, k, h⟩ := FurtherTheory.G2Spider.exists_inverses (genericParameter ℂ) Fact.out
  obtain ⟨hf, hf', -⟩ :=
    (equivalence_and_basis_of_card_le finite_nonElliptic card_nonElliptic_le (restrict Φ)).1
  have e := spiderInclusion_comp_onSpider Φ
  refine ⟨full_of_inclusion _ h (e ▸ hf), faithful_of_inclusion _ h (e ▸ hf'),
    Eq.trans ?_ (PlanarWebCategory.essImage_eq_isTensorWord _ Φ.strandIso)⟩
  ext M
  exact ⟨fun ⟨X, i⟩ => ⟨⟨X.word⟩, i⟩, fun ⟨X, i⟩ => ⟨⟨X.word⟩, i⟩⟩

end FurtherNotions.G2Spider
