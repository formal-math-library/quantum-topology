import Canon.Bridge.Proofs.HigherCat.Spaces
import Canon.Published2.SegalGamma.Exchange
import Canon.TensorCat.TC.Presentation.Proofs.ZeroUniverse.FlipCells

/-!
# The exchange of the two points of `⟨2⟩`

The two forms of Segal's category are identified by the functor `HigherCat.Bridge.toCanonGamma`,
which restricts a pointed map to the points other than the base point. It carries the official
exchange of the two points of `⟨2⟩` to that of the proofs.
-/

namespace Published2.Links.SegalGamma

open FusionFieldTheory.ZeroUniverse (exchangePoints)

/-- The official exchange of the two points of `⟨2⟩` is that of the proofs. -/
theorem toCanonGamma_map_exchange :
    HigherCat.Bridge.toCanonGamma.map Published2.SegalGamma.exchange = exchangePoints := by
  apply Canon.SegalGamma.Hom.ext
  funext i
  fin_cases i <;> rfl

end Published2.Links.SegalGamma
