import Canon.Lemmas.Links3.Proofs.Category.FusionBases
import Canon.Other.Proofs.Lemmas.Category.FusionBases.Change

/-!
# Gauge transformations of the bases of the fusion spaces

Rescaling the bases `Canon.FusionBases` of the fusion spaces by invertible scalars is the official
gauge transformation `Published3.SplittingBases.rescale` of the splitting bases.
-/

open CategoryTheory MonoidalCategory

namespace Published3.Links.FusionBases

universe v u w

variable {k : Type*} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {L : Type w} [Fintype L]
  {fusion : L → L → Finset L} {unit : L}

/-- **Gauge transformations** agree: the official bases of the rescaled bases are the official
rescaling, by the same scalars, of the official bases. In the proofs the basis vectors of the
products with the vacuum stay as they are. -/
theorem official_rescale (B : Canon.FusionBases k C fusion unit) (g : L → L → L → kˣ)
    (hl : ∀ x, g unit x x = 1) (hr : ∀ x, g x unit x = 1) :
    official (B.rescale g hl hr) = (official B).rescale g fun x => ⟨hl x, hr x⟩ := by
  have h : ((official B).rescale g fun x => ⟨hl x, hr x⟩).unitIso = (official B).unitIso :=
    Iso.ext (one_smul k _)
  unfold official SplittingBases.rescale at h ⊢
  congr 1
  exact h.symm

end Published3.Links.FusionBases
