import Canon.LanglandsStatement.Satake.Fusion.Sheaf

/-!
# Sections of the fusion product

## Main results

* `LanglandsStatement.filter_mem_fusionSections`: the section of a vector.
* `LanglandsStatement.fusionValue_exchange`: the values of an exchanged section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace LanglandsStatement

open scoped Classical
open LanglandsSatake.Torus

attribute [local instance] zariskiTopologyPoints

variable {k : Type u} [Field k] [IsAlgClosed k] {M : Type u} [AddCommGroup M]
  {X : Over (Spec (CommRingCat.of k))} [SmoothOfRelativeDimension 1 X.hom] [IsSeparated X.hom]
  [ConnectedSpace X.left] {A B : TorusSatakeCat k M} {V : Opens (PairPoint M X)}

/-- A vector gives a section of the fusion product over every open set. -/
theorem filter_mem_fusionSections (v : pairCohomology A B) (V : Opens (PairPoint M X)) :
    (fun y : V => v.filter fun p => y.1 ∈ closure (pairStratum p.1 p.2)) ∈ fusionSections X A B V :=
  IsFusionProductSection.congr (isFusionProductSection_filter v V) V.isOpen subset_rfl fun y hy =>
    (Subtype.val_injective.extend_apply
      (fun y : V => v.filter fun p => y.1 ∈ closure (pairStratum p.1 p.2)) 0 ⟨y, hy⟩).symm

/-- **The values of an exchanged section** are the exchanged values of the section. -/
theorem fusionValue_exchange
    (s : (fusionProduct X A B).obj.obj (op ((Opens.map (exchangePoints M X)).obj V)))
    (y : (Opens.map (exchangePoints M X)).obj V) :
    fusionValue ((fusionProductExchange X A B).hom.hom.app (op V) s) ⟨y.1.exchange, y.2⟩ =
      exchangeFactors A B (fusionValue s y) :=
  congrArg (exchangeFactors A B ∘ fusionValue s) (Subtype.ext y.1.exchange_exchange)

end LanglandsStatement

end
