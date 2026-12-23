/-
A map of simplicial sets changes no colimits exactly when it is cofinal.
-/
import Canon.Bridge.Proofs.InfinityCat.KanExtensions.CofinalDetection
import Canon.Lemmas.InfinityFoundations.Proofs.FibrationExtension
import Canon.Lemmas.Links3.Proofs.InfinityCat.Cofinal

/-!
# Cofinal maps and colimits

A map of simplicial sets is cofinal exactly when restriction along it changes neither the existence
nor the value of colimits in ∞-categories.  For a target that is an ∞-category the comma simplicial
sets detect both properties; every target has an inner anodyne map into an ∞-category, and both
properties pass along it.

See more: Lurie, *Higher topos theory*, Definition 4.1.1.1 and Proposition 4.1.1.8.

## Main results

* `InfinityFoundations.isCofinalForColimits_iff_isCofinal`
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial SSet

namespace InfinityFoundations

variable {C D E : SSet.{u}}

/-- Restriction along a cofinal map keeps colimit cocones and detects whether colimits exist. -/
theorem isCofinalForColimits_of_isCofinal {f : C ⟶ D} (hf : InfinityCat.IsCofinal f) :
    IsCofinalForColimits f := fun _ _ p =>
  have hf' := (Published3.Links.isCofinal_iff f).1 hf
  ⟨InfinityCat.KanExtensions.exists_isColimitCocone_iff hf' p,
    fun _ _ _ hk => (InfinityCat.KanExtensions.isColimitCocone_precomp_iff hf' hk.choose).2 hk⟩

/-- Maps that change no colimits compose. -/
theorem IsCofinalForColimits.comp {f : C ⟶ D} (hf : IsCofinalForColimits f) {g : D ⟶ E}
    (hg : IsCofinalForColimits g) : IsCofinalForColimits (f ≫ g) := fun X _ p => by
  refine ⟨?_, fun h x h₀ hh => ?_⟩
  · rw [Category.assoc]
    exact (hg X p).1.trans (hf X (g ≫ p)).1
  · rw [comp_whiskerRight, Category.assoc]
    exact (hf X (g ≫ p)).2 _ x (by rw [ι₀_comp_assoc, h₀]) ((hg X p).2 h x h₀ hh)

/-- **A map of simplicial sets changes no colimits exactly when it is cofinal.** -/
theorem isCofinalForColimits_iff_isCofinal (f : C ⟶ D) :
    IsCofinalForColimits f ↔ InfinityCat.IsCofinal f := by
  refine ⟨fun hf => ?_, isCofinalForColimits_of_isCofinal⟩
  let F := MorphismProperty.factorizationData innerHornInclusions.{u}.rlp.llp
    innerHornInclusions.rlp (terminal.from D)
  have : F.Z.Quasicategory := (quasicategory_iff_of_isTerminal F.p terminalIsTerminal).2 ⟨F.hp⟩
  exact isCofinal_of_comp_innerAnodyne F.hi ((Published3.Links.isCofinal_iff _).2
    (InfinityCat.KanExtensions.isCofinal_of_isContractible_underSlices _
      (InfinityCat.KanExtensions.isContractible_underSlices_of_isCofinalForColimits
        (hf.comp (isCofinalForColimits_of_isCofinal (isCofinal_of_innerAnodyne F.hi))))))

end InfinityFoundations
