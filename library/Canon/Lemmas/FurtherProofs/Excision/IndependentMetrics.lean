/-
Good data of the standard cobordism over independent metrics of its two ends.
-/
import Canon.Lemmas.FurtherProofs.Excision.ExistsGood
import Canon.Lemmas.FurtherProofs.Excision.StandardData
import Canon.Lemmas.FurtherProofs.Excision.StandardFrame.OtherMetric

/-!
# An excision over independent metrics

An excision fixes the direction of the field after it, but not the metric.  If the two metrics are
flat near the tori, the standard cobordism has good data over them, however they differ elsewhere.

## Main result

* `FarTopology.Excision.TorusExcision.IsMatched.exists_isGood`
-/

open InstantonWeb

namespace FarTopology.Excision.TorusExcision

variable {X X' : TwistedLink} {D : TorusExcision X X'} {a : TwistedFloerData X (dualClasses D.tori)}
  {a' : TwistedFloerData X' (dualClasses D.symm.tori)} {g : BifoldMetric a.atlas}
  {g' : BifoldMetric a'.atlas} {ξ : OrbifoldField g} {ξ' : OrbifoldField g'}

/-- **The standard cobordism has good data over independent metrics** of its two ends: the fields
of `a` and `a'` need only have the directions of fields that fit, over any metrics that are flat
near the tori.  The same holds for the reverse excision, by `IsMatched.symm`. -/
theorem IsMatched.exists_isGood (hm : D.IsMatched ξ ξ') (h : D.IsNonIntegralAway)
    (hK : ∀ y ∈ X.link, a.atlas.IsConicalAt y) (hK' : ∀ y ∈ X'.link, a'.atlas.IsConicalAt y)
    (hf : IsFlatNear D.collar a.field) (hf' : IsFlatNear D.collar' a'.field)
    (hc : IsTransported.IsCarriedField D.cut D.tori ξ a'.field)
    (hc' : IsTransported.IsCarriedField D.symm.cut D.symm.tori ξ' a.field)
    (S : D.StandardCobordism) :
    ∃ E : CobordismData a a' S.left S.right S.surface S.curve (dualClasses S.slices),
      S.IsProductField E.complexField a ∧ E.IsGood 1 := by
  obtain ⟨F, hF, hF'⟩ :=
    S.exists_frame_of_isFlatNear a.isConvex a'.isConvex hm hf hf' hc hc'
  let E := F.toData (hF hK hK')
  obtain ⟨l, r, hl, hr, hE⟩ := E.exists_isGood_withTerms h
  exact ⟨E.withTerms l r hl hr, hF', hE⟩

end FarTopology.Excision.TorusExcision
