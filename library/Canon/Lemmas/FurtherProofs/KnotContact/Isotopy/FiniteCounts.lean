/-
Enhanced data have finite counts, and the product descends.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.DoubleCounts
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.LinkEnds
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.RightNumbers
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.SameSigns
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.DescendingProduct
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.EnhancedCounts

/-!
# Enhanced data are well defined

The discs of enhanced data can be counted, as the data are generic.  The counts obey the Leibniz
rule, and so the product descends to the modules.

## Main results

* `KnotContact.LinkChoices.hasFiniteCounts`: the discs can be counted.
* `KnotContact.LinkChoices.exists_counts`: counts with the Leibniz rule.
* `KnotContact.LinkChoices.isWellDefined`: the product of enhanced data descends.
-/

noncomputable section

namespace KnotContact.LinkChoices

variable {K : SpaceKnot} (D : LinkChoices K)

/-- **The discs of enhanced data can be counted.** -/
theorem hasFiniteCounts : D.HasFiniteCounts := by
  obtain ⟨M, hM⟩ := D.exists_isChoice
  obtain ⟨C⟩ := hM.isGeneric.nonempty_count
  obtain ⟨P⟩ := hM.isGeneric.nonempty_productCount
  exact (hM.exists_hasValues C P D.exists_hasSign_iff).1

/-- **The counts of enhanced data** obey the Leibniz rule. -/
theorem exists_counts : ∃ (𝒞 : DiscKind (LinkChord K D.point) (LinkChord K D.point))
    (𝒢 : DiscKind (LinkChord K D.point × LinkChord K D.point) (LinkChord K D.point)) (C : 𝒞.Count)
    (P : 𝒢.Count), HasValues D.hasFiniteCounts C.toDiscCount.value P.toDiscCount.value ∧
      C.HasPathWords (fun a => a.finish ∈ unitConormal K) (fun a => a.start ∈ unitConormal K)
        LinkChord.degree 1 ∧
      ∀ a : LinkChord K D.point × LinkChord K D.point, a.1.IsToKnot → a.2.IsFromKnot →
        a.1.degree + a.2.degree = 2 → ∃ κ κ' : ℤˣ,
          wordDer LinkChord.degree C.toDiscCount.value (P.toDiscCount.value a) +
            (κ : ℤ) • DiscKind.Count.leftValue C P a +
              (κ' : ℤ) • DiscKind.Count.rightValue C P a = 0 := by
  obtain ⟨M, hM⟩ := D.exists_isChoice
  obtain ⟨C⟩ := hM.isGeneric.nonempty_count
  obtain ⟨P⟩ := hM.isGeneric.nonempty_productCount
  have hdeg : M.degree = LinkChord.degree :=
    funext fun c => congrArg LinkChord.degree (hM.isGeneric.chord_eq c)
  exact ⟨_, _, C, P, (hM.exists_hasValues C P D.exists_hasSign_iff).2,
    hM.isGeneric.hasPathWords hM.exponent_eq C, fun a h₁ h₂ ha => hdeg ▸
      hM.isGeneric.exists_wordDer_value_add_eq_zero ha h₁ h₂ (hM.isGeneric.hasRightNumbers ha h₂)⟩

/-- **Enhanced data are well defined.** -/
theorem isWellDefined : D.IsWellDefined := by
  obtain ⟨_, _, C, P, h, hC, h1⟩ := D.exists_counts
  exact isWellDefined_of_leibniz h hC h1

end KnotContact.LinkChoices

end
