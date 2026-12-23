/-
Identity sectors exist over every fusion with an identity defect.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.IdentityInverse

/-!
# Identity sectors over a given fusion

A fusion of a defect with an identity defect is unique up to isomorphism. So over each such fusion
there is an identity sector.

## Main results

* `FurtherNotions.exists_leftIdentity`, `FurtherNotions.exists_rightIdentity`: the identity sectors.
-/

open VonNeumannAlgebra ConformalNet

noncomputable section

namespace FurtherNotions

attribute [local instance] ConformalNet.instElementsAddCommMonoid ConformalNet.instElementsModule
  ConformalNet.instElementsMul ConformalNet.instElementsOne ConformalNet.instElementsStar

variable {A B : Net} {D F : BicolouredNet A B}

/-- **A left identity sector over any fusion with the identity defect.** -/
theorem exists_leftIdentity (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (φ : BicolouredNet.Fusion (BicolouredNet.identity A) D F) :
    ∃ L : Sector F D, L.IsLeftIdentity φ := by
  obtain ⟨H, hH⟩ := ConformalNets.exists_isVacuum hA hB hD
  obtain ⟨c, hc⟩ := Sector.exists_isLeftCollapse
  have h₀ := BicolouredNet.isLeftIdentity_collapsed hA hD ⟨H, hH⟩ hH hc
  obtain ⟨κ, hκ₁, hκ₂⟩ := (BicolouredNet.leftUnitFusion hA hD ⟨H, hH⟩).exists_iso hA φ
  obtain ⟨Φ, hΦ, H', U, l, r, hH', hl, hr, h₁, h₂, h₃⟩ :=
    FieldTheoryResults.ConformalNets.isLeftIdentity_congr_fusion h₀ κ
  let L := (H.collapsed (isPadCollapse_of_isLeftCollapse hc)).congrUpper κ.symm
  exact ⟨L, Φ, hΦ, H', U, l, r, hH', hl, hr,
    fun x v => (h₁ x v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₁ BiInterval.standard x)),
    fun y v => (h₂ y v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₂ BiInterval.standard y)), h₃⟩

/-- **A right identity sector over any fusion with the identity defect.** -/
theorem exists_rightIdentity (hA : A.IsConformal) (hB : B.IsConformal) (hD : D.IsDefect)
    (φ : BicolouredNet.Fusion D (BicolouredNet.identity B) F) :
    ∃ L : Sector F D, L.IsRightIdentity φ := by
  obtain ⟨H, hH⟩ := ConformalNets.exists_isVacuum hA hB hD
  obtain ⟨c, hc⟩ := Sector.exists_isRightCollapse
  have h₀ := BicolouredNet.isRightIdentity_collapsed hB hD ⟨H, hH⟩ hH hc
  obtain ⟨κ, hκ₁, hκ₂⟩ := (BicolouredNet.rightUnitFusion hB hD ⟨H, hH⟩).exists_iso hB φ
  obtain ⟨Φ, hΦ, H', U, l, r, hH', hl, hr, h₁, h₂, h₃⟩ :=
    FieldTheoryResults.ConformalNets.isRightIdentity_congr_fusion h₀ κ
  let L := (H.collapsed (isPadCollapse_of_isRightCollapse hc)).congrUpper κ.symm
  exact ⟨L, Φ, hΦ, H', U, l, r, hH', hl, hr,
    fun x v => (h₁ x v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₁ BiInterval.standard x)),
    fun y v => (h₂ y v).trans (congrArg (fun z => L.upper _ BiInterval.isUpper_standard z (U v))
      (hκ₂ BiInterval.standard y)), h₃⟩

end FurtherNotions

end
