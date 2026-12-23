/-
Systems of orientations twisted by signs of domains, and their groups.
-/
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Systems

/-!
# Twisted systems and their groups

A rule gives signs to integer functions on the surface of a based diagram.  A system is the twist of
another by the rule on a set of generators when the ratio of the two over the classes that miss the
basepoints, from a generator of the set to itself, is the sign of the domain.  Two twists of one
system have the same groups.  Groups for a family of rules pass from one diagram to another as soon
as each system of the first has one of the second such that twists of the two have the same groups.

## Main definitions

* `FurtherNotions.SuturedTransfer.IsTwist`: the twist of a system by a rule.
* `FurtherNotions.SuturedTransfer.HasTwistedGroups`: the groups of the twists of one system.

## Main results

* `FurtherNotions.SuturedTransfer.exists_twistedGroups`: every system has such groups.
* `FurtherNotions.SuturedTransfer.HasTwistedGroups.of_pairs`: they pass to another diagram.
-/

open scoped Manifold ContDiff ENNReal
open Set HeegaardFloer FloerAnalysis FloerAnalysis.Orientation
open FarFloer.Based FarFloer.Sutured
open FarFloer.Signs (restrictPaths)

noncomputable section

namespace FurtherNotions.SuturedTransfer

/-- A rule that gives signs to integer functions on the surface of a diagram. -/
abbrev SignRule (D : BasedDiagram) : Type := (D.Surface → ℤ) → ℤˣ → Prop

variable {D P Q : BasedDiagram} {Λ : Type*}

/-- The second system is the *twist* of the first by the rule on the set `S`: over a class from a
generator of `S` to itself that misses the basepoints their ratio is the sign of the domain. -/
def IsTwist (R : SignRule D) (S : Set D.Generator) (o o₁ : TamedSystems D) : Prop :=
  ∀ x ∈ S, ∀ (φ : DiskClass D x x) (F : D.Surface → ℤ) (ε : ℤˣ), HasDomain D φ F →
    (∀ i, F (D.w i) = 0) → R F ε → HasSignRatio (x := x) (y := x) o o₁ φ ε

/-- A twist on a set is one on a part of it, by a rule with fewer signs. -/
theorem IsTwist.mono {R R' : SignRule D} {S S' : Set D.Generator} {o o₁ : TamedSystems D}
    (h : IsTwist R S o o₁) (hS : S' ⊆ S) (hR : ∀ F ε, R' F ε → R F ε) : IsTwist R' S' o o₁ :=
  fun x hx φ F ε hF h0 hε => h x (hS hx) φ F ε hF h0 (hR F ε hε)

/-- The rule gives a sign to the domain of each class from a generator of the set to itself that
misses the basepoints. -/
def IsTotalOn (R : SignRule D) (S : Set D.Generator) : Prop :=
  ∀ x ∈ S, ∀ (φ : DiskClass D x x) (F : D.Surface → ℤ), HasDomain D φ F →
    (∀ i, F (D.w i) = 0) → ∃ ε, R F ε

/-- For some system all twists by the rules of a family have the groups of the family. -/
def HasTwistedGroups (R : Λ → SignRule D) (S : Set D.Generator) (G : Λ → ModuleCat.{0} ℤ) : Prop :=
  ∃ o : TamedSystems D, ∀ l o₁, IsTwist (R l) S o o₁ → HasGroup o₁ S (G l)

/-- **Two twists of one system** have the same groups. -/
theorem HasGroup.of_isTwist {R : SignRule D} {S : Set D.Generator} {o o₁ o₂ : TamedSystems D}
    {G : Type} [AddCommGroup G] (hG : HasGroup o₁ S G) (htot : IsTotalOn R S)
    (h₁ : IsTwist R S o o₁) (h₂ : IsTwist R S o o₂) : HasGroup o₂ S G :=
  hG.of_ratio_one fun x hx φ F hF h0 => by
    obtain ⟨ε, hε⟩ := htot x hx φ F hF h0
    exact Int.units_mul_self ε ▸
      hasSignRatio_mul (h₁ x hx φ F ε hF h0 hε) (h₂ x hx φ F ε hF h0 hε)

/-- Every admissible diagram has data with a regular path. -/
theorem exists_regularPath (D : BasedDiagram) : ∃ (A : AnalyticData D)
    (J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)),
    A.IsPath J ∧ D.IsHatRegular 4 J := by
  obtain ⟨A⟩ := nonempty_analyticData D
  have h := NearlySymmetricData.HoldsForGenericPath.and_isPath
    (A.holdsForGenericPath_isHatRegular two_lt_four four_ne_top)
  obtain ⟨J, ⟨hr, hJ⟩, -⟩ := A.exists_of_holdsForGenericPath h h
  exact ⟨A, J, hJ, hr⟩

/-- A system of an admissible diagram has some group on a closed set. -/
theorem exists_hasGroup (hD : D.IsAdmissible) {S : Set D.Generator} (hS : IsClassClosed S)
    (o : TamedSystems D) : ∃ G : ModuleCat.{0} ℤ, HasGroup o S G := by
  obtain ⟨A, J, hJ, hr⟩ := exists_regularPath D
  exact ⟨o.signedHomology J (IsHatClass D) S, hasGroup_of_regular hD hS A hJ hr ⟨.refl _⟩⟩

/-- **Every system has twisted groups**, for any family of rules that are total on the set. -/
theorem exists_twistedGroups (hD : D.IsAdmissible) {S : Set D.Generator} (hS : IsClassClosed S)
    {R : Λ → SignRule D} (htot : ∀ l, IsTotalOn (R l) S) (o : TamedSystems D) :
    ∃ G : Λ → ModuleCat.{0} ℤ, ∀ l o₁, IsTwist (R l) S o o₁ → HasGroup o₁ S (G l) := by
  have h : ∀ l, ∃ G : ModuleCat.{0} ℤ, ∀ o₁, IsTwist (R l) S o o₁ → HasGroup o₁ S G := fun l => by
    by_cases hex : ∃ o₁, IsTwist (R l) S o o₁
    · obtain ⟨o₁, h₁⟩ := hex
      obtain ⟨G, hG⟩ := exists_hasGroup hD hS o₁
      exact ⟨G, fun o₂ h₂ => hG.of_isTwist (htot l) h₁ h₂⟩
    · exact ⟨ModuleCat.of ℤ ℤ, fun o₁ h₁ => absurd ⟨o₁, h₁⟩ hex⟩
  choose G hG using h
  exact ⟨G, hG⟩

/-- The groups of the first system on its set are those of the second. -/
def KeepsGroup (p : TamedSystems P) (S : Set P.Generator) (q : TamedSystems Q)
    (S' : Set Q.Generator) : Prop :=
  ∀ (G : Type) [AddCommGroup G], HasGroup p S G → HasGroup q S' G

/-- **Equal groups at one pair of regular paths.** -/
theorem keepsGroup_of_regular (hQ : Q.IsAdmissible) {S : Set P.Generator} {S' : Set Q.Generator}
    (hS' : IsClassClosed S') {p : TamedSystems P} {q : TamedSystems Q} (A : AnalyticData P)
    (A' : AnalyticData Q)
    {J : EndomorphismPath 𝓘(ℝ, Fin P.d → ℂ) (SymmetricProductSpace P.Surface P.d)}
    {J' : EndomorphismPath 𝓘(ℝ, Fin Q.d → ℂ) (SymmetricProductSpace Q.Surface Q.d)}
    (hJ : A.IsPath J) (hJ' : A'.IsPath J') (hr : P.IsHatRegular 4 J) (hr' : Q.IsHatRegular 4 J')
    (h : Nonempty (hatGroupOn (restrictPaths p (paths_subset_tamed A)) J S ≃+
      hatGroupOn (restrictPaths q (paths_subset_tamed A')) J' S')) : KeepsGroup p S q S' := by
  intro G _ hG
  obtain ⟨e⟩ := h
  obtain ⟨a⟩ := hG A J hJ hr
  obtain ⟨b⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq (restrictPaths p (paths_subset_tamed A)) p
    J S (diskSign_restrictPaths A hJ)
  obtain ⟨b'⟩ := nonempty_hatGroupOn_equiv_of_diskSign_eq
    (restrictPaths q (paths_subset_tamed A')) q J' S' (diskSign_restrictPaths A' hJ')
  exact hasGroup_of_regular hQ hS' A' hJ' hr' ⟨((b'.symm.trans e.symm).trans b).trans a⟩

/-- **Equal groups at some pair of paths in any two generic sets.** -/
theorem keepsGroup_of_generic (hQ : Q.IsAdmissible) {S : Set P.Generator} {S' : Set Q.Generator}
    (hS' : IsClassClosed S') {p : TamedSystems P} {q : TamedSystems Q} (A : AnalyticData P)
    (A' : AnalyticData Q)
    (h : ∀ Good Good', A.HoldsForGenericPath Good → A'.HoldsForGenericPath Good' →
      ∃ J J', Good J ∧ Good' J' ∧
        Nonempty (hatGroupOn (restrictPaths p (paths_subset_tamed A)) J S ≃+
          hatGroupOn (restrictPaths q (paths_subset_tamed A')) J' S')) : KeepsGroup p S q S' := by
  obtain ⟨J, J', ⟨hr, hJ⟩, ⟨hr', hJ'⟩, e⟩ := h _ _
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A.holdsForGenericPath_isHatRegular two_lt_four four_ne_top))
    (NearlySymmetricData.HoldsForGenericPath.and_isPath
      (A'.holdsForGenericPath_isHatRegular two_lt_four four_ne_top))
  exact keepsGroup_of_regular hQ hS' A A' hJ hJ' hr hr' e

/-- **Twisted groups pass to another diagram** when each system of the first has one of the second
such that, for each rule, some twists of the two have the same groups. -/
theorem HasTwistedGroups.of_pairs {R : Λ → SignRule P} {R' : Λ → SignRule Q}
    {S : Set P.Generator} {S' : Set Q.Generator} {G : Λ → ModuleCat.{0} ℤ}
    (hG : HasTwistedGroups R S G) (htot : ∀ l, IsTotalOn (R' l) S')
    (h : ∀ p : TamedSystems P, ∃ q : TamedSystems Q, ∀ l, ∃ p₁ q₁, IsTwist (R l) S p p₁ ∧
      IsTwist (R' l) S' q q₁ ∧ KeepsGroup p₁ S q₁ S') : HasTwistedGroups R' S' G := by
  obtain ⟨p, hp⟩ := hG
  obtain ⟨q, hq⟩ := h p
  refine ⟨q, fun l q₂ h₂ => ?_⟩
  obtain ⟨p₁, q₁, h₁, h₁', hk⟩ := hq l
  exact (hk _ (hp l p₁ h₁)).of_isTwist (htot l) h₁' h₂

end FurtherNotions.SuturedTransfer

end
