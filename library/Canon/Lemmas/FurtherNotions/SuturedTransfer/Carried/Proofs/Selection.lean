/-
Twisted groups of chosen generators on the cappings of a balanced diagram.
-/
import Canon.Lemmas.FurtherTheory.SuturedGraded.Selection
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Duality.MapDomain
import Canon.Lemmas.FurtherNotions.SuturedTransfer.Partners.Proofs.Twist

/-!
# Twisted groups on cappings

A character of the group of maps from `M/∂M` to the circle gives signs to the domains of a balanced
diagram of `(M, γ)`, and so to those of its cappings.  A family of groups, one for each character,
belongs to a set of `Spin^c` structures on a diagram when every capping around a large compact set
has a system whose twists have these groups on the chosen generators.

## Main definitions

* `FurtherNotions.SuturedTransfer.HasTwistedGroupsIn`: the groups.
* `FurtherNotions.SuturedTransfer.CarriesTwistedGroups`: the large cappings of the second diagram have
  the twisted groups of cappings of the first, and conversely.
* `FurtherNotions.SuturedTransfer.HasTwistedCore`: the cappings around a core have one family of groups.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer FloerAnalysis Sutured FarFloer.Sutured FurtherTheory.SuturedGraded
open FarFloer.Based (BasedDiagram cappedDiagram)

noncomputable section

namespace FurtherNotions.SuturedTransfer

section Rules

variable {P Q Q' : BasedDiagram} {Λ : Type*} {R : Λ → SignRule P} {S : Set P.Generator}
  {R' : Λ → SignRule Q} {S' : Set Q.Generator} {R'' : Λ → SignRule Q'} {S'' : Set Q'.Generator}

/-- Twisted groups of the first diagram are twisted groups of the second. -/
def KeepsTwistedGroups (R : Λ → SignRule P) (S : Set P.Generator) (R' : Λ → SignRule Q)
    (S' : Set Q.Generator) : Prop :=
  ∀ G : Λ → ModuleCat.{0} ℤ, HasTwistedGroups R S G → HasTwistedGroups R' S' G

/-- Keeping twisted groups composes. -/
theorem KeepsTwistedGroups.trans (h : KeepsTwistedGroups R S R' S')
    (h' : KeepsTwistedGroups R' S' R'' S'') : KeepsTwistedGroups R S R'' S'' :=
  fun G hG => h' G (h G hG)

end Rules

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} {O : Set γ.Spinc} {D D' D'' : BalancedDiagram γ}

/-- The characters of the group of maps from `M/∂M` to the circle. -/
abbrev Character (M : Type*) [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M] :
    Type _ :=
  C(OnePoint ((𝓡∂ 3).interior M), Circle) →* ℤˣ

/-- The signs that a character gives to the domains of a diagram. -/
def charRule (D : BalancedDiagram γ) (χ : Character M) (F : D.Surface → ℤ) (ε : ℤˣ) : Prop :=
  ∃ η, IsMapDomain D η F ∧ ε = χ η

variable [Nonempty D.Surface]

/-- Signs of functions on the surface of a diagram, read on a capping. -/
def cappedRule {K : Set D.Surface} (C : D.Capping K) (h : 0 < D.size)
    (R : (D.Surface → ℤ) → ℤˣ → Prop) : SignRule (cappedDiagram C h) := fun F ε =>
  ∃ f, R f ε ∧ ∀ q ∈ offCurves (range ∘ C.lower) (range ∘ C.upper), F q = C.extend f q

/-- The signs that characters give to the domains of a capping. -/
def cappedCharRule {K : Set D.Surface} (C : D.Capping K) (h : 0 < D.size) (χ : Character M) :
    SignRule (cappedDiagram C h) :=
  cappedRule C h (charRule D χ)

omit [Nonempty D.Surface] in
/-- The groups are free on the chosen generators if there are no circles, and otherwise every
capping around a large compact set has a system whose twists by the characters have these groups on
the chosen generators. -/
def HasTwistedGroupsIn (O : Set γ.Spinc) (G : Character M → ModuleCat.{0} ℤ)
    (D : BalancedDiagram γ) : Prop :=
  (D.size = 0 → ∀ χ, Nonempty (G χ ≃+ (↥(generatorsIn O D) →₀ ℤ))) ∧
    ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
      ∀ {K : Set D.Surface} (C : D.Capping K), IsCompact K → K₀ ⊆ K →
        HasTwistedGroups (cappedCharRule C h) (cappedIn O C h) G

omit [Nonempty D.Surface] in
/-- Around every compact set of the first diagram there is a capping with the twisted groups of a
given capping of the second around a large compact set. -/
def CarriesTwistedGroups (O : Set γ.Spinc) (D D' : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] [Nonempty D'.Surface] (h : 0 < D.size) (h' : 0 < D'.size)
    {K : Set D.Surface}, IsCompact K → ∃ L : Set D'.Surface, IsCompact L ∧
      ∀ {L' : Set D'.Surface} (C' : D'.Capping L'), IsCompact L' → L ⊆ L' →
        ∃ C : D.Capping K,
          KeepsTwistedGroups (cappedCharRule C h) (cappedIn O C h) (cappedCharRule C' h')
              (cappedIn O C' h') ∧
            KeepsTwistedGroups (cappedCharRule C' h') (cappedIn O C' h') (cappedCharRule C h)
              (cappedIn O C h)

omit [Nonempty D.Surface] in
/-- All cappings around a compact core have the same twisted groups. -/
def HasTwistedCore (O : Set γ.Spinc) (D : BalancedDiagram γ) : Prop :=
  ∀ [Nonempty D.Surface] (h : 0 < D.size), ∃ K₀ : Set D.Surface, IsCompact K₀ ∧
    ∀ {K K' : Set D.Surface} (C : D.Capping K) (C' : D.Capping K'), K₀ ⊆ C.map.source →
      K₀ ⊆ C'.map.source →
        KeepsTwistedGroups (cappedCharRule C h) (cappedIn O C h) (cappedCharRule C' h)
          (cappedIn O C' h)

/-- **The groups are carried** to a diagram with circles whose large cappings have the twisted
groups of cappings of the first. -/
theorem HasTwistedGroupsIn.of_carries {G : Character M → ModuleCat.{0} ℤ}
    (hG : HasTwistedGroupsIn O G D) (h : 0 < D.size) (h' : 0 < D'.size)
    (hcar : CarriesTwistedGroups O D D') : HasTwistedGroupsIn O G D' := by
  refine ⟨fun h0 => absurd h0 h'.ne', fun _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := hG.2 h
  obtain ⟨L, hL, hpartner⟩ := hcar h h' hK
  refine ⟨L, hL, fun {L'} C' hL' hLL' => ?_⟩
  obtain ⟨C, hC, -⟩ := hpartner C' hL' hLL'
  exact hC G (hgroup C hK Subset.rfl)

/-- **The groups are carried to a diagram with a core**, some capping of which has the twisted
groups of a capping of the first diagram around any compact sets. -/
theorem HasTwistedGroupsIn.of_core {G : Character M → ModuleCat.{0} ℤ}
    (hG : HasTwistedGroupsIn O G D) (h : 0 < D.size) (h' : 0 < D'.size)
    (hcore : HasTwistedCore O D')
    (hcap : ∀ {K : Set D.Surface} (_ : IsCompact K) {K₁ : Set D'.Surface} (_ : IsCompact K₁),
      ∃ (C : D.Capping K) (C' : D'.Capping K₁), KeepsTwistedGroups (cappedCharRule C h)
        (cappedIn O C h) (cappedCharRule C' h') (cappedIn O C' h')) :
    HasTwistedGroupsIn O G D' := by
  refine ⟨fun h0 => absurd h0 h'.ne', fun _ => ?_⟩
  obtain ⟨K, hK, hgroup⟩ := hG.2 h
  obtain ⟨K₁, hK₁, hsame⟩ := hcore h'
  refine ⟨K₁, hK₁, fun {L} C'' _ hL => ?_⟩
  obtain ⟨C, C', hC⟩ := hcap hK hK₁
  exact (hC.trans (hsame C' C'' C'.subset_source (hL.trans C''.subset_source))) G
    (hgroup C hK Subset.rfl)

omit [Nonempty D.Surface] in
/-- Carrying twisted groups composes through a diagram with circles. -/
theorem CarriesTwistedGroups.trans [Nonempty D'.Surface] (h' : 0 < D'.size)
    (h₁ : CarriesTwistedGroups O D D') (h₂ : CarriesTwistedGroups O D' D'') :
    CarriesTwistedGroups O D D'' := by
  intro _ _ hs hs'' K hK
  obtain ⟨L, hL, hp₁⟩ := h₁ hs h' hK
  obtain ⟨L₂, hL₂, hp₂⟩ := h₂ h' hs'' hL
  refine ⟨L₂, hL₂, fun {L'} C'' hL' hsub => ?_⟩
  obtain ⟨C', hC', hback'⟩ := hp₂ C'' hL' hsub
  obtain ⟨C, hC, hback⟩ := hp₁ C' hL Subset.rfl
  exact ⟨C, hC.trans hC', hback'.trans hback⟩

/-- **The core passes** to a diagram whose large cappings have the twisted groups of cappings of a
diagram with a core. -/
theorem HasTwistedCore.of_carries (hs : 0 < D.size) (hcore : HasTwistedCore O D)
    (hcar : CarriesTwistedGroups O D D') : HasTwistedCore O D' := by
  intro _ hs'
  obtain ⟨K₀, hK₀, hsame⟩ := hcore hs
  obtain ⟨L, hL, hp⟩ := hcar hs hs' hK₀
  refine ⟨L, hL, fun {K K'} C C' hC hC' => ?_⟩
  obtain ⟨E, -, hE⟩ := hp (cappingAround C hC) hL Subset.rfl
  obtain ⟨E', hE', -⟩ := hp (cappingAround C' hC') hL Subset.rfl
  exact (hE.trans (hsame E E' E.subset_source E'.subset_source)).trans hE'

end FurtherNotions.SuturedTransfer

end
