/-
The classes of the maps of a rule.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CornerMaps.Proofs.CornerRules

/-!
# The classes of the maps of a rule

The maps of a rule for two pairs of families have one class between the complexes of any two paths
over one marked surface.  When the maps do not change along marked surfaces, these classes commute
with the identifications of the complexes over different marked surfaces.

## Main definitions

* `FurtherProofs.FloerNaturality.PathMaps`: morphisms between the complexes of all paths.
* `FurtherProofs.FloerNaturality.IsRuleHom`: the classes of the maps of a rule.

## Main results

* `FurtherProofs.FloerNaturality.IsLocalRule.exists_isRuleHom`: they exist.
* `FurtherProofs.FloerNaturality.IsRuleHom.comp_eq`: composites for any two paths.
* `FurtherProofs.FloerNaturality.IsRuleHom.transport_comp`: they do not depend on the marked
  surface.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ} {M : MultiDiagram N} [Fact (1 ≤ (3 : ℝ≥0∞))] {a b a' b' a'' b'' : Fin N}
  (hab : a ≠ b) (hab' : a' ≠ b') {hab'' : a'' ≠ b''} (m : Fin M.k) (f : Flavour)
  (S : Set (M.Generator a b)) (S' : Set (M.Generator a' b')) {S'' : Set (M.Generator a'' b'')}

/-- Morphisms between the complexes of all paths over each marked surface, for two pairs of
families. -/
abbrev PathMaps : Type 1 := ∀ (Z : MarkedSurface M.Surface)
  (r : PathDatum (D := M.pair a b hab) S Z)
  (q : PathDatum (D := M.pair a' b' hab') S' Z), lowComplex (D := M.pair a b hab) m f S Z r.2.1 ⟶
    lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1

variable {f S S'} (V : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z →
  MarkedPath Z → ((S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S' × f.levels →₀ ZMod 2)) → Prop)
  {V' : ∀ Z : MarkedSurface M.Surface, MultiAnalyticData M → MarkedPath Z → MarkedPath Z →
    ((S' × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S'' × f.levels →₀ ZMod 2)) → Prop}
  (hk : M.k = 1) (hS : IsDiscSetting (M.pair a b hab) f S)
  (hS' : IsDiscSetting (M.pair a' b' hab') f S') {hS'' : IsDiscSetting (M.pair a'' b'' hab'') f S''}

/-- The rule `V` has maps over each marked surface. -/
def HasMaps : Prop := ∀ Z, ∃ (Δ : MultiAnalyticData M) (r : PathDatum (D := M.pair a b hab) S Z)
  (q : PathDatum (D := M.pair a' b' hab') S' Z) (φ : _),
    (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)).IsPath r.2.1 ∧
    (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')).IsPath q.2.1 ∧
    V Z Δ r.2.1 q.2.1 φ

variable {hab hab'}

/-- The morphisms `g` commute with continuation maps and are the classes of the maps of the rule
`V`. -/
structure IsRuleHom (g : PathMaps hab hab' m f S S') : Prop where
  /-- They do not change with continuation maps before them. -/
  pathIso_comp : ∀ {Z} (r r' : PathDatum (D := M.pair a b hab) S Z)
    (q : PathDatum (D := M.pair a' b' hab') S' Z),
      (pathIso (D := M.pair a b hab) m f hk hS r r').hom ≫ g Z r' q = g Z r q
  /-- They do not change with continuation maps after them. -/
  comp_pathIso : ∀ {Z} (r : PathDatum (D := M.pair a b hab) S Z)
    (q q' : PathDatum (D := M.pair a' b' hab') S' Z),
      g Z r q ≫ (pathIso (D := M.pair a' b' hab') m f hk hS' q q').hom = g Z r q'
  /-- They are the classes of the maps of the rule. -/
  eq_homMk : ∀ {Z Δ} {r : PathDatum (D := M.pair a b hab) S Z}
    {q : PathDatum (D := M.pair a' b' hab') S' Z} {φ},
      (markedData (D := M.pair a b hab) Z (Δ.pairData a b hab)).IsPath r.2.1 →
      (markedData (D := M.pair a' b' hab') Z (Δ.pairData a' b' hab')).IsPath q.2.1 →
      V Z Δ r.2.1 q.2.1 φ → ∃ h, g Z r q = VariableComplex.homMk
        (C := lowComplex (D := M.pair a b hab) m f S Z r.2.1)
        (C' := lowComplex (D := M.pair a' b' hab') m f S' Z q.2.1) φ h

variable {m V hk hS hS'}

/-- **The classes of the maps of a rule.** -/
theorem IsLocalRule.exists_isRuleHom (hV : IsLocalRule hab hab' m V) (h : HasMaps hab hab' V) :
    ∃ g, IsRuleHom m V hk hS hS' g := by
  choose Δ r₀ q₀ φ hr hq hφ using h
  have hc := fun Z => hV.isEquivariantChainMap hk hS hS' (hr Z) (hq Z) (hφ Z)
  refine ⟨fun Z r q => (pathIso (D := M.pair a b hab) m f hk hS r (r₀ Z)).hom ≫
    VariableComplex.homMk (C := lowComplex (D := M.pair a b hab) m f S Z (r₀ Z).2.1)
      (C' := lowComplex (D := M.pair a' b' hab') m f S' Z (q₀ Z).2.1) (φ Z) (hc Z) ≫
        (pathIso (D := M.pair a' b' hab') m f hk hS' (q₀ Z) q).hom, fun {Z} r r' q => ?_,
          fun {Z} r q q' => ?_, fun {Z Δ' r q ψ} hr' hq' hψ => ?_⟩
  · rw [← pathIso_trans (D := M.pair a b hab) m f hk hS r r' (r₀ Z)]
    simp only [Iso.trans_hom, Category.assoc]
  · rw [← pathIso_trans (D := M.pair a' b' hab') m f hk hS' (q₀ Z) q q']
    simp only [Iso.trans_hom, Category.assoc]
  · refine ⟨hV.isEquivariantChainMap hk hS hS' hr' hq' hψ, ?_⟩
    have h := hV.pathIso_comp hk hS hS' (hr Z) (hq Z) hr' hq' (hφ Z) hψ (h := hc Z)
      (h' := hV.isEquivariantChainMap hk hS hS' hr' hq' hψ)
    refine (congrArg (_ ≫ ·) h.symm).trans ?_
    have e := congrArg Iso.hom ((pathIso_trans (D := M.pair a b hab) m f hk hS r (r₀ Z) r).trans
      (pathIso_data (D := M.pair a b hab) m f hk hS r r.2.2.1))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e).trans (Category.id_comp _))

namespace IsRuleHom

variable {g g' : PathMaps hab hab' m f S S'} (hg : IsRuleHom m V hk hS hS' g)
include hg

/-- The morphisms for two paths determine all of them over one marked surface. -/
theorem conj_eq {Z : MarkedSurface M.Surface} (r r₀ : PathDatum (D := M.pair a b hab) S Z)
    (q q₀ : PathDatum (D := M.pair a' b' hab') S' Z) :
    (pathIso (D := M.pair a b hab) m f hk hS r r₀).hom ≫ g Z r₀ q₀ ≫
      (pathIso (D := M.pair a' b' hab') m f hk hS' q₀ q).hom = g Z r q := by
  rw [hg.comp_pathIso, hg.pathIso_comp]

/-- Composites for two paths determine all of them over one marked surface. -/
theorem conj_comp_eq {g' : PathMaps hab' hab'' m f S' S''} (hg' : IsRuleHom m V' hk hS' hS'' g')
    {Z : MarkedSurface M.Surface} (r r₀ : PathDatum (D := M.pair a b hab) S Z)
    (q q₀ : PathDatum (D := M.pair a' b' hab') S' Z)
    (t t₀ : PathDatum (D := M.pair a'' b'' hab'') S'' Z) :
    (pathIso (D := M.pair a b hab) m f hk hS r r₀).hom ≫ (g Z r₀ q₀ ≫ g' Z q₀ t₀) ≫
      (pathIso (D := M.pair a'' b'' hab'') m f hk hS'' t₀ t).hom = g Z r q ≫ g' Z q t := by
  rw [Category.assoc, hg'.comp_pathIso, ← Category.assoc, hg.pathIso_comp, ← hg.comp_pathIso r q q₀,
    Category.assoc, hg'.pathIso_comp]

/-- The classes of the maps of a rule are unique. -/
theorem eq (hg' : IsRuleHom m V hk hS hS' g') (hV : HasMaps hab hab' V) : g = g' :=
  funext fun Z => funext fun r => funext fun q => by
    obtain ⟨Δ, r₀, q₀, φ, hr, hq, hφ⟩ := hV Z
    obtain ⟨h₁, e₁⟩ := hg.eq_homMk hr hq hφ
    obtain ⟨h₂, e₂⟩ := hg'.eq_homMk hr hq hφ
    rw [← hg.conj_eq r r₀ q q₀, e₁, ← e₂, hg'.conj_eq]

end IsRuleHom

/-- **The classes of the maps of a rule** do not depend on the marked surface. -/
theorem IsRuleHom.transport_comp {hS : IsClassClosed (M.pair a b hab) S}
    {hord : HasDomainOrder (M.pair a b hab) S} {hS' : IsClassClosed (M.pair a' b' hab') S'}
    {hord' : HasDomainOrder (M.pair a' b' hab') S'} {g : PathMaps hab hab' m f S S'}
    (hg : IsRuleHom m V hk (hord.isDiscSetting hS) (hord'.isDiscSetting hS') g)
    (hV : IsCornerRule hab hab' m V) (h : HasMaps hab hab' V) {X Y : MarkedSurface M.Surface}
    (r : PathDatum (D := M.pair a b hab) S X) (r' : PathDatum (D := M.pair a b hab) S Y)
    (q : PathDatum (D := M.pair a' b' hab') S' X) (q' : PathDatum (D := M.pair a' b' hab') S' Y) :
    (transport (D := M.pair a b hab) m f hk hS hord r r').hom ≫ g Y r' q' =
      g X r q ≫ (transport (D := M.pair a' b' hab') m f hk hS' hord' q q').hom := by
  obtain ⟨g', hg', hφ⟩ := hV.exists_isCoherentMap hk hS hord hS' hord'
  have key : IsRuleHom m V hk (hord.isDiscSetting hS) (hord'.isDiscSetting hS') g' :=
    ⟨fun r r' q => hg'.iso_comp _ r r' q, fun r q q' => hg'.comp_iso _ r q q',
      fun hr hq h => hφ _ _ _ _ _ hr hq h⟩
  rw [hg.eq key h]
  exact FurtherProofs.FloerNaturality.transport_comp hg' r r' q q'

end FurtherProofs.FloerNaturality
