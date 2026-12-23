/-
The paths of all analytic data over all marked surfaces form a coherent family.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.LowFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.TwoData
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.CommonPaths

/-!
# The paths of all analytic data

The complexes of the paths of one pointed diagram, for all its analytic data and over all marked
surfaces, form a coherent family in the homotopy category.  Two data are compared with a path that
belongs to both.

## Main definitions

* `FurtherProofs.FloerNaturality.PathDatum`: the paths of all data over a marked surface.
* `FurtherProofs.FloerNaturality.pathFamily`: the family of their complexes.

## Main results

* `FurtherProofs.FloerNaturality.pathIso_eq`: the isomorphism of two paths through a common one.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherTheory.FloerNaturality.CoherentFamily

/-- Composites of equal isomorphisms are equal, when the objects are only equal. -/
theorem sigma_comp_eq {C : Type*} [Category C] {A B Z A' B' Z' : C} {f : A ≅ B} {g : B ≅ Z}
    {f' : A' ≅ B'} {g' : B' ≅ Z'}
    (hf : (⟨(A, B), f⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(A', B'), f'⟩)
    (hg : (⟨(B, Z), g⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(B', Z'), g'⟩) :
    (⟨(A, Z), f ≪≫ g⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(A', Z'), f' ≪≫ g'⟩ := by
  obtain ⟨h, hf⟩ := Sigma.mk.inj hf
  obtain ⟨h', hg⟩ := Sigma.mk.inj hg
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain rfl : Z = Z' := congrArg Prod.snd h'
  rw [eq_of_heq hf, eq_of_heq hg]

end FurtherTheory.FloerNaturality.CoherentFamily

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} [Fact (1 ≤ (3 : ℝ≥0∞))] {A A' : AnalyticData D} (S : Set D.Generator)
  {X : MarkedSurface D.Surface}

/-- The paths of all data over a marked surface that are regular in low index on `S`. -/
abbrev PathDatum (X : MarkedSurface D.Surface) : Type := Σ A : AnalyticData D, LowPath A 3 S X

variable {S} (m : Fin D.k) (f : Flavour) (hk : D.k = 1)

section Iso

variable (hS : IsDiscSetting D f S)

include hk hS in
/-- Continuation maps over a marked surface do not depend on the data. -/
theorem joining_homotopic_marked {P P' : (markedDiagram D X).target.Path D.d}
    {K K' : ℝ → (markedDiagram D X).target.Path D.d} {T T' : ℝ}
    (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) K P P' T)
    (h' : IsLowRegularJoining (markedData X A') 3 (markedGenerator D X '' S) K' P P' T') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P') f.levels)
      (levelMap (markedStrips m S X K) f.levels) (levelMap (markedStrips m S X K') f.levels) := by
  have H := joining_homotopic (D := markedDiagram D X) hk m (isDiscSetting_marked X hS) h h'
  exact areEquivariantlyHomotopic_relabel (L := f.levels) ((markedGenerator D X).image S)
    ((markedGenerator D X).image S) (a := markedCount m S X P) (a' := markedCount m S X P')
    (b := setCount (markedDiagram D X) m P (markedGenerator D X '' S))
    (b' := setCount (markedDiagram D X) m P' (markedGenerator D X '' S))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (levelMap_comp_relabel K) (levelMap_comp_relabel K') H

/-- The isomorphism of two paths does not depend on the data. -/
theorem lowIso_eq {P P' : (markedDiagram D X).target.Path D.d} (hP : (markedData X A).IsPath P ∧
      IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P)
    (hP' : (markedData X A).IsPath P' ∧
      IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P')
    (hQ : (markedData X A').IsPath P) (hQ' : (markedData X A').IsPath P') :
    lowIso m f hk hS (A := A) ⟨P, hP⟩ ⟨P', hP'⟩ =
      lowIso m f hk hS (A := A') ⟨P, hQ, hP.2⟩ ⟨P', hQ', hP'.2⟩ := by
  obtain ⟨K, hK⟩ := LowPath.exists_joining (A := A) ⟨P, hP⟩ ⟨P', hP'⟩
  obtain ⟨K', hK'⟩ := LowPath.exists_joining (A := A') ⟨P, hQ, hP.2⟩ ⟨P', hQ', hP'.2⟩
  refine Iso.ext ((homMk_joining hk hS hK).symm.trans (Eq.trans ?_
    (homMk_joining hk hS hK')))
  exact (VariableComplex.homMk_eq_iff _ _).2 (joining_homotopic_marked m f hk hS hK hK')

/-- The isomorphism of a path with itself. -/
theorem lowIso_self (r : LowPath A 3 S X) : lowIso m f hk hS r r = Iso.refl _ := by
  have h := lowIso_trans m f hk hS r r r
  exact Iso.ext (by simpa using congrArg (fun e => (lowIso m f hk hS r r).inv ≫ e.hom) h)

omit hk hS in
/-- Three data have a common path. -/
theorem exists_common (S : Set D.Generator) (X : MarkedSurface D.Surface)
    (A A' A'' : AnalyticData D) : ∃ P : (markedDiagram D X).target.Path D.d,
      IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P ∧
        (markedData X A).IsPath P ∧ (markedData X A').IsPath P ∧ (markedData X A'').IsPath P :=
  (exists_isPath_forall (by norm_num) ENNReal.ofNat_ne_top ![A, A', A''] X).imp fun _ h =>
    ⟨h.2, h.1 0, h.1 1, h.1 2⟩

/-- The isomorphism of two paths of any data: through a common path. -/
def pathIso (r r' : PathDatum S X) :
    lowComplex m f S X r.2.1 ≅ lowComplex m f S X r'.2.1 :=
  have h := (exists_common S X r.1 r'.1 r'.1).choose_spec
  lowIso m f hk hS r.2 ⟨_, h.2.1, h.1⟩ ≪≫ lowIso m f hk hS ⟨_, h.2.2.1, h.1⟩ r'.2

/-- Every common path gives this isomorphism. -/
theorem pathIso_eq (r r' : PathDatum S X) {P : (markedDiagram D X).target.Path D.d}
    (hP : IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P)
    (h : (markedData X r.1).IsPath P) (h' : (markedData X r'.1).IsPath P) :
    pathIso m f hk hS r r' =
      lowIso m f hk hS r.2 ⟨P, h, hP⟩ ≪≫ lowIso m f hk hS ⟨P, h', hP⟩ r'.2 := by
  have h₀ := (exists_common S X r.1 r'.1 r'.1).choose_spec
  rw [← lowIso_trans m f hk hS r.2 ⟨_, h₀.2.1, h₀.1⟩ ⟨P, h, hP⟩, Iso.trans_assoc,
    lowIso_eq m f hk hS ⟨h₀.2.1, h₀.1⟩ ⟨h, hP⟩ h₀.2.2.1 h', lowIso_trans]
  rfl

/-- The isomorphisms compose. -/
theorem pathIso_trans (r r' r'' : PathDatum S X) :
    pathIso m f hk hS r r' ≪≫ pathIso m f hk hS r' r'' =
      pathIso m f hk hS r r'' := by
  obtain ⟨P, hP, h, h', h''⟩ := exists_common S X r.1 r'.1 r''.1
  rw [pathIso_eq m f hk hS r r' hP h h', pathIso_eq m f hk hS r' r'' hP h' h'',
    pathIso_eq m f hk hS r r'' hP h h'', Iso.trans_assoc,
    ← Iso.trans_assoc (lowIso m f hk hS ⟨P, h', hP⟩ r'.2), lowIso_trans, lowIso_self,
    Iso.refl_trans]

/-- Other data of one path give the identity. -/
theorem pathIso_data (r : PathDatum S X) (h : (markedData X A).IsPath r.2.1) :
    pathIso m f hk hS r ⟨A, r.2.1, h, r.2.2.2⟩ = Iso.refl _ :=
  (pathIso_eq m f hk hS r ⟨A, r.2.1, h, r.2.2.2⟩ r.2.2.2 r.2.2.1 h).trans
    ((congrArg₂ Iso.trans (lowIso_self m f hk hS r.2)
      (lowIso_self m f hk hS (A := A) ⟨r.2.1, h, r.2.2.2⟩)).trans (Iso.refl_trans _))

end Iso

variable (hS : IsClassClosed D S) (hord : HasDomainOrder D S)

/-- The paths `r` over the points of a curve of marked surfaces are paths of one data and continuous
at the time zero. -/
def IsContinuousDatum (c : ℝ → MarkedSurface D.Surface) (r : ∀ t, PathDatum S (c t)) : Prop :=
  ∃ (A : AnalyticData D) (q : ∀ t, LowPath A 3 S (c t)), r = (fun t => ⟨A, q t⟩) ∧
    IsContinuousCurve A.nearDiagonal c fun t => (q t).1

/-- **The complexes of the paths of all data** over all marked surfaces. -/
def pathFamily : CoherentFamily (MarkedSurface D.Surface) (VariableComplex.{0, 0} (ZMod 2)) where
  Datum := PathDatum S
  obj r := lowComplex m f S _ r.2.1
  iso := pathIso m f hk (hord.isDiscSetting hS)
  iso_trans := pathIso_trans m f hk (hord.isDiscSetting hS)
  IsContinuous := IsContinuousDatum
  eventually_iso_eq {c r r'} := by
    rintro ⟨A, q, rfl, hq⟩ ⟨A', q', rfl, hq'⟩
    obtain ⟨P, hP, hlow, hc⟩ := exists_isPath_forall_curve (p := 3) (by norm_num)
      ENNReal.ofNat_ne_top ![A, A'] hk (fun x hx y h => (hS x y h).1 hx) hord hq.isSurfaceFamily
    have h₁ := (lowFamily hk m f hS hord A).eventually_iso_eq (c := c) (r := q)
      (r' := fun t => ⟨P t, hP 0 t, hlow t⟩) hq (hc 0)
    have h₂ := (lowFamily hk m f hS hord A').eventually_iso_eq (c := c)
      (r := fun t => ⟨P t, hP 1 t, hlow t⟩) (r' := q') (hc 1) hq'
    filter_upwards [h₁, h₂] with t h₁ h₂
    rw [pathIso_eq m f hk (hord.isDiscSetting hS) ⟨A, q t⟩ ⟨A', q' t⟩ (hlow t) (hP 0 t) (hP 1 t),
      pathIso_eq m f hk (hord.isDiscSetting hS) ⟨A, q 0⟩ ⟨A', q' 0⟩ (hlow 0) (hP 0 0) (hP 1 0)]
    exact CoherentFamily.sigma_comp_eq h₁ h₂

end FurtherProofs.FloerNaturality
