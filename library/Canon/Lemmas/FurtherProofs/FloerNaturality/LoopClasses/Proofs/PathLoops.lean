/-
The actions of loops on the complexes of all paths.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.Transport
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.LowLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.MarkedLoops

/-!
# The actions of loops on the complexes of all paths

Finitely many points off the circles of a pointed diagram act on the complexes of all paths over all
marked surfaces.  The classes of these maps commute with the identifications of the complexes.

## Main definitions

* `FurtherProofs.FloerNaturality.pathLoop`: the action.

## Main results

* `FurtherProofs.FloerNaturality.pathLoop_comp_pathIso`,
  `FurtherProofs.FloerNaturality.pathLoop_comp_transport`: it commutes with the identifications.
-/

open CategoryTheory Set Function Filter HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open FurtherTheory.RibbonMaps (loopDiscs)
open scoped Manifold ContDiff ENNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Endomorphisms that correspond to each other by two morphisms do so by their composite. -/
theorem comp_comp_comm {C : Type*} [Category C] {A B B' : C} {a : A ⟶ A} {b : B ⟶ B} {b' : B' ⟶ B'}
    {e : A ⟶ B} {e' : B ⟶ B'} (h : a ≫ e = e ≫ b) (h' : b ≫ e' = e' ≫ b') :
    a ≫ e ≫ e' = (e ≫ e') ≫ b' := by
  rw [← Category.assoc, h, Category.assoc, h', Category.assoc]

/-- Composites with isomorphisms are equal, when the objects are only equal. -/
theorem sigma_comp_hom_eq {C : Type*} [Category C] {A A' B B' : C} {a : A ⟶ A} {a' : A' ⟶ A'}
    {e : A ≅ B} {e' : A' ≅ B'} (ha : (⟨A, a⟩ : Σ Z : C, Z ⟶ Z) = ⟨A', a'⟩)
    (he : (⟨(A, B), e⟩ : Σ Z : C × C, Z.1 ≅ Z.2) = ⟨(A', B'), e'⟩) :
    (⟨(A, B), a ≫ e.hom⟩ : Σ Z : C × C, Z.1 ⟶ Z.2) = ⟨(A', B'), a' ≫ e'.hom⟩ := by
  obtain ⟨rfl, ha⟩ := Sigma.mk.inj ha
  obtain ⟨h, he⟩ := Sigma.mk.inj he
  obtain rfl : B = B' := congrArg Prod.snd h
  rw [eq_of_heq ha, eq_of_heq he]

/-- Endomorphisms with the same coefficients are equal. -/
theorem sigma_endMk_eq {G R : Type} [CommRing R] {L : Set ℤ} {a a' c c' : G → G → ℤ → R} {h h'}
    (ha : a = a') (hc : c = c') :
    (⟨.ofCoefficients a L, VariableComplex.homMk (C := .ofCoefficients a L)
        (C' := .ofCoefficients a L) (levelMap c L) h⟩ : Σ Z : VariableComplex.{0, 0} R, Z ⟶ Z) =
      ⟨.ofCoefficients a' L, VariableComplex.homMk (C := .ofCoefficients a' L)
        (C' := .ofCoefficients a' L) (levelMap c' L) h'⟩ := by
  subst ha hc
  rfl

variable {D : PointedDiagram} {S : Set D.Generator} (m : Fin D.k) (f : Flavour)
  [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) (hS : IsDiscSetting D f S) {ι : Type*} [Fintype ι]
  {q : ι → D.Surface} (hq : ∀ c, q c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
  {A : AnalyticData D} {X : MarkedSurface D.Surface}

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The weighted discs, with the generators read in the marked surface. -/
theorem levelMap_comp_relabel_loops (P : (markedDiagram D X).target.Path D.d) :
    levelMap (setLoops (D := markedDiagram D X) m (X.map ∘ q) P (markedGenerator D X '' S))
        f.levels ∘ₗ relabel (ZMod 2) f.levels ((markedGenerator D X).image S) =
      relabel (ZMod 2) f.levels ((markedGenerator D X).image S) ∘ₗ
        levelMap (markedLoops m S q X P) f.levels :=
  levelMap_comp_lmapDomain _ _ (fun _ _ _ => rfl) _

include hk hS hq

/-- The weighted discs are a chain map. -/
theorem isEquivariantChainMap_markedLoops (r : LowPath A 3 S X) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X r.1) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X r.1) f.levels)
      (levelMap (markedLoops m S q X r.1) f.levels) := by
  have h := isEquivariantChainMap_setLoops (D := markedDiagram D X) (q := X.map ∘ q) hk m
    (isDiscSetting_marked X hS) (fun c => offCurves_marked (D := D) X ▸ mem_image_of_mem _ (hq c))
    r.2.1 r.2.2
  exact (areEquivariantlyHomotopic_relabel ((markedGenerator D X).image S)
    ((markedGenerator D X).image S) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (levelMap_comp_relabel_loops m f r.1) (levelMap_comp_relabel_loops m f r.1) h.homotopic).1

/-- The action of finitely many points on the complex of a path. -/
def pathLoop (r : PathDatum S X) : lowComplex m f S X r.2.1 ⟶ lowComplex m f S X r.2.1 :=
  VariableComplex.homMk (C := lowComplex m f S X r.2.1) (C' := lowComplex m f S X r.2.1)
    (levelMap (markedLoops m S q X r.2.1) f.levels)
    (isEquivariantChainMap_markedLoops m f hk hS hq r.2)

/-- It commutes with the isomorphisms for one data. -/
theorem pathLoop_comp_lowIso (r r' : LowPath A 3 S X) :
    pathLoop m f hk hS hq ⟨A, r⟩ ≫ (lowIso m f hk hS r r').hom =
      (lowIso m f hk hS r r').hom ≫ pathLoop m f hk hS hq ⟨A, r'⟩ := by
  obtain ⟨K, hK⟩ := r.exists_joining r'
  rw [← homMk_joining hk hS hK]
  refine ((VariableComplex.homMk_eq_iff _ _).2 ?_).symm
  have h := comp_setLoops (D := markedDiagram D X) (q := X.map ∘ q) hk m
    (isDiscSetting_marked X hS)
    (fun c => offCurves_marked (D := D) X ▸ mem_image_of_mem _ (hq c)) hK
  exact areEquivariantlyHomotopic_relabel (L := f.levels) ((markedGenerator D X).image S)
    ((markedGenerator D X).image S) (a := markedCount m S X r.1) (a' := markedCount m S X r'.1)
    (b := setCount (markedDiagram D X) m r.1 (markedGenerator D X '' S))
    (b' := setCount (markedDiagram D X) m r'.1 (markedGenerator D X '' S))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    (comp_comp_eq (levelMap_comp_relabel K) (levelMap_comp_relabel_loops m f r'.1))
    (comp_comp_eq (levelMap_comp_relabel_loops m f r.1) (levelMap_comp_relabel K)) h

/-- **The action commutes** with the isomorphisms over one marked surface. -/
theorem pathLoop_comp_pathIso (r r' : PathDatum S X) :
    pathLoop m f hk hS hq r ≫ (pathIso m f hk hS r r').hom =
      (pathIso m f hk hS r r').hom ≫ pathLoop m f hk hS hq r' := by
  obtain ⟨P, hP, h, h', -⟩ := exists_common S X r.1 r'.1 r'.1
  rw [pathIso_eq m f hk hS r r' hP h h']
  exact comp_comp_comm (pathLoop_comp_lowIso m f hk hS hq r.2 ⟨P, h, hP⟩)
    (pathLoop_comp_lowIso m f hk hS hq (A := r'.1) ⟨P, h', hP⟩ r'.2)

omit hS in
/-- **The action commutes** with the identifications over different marked surfaces. -/
theorem pathLoop_comp_transport (hS : IsClassClosed D S) (hord : HasDomainOrder D S)
    {Y : MarkedSurface D.Surface} (r : PathDatum S X) (r' : PathDatum S Y) :
    pathLoop m f hk (hord.isDiscSetting hS) hq r ≫ (transport m f hk hS hord r r').hom =
      (transport m f hk hS hord r r').hom ≫ pathLoop m f hk (hord.isDiscSetting hS) hq r' := by
  have hS' := hord.isDiscSetting (f := f) hS
  have key : (pathFamily m f hk hS hord).IsCoherentMap (pathFamily m f hk hS hord)
      fun Z r q => pathLoop m f hk hS' hq r ≫ (pathIso m f hk hS' r q).hom := by
    refine ⟨fun Z r r' p => ?_, fun Z r p p' => ?_, fun {c r p} hr hp => ?_⟩
    · refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ (pathIso m f hk hS' r' p).hom)
        (pathLoop_comp_pathIso m f hk hS' hq r r').symm).trans ((Category.assoc _ _ _).trans ?_)
      exact congrArg (fun e => pathLoop m f hk hS' hq r ≫ e.hom) (pathIso_trans m f hk hS' r r' p)
    · exact (Category.assoc _ _ _).trans (congrArg (fun e => pathLoop m f hk hS' hq r ≫ e.hom)
        (pathIso_trans m f hk hS' r p p'))
    · have h₁ := (pathFamily m f hk hS hord).eventually_iso_eq hr hp
      obtain ⟨A, r, rfl, hr⟩ := hr
      filter_upwards [h₁, eventually_markedCount_eq hk m hS hord hr,
        eventually_markedLoops_eq (q := q) (m := m) hk hS hord hr] with t h₁ h₂ h₃
      exact sigma_comp_hom_eq (sigma_endMk_eq h₂ h₃) h₁
  have h := symm_trans_comp_eq
    (key.comp_coneIso (hF := isCone_pathFamily m f hk hS hord)
      (hG := isCone_pathFamily m f hk hS hord) (isConeIso_baseIso m f hk hS hord)
      (isConeIso_baseIso m f hk hS hord) X r r)
    (key.comp_coneIso (hF := isCone_pathFamily m f hk hS hord)
      (hG := isCone_pathFamily m f hk hS hord) (isConeIso_baseIso m f hk hS hord)
      (isConeIso_baseIso m f hk hS hord) Y r' r')
  have e : ∀ {Z} (r : PathDatum S Z), pathLoop m f hk hS' hq r ≫ (pathIso m f hk hS' r r).hom =
      pathLoop m f hk hS' hq r := fun r =>
    (congrArg (fun e => pathLoop m f hk hS' hq r ≫ e.hom)
      (pathIso_data m f hk hS' r r.2.2.1)).trans (Category.comp_id _)
  exact (congrArg (· ≫ (transport m f hk hS hord r r').hom) (e r)).symm.trans
    (h.symm.trans (congrArg ((transport m f hk hS hord r r').hom ≫ ·) (e r')))

end FurtherProofs.FloerNaturality
