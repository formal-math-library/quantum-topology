/-
Triangle maps at a small translate over all marked surfaces.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CoherentPaths.Proofs.LowComplex
import Canon.Lemmas.FurtherProofs.FloerNaturality.OneDiagram.Proofs.CornerFamilies

/-!
# Triangle maps at a small translate over all marked surfaces

The triangles at the top of a small translate of the upper circles of a pointed diagram give maps to
the complexes of its paths, over every marked surface.  They are read on fixed sets of generators.

## Main results

* `FurtherProofs.FloerNaturality.UpperTranslate.exists_isRegularFamily`: bijective maps.
* `FurtherProofs.FloerNaturality.UpperTranslate.joining_comp`: a continuation map after a triangle
  map is a triangle map.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels FloerAnalysis.SymFamily
open FurtherTheory.FloerNaturality.Associativity (discs triangles)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality.UpperTranslate

variable {D : PointedDiagram} {A : AnalyticData D} {S : Set D.Generator} (U : UpperTranslate A S)
  (X : MarkedSurface D.Surface)

/-- The multi-diagram of the upper translate. -/
abbrev multi : MultiDiagram 3 := (twoFamilies D).addFamily U.isFurther

/-- Its data over a marked surface. -/
abbrev dataAt : MultiAnalyticData (markedMulti U.multi X) :=
  markedMultiData (M := U.multi) X U.data

/-- The data of the pair of the diagram. -/
abbrev pairAt : AnalyticData (markedDiagram D X) :=
  (U.dataAt X).pairData 0 1 (by decide)

/-- They have the metric of the data. -/
theorem metric_pairAt : (U.pairAt X).metric = (markedData X A).metric :=
  eq_metric_markedData (D := D) (Y := X) (A := A) fun x v w =>
    (metric_markedMultiData (M := U.multi) X U.data x v w).trans (by rw [U.metric_eq])

/-- Their open set is smaller than that of the data. -/
theorem nearDiagonal_pairAt : (U.pairAt X).nearDiagonal ⊆ (markedData X A).nearDiagonal := by
  rw [nearDiagonal_markedData]
  exact image_mono U.nearDiagonal_subset

variable {X}

/-- The paths of the diagram are paths of these data. -/
theorem isPath {P : (markedDiagram D X).target.Path D.d} (h : (markedData X A).IsPath P) :
    (U.pairAt X).IsPath P :=
  (U.pairAt X).toNearlySymmetricData.isPath_of_subset (U.nearDiagonal_pairAt X)
    (U.metric_pairAt X ▸ h)

variable (m : Fin D.k) (f : Flavour)

/-- The numbers of discs between the points of the lower circles and the translate. -/
abbrev sideCount (X : MarkedSurface D.Surface) (P : (markedMulti U.multi X).PathOn)
    (x y : U.gens) : ℤ → ZMod 2 :=
  discs (D := markedMulti U.multi X) m P (markedPoint U.multi X 0 2 x.1)
    (markedPoint U.multi X 0 2 y.1)

/-- The numbers of triangles at the top of the translate. -/
abbrev cornerCount (X : MarkedSurface D.Surface) (K : (markedMulti U.multi X).FamilyOn)
    (x : U.gens) (v : S) : ℤ → ZMod 2 :=
  triangles (D := markedMulti U.multi X) m K (markedPoint U.multi X 0 2 x.1)
    (markedPoint U.multi X 2 1 U.top) (markedPoint U.multi X 0 1 v.1)

variable [Fact (1 ≤ (3 : ℝ≥0∞))]

variable (hk : D.k = 1)

include hk

/-- **The corner of the translate** over a marked surface. -/
theorem isTriangleCorner {J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn}
    (h₁ : (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2))
    (h₂ : (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1)) :
    IsTriangleCorner (U.dataAt X) 3 m f J (markedPoint U.multi X 0 2 '' U.gens) univ
      (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 2 1 U.top) (by decide) (by decide)
      (by decide) := by
  have H := isWaveTranslate_marked X U.isWaveTranslate
  have hθ := markedPoint_top X U.isWaveTranslate U.top_eq
  have hSS := matchesAlong_marked X U.matchesAlong
  have hS : IsDiscSetting ((markedMulti U.multi X).pair 0 2 (by decide)) f
      (markedPoint U.multi X 0 2 '' U.gens) :=
    (hasDomainOrder_marked (D := U.multi.pair 0 2 (by decide)) X U.hasDomainOrder).isDiscSetting
      (isClassClosed_markedPoint X U.isClassClosed)
  exact isTriangleCorner_of_isWaveTranslate (D := markedMulti U.multi X) (U.dataAt X) (by decide)
    (by decide) (by decide) H hk hθ hS hSS m h₁ h₂

/-- **Bijective triangle maps** over a marked surface. -/
theorem exists_bijective : ∃ J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn,
    (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2) ∧
      (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1) ∧
        ∀ P, (U.pairAt X).IsPath P →
          IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P → ∃ φ,
            IsTriangleMap (U.dataAt X) 3 m f J (markedPoint U.multi X 0 2 '' U.gens) univ
              (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 2 1 U.top) P φ ∧
                Bijective φ := by
  have H := isWaveTranslate_marked X U.isWaveTranslate
  have hθ := markedPoint_top X U.isWaveTranslate U.top_eq
  have hSS := matchesAlong_marked X U.matchesAlong
  have hS : IsDiscSetting ((markedMulti U.multi X).pair 0 2 (by decide)) f
      (markedPoint U.multi X 0 2 '' U.gens) :=
    (hasDomainOrder_marked (D := U.multi.pair 0 2 (by decide)) X U.hasDomainOrder).isDiscSetting
      (isClassClosed_markedPoint X U.isClassClosed)
  exact exists_bijective_isTriangleMap (D := markedMulti U.multi X) (U.dataAt X) (by decide)
    (by decide) (by decide) H hk hθ hS hSS m

/-- The classes of triangles at the top are bounded. -/
theorem hasBoundedTriangles : HasBoundedTriangles (U.dataAt X) (markedPoint U.multi X 0 2 '' U.gens)
    {markedPoint U.multi X 2 1 U.top} (markedPoint U.multi X 0 1 '' S) := by
  have m : Fin D.k := ⟨0, by rw [hk]; exact one_pos⟩
  obtain ⟨J, h₁, h₂, -⟩ := U.exists_bijective (X := X) m Flavour.minus hk
  exact (U.isTriangleCorner m Flavour.minus hk h₁ h₂).hasBoundedTriangles
    (show (-1 : ℤ) < 0 by decide)

variable {m f}

omit hk [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- The triangle map, with the generators read in the marked surface. -/
theorem levelMap_corner (K : (markedMulti U.multi X).FamilyOn) :
    levelMap (restrictCoeff (fun x v => triangles (D := markedMulti U.multi X) m K x
        (markedPoint U.multi X 2 1 U.top) v) (markedPoint U.multi X 0 2 '' U.gens)
          (markedPoint U.multi X 0 1 '' S)) f.levels ∘ₗ
        relabel (ZMod 2) f.levels ((markedPoint U.multi X 0 2).image U.gens) =
      relabel (ZMod 2) f.levels ((markedGenerator D X).image S) ∘ₗ
        levelMap (U.cornerCount m X K) f.levels :=
  levelMap_comp_lmapDomain _ _ (fun _ _ _ => rfl) _

variable (m f) in
/-- **Bijective families** over a marked surface: at some regular paths every path of the diagram
has a regular family of triangles with a bijective map. -/
theorem exists_isRegularFamily : ∃ J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn,
    (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2) ∧
      (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1) ∧ ∀ r : LowPath A 3 S X, ∃ K,
        (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 r.1) 0 2 1 K ∧
          Bijective (levelMap (U.cornerCount m X K) f.levels) := by
  obtain ⟨J, h₁, h₂, hJ⟩ := U.exists_bijective (X := X) m f hk
  refine ⟨J, h₁, h₂, fun r => ?_⟩
  obtain ⟨φ, hφ, hb⟩ := hJ r.1 (U.isPath r.2.1) r.2.2
  obtain ⟨K, hK, rfl⟩ := hφ.exists_isRegularFamily trivial (U.hasBoundedTriangles hk)
  exact ⟨K, hK, bijective_of_comp_eq (U.levelMap_corner K) (bijective_relabel _)
    (bijective_relabel _) hb⟩

variable (hord : HasDomainOrder D S)
  {J : Fin 3 → Fin 3 → (markedMulti U.multi X).PathOn}
  (h₁ : (U.dataAt X).IsRegularPath 3 0 2 (by decide) (J 0 2))
  (h₂ : (U.dataAt X).IsRegularPath 3 2 1 (by decide) (J 2 1))
  {P P' : (markedDiagram D X).target.Path D.d}
  {K K' : (markedMulti U.multi X).FamilyOn}
  (hK : (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K)

omit hk hord h₁ h₂ in
/-- Regular families give triangle maps. -/
theorem isTriangleMap (hK : (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P) 0 2 1 K) :
    IsTriangleMap (U.dataAt X) 3 m f J (markedPoint U.multi X 0 2 '' U.gens) univ
      (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 2 1 U.top) P
      (levelMap (restrictCoeff (fun x v => triangles (D := markedMulti U.multi X) m K x
        (markedPoint U.multi X 2 1 U.top) v) (markedPoint U.multi X 0 2 '' U.gens)
          (markedPoint U.multi X 0 1 '' S)) f.levels) :=
  ⟨triangles m K, fun _ => ⟨K, hK, fun _ _ _ _ _ _ _ _ => rfl⟩, rfl⟩

include hk hord h₁ h₂ hK

/-- The triangle maps are equivariant chain maps. -/
theorem isEquivariantChainMap_corner (hP : (markedData X A).IsPath P)
    (hlow : IsLowRegular (D := markedDiagram D X) 3 (markedGenerator D X '' S) P) :
    IsEquivariantChainMap (lowerLevel (ZMod 2) U.gens f.levels)
      (levelDifferential (U.sideCount m X (J 0 2)) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P) f.levels)
      (levelMap (U.cornerCount m X K) f.levels) := by
  have hord₁ := (hasDomainOrder_marked (D := U.multi.pair 0 2 (by decide)) X
    U.hasDomainOrder).hasStrongDomainAntichain
  have hord₃ := (hasDomainOrder_marked X hord).hasStrongDomainAntichain
  have H := (U.isTriangleMap hK).isEquivariantChainMap (U.isTriangleCorner m f hk h₁ h₂)
    (by norm_num) ENNReal.ofNat_ne_top (fun _ => hord₁) (fun _ => hord₃) (U.isPath hP) hlow
  exact (areEquivariantlyHomotopic_relabel (L := f.levels)
    ((markedPoint U.multi X 0 2).image U.gens) ((markedGenerator D X).image S)
    (a := U.sideCount m X (J 0 2)) (a' := markedCount m S X P)
    (b := restrictCoeff (discs (D := markedMulti U.multi X) m (J 0 2))
      (markedPoint U.multi X 0 2 '' U.gens) (markedPoint U.multi X 0 2 '' U.gens))
    (b' := restrictCoeff (discs (D := markedMulti U.multi X) m P)
      (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 0 1 '' S))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (U.levelMap_corner K) (U.levelMap_corner K)
    H.homotopic).1

/-- **A continuation map after a triangle map.** -/
theorem joining_comp (hK' : (U.dataAt X).IsRegularFamily 3 (withTop J 0 1 P') 0 2 1 K')
    {N : ℝ → (markedDiagram D X).target.Path D.d} {T : ℝ}
    (h : IsLowRegularJoining (markedData X A) 3 (markedGenerator D X '' S) N P P' T) :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) U.gens f.levels)
      (levelDifferential (U.sideCount m X (J 0 2)) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P') f.levels)
      (levelMap (markedStrips m S X N) f.levels ∘ₗ levelMap (U.cornerCount m X K) f.levels)
      (levelMap (U.cornerCount m X K') f.levels) := by
  have hord₁ := (hasDomainOrder_marked (D := U.multi.pair 0 2 (by decide)) X
    U.hasDomainOrder).hasStrongDomainAntichain
  have hord₃ := (hasDomainOrder_marked X hord).hasStrongDomainAntichain
  have H := (U.isTriangleMap hK).joining_comp (U.isTriangleCorner m f hk h₁ h₂) (by norm_num)
    ENNReal.ofNat_ne_top (fun _ => hord₁) (fun _ => hord₃) (U.isTriangleMap hK')
    (h.of_subset (A' := U.pairAt X) (U.metric_pairAt X) (U.nearDiagonal_pairAt X))
  have hN : levelMap (restrictCoeff (strips (D := markedMulti U.multi X) (i := 0) (l := 1) m N)
        (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 0 1 '' S)) f.levels ∘ₗ
        relabel (ZMod 2) f.levels ((markedGenerator D X).image S) =
      relabel (ZMod 2) f.levels ((markedGenerator D X).image S) ∘ₗ
        levelMap (markedStrips m S X N) f.levels :=
    levelMap_comp_lmapDomain _ _ (fun _ _ _ => rfl) _
  exact areEquivariantlyHomotopic_relabel (L := f.levels) ((markedPoint U.multi X 0 2).image U.gens)
    ((markedGenerator D X).image S) (a := U.sideCount m X (J 0 2)) (a' := markedCount m S X P')
    (b := restrictCoeff (discs (D := markedMulti U.multi X) m (J 0 2))
      (markedPoint U.multi X 0 2 '' U.gens) (markedPoint U.multi X 0 2 '' U.gens))
    (b' := restrictCoeff (discs (D := markedMulti U.multi X) m P')
      (markedPoint U.multi X 0 1 '' S) (markedPoint U.multi X 0 1 '' S))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) (comp_comp_eq (U.levelMap_corner K) hN)
    (U.levelMap_corner K') H

end FurtherProofs.FloerNaturality.UpperTranslate
