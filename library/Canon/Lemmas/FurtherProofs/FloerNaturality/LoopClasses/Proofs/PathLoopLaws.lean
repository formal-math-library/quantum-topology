/-
The laws of the actions of loops on the complexes of all paths.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.LoopClasses.Proofs.PathLoops
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.HomotopySums

/-!
# Squares and sums of the actions of loops

On the complexes of all paths over all marked surfaces the action of finitely many points has square
zero and is additive, and it depends only on the parities of periodic domains at the points.

## Main results

* `FurtherProofs.FloerNaturality.pathLoop_comp_self`: the square.
* `FurtherProofs.FloerNaturality.pathLoop_sumElim`: sums.
* `FurtherProofs.FloerNaturality.pathLoop_congr`: points with the same parities.
-/

open CategoryTheory Set Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
  FloerAnalysis.FlavourLevels
open scoped ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {S : Set D.Generator} (m : Fin D.k) (f : Flavour)
  [Fact (1 ≤ (3 : ℝ≥0∞))] (hk : D.k = 1) (hS : IsDiscSetting D f S) {ι κ : Type*} [Fintype ι]
  [Fintype κ] {q : ι → D.Surface} {q' : κ → D.Surface}
  (hq : ∀ c, q c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper))
  (hq' : ∀ c, q' c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {X : MarkedSurface D.Surface}
  (r : PathDatum S X)

/-- There are paths over each marked surface that are regular in both readings. -/
theorem exists_regular_pathDatum (S : Set D.Generator) (X : MarkedSurface D.Surface)
    (A : AnalyticData D) : ∃ P : LowPath A 3 S X,
      (twoFamiliesData (markedData X A)).IsRegularPath 3 0 1 (by decide) P.1 := by
  obtain ⟨P, -, -, hP⟩ := ((twoFamiliesData (markedData X A)).pairData 0 1
    (by decide)).toNearlySymmetricData.exists_generic_near_complexStructure
      ((twoFamiliesData (markedData X A)).holdsForGenericPath_isRegularPath (p := 3) (by norm_num)
        ENNReal.ofNat_ne_top (by decide)) Filter.univ_mem
  exact ⟨⟨P, hP.path, fun x _ y _ φ _ _ _ u hu hne =>
    (markedData X A).isRegularDisc_of_isMinusRegular hP.path hP.isMinusRegular
      ⟨hu.2.choose, hu.2.choose_spec.2⟩ hne⟩, hP⟩

omit [Fact (1 ≤ (3 : ℝ≥0∞))] [Fintype ι] in
/-- The points are off the circles of the marked surface. -/
theorem marked_notMem (hq : ∀ c, q c ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) (c : ι) :
    (X.map ∘ q) c ∉ ⋃ e, familySet (twoFamilies (markedDiagram D X)).curve e := by
  have h := offCurves_marked (D := D) X ▸ mem_image_of_mem X.map (hq c)
  rw [mem_iUnion, Fin.exists_fin_two]
  exact h

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Homotopies over a marked surface are homotopies on the generators. -/
theorem areEquivariantlyHomotopic_of_marked {P : (markedDiagram D X).target.Path D.d}
    {φ φ' : (S × f.levels →₀ ZMod 2) →ₗ[ZMod 2] (S × f.levels →₀ ZMod 2)}
    {ψ ψ' : Module.End (ZMod 2) (↥(markedGenerator D X '' S) × f.levels →₀ ZMod 2)}
    (hφ : ψ ∘ₗ relabel (ZMod 2) f.levels ((markedGenerator D X).image S) =
      relabel (ZMod 2) f.levels ((markedGenerator D X).image S) ∘ₗ φ)
    (hφ' : ψ' ∘ₗ relabel (ZMod 2) f.levels ((markedGenerator D X).image S) =
      relabel (ZMod 2) f.levels ((markedGenerator D X).image S) ∘ₗ φ')
    (H : AreHomotopicAt (D := twoFamilies (markedDiagram D X)) (a := 0) (b := 1) (i := 0) (j := 1) m
      (S := markedGenerator D X '' S) (S' := markedGenerator D X '' S) P P ψ ψ') :
    AreEquivariantlyHomotopic (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P) f.levels) (lowerLevel (ZMod 2) S f.levels)
      (levelDifferential (markedCount m S X P) f.levels) φ φ' :=
  areEquivariantlyHomotopic_relabel (L := f.levels) ((markedGenerator D X).image S)
    ((markedGenerator D X).image S) (a := markedCount m S X P) (a' := markedCount m S X P)
    (b := setCount (markedDiagram D X) m P (markedGenerator D X '' S))
    (b' := setCount (markedDiagram D X) m P (markedGenerator D X '' S))
    (fun _ _ _ => rfl) (fun _ _ _ => rfl) hφ hφ' H

/-- The square for regular paths. -/
theorem pathLoop_comp_self_of_isRegularPath
    (hr : (twoFamiliesData (markedData X r.1)).IsRegularPath 3 0 1 (by decide) r.2.1) :
    pathLoop m f hk hS hq r ≫ pathLoop m f hk hS hq r = 0 := by
  have e := levelMap_comp_relabel_loops m f (S := S) (q := q) r.2.1
  exact (VariableComplex.homMk_eq_iff _ .zero).2 (areEquivariantlyHomotopic_of_marked m f
    (comp_comp_eq e e) ((LinearMap.zero_comp _).trans (LinearMap.comp_zero _).symm)
    (IsDiscSetting.loopMap_comp_self (D := twoFamilies (markedDiagram D X)) (hab := by decide)
      (Δ := twoFamiliesData (markedData X r.1)) (isDiscSetting_marked X hS) hk hr
        (marked_notMem hq)))

include hk hS in
/-- The weighted counts act in the flavour. -/
theorem hasFlavour_markedLoops (q : ι → D.Surface) :
    Associativity.HasFlavour f (markedLoops m S q X r.2.1) :=
  have h := hasFlavour_setLoops (D := markedDiagram D X) (q := X.map ∘ q) hk m
    (isDiscSetting_marked X hS) r.2.2.1 r.2.2.2
  ⟨fun x y n hn => h.neg ((markedGenerator D X).image S x) ((markedGenerator D X).image S y) n hn,
    fun hm x y => h.finite hm ((markedGenerator D X).image S x) ((markedGenerator D X).image S y)⟩

/-- **The action is additive** in the points. -/
theorem pathLoop_sumElim :
    pathLoop m f hk hS (q := Sum.elim q q') (Sum.rec hq hq') r =
      pathLoop m f hk hS hq r + pathLoop m f hk hS hq' r := by
  have := D.finite_generator
  have e : levelMap (markedLoops m S (Sum.elim q q') X r.2.1) f.levels =
      levelMap (markedLoops m S q X r.2.1) f.levels +
        levelMap (markedLoops m S q' X r.2.1) f.levels :=
    (congrArg (levelMap · f.levels) (funext₃ fun x y n => Fintype.sum_sum_type _)).trans
      ((hasFlavour_markedLoops m f hk hS r q).levelMap_add (hasFlavour_markedLoops m f hk hS r q'))
  refine Eq.trans ((VariableComplex.homMk_eq_iff _ _).2 ?_) (homMk_add _ _)
  exact e ▸ (isEquivariantChainMap_markedLoops m f hk hS (Sum.rec hq hq') r.2).homotopic

omit [Fact (1 ≤ (3 : ℝ≥0∞))] in
/-- Periodic domains over a marked surface are periodic domains of the diagram. -/
theorem isPeriodicDomain_comp_marked {g : X.Carrier → ℤ}
    (hg : Manifold3.IsPeriodicDomain univ (Manifold3.circleSet (markedDiagram D X).lower)
      (Manifold3.circleSet (markedDiagram D X).upper) (range (markedDiagram D X).w) g) :
    Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower) (Manifold3.circleSet D.upper)
      (range D.w) (g ∘ X.map) := by
  refine .comp X.map.toHomeomorph.isEmbedding ?_
  rw [image_univ_of_surjective X.map.toHomeomorph.surjective, ← Manifold3.circleSet_comp,
    ← Manifold3.circleSet_comp, ← range_comp]
  exact hg

/-- Points with the same parities for regular paths. -/
theorem pathLoop_congr_of_isRegularPath
    (hr : (twoFamiliesData (markedData X r.1)).IsRegularPath 3 0 1 (by decide) r.2.1)
    (hcard : Even (Fintype.card ι + Fintype.card κ))
    (heven : ∀ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) g → Even (∑ c, g (q c) + ∑ c, g (q' c))) :
    pathLoop m f hk hS hq r = pathLoop m f hk hS hq' r :=
  (VariableComplex.homMk_eq_iff _ _).2 (areEquivariantlyHomotopic_of_marked m f
    (levelMap_comp_relabel_loops m f r.2.1) (levelMap_comp_relabel_loops m f r.2.1)
    (IsDiscSetting.loopMap_congr (D := twoFamilies (markedDiagram D X)) (hab := by decide)
      (Δ := twoFamiliesData (markedData X r.1)) (isDiscSetting_marked X hS) hk hr (marked_notMem hq)
        (marked_notMem hq') hcard fun g hg =>
          heven (g ∘ X.map) (isPeriodicDomain_comp_marked hg)))

/-- **The square** of the action is zero. -/
theorem pathLoop_comp_self : pathLoop m f hk hS hq r ≫ pathLoop m f hk hS hq r = 0 := by
  obtain ⟨P, hP⟩ := exists_regular_pathDatum S X r.1
  have h := pathLoop_comp_pathIso m f hk hS hq r ⟨r.1, P⟩
  have h0 := pathLoop_comp_self_of_isRegularPath m f hk hS hq ⟨r.1, P⟩ hP
  rw [← cancel_mono (pathIso m f hk hS r ⟨r.1, P⟩).hom, Category.assoc, h, ← Category.assoc, h,
    Category.assoc, h0]
  exact Limits.comp_zero.trans Limits.zero_comp.symm

/-- **Points with the same parities** have one action. -/
theorem pathLoop_congr (hcard : Even (Fintype.card ι + Fintype.card κ))
    (heven : ∀ g : D.Surface → ℤ, Manifold3.IsPeriodicDomain univ (Manifold3.circleSet D.lower)
      (Manifold3.circleSet D.upper) (range D.w) g → Even (∑ c, g (q c) + ∑ c, g (q' c))) :
    pathLoop m f hk hS hq r = pathLoop m f hk hS hq' r := by
  obtain ⟨P, hP⟩ := exists_regular_pathDatum S X r.1
  rw [← cancel_mono (pathIso m f hk hS r ⟨r.1, P⟩).hom, pathLoop_comp_pathIso,
    pathLoop_comp_pathIso, pathLoop_congr_of_isRegularPath m f hk hS hq hq' ⟨r.1, P⟩ hP hcard heven]

end FurtherProofs.FloerNaturality
