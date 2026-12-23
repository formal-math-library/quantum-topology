/-
A nice code read off a based diagram without integral hat homology has no homology.
-/
import Canon.Lemmas.FloerApplications.Based.Isotopy.HatGroups
import Canon.Lemmas.FloerApplications.Based.Isotopy.Proofs.BandTopCycle
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.DiskSignUnit
import Canon.Lemmas.FloerApplications.Based.Signs.Proofs.NiceCounts
import Canon.Lemmas.FloerApplications.Sutured.EndomorphismHomology
import Canon.Lemmas.FloerAnalysis.HAT.CodeCount

/-!
# The homology of a code read off a based diagram

On a based diagram with one basepoint, whose circles need not be as many as the genus, let an
admissible code with bigon and square faces be read.  Near the complex structure the classes with
discs of the hat complex are those of the empty bigons and squares of the code, one orbit each
(Sarkar and Wang, Theorem 3.3), so the signed counts reduce modulo two to the counts of the code.
The hat complex over the integers is free, so when it has no homology neither has the code.

## Main results

* `FloerTheory.BorderedUniqueness.Extend.isAdmissible_of_isReading`: the diagram is admissible.
* `FloerTheory.BorderedUniqueness.Extend.subsingleton_hatHomology_of_isReading`: the homology.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Function HeegaardFloer FloerAnalysis FloerAnalysis.CodeCells FarFloer FarFloer.Based

noncomputable section

namespace FloerTheory.BorderedUniqueness.Extend

section Pair

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [CompactSpace S]
  {g m : ℕ} {P : FloerAnalysis.Cells.CurvePair S g} {w : S}
  {edge : Fin m × ZMod 4 → Fin m × ZMod 4} {circ : Fin m × Bool → Fin g}
  {B : Finset (Fin m × ZMod 4)} {σ : Fin m × ZMod 4 ≃ P.Dart}

omit [CompactSpace S] in
/-- The alternating values of a function on corners at a crossing, at the ends or at the darts. -/
theorem defect_eq (h : IsReading P w edge circ B σ) (f : S → ℤ) (q : Fin m) :
    P.dartValue f (σ (q, 1)) + P.dartValue f (σ (q, 3)) - P.dartValue f (σ (q, 0)) -
        P.dartValue f (σ (q, 2)) =
      P.dartValue f ((σ (q, 0)).1, 1) + P.dartValue f ((σ (q, 0)).1, 3) -
        P.dartValue f ((σ (q, 0)).1, 0) - P.dartValue f ((σ (q, 0)).1, 2) := by
  have hk := h.apply_eq_add q
  have hfam : FloerAnalysis.Cells.endFamily (σ (q, 0)).2 = false := h.family (q, 0)
  simp only [hk 1, hk 2, hk 3]
  rcases (show ∀ j : ZMod 4, FloerAnalysis.Cells.endFamily j = false → j = 0 ∨ j = 2 by decide) _
    hfam with e | e
  · rw [show σ (q, 0) = ((σ (q, 0)).1, 0) from Prod.ext rfl e]
    dsimp only
    simp only [zero_add]
  · rw [show σ (q, 0) = ((σ (q, 0)).1, 2) from Prod.ext rfl e]
    dsimp only
    rw [show (2 : ZMod 4) + 1 = 3 from rfl, show (2 : ZMod 4) + 2 = 0 from rfl,
      show (2 : ZMod 4) + 3 = 1 from rfl]
    ring

omit [CompactSpace S] in
/-- Functions constant on regions and zero at the basepoint agree off the curves once they agree
at the corners. -/
theorem eqOn_off_of_dartValue (h : IsReading P w edge circ B σ) {f f' : S → ℤ}
    (hf : P.IsRegionConstant f) (hf' : P.IsRegionConstant f') (hw : f w = 0) (hw' : f' w = 0)
    (he : ∀ d, P.dartValue f (σ d) = P.dartValue f' (σ d)) : EqOn f f' P.off := fun q hq => by
  by_cases hwq : w ∈ P.regionOf q
  · rw [← hf q hq w hwq, ← hf' q hq w hwq, hw, hw']
  · obtain ⟨a, ha⟩ := h.exists_corner q hq hwq
    obtain ⟨d, rfl⟩ := σ.surjective a
    have hc : P.cornerPoint (σ d) ∈ P.regionOf q := P.cornerPoint_mem_regionOf_iff.2 ha
    rw [← hf q hq _ hc, ← hf' q hq _ hc]
    exact he d

/-- A non-negative function on the corners, constant on the faces and zero at the marked corners,
comes from a non-negative function on the surface, constant on the regions and zero at the
basepoint. -/
theorem exists_isRegionConstant (h : IsReading P w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) (hw : w ∈ P.off) {F : Fin m × ZMod 4 → ℤ}
    (hF : ∀ d, F (faceNext edge d) = F d) (hB : ∀ d ∈ B, F d = 0) (hpos : ∀ d, 0 ≤ F d) :
    ∃ f : S → ℤ, P.IsRegionConstant f ∧ f w = 0 ∧ (∀ q, 0 ≤ f q) ∧
      ∀ d, P.dartValue f (σ d) = F d := by
  refine ⟨fun q => P.regionVal {w} (F ∘ σ.symm) (P.regionOf q), fun q _ r hr => ?_, ?_,
    fun q => ?_, fun d => ?_⟩
  · show P.regionVal {w} (F ∘ σ.symm) (P.regionOf r) = P.regionVal {w} (F ∘ σ.symm) (P.regionOf q)
    rw [show P.regionOf r = P.regionOf q from (connectedComponentIn_eq hr).symm]
  · show P.regionVal {w} (F ∘ σ.symm) (P.regionOf w) = 0
    rw [FloerAnalysis.Cells.CurvePair.regionVal, dif_neg]
    rintro ⟨a, ha, hm⟩
    exact hm (not_disjoint_iff.2 ⟨w, ha ▸ mem_connectedComponentIn hw, rfl⟩)
  · show 0 ≤ P.regionVal {w} (F ∘ σ.symm) (P.regionOf q)
    rw [FloerAnalysis.Cells.CurvePair.regionVal]
    split_ifs
    exacts [hpos _, le_rfl]
  · rw [FloerAnalysis.Cells.CurvePair.dartValue, (h.isNice hbs).regionVal_eq (a := σ d) ?_ ?_ rfl]
    · simp
    · intro a
      obtain ⟨d', rfl⟩ := σ.surjective a
      simp [← h.apply_next, hF]
    · intro a ha
      obtain ⟨d', rfl⟩ := σ.surjective a
      simpa using hB d' ((h.base d').2 ha)

end Pair

variable {D : BasedDiagram} {w : D.Surface} {m : ℕ} {edge : Fin m × ZMod 4 → Fin m × ZMod 4}
  {circ : Fin m × Bool → Fin D.d} {B : Finset (Fin m × ZMod 4)}
  {σ : Fin m × ZMod 4 ≃ (FarFloer.Based.Cells.cellPair D).Dart}

/-- The only basepoint is off the curves and in every component of each family's complement. -/
theorem basepoint_props (hk : range D.w = {w}) : w ∈ (FarFloer.Based.Cells.cellPair D).off ∧
    ∀ c, ∀ q ∉ (FarFloer.Based.Cells.cellPair D).union c,
      w ∈ connectedComponentIn ((FarFloer.Based.Cells.cellPair D).union c)ᶜ q := by
  obtain ⟨i, hi⟩ : ∃ i, D.w i = w := hk.symm.subset (mem_singleton w)
  refine ⟨hi ▸ D.w_notMem i, fun c q hq => ?_⟩
  cases c
  · obtain ⟨j, hj, -⟩ := D.lower_component q hq
    rwa [show D.w j = w from hk.subset (mem_range_self j)] at hj
  · obtain ⟨j, hj, -⟩ := D.upper_component q hq
    rwa [show D.w j = w from hk.subset (mem_range_self j)] at hj

/-- **A diagram with an admissible code is admissible.** -/
theorem isAdmissible_of_isReading (hk : range D.w = {w})
    (h : IsReading (FarFloer.Based.Cells.cellPair D) w edge circ B σ)
    (hadm : IsAdmissibleCode edge B) : D.IsAdmissible := by
  intro φ hφ hpos q hq
  have hoff : (univ : Set D.Surface) \ (Manifold3.circleSet D.lower ∪ Manifold3.circleSet D.upper)
      = (FarFloer.Based.Cells.cellPair D).off := Set.compl_eq_univ_sdiff _ |>.symm
  obtain ⟨hconst, hb, halt⟩ := hφ
  rw [hoff] at hconst hpos hq
  have hrc : (FarFloer.Based.Cells.cellPair D).IsRegionConstant φ := hconst
  have hw : φ w = 0 := hb w (hk.symm.subset (mem_singleton w))
  refine eqOn_off_of_dartValue h hrc (f' := 0) (fun _ _ _ _ => rfl) hw rfl (fun d => ?_) hq
  show (FarFloer.Based.Cells.cellPair D).dartValue φ (σ d) = 0
  refine hadm (fun d => (FarFloer.Based.Cells.cellPair D).dartValue φ (σ d)) ⟨fun e => ?_, fun e he
      => ?_, fun p => ?_⟩
    (fun e => hpos _ ((FarFloer.Based.Cells.cellPair D).cornerPoint_mem_off _)) d
  · show (FarFloer.Based.Cells.cellPair D).dartValue φ (σ (faceNext edge e)) =
      (FarFloer.Based.Cells.cellPair D).dartValue φ (σ e)
    rw [h.apply_next]
    exact hrc.isFaceConstant _
  · obtain ⟨r, hr, rfl⟩ := not_disjoint_iff.1 ((h.base e).1 he)
    exact (hrc _ ((FarFloer.Based.Cells.cellPair D).cornerPoint_mem_off _) _ hr).symm.trans hw
  · have hc : Manifold3.IsCrossingChart univ (Manifold3.circleSet D.lower)
        (Manifold3.circleSet D.upper) ((σ (p, 0)).1 : D.Surface)
        (CornerChart.onUniv ((FarFloer.Based.Cells.cellPair D).frame (σ (p, 0)).1).chart) :=
      (FarFloer.Based.Cells.cellPair D).isCrossingChart_frame _
    have hmem : ((σ (p, 0)).1 : D.Surface) ∈
        Manifold3.circleSet D.lower ∩ Manifold3.circleSet D.upper := (σ (p, 0)).1.2
    have hq' : ∀ j, (FarFloer.Based.Cells.cellPair D).cornerPoint ((σ (p, 0)).1, j) ∈
        cornerSet (CornerChart.onUniv ((FarFloer.Based.Cells.cellPair D).frame (σ (p, 0)).1).chart)
            j := fun j => by
      rw [show cornerSet (CornerChart.onUniv ((FarFloer.Based.Cells.cellPair D).frame
          (σ (p, 0)).1).chart) j =
          (FarFloer.Based.Cells.cellPair D).quarter ((σ (p, 0)).1, j) by
        rw [cornerSet, FloerAnalysis.Cells.CurvePair.quarter]; rfl]
      exact (FarFloer.Based.Cells.cellPair D).cornerPoint_mem_quarter _
    have hz := halt _ hmem _ hc (fun j => (FarFloer.Based.Cells.cellPair D).cornerPoint
        ((σ (p, 0)).1, j)) hq'
    have h4 : ∀ g : ZMod 4 → ℤ, ∑ j, g j = g 0 + g 1 + g 2 + g 3 := fun g => Fin.sum_univ_four g
    rw [h4] at hz
    rw [defect_eq h φ p]
    simp only [FloerAnalysis.Cells.CurvePair.dartValue, Finset.notMem_empty, if_false, sub_self]
    simp only [show (0 : ZMod 4).val = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl,
      show (2 : ZMod 4).val = 2 from rfl, show (3 : ZMod 4).val = 3 from rfl] at hz
    linarith

/-- The generators of the code are those of the diagram. -/
theorem exists_generators (h : IsReading (FarFloer.Based.Cells.cellPair D) w edge circ B σ) :
    ∃ e : {x : Finset (Fin m) // IsGenerator circ x} ≃ D.Generator,
      ∀ x d, (FarFloer.Based.Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1 := by
  let pt : Fin m → D.Surface := fun p => ((σ (p, 0)).1 : D.Surface)
  have hpt : ∀ d, ((σ d).1 : D.Surface) = pt d.1 := fun d => by rw [h.apply_eq_add d.1 d.2]
  have hinj : Injective pt := fun p q e => h.fst_eq (a := (p, 0)) (b := (q, 0)) (Subtype.ext e)
  have hon : ∀ p j, pt p ∈
      range ((FarFloer.Based.Cells.cellPair D).curve (CodeDarts.endColour (p, j))
          (circ (p, CodeDarts.endColour (p, j)))) :=
    fun p j => by
      rw [← h.curve (p, j), ← h.family (p, j), ← hpt (p, j)]
      exact ⟨_, (FarFloer.Based.Cells.cellPair D).path_angleOf (σ (p, j))⟩
  obtain ⟨e, he⟩ := CodeBridge.exists_equiv_generators (q := SymmetricProductSpace.mk)
    (a := range ∘ D.lower) (b := range ∘ D.upper) (circ := circ) (pt := pt)
    SymmetricProductSpace.mk_eq_mk_iff hinj
    (fun y => ⟨fun ⟨p, hp⟩ => hp ▸ (σ (p, 0)).1.2, fun hy => by
      obtain ⟨d, hd⟩ := σ.surjective (⟨y, hy⟩, 0)
      exact ⟨d.1, by rw [← hpt, hd]⟩⟩)
    (fun p => ⟨hon p 0, hon p 1⟩) (fun i j hij => D.lower_disjoint hij)
    (fun i j hij => D.upper_disjoint hij)
  refine ⟨e, fun x d => ?_⟩
  obtain ⟨t, -, ht⟩ := (e x).2.1
  rw [FloerAnalysis.Cells.CurvePair.vertexSet, hpt]
  refine (Iff.of_eq (congrArg (fun z => pt d.1 ∈ SymmetricProductSpace.points z) ht.symm)).trans ?_
  rw [SymmetricProductSpace.mem_points_mk, ← mem_range, he x t ht]
  exact ⟨fun ⟨p, hp, e'⟩ => hinj e' ▸ hp, fun hd => ⟨_, hd, rfl⟩⟩

variable {e : {x : Finset (Fin m) // IsGenerator circ x} ≃ D.Generator}

open Classical in
/-- The defect of a generator of the code at a crossing. -/
theorem count_eq (he : ∀ x d, (FarFloer.Based.Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    (x : {x : Finset (Fin m) // IsGenerator circ x}) (p : Fin m) :
    ((SymmetricProductSpace.points (e x).1).count ((σ (p, 0)).1 : D.Surface) : ℤ) =
      if p ∈ x.1 then 1 else 0 :=
  (FloerAnalysis.Cells.CurvePair.count_points (P := FarFloer.Based.Cells.cellPair D) (e x).2.1
    _).trans (if_congr (he x (p, 0)) rfl rfl)

open Classical in
/-- The index sum of the code is that of the diagram. -/
theorem indexSum_code [Fintype (FarFloer.Based.Cells.cellPair D).Dart]
    (h : IsReading (FarFloer.Based.Cells.cellPair D) w edge circ B σ)
    (he : ∀ x d, (FarFloer.Based.Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    (x y : {x : Finset (Fin m) // IsGenerator circ x}) (f : D.Surface → ℤ) :
    DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ x.1) (fun d => d.1 ∈ y.1)
        (fun d => (FarFloer.Based.Cells.cellPair D).dartValue f (σ d)) =
      DartMap.indexSum (FarFloer.Based.Cells.cellPair D).dartMap
        ((FarFloer.Based.Cells.cellPair D).vertexSet (e x).1)
        ((FarFloer.Based.Cells.cellPair D).vertexSet (e y).1)
        ((FarFloer.Based.Cells.cellPair D).dartValue f) := by
  simp only [DartMap.indexSum, Finset.sum_filter]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
  · refine Fintype.sum_equiv σ _ _ fun d => ?_
    have hiff : (CodeDarts.codeMap h.isDartCode).next ((CodeDarts.codeMap h.isDartCode).next d) = d
        ↔
        (FarFloer.Based.Cells.cellPair D).dartMap.next
          ((FarFloer.Based.Cells.cellPair D).dartMap.next (σ d)) = σ d := by
      rw [CodeDarts.codeMap_next, CodeDarts.codeMap_next, ← h.apply_next, ← h.apply_next]
      exact σ.apply_eq_iff_eq.symm
    split_ifs <;> simp_all
  · exact Fintype.sum_equiv σ _ _ fun d => if_congr (he x d).symm rfl rfl
  · exact Fintype.sum_equiv σ _ _ fun d => if_congr (he y d).symm rfl rfl

open Classical in
/-- **The signed count modulo two is the count of the code**, at a path where the orbits of
index one have signs and the counts are those of the polygons. -/
theorem cast_signedCount_eq_polygonCount (hk : range D.w = {w}) (hd : 2 ≤ D.d)
    (h : IsReading (FarFloer.Based.Cells.cellPair D) w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) (hadm : IsAdmissibleCode edge B)
    (he : ∀ x d, (FarFloer.Based.Cells.cellPair D).vertexSet (e x).1 (σ d) ↔ d.1 ∈ x.1)
    {A : AnalyticData D} (o : Systems A)
    {J : EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d)}
    (hcount : HasPolygonCounts D J)
    (hsign : ∀ (x y : D.Generator)
      (φ : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1),
      IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
      ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus (range ∘ D.lower))
          (torus (range ∘ D.upper)) x.1 y.1 φ,
        o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1)
    (x y : {x : Finset (Fin m) // IsGenerator circ x}) :
    (o.signedCount J (e x) (e y) (IsHatClass D (e x) (e y)) : ZMod 2) =
      (polygonCount edge B x.1 y.1 : ZMod 2) := by
  have : Fintype (FarFloer.Based.Cells.cellPair D).Dart := Fintype.ofFinite _
  obtain ⟨hoff, hcomp⟩ := basepoint_props hk
  set a := range ∘ D.lower with ha
  set b := range ∘ D.upper with hb
  have hwoff : ∀ i, D.w i ∈ offCurves a b := fun i => D.w_notMem i
  have hwi : ∀ {f : D.Surface → ℤ}, f w = 0 → ∀ i, f (D.w i) = 0 := fun hf i => by
    rwa [show D.w i = w from hk.subset (mem_range_self i)]
  have hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    hk ▸ h.isNice hbs
  have hjump := h.eq_zero_of_no_jump hbs hoff hcomp
  -- a class has one index, that of the index formula
  have hindex : ∀ φ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1,
      ∃! μ : ℤ, IsMaslovIndex a b φ μ := fun φ =>
    DiagramClasses.existsUnique_hasClassMaslovIndex D.isCurveFamily_lower D.isCurveFamily_upper
      D.crosses φ
  -- the domains of the code of index one
  set K : Set (Fin m × ZMod 4 → ℤ) := {F | HeegaardFloer.IsDomain edge B F x.1 y.1 ∧
    (∀ d, 0 ≤ F d) ∧ DartMap.indexSum (CodeDarts.codeMap h.isDartCode) (fun d => d.1 ∈ x.1)
      (fun d => d.1 ∈ y.1) F = 4} with hK
  have hfin : K.Finite := by
    refine (finite_range fun S : Finset (Fin m × ZMod 4) => CodeDarts.ind S).subset ?_
    rintro F ⟨h1, h2, h3⟩
    obtain ⟨S, rfl, -⟩ := CodeDarts.exists_polygon h.isDartCode hbs x.2 y.2 hjump h1 h2 h3
    exact mem_range_self S
  have := hfin.fintype
  -- each is the domain of classes of index one with one orbit
  have hclass : ∀ F : K, ∃ f : D.Surface → ℤ, (FarFloer.Based.Cells.cellPair D).IsRegionConstant f ∧
      f w = 0 ∧
      (∀ d, (FarFloer.Based.Cells.cellPair D).dartValue f (σ d) = F.1 d) ∧
      (∀ ψ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1, IsDomain a b ψ f →
        IsHatClass D (e x) (e y) ψ) ∧
      (⋃ (ψ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1) (_ : IsDomain a b ψ f),
          unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus a) (torus b) (e x).1 (e y).1 ψ).ncard
        = 1 := by
    rintro ⟨F, hF, hpos, hsum⟩
    obtain ⟨f, hrc, hfw, hfpos, hval⟩ := exists_isRegionConstant h hbs hoff hF.1 hF.2.1 hpos
    obtain ⟨φ, hφ⟩ := FloerAnalysis.exists_isDomain_of_hasCorners D.isCurveFamily_lower
      D.isCurveFamily_upper D.crosses hd hrc (x := (e x).1) (y := (e y).1)
      (fun p hp => by
        obtain ⟨i, θ, hθ⟩ := (FarFloer.Based.Cells.cellPair D).exists_path_eq (c := false) hp.1
        obtain ⟨j, ψ, hψ⟩ := (FarFloer.Based.Cells.cellPair D).exists_path_eq (c := true) hp.2
        obtain ⟨_, _, Ψ, -, -, -, -, hΨ, -, -, -, hax⟩ :=
          exists_straightening_crossing (n := 1) one_ne_zero
            D.isCurveFamily_lower D.isCurveFamily_upper D.crosses D.isCurveFamily_lower.contMDiff
            D.isCurveFamily_upper.contMDiff (i := i) (j := j) (θ := θ) (φ := ψ)
            (hθ.trans hψ.symm) (U := univ) univ_mem
        rw [show D.lower i (Circle.exp θ) = p from hθ] at hΨ
        refine ⟨Ψ, hΨ, hax, ?_⟩
        rw [alternatingSum_eq_dartValue hrc ⟨p, hp⟩ hΨ hax]
        obtain ⟨⟨q, k⟩, hq⟩ := σ.surjective (⟨p, hp⟩, 0)
        have hpq : (⟨p, hp⟩ : (FarFloer.Based.Cells.cellPair D).Crossing) = (σ (q, 0)).1 := by
          have := congrArg Prod.fst hq
          rw [h.apply_eq_add q k] at this
          exact this.symm
        have h3 := hF.2.2 q
        rw [← hval, ← hval, ← hval, ← hval, defect_eq h f q, ← hpq] at h3
        obtain rfl : p = ((σ (q, 0)).1 : D.Surface) := congrArg Subtype.val hpq
        rw [count_eq he x q, count_eq he y q]
        rw [hpq] at h3 ⊢
        linarith) (e x).2 (e y).2
    have h4 : DartMap.indexSum (FarFloer.Based.Cells.cellPair D).dartMap
        ((FarFloer.Based.Cells.cellPair D).vertexSet (e x).1)
        ((FarFloer.Based.Cells.cellPair D).vertexSet (e y).1)
        ((FarFloer.Based.Cells.cellPair D).dartValue f) = 4 := by
      rw [← indexSum_code h he x y f, funext hval, hsum]
    have hone : ∀ ψ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1, IsDomain a b ψ f →
        IsMaslovIndex a b ψ 1 ∧ IsHatClass D (e x) (e y) ψ := fun ψ hψ => by
      obtain ⟨μ, hμ, huniq⟩ := hindex ψ
      have hμ4 := Based.Cells.indexSum_eq_mul hnice hψ (hwi hfw)
        (D.maslovIndex_eq_measures (e x) (e y) hμ hψ)
      obtain rfl : μ = 1 := by omega
      exact ⟨hμ, fun ν => ⟨fun hν => huniq ν hν, fun hν => hν ▸ hμ⟩,
        (hψ.isWFree_iff hwoff).2 (hwi hfw)⟩
    obtain ⟨hμ, hhat⟩ := hone φ hφ
    refine ⟨f, hrc, hfw, hval, fun ψ hψ => (hone ψ hψ).2, ?_⟩
    exact (hcount (e x) (e y) φ ((hφ.isWFree_iff hwoff).2 (hwi hfw)) hμ).1 f hφ
      (Based.Cells.isEmptyPolygon_of_index_one hnice hφ (hwi hfw) (fun q _ => hfpos q)
        (D.maslovIndex_eq_measures (e x) (e y) hμ hφ) rfl)
  choose f hrc hfw hval hhat huniq using hclass
  choose O hO using fun F => Set.ncard_eq_one.1 (huniq F)
  choose ψ hψ hψO using fun F => mem_iUnion₂.1 ((hO F).symm.subset (mem_singleton (O F)))
  have hinj : Injective ψ := fun F F' e' => Subtype.ext <| funext fun d => by
    rw [← hval F d, ← hval F' d]
    exact (hψ F).eqOn (e'.symm ▸ hψ F') ((FarFloer.Based.Cells.cellPair D).cornerPoint_mem_off _)
  -- they are all the classes with discs
  have hall : ∀ φ : WhitneyClass (torus a) (torus b) (e x).1 (e y).1, IsHatClass D (e x) (e y) φ →
      (unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus a) (torus b) (e x).1 (e y).1 φ).Nonempty →
      φ ∈ range ψ := by
    rintro φ hφ ⟨Q, hQ⟩
    have hμ := (hφ.1 1).2 rfl
    obtain ⟨g, hg, hpoly⟩ := by_contra fun hno =>
      (Set.eq_empty_iff_forall_notMem.1 ((hcount _ _ φ hφ.2 hμ).2 hno)) Q hQ
    have hgw : g w = 0 := by
      obtain ⟨i, hi⟩ := hk.symm.subset (mem_singleton w)
      exact hi ▸ (hg.isWFree_iff hwoff).1 hφ.2 i
    have hgrc : (FarFloer.Based.Cells.cellPair D).IsRegionConstant g :=
        FloerAnalysis.Cells.CurvePair.isRegionConstant_of_isDomain hg
    let F : K := ⟨fun d => (FarFloer.Based.Cells.cellPair D).dartValue g (σ d), by
      refine ⟨⟨fun d => ?_, fun d hd => ?_, fun q => ?_⟩, fun d => ?_, ?_⟩
      · show (FarFloer.Based.Cells.cellPair D).dartValue g (σ (faceNext edge d)) =
          (FarFloer.Based.Cells.cellPair D).dartValue g (σ d)
        rw [h.apply_next]
        exact hgrc.isFaceConstant _
      · obtain ⟨r, hr, rfl⟩ := not_disjoint_iff.1 ((h.base d).1 hd)
        exact (hgrc _ ((FarFloer.Based.Cells.cellPair D).cornerPoint_mem_off _) _ hr).symm.trans hgw
      · rw [defect_eq h g q, FloerAnalysis.Cells.CurvePair.dartValue_defect
          (P := FarFloer.Based.Cells.cellPair D) hg,
          count_eq he y q, count_eq he x q]
      · have h01 := (hpoly.elim (fun p => p.2.1) fun p => p.2.1) _
          ((FarFloer.Based.Cells.cellPair D).cornerPoint_mem_off (σ d))
        rcases h01 with h' | h' <;> exact le_of_le_of_eq (by norm_num) h'.symm
      · rw [indexSum_code h he x y]
        exact Based.Cells.indexSum_eq_mul hnice hg (hwi hgw)
          (D.maslovIndex_eq_measures (e x) (e y) hμ hg)⟩
    have hgf : EqOn g (f F) (FarFloer.Based.Cells.cellPair D).off :=
      eqOn_off_of_dartValue h hgrc (hrc F) hgw (hfw F) fun d => (hval F d).symm
    refine ⟨F, ?_⟩
    have hQ' : Q ∈ ({O F} : Set _) :=
      (hO F).subset (mem_iUnion₂.2 ⟨φ, hg.congr fun q hq => hgf hq, hQ⟩)
    obtain rfl : Q = O F := hQ'
    exact (eq_of_mem_unparametrizedModuli hQ (hψO F)).symm
  have hmod : ∀ F, unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (torus a) (torus b) (e x).1 (e y).1
      (ψ F) = {O F} := fun F => Subset.antisymm
    (fun Q hQ => (hO F).subset (mem_iUnion₂.2 ⟨ψ F, hψ F, hQ⟩)) (singleton_subset_iff.2 (hψO F))
  rw [CodeDarts.polygonCount_eq_ncard h.isDartCode hbs hadm x.2 y.2 hjump, ← hK,
    ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, CoherentOrientation.signedCount,
    finsum_eq_sum_of_support_subset _ (s := Finset.univ.image ψ) ?_,
    Finset.sum_image fun F _ F' _ e' => hinj e', Int.cast_sum]
  · refine (Finset.sum_congr rfl fun F _ => ?_).trans
      ((Finset.sum_const (1 : ZMod 2)).trans (nsmul_one _))
    rw [if_pos (hhat F _ (hψ F)), hmod F, finsum_mem_singleton]
    rcases hsign _ _ (ψ F) ((hhat F _ (hψ F)).1 1 |>.2 rfl) _ (hψO F) with h' | h' <;>
      simp [h']
  · intro φ hφ
    simp only [mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hφ
    obtain ⟨F, hF⟩ := hall φ hφ.1 (nonempty_iff_ne_empty.2 fun h' => hφ.2 (by rw [h']; simp))
    simp only [Finset.coe_image, Finset.coe_univ, image_univ, mem_range]
    exact ⟨F, hF⟩

/-- **Without hat groups the code has no homology.** -/
theorem subsingleton_hatHomology_of_isReading (hk : range D.w = {w}) (hd : 2 ≤ D.d)
    (h : IsReading (FarFloer.Based.Cells.cellPair D) w edge circ B σ)
    (hbs : HasBigonSquareFaces edge B) (hadm : IsAdmissibleCode edge B)
    (hzero : ∀ A : AnalyticData D, ∃ o : Systems A,
      A.HoldsForGenericPath fun J => Subsingleton (hatGroup o J)) :
    Subsingleton (hatHomology edge circ B) := by
  obtain ⟨A⟩ := nonempty_analyticData D
  obtain ⟨o, ho⟩ := hzero A
  obtain ⟨e, he⟩ := exists_generators h
  have := D.finite_generator
  have : Fintype D.Generator := Fintype.ofFinite _
  have : Fintype ↥(univ : Set D.Generator) := Fintype.ofFinite _
  have hnice : Manifold3.IsNiceDiagram (univ : Set D.Surface) D.lower D.upper (range D.w) :=
    hk ▸ h.isNice hbs
  obtain ⟨O, hO, hOsub⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.1
    (eventually_hasPolygonCounts A hnice)
  obtain ⟨J, hJO, hJ, hgen⟩ := Isotopy.exists_mem_of_holdsForGenericPath A
    (A.holdsForGenericPath_forall (ι := Fin 3)
      (P := ![fun J => Subsingleton (hatGroup o J),
        fun J => ∀ o : Systems A, HasHatPairSums o J ∧ hatSigned o J ∘ₗ hatSigned o J = 0,
        fun J => ∀ (𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ)
            (SymmetricProductSpace D.Surface D.d))), (∀ K, A.IsPath K → K ∈ 𝒥) →
          ∀ (o : CoherentOrientation 𝒥 (TR.lowerTorus D) (TR.upperTorus D)) (x y : D.Generator)
            (φ : WhitneyClass (TR.lowerTorus D) (TR.upperTorus D) x.1 y.1),
            IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ 1 →
            ∀ O ∈ unparametrizedModuli 𝓘(ℝ, Fin D.d → ℂ) J (TR.lowerTorus D) (TR.upperTorus D)
                x.1 y.1 φ,
              o.diskSign (x := x) (y := y) J φ O = 1 ∨ o.diskSign (x := x) (y := y) J φ O = -1]) (by
      intro i
      fin_cases i
      exacts [ho,
        holdsForGenericPath_hasHatPairSums A (isAdmissible_of_isReading hk h hadm)
          (Signs.hasEndDirections D),
        holdsForGenericPath_diskSign_eq_one_or A]))
    A.isPath_complexStructurePath hO
  have hcount := cast_signedCount_eq_polygonCount hk hd h hbs hadm he o (hOsub ⟨hJO, hJ⟩)
    fun x y φ => hgen 2 _ (fun _ hK => hK) o x y φ
  set e' := e.trans (Equiv.Set.univ D.Generator).symm with he'
  set n := fun a b : ↥(univ : Set D.Generator) => o.signedCount J a.1 b.1 (IsHatClass D a.1 b.1)
  have hmod : ∀ a b, (n a b : ZMod 2) =
      (polygonCount edge B (e'.symm a).1 (e'.symm b).1 : ZMod 2) := fun a b => by
    have := hcount (e'.symm a) (e'.symm b)
    rwa [show e (e'.symm a) = a.1 by simp [he'], show e (e'.symm b) = b.1 by simp [he']] at this
  have hd2 : hatSigned o J ∘ₗ hatSigned o J = 0 := ((hgen 1) o).2
  have hsub := subsingleton_cyclesModBoundaries_modTwo n _ hmod
    (fun v => LinearMap.congr_fun hd2 v) (hgen 0 : Subsingleton (hatGroup o J))
  obtain ⟨Ψ⟩ := CodeBridge.nonempty_equiv_differentialHomology edge circ B e'
    (Finsupp.linearCombination (ZMod 2) fun a => ∑ᶠ b, Finsupp.single b
      (polygonCount edge B (e'.symm a).1 (e'.symm b).1 : ZMod 2)) fun x y => by
    rw [Finsupp.linearCombination_single, one_smul, FarFloer.finsum_single_apply]
    simp
  exact Ψ.toEquiv.subsingleton_congr.2 hsub

end FloerTheory.BorderedUniqueness.Extend

end
