/-
The stories of a broken twisted curve, with their clocks.
-/
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.RegularModel
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.LevelData

/-!
# The stories of a broken twisted curve

A story of a broken curve is glued in a regular model at its curve, with a clock that completes the
derivative to an isomorphism.  The model is that of a generic structure at a curve of index zero or
one.  At a static story of index one the clock is that of the level, with real values; at a moving
story of index zero the derivative is an isomorphism already and the clock has values in the trivial
space.

## Main definitions

* `BorderedFloer.Isotopy.RegularStory`: a regular model at a curve.
* `BorderedFloer.Isotopy.RegularStory.Clock`: a clock that completes its derivative.

## Main results

* `BorderedFloer.Isotopy.exists_regularStory`: the models of a generic structure.
* `BorderedFloer.Isotopy.RegularStory.exists_clock`: **the clock of a static story**.
* `BorderedFloer.Isotopy.RegularStory.nonempty_clock`: the trivial one of a moving story.
-/

open scoped Manifold ContDiff Topology ENNReal unitInterval
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover Function

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open Strips Strips.Linear CurveModel

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z} {V : Set H.Surface}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {x y : H.Generator} {n : H.Surface → ℤ}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
  {v : X → ℂ}

/-- A regular model at an embedded twisted curve, in a given flat system, with a kernel of
dimension `d`. -/
structure RegularStory (K : H.structuresSplitOver V) (e : FlatSystem H.1)
    (hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hv : IsStripMap v Pm Pp)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp' : p ≠ ⊤) (d : ℕ) where
  /-- The labels of the interior branch points. -/
  ι : Type
  /-- They are finitely many. -/
  [fintype : Fintype ι]
  /-- The model. -/
  M : CurveModel H V (fun _ : ℝ => K.1) univ 0 u v Pm Pp E ι (Fin ρs.length)
  /-- The heights of the chords. -/
  t : Fin ρs.length → ℝ
  /-- The change radius. -/
  δ : ℝ
  /-- The section of the curve. -/
  ξ : (M.cover.system hv (M.isFrame hc.boundary hv)).sections p
  /-- Its values have a fibre structure. -/
  isFibreStructure : M.cover.IsFibreStructure (M.cover.frameChange M.centre) (M.valueStructure ξ.1)
  /-- The heights increase. -/
  strictMono : StrictMono t
  /-- The levels are at these heights. -/
  centre_eq : ∀ l, M.data.centre l = 1 + t l * Complex.I
  /-- The cut-offs at the levels are disjoint. -/
  disjoint : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
    (closedBall (M.data.centre l') (M.data.bump l').rOut)
  /-- Every chord is at a level. -/
  exists_centre_eq : ∀ q ∈ E, ∃ l, M.data.centre l = v q
  /-- The interior branch points are branched. -/
  two_le_order : ∀ i, 2 ≤ M.data.order i
  /-- The model is in the flat system. -/
  system_eq : M.system = e
  /-- At the ends it reads values in the flat charts. -/
  readingChart_eq : ∀ i, ∀ q ∈ (Pm ∪ Pp) ∩ M.cover.nbhd i,
    M.cover.readingChart i = flatChartAt H.1 (u q)
  /-- The change radius is one. -/
  isChangeRadius : M.IsChangeRadius δ
  /-- The section is that of the curve. -/
  curve_eq : M.curve ξ.1 = u
  /-- It is smooth. -/
  isSmoothDecaying : ∀ i,
    IsSmoothDecaying (CR.rep ((ξ : Fin M.cover.size → TR.StripSections 1 p) i))
  /-- It is small. -/
  norm_patch_le : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    ‖M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q‖ ≤ δ / 2
  /-- So are its readings. -/
  norm_rep_le : ∀ i a,
    ‖CR.rep (combine (M.cover.reading hv (M.isFrame hc.boundary hv)) p ξ.1 i) a‖ ≤ δ / 2
  /-- The leading coefficients are the fibre structure. -/
  lead_eq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
    M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
      (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = M.valueStructure ξ.1 i q
  /-- The section is in the domain of the equation. -/
  mem_domain : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain hv (M.isFrame hc.boundary hv)
    (ContinuousLinearMap.id ℝ M.data.Parameter)
  /-- It is a zero. -/
  equation_eq_zero : M.structureEquation hv (M.isFrame hc.boundary hv)
    (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) isFibreStructure) hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ) = 0
  /-- The derivative is onto. -/
  surjective : Surjective (M.structureDeriv hv (M.isFrame hc.boundary hv)
    (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) isFibreStructure) hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ))
  /-- Its kernel has dimension `d`. -/
  rank_ker : Module.rank ℝ (M.structureDeriv hv (M.isFrame hc.boundary hv)
    (SourceCover.isFrame_valueFrame hv (M.isFrame hc.boundary hv) isFibreStructure) hp'
    (ContinuousLinearMap.id ℝ M.data.Parameter) K (0, ξ)).ker = d
  /-- Values near those of the curve have small differences from the centre. -/
  exists_close : ∃ η₀ > 0, ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
    let c := M.cover.readingChart i
    u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
      z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
        ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ / 2 ∧
        M.expMap i (c (M.centre q)) (flatDifference M.system c (M.centre q) (c.symm z)) = z
  /-- The section reads the curve in the fibres. -/
  patch_eq : ∀ i, ∀ q ∈ (M.cover.chart i).source,
    M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
      M.cover.fibreReading M.system M.centre i q (u q)

instance {K : H.structuresSplitOver V} {e : FlatSystem H.1}
    {hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v} {hv : IsStripMap v Pm Pp}
    {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp' : p ≠ ⊤} {d : ℕ} (D : RegularStory K e hc hv p hp' d) :
    Fintype D.ι := D.fintype

/-- **The models of a generic structure** at a curve of index zero, or of index one if the twist
does not depend on the height and the curve is not trivial. -/
theorem exists_regularStory (K : H.structuresSplitOver V) (hV : V ∈ 𝓝 H.puncture)
    (hVc : closure V ⊆ H.endChart.source) (e : FlatSystem H.1) {Va : H.Surface → ℂ}
    (hVa : IsAngularField H Va) (hg : 0 < H.genus)
    (hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v) (hv : IsStripMap v Pm Pp)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a))
    (hw : IsTautological H.1 Pm Pp u v w) {d : ℕ} (hindex : H.embeddedIndex x y n ρs = d)
    {R : Set ℝ} (hd : d = 0 ∧ R = {0} ∨ d = 1 ∧
      (∀ z a, ∀ r : ℝ, H.twist (z + r * Complex.I) a = H.twist z a) ∧ ∃ q, u q ∉ x.1)
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤)
    (hmv : MovesByTranslation (fun K : H.structuresSplitOver V =>
      tautMaps H (K : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) x y n ρs) R p K w) :
    ∃ ρ > (0 : ℝ), ∀ ε > (0 : ℝ), ∃ D : RegularStory K e hc hv p hp' d,
      D.M.radius = ρ ∧ D.δ ≤ ε := by
  refine (exists_regularModel K hV hVc e hVa hg hc ⟨w, hw, hn⟩ hw hindex hd hp hp' hmv).imp
    fun ρ hρ => hρ.imp_right fun hρ ε hε => ?_
  refine (hρ ε hε).elim fun ι h => h.elim fun _ h => h.elim fun M h => h.elim fun t h =>
    h.elim fun δ h => h.elim fun ξ h => h.elim fun hK h => ?_
  have h2 := h.2.2
  have h3 := h2.2.2.2.2
  have h4 := h3.2.2.2.2.2
  have h5 := h4.2.2.2.2
  exact ⟨⟨ι, M, t, δ, ξ, hK, h2.1, h2.2.1, h2.2.2.1, h2.2.2.2.1, h3.1, h3.2.1, h3.2.2.1,
    h3.2.2.2.1, h3.2.2.2.2.1, h4.1, h4.2.1, h4.2.2.1, h4.2.2.2.1, h5.1, h5.2.1, h5.2.2.1,
    h5.2.2.2.1, h5.2.2.2.2.1, h5.2.2.2.2.2.1⟩, h.1, h.2.1⟩

namespace RegularStory

variable {K : H.structuresSplitOver V} {e : FlatSystem H.1}
  {hc : H.IsCurve (K.1 : H.StructureFamily) x y ρs Pm Pp E u v} {hv : IsStripMap v Pm Pp}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {hp' : p ≠ ⊤} {d : ℕ}

/-- A clock of a story with values in `F`: on nearby curves it is affine in the sections, it does
not see the ends, and it completes the derivative of the equation to an isomorphism. -/
structure Clock (D : RegularStory K e hc hv p hp' d) (F : Type) [NormedAddCommGroup F]
    [NormedSpace ℝ F] where
  /-- The clock. -/
  G : C(ℝ × I, SymmetricProductSpace H.Surface H.genus) → F
  /-- The line of its window. -/
  s₀ : I
  /-- The lower end of the window. -/
  a : ℝ
  /-- The upper end of the window. -/
  b : ℝ
  /-- The clock on sections. -/
  l : (Fin D.M.cover.size → TR.StripSections 1 p) →L[ℝ] F
  /-- The values at which it can be read. -/
  W : Set (H.Surface × H.Surface)
  /-- The line is inside the strip. -/
  mem_Ioo : (s₀ : ℝ) ∈ Ioo (0 : ℝ) 1
  /-- Being readable is an open condition. -/
  isOpen : IsOpen W
  /-- The curve itself can be read. -/
  diag_mem : ∀ z, (z, z) ∈ W
  /-- On nearby curves the clock is affine in the sections. -/
  eventually_eq : ∀ᶠ β in 𝓝 (0 : D.M.data.Parameter),
    ∀ (η : Fin D.M.cover.size → TR.StripSections 1 p)
      (f : C(ℝ × I, SymmetricProductSpace H.Surface H.genus)),
      (∀ i, ∀ q ∈ (D.M.cover.chart i).source, D.M.cover.psi i q ≠ 0 →
        ‖D.M.cover.patch (D.M.cover.frameChange D.M.centre) η i q‖ < D.M.radius ∧
          D.M.curve η q =
            D.M.point i q (D.M.cover.patch (D.M.cover.frameChange D.M.centre) η i q)) →
      (∃ N : Set ℝ, N.Finite ∧ ∀ t ∈ Ioo a b \ N, ∃ S : Finset X,
        (∀ r, r ∈ S ↔ r ∉ Pm ∪ Pp ∧ D.M.data.deform β r = windowPoint s₀ t) ∧
        (∀ r ∈ S, (u r, D.M.curve η r) ∈ W) ∧
        SymmetricProductSpace.points (f (t, s₀)) = S.val.map (D.M.curve η)) →
      G f = l η - l D.ξ.1
  /-- It does not see the ends. -/
  exists_height : ∃ R : ℝ, ∀ η : Fin D.M.cover.size → TR.StripSections 1 p,
    (∀ j, η j = 0 ∨ ((D.M.cover.nbhd j ∩ (Pm ∪ Pp)).Nonempty ∧
      ∀ z ∈ strip, |z.2| ≤ R → CR.rep (η j) z = 0)) → l η = 0
  /-- The completion of the derivative. -/
  equiv : (D.M.data.Parameter × (D.M.cover.system hv (D.M.isFrame hc.boundary hv)).sections p) ≃L[ℝ]
    (D.M.cover.system hv (SourceCover.isFrame_valueFrame hv (D.M.isFrame hc.boundary hv)
      D.isFibreStructure)).values p × F
  /-- It is the derivative with the clock. -/
  equiv_apply : ∀ c, equiv c = (D.M.structureDeriv hv (D.M.isFrame hc.boundary hv)
    (SourceCover.isFrame_valueFrame hv (D.M.isFrame hc.boundary hv) D.isFibreStructure) hp'
    (ContinuousLinearMap.id ℝ D.M.data.Parameter) K (0, D.ξ) c, l c.2.1)

/-- **The clock of a static story.**  Where the nearby maps of the class are translates, a regular
model of index one has a clock that is one of the tautological map. -/
theorem exists_clock (D : RegularStory K e hc hv p hp' 1) (hp : 2 < p)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hV : V ∈ 𝓝 H.puncture) (hn : ∀ a ∉ H.alphaSet ∪ H.betaSet, HasWindingAt a w (n a))
    (hw : IsTautological H.1 Pm Pp u v w) (hindex : H.embeddedIndex x y n ρs ≠ 0)
    (hdisc : ∀ w : tautMaps H (K.1 : H.StructureFamily) x y n ρs, ∀ᶠ w' in 𝓝 w,
      ∃ τ, translate τ w.1 = w'.1) :
    ∃ (C : D.Clock ℝ) (G' : _), Orbits.IsClock w C.G G' := by
  refine (D.M.exists_levelData K hc hv hp hp' D.isChangeRadius D.ξ D.curve_eq
    (fun i => (D.isSmoothDecaying i).smooth) D.norm_patch_le D.norm_rep_le
    (SourceCover.isFrame_valueFrame hv (D.M.isFrame hc.boundary hv) D.isFibreStructure) hV
    ⟨w, hw, hn⟩ hw rfl hdisc hindex D.disjoint D.exists_centre_eq D.mem_domain D.equation_eq_zero
    D.surjective (Module.rank_eq_one_iff_finrank_eq_one.1 (by simpa using D.rank_ker))).elim fun G h =>
      h.elim fun G' h => h.elim fun s₀ h => h.elim fun a h => h.elim fun b h => h.elim fun l h =>
        h.elim fun W h => ?_
  have h2 := h.2.2.2.2
  exact h2.2.2.elim fun e he => ⟨⟨G, s₀, a, b, l, W, h.2.1, h.2.2.1, h.2.2.2.1, h2.1, h2.2.1, e,
    he⟩, G', h.1⟩

/-- **The trivial clock of a moving story.**  In a regular model of index zero the derivative is an
isomorphism. -/
theorem nonempty_clock (D : RegularStory K e hc hv p hp' 0) (hp : 2 < p) :
    Nonempty (D.Clock PUnit) := by
  have : CompleteSpace ((D.M.cover.system hv (D.M.isFrame hc.boundary hv)).sections p) :=
    (D.M.cover.system hv _).completeSpace_sections hp hp'
  have : CompleteSpace ((D.M.cover.system hv (SourceCover.isFrame_valueFrame hv
      (D.M.isFrame hc.boundary hv) D.isFibreStructure)).values p) :=
    (D.M.cover.system hv _).completeSpace_values hp'
  have hker : (D.M.structureDeriv hv (D.M.isFrame hc.boundary hv)
      (SourceCover.isFrame_valueFrame hv (D.M.isFrame hc.boundary hv) D.isFibreStructure) hp'
      (ContinuousLinearMap.id ℝ D.M.data.Parameter) K (0, D.ξ)).ker = ⊥ :=
    Submodule.rank_eq_zero.1 (by simpa using D.rank_ker)
  exact ⟨{
    G := fun _ => 0
    s₀ := ⟨1 / 2, by norm_num, by norm_num⟩
    a := 0
    b := 0
    l := 0
    W := univ
    mem_Ioo := by norm_num
    isOpen := isOpen_univ
    diag_mem := fun _ => mem_univ _
    eventually_eq := .of_forall fun _ _ _ _ _ => Subsingleton.elim _ _
    exists_height := ⟨0, fun _ _ => rfl⟩
    equiv := (ContinuousLinearEquiv.ofBijective _ hker
      (LinearMap.range_eq_top.2 D.surjective)).trans
        (ContinuousLinearEquiv.prodUnique ℝ _ PUnit).symm
    equiv_apply := fun c => Prod.ext rfl (Subsingleton.elim _ _) }⟩

end RegularStory

end BorderedFloer.Isotopy
