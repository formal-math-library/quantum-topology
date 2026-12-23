/-
The discs of thin necks of index at most zero.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.DiscTurns
import Canon.Lemmas.FurtherProofs.FloerNaturality.ThinNecks.Proofs.ThinNeck
import Canon.Lemmas.FurtherProofs.NeckTriangles.ModelEdges
import Canon.Lemmas.FurtherProofs.NeckTriangles.Proofs.DiscClasses

/-!
# Discs of low index on thin necks

A disc of index at most zero between generators of the diagram with a thin pair of circles comes
from a class of the diagram and a pair of crossings of the circles.  Its strip is one on the short
neck with edges on these circles, and it turns as a disc of the class.

## Main definitions

* `FurtherProofs.FloerNaturality.ThinNeck`: a thin neck with its data.
* `FurtherProofs.FloerNaturality.ThinNeck.ThinDisc`: its discs of index at most zero.
* `FurtherProofs.FloerNaturality.ThinNeck.ThinDisc.Domain`: a domain of such a disc with the class
  of the diagram that it comes from.

## Main results

* `FurtherProofs.FloerNaturality.ThinNeck.ThinDisc.nonempty_domain`: the domain.
* `FurtherProofs.FloerNaturality.ThinNeck.ThinDisc.Domain.isNeckStrip`: the strip.
* `FurtherProofs.FloerNaturality.ThinNeck.ThinDisc.Domain.turnsAs`: the turns.
-/

open MeasureTheory Set Metric Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open FurtherProofs.NeckTriangles
open scoped Manifold ContDiff NNReal ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

/-- Area densities depend on the area form only. -/
theorem areaDensity_congr {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ}
    {g g' : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ fun p : S => TangentSpace 𝓘(ℝ, ℂ) p}
    (h : ∀ (y : S) (v w : ℂ), g.inner y (Complex.I * v : ℂ) w = g'.inner y (Complex.I * v : ℂ) w)
    (u : ℂ → SymmetricProductSpace S d) (z : ℂ) : areaDensity g u z = areaDensity g' u z := by
  unfold areaDensity
  split_ifs
  exacts [Finset.sum_congr rfl fun k _ => h _ _ _, rfl]

variable {D : MultiDiagram 3} {h01 : (0 : Fin 3) ≠ 1}

/-- The generators over those in `S` come from them and the crossings of the circles. -/
theorem MultiPlace.exists_eq_overGenerator {N : MultiPlace D} {T : MarkedCircles} {l : ℝ}
    {c : BoundaryCoordinates D.Surface 1} {hc : IsShrunkCoordinate c N.coord l}
    {S : Set (D.Generator 0 1)} {y : (N.thinModel hc T).Generator}
    (hy : y ∈ N.thinGenerators hc T S) :
    ∃ x ∈ S, ∃ (e : AngleTorus) (he : e ∈ range (T.circle 0) ∩ range (T.circle 1)), y =
      overGenerator hc.target (disjoint_source_of_shrunk hc N.disjoint) T.isTorusSystem x he := by
  obtain ⟨x, hx, e, hxe⟩ := hy
  have he : ∀ {i j : Fin 3}, x.1 ∈ torus (range ∘ D.curve j) →
      y.1 ∈ torus (range ∘ (N.model hc T.isTorusSystem).curve i) → e ∈ range (T.circle i) :=
    fun hx hy => mem_range_of_gluePoint_mem_torus (hc := hc.target)
      (hdis := disjoint_source_of_shrunk hc N.disjoint) T.isTorusSystem hx (hxe ▸ hy)
  exact ⟨x, hx, e, ⟨he x.2.1 y.2.1, he x.2.1 y.2.2⟩, Subtype.ext hxe⟩

/-- A thin neck with all its data. -/
structure ThinNeck (N : MultiPlace D) (T : MarkedCircles) (A : AnalyticData (D.pair 0 1 h01))
    (J : D.PathOn) (U : Set AngleTorus) (K : ℝ≥0) (b : ℝ)
    (P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus) extends ShortNeck (N.pair h01) A J U K b P where
  /-- The data of the diagram with the circles `T`. -/
  thinData : AnalyticData (N.thinModel shrunk T)
  isThinNeck : IsThinNeck N shrunk T A J U K b P marking data thinData path

namespace ThinNeck

variable {N : MultiPlace D} {T : MarkedCircles} {A : AnalyticData (D.pair 0 1 h01)} {J : D.PathOn}
  {U : Set AngleTorus} {K : ℝ≥0} {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus}
  (M : ThinNeck N T A J U K b P)

/-- Where `J` is the complex structure, the path is a product of `J`. -/
theorem isProductAt_of_eq_I {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    {y : SymmetricProductSpace M.marking.Carrier (D.d + 1)} (hy : y ∈ M.split.target)
    (hI : ∀ v : Fin D.d → ℂ, J s (M.outerPoints y) v = Complex.I • v) : M.IsProductAt J s y := by
  have h := M.isThinNeck.split_of_eq_I s hs _ (M.split.map_target hy) hI
  rwa [show appendPoint (SymmetricProductSpace.map (neckOuter N.coord M.marking.map.toHomeomorph
    (2 * √b)) (M.split.symm y).1, (M.split.symm y).2) = y from M.split.right_inv hy] at h

/-- The diagram with the circles `T` on the surface of the neck. -/
abbrev thinDiagram : PointedDiagram := markedDiagram (N.thinModel M.shrunk T) M.marking

/-- Its generator over a generator of the pair and a crossing of the circles. -/
def thinGenerator (x : D.Generator 0 1) {e : AngleTorus}
    (he : e ∈ range (T.circle 0) ∩ range (T.circle 1)) : M.thinDiagram.Generator :=
  markedGenerator (N.thinModel M.shrunk T) M.marking (overGenerator M.shrunk.target
    (disjoint_source_of_shrunk M.shrunk N.disjoint) T.isTorusSystem x he)

/-- The crossings of the circles are off the disc of the torus. -/
theorem notMem_source {e : AngleTorus} (he : e ∈ range (T.circle 0) ∩ range (T.circle 1)) :
    e ∉ (torusCoordinates.coord 0).source := by
  obtain ⟨⟨s, rfl⟩, -⟩ := he
  exact T.isTorusSystem.notMem 0 s

/-- **The tuple** of a generator. -/
theorem coe_thinGenerator (x : D.Generator 0 1) {e : AngleTorus}
    (he : e ∈ range (T.circle 0) ∩ range (T.circle 1)) :
    (M.thinGenerator x he).1 = M.split (x.1, M.torusPart e) :=
  M.map_gluePoint x.1 (notMem_source he)

/-- The discs of index at most zero over the generators `x` and `y` and two crossings. -/
abbrev ThinDisc (x y : D.Generator 0 1) {e e' : AngleTorus}
    (he : e ∈ range (T.circle 0) ∩ range (T.circle 1))
    (he' : e' ∈ range (T.circle 0) ∩ range (T.circle 1)) : Type :=
  LowDisc (D := M.thinDiagram) M.path (M.thinGenerator x he) (M.thinGenerator y he')

namespace ThinDisc

variable {M} {x y : D.Generator 0 1} {e e' : AngleTorus}
  {he : e ∈ range (T.circle 0) ∩ range (T.circle 1)}
  {he' : e' ∈ range (T.circle 0) ∩ range (T.circle 1)} (X : M.ThinDisc x y he he')

/-- The strip of a low disc on the surface of the neck. -/
def strip : ℝ × ℝ → SymmetricProductSpace M.marking.Carrier (D.d + 1) :=
  stripForm X.disc

/-- The low disc is constant. -/
def IsConstant : Prop :=
  ∀ z, X.disc z = (M.thinGenerator x he).1

/-- A domain of a low disc that is outside the domain of a disc of the diagram with a constant
added, which adds to the index.  It is at most `C`, with value at most `B` at the neck, and the disc
is constant if both crossings are the same and the domain outside is zero. -/
structure Domain (B C : ℕ) where
  /-- The disc of the diagram. -/
  disc : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)
  isWhitneyDisk : IsWhitneyDisk (torus (range ∘ D.curve 0)) (torus (range ∘ D.curve 1)) x.1 y.1 disc
  /-- The domain of this disc. -/
  outer : D.Surface → ℤ
  isDomain_outer : IsDomain (range ∘ D.curve 0) (range ∘ D.curve 1)
    (Quot.mk _ ⟨disc, isWhitneyDisk⟩) outer
  /-- The index of this disc. -/
  index : ℤ
  isMaslovIndex : IsMaslovIndex (range ∘ D.curve 0) (range ∘ D.curve 1)
    (Quot.mk _ ⟨disc, isWhitneyDisk⟩) index
  /-- The constant. -/
  shift : ℤ
  index_eq : X.index = index + 2 * shift + T.discIndex 0 1 e e'
  /-- The domain of the low disc. -/
  domain : M.marking.Carrier → ℤ
  isDomain : IsDomain (range ∘ M.thinDiagram.lower) (range ∘ M.thinDiagram.upper) X.whitneyClass
    domain
  domain_eq : ∀ p ∈ (oldMap M.small).source,
    p ∈ offCurves (range ∘ D.curve 0) (range ∘ D.curve 1) →
      domain (M.marking.map (oldMap M.small p)) = outer p + shift
  domain_le : ∀ q ∈ offCurves (range ∘ M.thinDiagram.lower) (range ∘ M.thinDiagram.upper),
    domain q ≤ C
  /-- The value at the neck. -/
  value : ℕ
  outer_add_shift : outer (N.coord.point 0) + shift = value
  value_le : value ≤ B
  isConstant : x = y → e = e' →
    (∀ p ∈ offCurves (range ∘ D.curve 0) (range ∘ D.curve 1), outer p + shift = 0) → X.IsConstant

/-- **The domain** of a low disc. -/
theorem nonempty_domain {β : ℕ → ℕ} (hold : T.HasOldDiscs β) (hβ : β 0 ≤ 1) (hk : D.k = 1)
    (hidx : -1 ≤ T.discIndex 0 1 e e') {S : Set (D.Generator 0 1)} {B : ℕ}
    (hB : HasLowDomainBound (D.pair 0 1 h01) S B) (hx : x ∈ S) (hy : y ∈ S) :
    Nonempty (X.Domain B (B + β B)) := by
  obtain ⟨h, hh, hh0, hconst⟩ := LowDisc.exists_domain_nonneg (D := N.thinModel M.shrunk T)
    (c := M.marking) X M.isThinNeck.isPath_thin
  have hμ := LowDisc.isMaslovIndex_read (D := N.thinModel M.shrunk T) (c := M.marking) X
  have hdom := LowDisc.isDomain_read (D := N.thinModel M.shrunk T) (c := M.marking) X hh
  have hoff := offCurves_marked (D := N.thinModel M.shrunk T) M.marking
  have hh0' : ∀ q ∈ offCurves (range ∘ (N.thinModel M.shrunk T).lower)
      (range ∘ (N.thinModel M.shrunk T).upper), 0 ≤ (h ∘ M.marking.map) q := fun q hq =>
    hh0 _ (hoff.symm.subset (mem_image_of_mem _ hq))
  obtain ⟨φ, f, μ, m, k, hf, hμ₀, hsum, hfg, hfk, hkB, hle⟩ := hold.exists_class_of_nonneg hk
    (by decide : (0 : Fin 3) < 1) hB hx hy rfl rfl hμ (X.index_le.trans (by omega)) hdom hh0'
  obtain ⟨⟨g, hg⟩, rfl⟩ := Quot.exists_rep φ
  refine ⟨⟨g, hg, f, hf, μ, hμ₀, m, hsum, h, hh, hfg, fun q hq => ?_, k, ?_, hkB,
    fun hxy hee h0 => hconst fun q hq => ?_⟩⟩
  · obtain ⟨q, hq', rfl⟩ := hoff.subset hq
    exact (hle q hq').trans_eq (by push_cast; rfl)
  · rw [← hfk, domain_eq_of_mem_coord_source N.target (N.disjoint.mono_right subset_union_left) hf
      ((M.shrunk.mem_source _).1 (M.small.point_mem 0)).1]
  · subst hxy hee
    exact hold.domain_eq_zero hβ hk (by decide : (0 : Fin 3) < 1) hdom hh0' (fun p hp hpD =>
      (hfg p hp (mem_offCurves_of_notMem_circleUnion hpD)).trans
        (h0 p (mem_offCurves_of_notMem_circleUnion hpD))) hq

variable {X} {B C k : ℕ} (Y : X.Domain B C)

include Y

/-- **The strip of a low disc** is a strip on the short neck. -/
theorem Domain.isNeckStrip (hk : Y.value = k) :
    IsNeckStrip M.toShortNeck (T.circle 0) (T.circle 1) x y e e' k C X.strip := by
  obtain ⟨-, hW, -, -⟩ := id X.mem
  obtain ⟨hv, ⟨E, hE, -, hnd⟩, -⟩ := Stab.exists_strip_facts (D := M.thinDiagram)
    (markedData (D := N.thinModel M.shrunk T) M.marking M.thinData) M.isThinNeck.isPath_thin X.mem
  refine ⟨T.isTorusSystem.notMem 0, T.isTorusSystem.notMem 1, hv, ⟨E, hE, hnd⟩, ?_, fun p hp => ?_,
    he.symm, he'.symm, ?_, ?_⟩
  · refine (lintegral_congr fun z => congrArg ENNReal.ofReal (areaDensity_congr (g := M.metric)
      (g' := (markedData (D := N.thinModel M.shrunk T) M.marking M.thinData).metric) (fun y v w =>
      (inner_markedData_thin (B := M.data) M.isThinNeck.metric_eq y v w).symm) _ z)).trans_le ?_
    exact lintegral_areaDensity_strip_le (D := M.thinDiagram)
      (markedData (D := N.thinModel M.shrunk T) M.marking M.thinData) M.isThinNeck.isPath_thin
      (K := K) (hasAreaBound_of_diffeomorph M.thinData.isInvariantI_metric
        (markedData (D := N.thinModel M.shrunk T) M.marking M.thinData).isInvariantI_metric
        M.marking.map (metric_markedData (D := N.thinModel M.shrunk T) M.marking M.thinData)
        (by rw [M.isThinNeck.metric_eq]; exact M.isShortNeck.hasAreaBound))
      X.mem fun p hp n hn => (Y.isDomain p hp n).1 hn ▸ Y.domain_le p hp
  · obtain ⟨_, ⟨a, ⟨ha, has, -⟩, rfl⟩, rfl⟩ := id hp
    have haD := disjoint_left.1 (N.disjoint.mono_right subset_union_left) has
    have hoff : M.marking.map (oldMap M.small a) ∈
        offCurves (range ∘ M.thinDiagram.lower) (range ∘ M.thinDiagram.upper) :=
      (offCurves_marked (D := N.thinModel M.shrunk T) M.marking).symm.subset (mem_image_of_mem _
        (mem_offCurves_of_notMem_circleUnion (oldMap_notMem_circleUnion T.isTorusSystem ha haD)))
    obtain ⟨hfin, hle⟩ := ncard_stripForm_le (D := M.thinDiagram)
      (M.marking.map.toHomeomorph.isOpenMap _ (isOpen_neckBand _ _))
      (fun s hs y hy v => M.isShortNeck.eq_I s hs y hy v) X.mem Y.isDomain hp hoff
    refine ⟨hfin, Nat.cast_le.1 (hle.trans_eq ?_)⟩
    rw [Y.domain_eq a ha (mem_offCurves_of_notMem_circleUnion haD), ← hk, ← Y.outer_add_shift,
      domain_eq_of_mem_coord_source N.target (N.disjoint.mono_right subset_union_left)
        Y.isDomain_outer has]
  · rw [← M.coe_thinGenerator x he]
    exact GLUB.tendsto_stripForm_atBot hW
  · rw [← M.coe_thinGenerator y he']
    exact GLUB.tendsto_stripForm_atTop hW

/-- **A low disc turns as a disc of the diagram** whose domain is its own up to a constant. -/
theorem Domain.turnsAs : M.toShortNeck.TurnsAs x y Y.disc X.strip := by
  obtain ⟨-, hW, -, -⟩ := id X.mem
  exact M.toShortNeck.turnsAs_of_model (notMem_source he) (notMem_source he') ((hW.1 _ rfl).trans
    (M.coe_thinGenerator x he)) ((hW.2.1 _ rfl).trans (M.coe_thinGenerator y he'))
    fun V W hWold hWnew Θ Θ' hΘ hΘ' => disc_turn_eq_of_model M.shrunk.target
      (disjoint_source_of_shrunk M.shrunk N.disjoint) T.isTorusSystem hWold hWnew
      (by decide : (0 : Fin 3) < 1) rfl rfl
      (LowDisc.isWhitneyDisk_read (D := N.thinModel M.shrunk T) (c := M.marking) X)
      (LowDisc.isDomain_read (D := N.thinModel M.shrunk T) (c := M.marking) X Y.isDomain)
      Y.isWhitneyDisk Y.isDomain_outer Y.domain_eq hΘ' hΘ

end ThinDisc

end ThinNeck

end FurtherProofs.FloerNaturality
