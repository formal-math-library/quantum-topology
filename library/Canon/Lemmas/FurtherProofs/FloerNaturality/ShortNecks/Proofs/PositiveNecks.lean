/-
Short necks over a positive path are positive.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.StripChains
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.StripSquares

/-!
# Positive paths of short necks

At a path of structures whose non-constant discs have positive index, the paths of short necks have
this property too.  Otherwise there are discs of index at most zero on shorter and shorter necks.
Off few small squares the point on the torus is near the crossing, so the points outside are
solutions for the given path.  They tend to a chain of discs of positive index, and the squares take
nothing off the index, so the domains are zero and the discs are constant.

## Main results

* `FurtherProofs.FloerNaturality.ShortNeck.isPositivePath`: one neck.
* `FurtherProofs.FloerNaturality.exists_isPositivePath_of_isShortNeck`: the length of the necks.
-/

open MeasureTheory Set Metric Filter Function FloerAnalysis FloerAnalysis.Stab HeegaardFloer
open SymmetricProductSpace FloerAnalysis.PairBlend FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology ENNReal NNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {D : PointedDiagram} {N : NeckPlace D} {A : AnalyticData D} {J : D.target.Path D.d}
  {U : Set AngleTorus} {K : ℝ≥0} {S : Set D.Generator} {x y : D.Generator}

section OneNeck

variable {b : ℝ} {P : EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} {M : ShortNeck N A J U K b P}

/-- The multiplicity of a disc of low index at a point of the band is bounded. -/
theorem ShortNeck.LowDisc.exists_multiplicity (X : M.LowDisc x y) (hk : D.k = 1) {B : ℕ}
    (hB : HasLowDomainBound D S B) (hx : x ∈ S) (hy : y ∈ S)
    {q₀ : D.Surface} (hq₀ : q₀ ∈ (N.coord.coord 0).source)
    (hq₁ : b < ‖N.coord.coord 0 q₀‖) (hq₂ : ‖N.coord.coord 0 q₀‖ < 1) :
    ∃ k : Fin (B + 1), ∀ h : M.marking.Carrier → ℤ, IsDomain (range ∘ M.diagram.lower)
      (range ∘ M.diagram.upper) X.whitneyClass h → h (M.outer q₀) = (k : ℕ) := by
  obtain ⟨-, -, -, -, -, h', -, -, -, hh, -, hbd, -⟩ := X.exists_domain hk hB hx hy
  have hoff := M.mem_offCurves (p := M.outer q₀) ⟨_, ⟨q₀, ⟨M.shrunk.mem_oldMap_source fun h => by
    linarith [h.2, M.size_le, M.shrunk.pos], hq₀, hq₁, hq₂⟩, rfl⟩, rfl⟩
  obtain ⟨h0, h1⟩ := hbd _ hoff
  exact ⟨⟨(h' (M.outer q₀)).toNat, by omega⟩, fun h'' hh'' =>
    ((hh'' _ hoff _).1 ((hh _ hoff _).2 rfl)).symm.trans (Int.toNat_of_nonneg h0).symm⟩

/-- **The path of a short neck is positive** when its discs of index at most zero are constant. -/
theorem ShortNeck.isPositivePath (M : ShortNeck N A J U K b P)
    (hS : ∀ x ∈ S, ∀ y : D.Generator, Nonempty (Degeneration.Cls D.lower D.upper x y) → y ∈ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ X : M.LowDisc x y, ∀ z, X.disc z = (M.generator x).1) :
    IsPositivePath (D := M.diagram)
      (markedGenerator (N.model M.shrunk) M.marking '' N.generators M.shrunk S) M.path := by
  refine isPositivePath_of_lowDisc (isClassClosed_marked _ (mem_image_modelGenerator hS)) ?_
  rintro - ⟨-, ⟨x, hx, rfl⟩, rfl⟩ - ⟨-, ⟨y, hy, rfl⟩, rfl⟩ X
  exact h x hx y hy X

end OneNeck

variable {κ : Type*} [TopologicalSpace κ] [CompactSpace κ]
  [SeqCompactSpace κ] {P : κ → EndomorphismField 𝓘(ℝ, ℂ) AngleTorus} (hP : Continuous P)
  (hstr : ∀ i, IsTorusStructure (P i)) (hJ : A.IsPath J)
  (hpos : IsPositivePath S J) (hk : D.k = 1) {B : ℕ} (hB : HasLowDomainBound D S B)
  (hU : U ∈ 𝓝 (AngleTorus.mk 1 1)) {q₀ : D.Surface}

include hP hstr hJ hpos hk hB hU

/-- Some discs of index at most zero of a sequence of short necks whose bands shrink are constant,
if they have the same multiplicity at a point of the disc of the neck. -/
theorem exists_disc_eq (hx : x ∈ S) (hy : y ∈ S) {b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {r : ℕ → κ} {M : ∀ n, ShortNeck N A J U K (b n) (P (r n))} (X : ∀ n, (M n).LowDisc x y)
    (hq₀ : q₀ ∈ (N.coord.coord 0).source) (hq₁ : 1 / 2 < ‖N.coord.coord 0 q₀‖)
    (hq₂ : ‖N.coord.coord 0 q₀‖ < 1) {k : ℕ} (hk' : ∀ n (h : (M n).marking.Carrier → ℤ),
      IsDomain (range ∘ (M n).diagram.lower) (range ∘ (M n).diagram.upper) (X n).whitneyClass h →
        h ((M n).outer q₀) = k) :
    ∃ n, ∀ z, (X n).disc z = ((M n).generator x).1 := by
  choose g hg f μ m h hf hμ hidx hh hmod hbd hconst using fun n =>
    (X n).exists_domain hk hB hx hy
  have hfk : ∀ n, f n q₀ + m n = k := fun n => by
    rw [← hk' n (h n) (hh n)]
    exact ((hmod n).old q₀ ((M n).shrunk.mem_oldMap_source fun h => by
      linarith [h.2, (M n).size_le, (M n).shrunk.pos, (M n).lt])
      (mem_offCurves_of_mem_coord (hc := N.target) (hdis := N.disjoint) hq₀)).symm
  have hv := fun n => (X n).isNeckStrip (hf n) (hh n) (hmod n) (fun q hq => (hbd n q hq).2) hq₀
    (hfk n)
  obtain ⟨ψ, l, Z, ε, hψ, hε, H⟩ := exists_crossing_squares hP hstr hv hU (fun _ => rfl) hb
  obtain ⟨n, -, -, hn⟩ := exists_outer_domain_eq_zero hP hstr hJ hpos hk (mem_of_mem_nhds hU) hx
    (hb.comp hψ.tendsto_atTop) (fun n => hv (ψ n)) hε H (fun n => hg (ψ n)) (fun n => hf (ψ n))
    (fun n => hμ (ψ n)) (fun n => hidx (ψ n) ▸ (X (ψ n)).index_le)
    (fun n => (X (ψ n)).turnsAs (hg (ψ n)) (hf (ψ n)) (hh (ψ n)) (hmod (ψ n))) hq₀
    fun n => hfk (ψ n)
  exact ⟨ψ n, hconst (ψ n) hn⟩

/-- The discs of index at most zero on necks that are short enough are constant, if they have the
multiplicity `k` at a point of the disc of the neck. -/
theorem eventually_disc_eq (hx : x ∈ S) (hy : y ∈ S) (hq₀ : q₀ ∈ (N.coord.coord 0).source)
    (hq₁ : 1 / 2 < ‖N.coord.coord 0 q₀‖) (hq₂ : ‖N.coord.coord 0 q₀‖ < 1) (k : ℕ) :
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ (i : κ) (M : ShortNeck N A J U K b (P i)) (X : M.LowDisc x y),
      (∀ h : M.marking.Carrier → ℤ, IsDomain (range ∘ M.diagram.lower) (range ∘ M.diagram.upper)
        X.whitneyClass h → h (M.outer q₀) = k) → ∀ z, X.disc z = (M.generator x).1 := by
  by_contra hcon
  rw [not_eventually] at hcon
  obtain ⟨b, hb, hb'⟩ := exists_seq_forall_of_frequently hcon
  push Not at hb'
  choose r M X hk' z hz using hb'
  obtain ⟨n, hn⟩ := exists_disc_eq hP hstr hJ hpos hk hB hU hx hy
    (hb.mono_right nhdsWithin_le_nhds) X hq₀ hq₁ hq₂ hk'
  exact hz n (hn _)

variable (N K) in
/-- **Short necks over a positive path are positive**: for a compact family of structures of the
torus there is one length below which every short neck with constant `K` over a path whose
non-constant discs have positive index has this property too. -/
theorem exists_isPositivePath_of_isShortNeck :
    ∃ δ > 0, ∀ b ∈ Ioo 0 δ, ∀ l ≤ b, ∀ (c : BoundaryCoordinates D.Surface 1)
      (hc : IsShrunkCoordinate c N.coord l) (i : κ) (X : MarkedSurface (ModelSurface c))
      (A' : AnalyticData (N.model hc)) (Q : (markedDiagram (N.model hc) X).target.Path (D.d + 1)),
      IsShortNeck N hc A J U K b (P i) X A' Q →
        IsPositivePath (D := markedDiagram (N.model hc) X)
          (markedGenerator (N.model hc) X '' N.generators hc S) Q := by
  have : Finite D.Generator := D.finite_generator
  -- a point of the disc of the neck
  have hw : (3 / 4 : ℂ) ∈ (N.coord.coord 0).target := by
    rw [N.target]
    norm_num
  set q₀ := (N.coord.coord 0).symm (3 / 4)
  have hq₀ : q₀ ∈ (N.coord.coord 0).source := (N.coord.coord 0).map_target hw
  have hq : ‖N.coord.coord 0 q₀‖ = 3 / 4 := by
    rw [(N.coord.coord 0).right_inv hw]
    norm_num
  have key := (eventually_all.2 fun x : S => eventually_all.2 fun y : S =>
    eventually_all.2 fun k : Fin (B + 1) => eventually_disc_eq (K := K) hP hstr hJ hpos hk hB hU
      x.2 y.2 hq₀ (by rw [hq]; norm_num) (by rw [hq]; norm_num) k).and
        (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 256))
  obtain ⟨δ, hδ, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 key
  refine ⟨δ, hδ, fun b hb l hl c hc i X A' Q h => ?_⟩
  obtain ⟨hdisc, hb0, hb1⟩ := hsub hb
  let M : ShortNeck N A J U K b (P i) := ⟨l, c, hc, hl, by linarith, hstr i, X, A', Q, h⟩
  refine M.isPositivePath hpos.mem fun x hx y hy X' => ?_
  obtain ⟨k, hk'⟩ := X'.exists_multiplicity hk hB hx hy hq₀ (by linarith) (by linarith)
  exact hdisc ⟨x, hx⟩ ⟨y, hy⟩ k i M X' hk'

end FurtherProofs.FloerNaturality
