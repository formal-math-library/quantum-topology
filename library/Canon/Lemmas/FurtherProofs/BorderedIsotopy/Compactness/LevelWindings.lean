/-
The twisted curves of a level system and their domains.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelLimits
import Canon.Lemmas.FloerAnalysis.CPT.ChainWinding
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LevelSystem
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.SimpleLimit
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.Constancy

/-!
# The curves of a level system

The levels of a level system are the tautological maps of simple curves between consecutive
generators.  The multiplicity of a domain at a point off the curves is the winding of the
tautological map about the divisor of the point, and windings add along chains: so the domain of
a late curve is the sum of the domains of the levels.

## Main results

* `BorderedFloer.Isotopy.IsLevelSystem.isChainLimit_discs`: the chain of the discs of the levels.
* `BorderedFloer.Isotopy.IsLevelSystem.exists_notMem_generator`: no level is trivial.
* `BorderedFloer.Isotopy.IsLevelSystem.exists_levelCurves`: the curves of the levels and the
  additivity of their domains.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {J : H.StructureFamily} {M : ℕ} {V : Set H.Surface} {x y : H.Generator}
  {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
  {G : Type*} [MetricSpace G] {e : SymmetricProductSpace H.Surface H.genus → G} {m : ℕ}
  {i₀ : Fin m} {Q : Fin (m + 1) → SymmetricProductSpace H.Surface H.genus}
  {W : Fin m → ℝ × ℝ → SymmetricProductSpace H.Surface H.genus} {B : Fin m → Set ℂ}
  {c : ℕ → Fin m → ℝ}

/-- Discs that agree with the levels on the strip form the same chain. -/
theorem IsLevelSystem.isChainLimit_discs (h : IsLevelSystem H J M e x y w i₀ Q W B c)
    {wW : Fin m → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hW : ∀ i, ∀ p ∈ closedStrip, stripForm (wW i) p = W i p) :
    IsChainLimit (fun l p => e (stripForm (w l) p)) m (e ∘ Q)
      (fun i p => e (stripForm (wW i) p)) c := by
  refine ⟨h.chain.gap, fun i R ε hε => ?_, fun i ε hε => ?_, fun i ε hε => ?_, h.chain.neck⟩
  · exact (h.chain.tendsto i R ε hε).mono fun l hl p hp => by
      simpa [hW i p ⟨hp.1, mem_univ _⟩] using hl p hp
  · obtain ⟨R, hR⟩ := h.chain.end_bot i ε hε
    exact ⟨R, fun p hp => by simpa [hW i p ⟨hp.1, mem_univ _⟩] using hR p hp⟩
  · obtain ⟨R, hR⟩ := h.chain.end_top i ε hε
    exact ⟨R, fun p hp => by simpa [hW i p ⟨hp.1, mem_univ _⟩] using hR p hp⟩

/-- A level is not a curve of trivial strips: its surface projection leaves the generator at
`-∞`. -/
theorem IsLevelSystem.exists_notMem_generator (h : IsLevelSystem H J M e x y w i₀ Q W B c)
    (hinj : Function.Injective e) {i : Fin m} (hi : i ≠ i₀) {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] {x' y' : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Pm Pp E : Set X} {u : X → H.Surface}
    {v : X → ℂ} {wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hs : IsSimpleCurve (H.stage (compare i i₀)) J x' y' ρs Pm Pp E u v)
    (hT : IsTautological H.1 Pm Pp u v wW) (hW : ∀ p ∈ closedStrip, stripForm wW p = W i p) :
    ∃ q, u q ∉ x'.1 := by
  by_contra hall
  push Not at hall
  obtain ⟨w', hw', hmem, -⟩ := hs.exists_isTautological
  obtain rfl := hT.unique hw'
  -- the tuples consist of crossings, so they are all one
  have hsub : stripForm wW '' closedStrip ⊆ crossingTuples H.1 := by
    rintro _ ⟨p, hp, rfl⟩ a ha
    obtain ⟨q, -, -, rfl⟩ := (hmem p hp.1 a).1 ha
    exact ⟨(x'.2.1 (hall q)).1.1, (x'.2.1 (hall q)).2⟩
  have hconst : (stripForm wW '' closedStrip).Subsingleton := not_nontrivial_iff.1 fun hn =>
    ((isPreconnected_Icc.prod isPreconnected_univ).image _
      (StripDisc.continuousOn_stripForm wW)).infinite_of_nontrivial hn
      ((finite_crossingTuples H.1).subset hsub)
  obtain ⟨p, hp, hne⟩ := h.nontrivial i hi
  refine hne (hinj (eq_of_forall_dist_le fun ε hε => ?_))
  obtain ⟨R, hR⟩ := h.chain.end_bot i ε hε
  have h0 : ((0 : ℝ), -R) ∈ closedStrip := ⟨by simp, mem_univ _⟩
  rw [← hW p hp, hconst (mem_image_of_mem _ hp) (mem_image_of_mem _ h0), hW _ h0]
  exact (hR (0, -R) ⟨by simp, self_mem_Iic⟩).le

/-- **The curves of a level system.**  The levels are the tautological maps of simple curves
between consecutive generators from `x` to `y`, and off the curves the domain of a late curve is
the sum of their domains. -/
theorem IsLevelSystem.exists_levelCurves (h : IsLevelSystem H J M e x y w i₀ Q W B c)
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hV : IsOpen V)
    (hpV : H.puncture ∈ V) (he : Continuous e) (hinj : Function.Injective e) :
    ∃ (z : Fin (m + 1) → H.Generator) (n : Fin m → H.Surface → ℤ),
      z 0 = x ∧ z (Fin.last m) = y ∧
      (∀ j a, a ∈ SymmetricProductSpace.points (Q j) ↔ a ∈ (z j).1) ∧
      (∀ i, ∃ (ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))) (X : Type) (_ : TopologicalSpace X)
        (_ : ChartedSpace (EuclideanHalfSpace 2) X) (Pm Pp E : Set X) (u : X → H.Surface)
        (v : X → ℂ) (wW : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
        IsSimpleCurve (H.stage (compare i i₀)) J (z i.castSucc) (z i.succ) ρs Pm Pp E u v ∧
          IsTautological H.1 Pm Pp u v wW ∧ (∀ p ∈ closedStrip, stripForm wW p = W i p) ∧
          (∀ q ∈ E, v q ∈ B i) ∧ H.IsDomain Pm Pp u v (n i)) ∧
      ∀ᶠ l in atTop, ∀ (X : Type) [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
        (x' y' : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
        (Pm Pp E : Set X) (u : X → H.Surface) (v : X → ℂ) (N : H.Surface → ℤ),
        IsSimpleCurve H J x' y' ρs Pm Pp E u v → IsTautological H.1 Pm Pp u v (w l) →
        H.IsDomain Pm Pp u v N → EqOn N (∑ i, n i) (H.alphaSet ∪ H.betaSet)ᶜ := by
  classical
  choose hnd z hz using h.generator
  have hext : ∀ {g g' : H.Generator}, (∀ a, a ∈ g.1 ↔ a ∈ g'.1) → g = g' := fun hh =>
    Subtype.ext (Set.ext hh)
  choose xi yi ρi X tX cX Pm Pp E u v wW hs hT hW hE using fun i =>
    (h.limit i).exists_simpleCurve hJ hV hpV
  have : ∀ i, CompactSpace (X i) := fun i => (hs i).source.1
  have : ∀ i, BorderedRiemannSurface (X i) := fun i => (hs i).source.2
  have hex : ∀ i, ∃ n : H.Surface → ℤ, H.IsDomain (Pm i) (Pp i) (u i) (v i) n := fun i =>
    (hs i).exists_isDomain
  choose n hn using hex
  have hchain := h.isChainLimit_discs hW
  -- the ends of the levels
  have hlim : ∀ i, diskExtension (wW i) (-Complex.I) = Q i.castSucc ∧
      diskExtension (wW i) Complex.I = Q i.succ := fun i => by
    have ht := tendsto_stripForm_ends (wW i)
    refine ⟨hinj (eq_of_forall_dist_le fun ε hε => ?_),
      hinj (eq_of_forall_dist_le fun ε hε => ?_)⟩
    · obtain ⟨R, hR⟩ := hchain.end_bot i ε hε
      exact le_of_tendsto (((he.tendsto _).comp ht.1).dist tendsto_const_nhds)
        ((eventually_le_atBot (-R)).mono fun t htR => (hR (0, t) ⟨by simp, htR⟩).le)
    · obtain ⟨R, hR⟩ := hchain.end_top i ε hε
      exact le_of_tendsto (((he.tendsto _).comp ht.2).dist tendsto_const_nhds)
        ((eventually_ge_atTop R).mono fun t htR => (hR (0, t) ⟨by simp, htR⟩).le)
  have hends : ∀ i, xi i = z i.castSucc ∧ yi i = z i.succ := fun i => by
    obtain ⟨w', hw', -, -, ⟨-, hx⟩, -, hy⟩ := (hs i).exists_isTautological
    rw [← (hT i).unique hw', (hlim i).1] at hx
    rw [← (hT i).unique hw', (hlim i).2] at hy
    exact ⟨hext fun a => (hx a).symm.trans (hz _ a), hext fun a => (hy a).symm.trans (hz _ a)⟩
  refine ⟨z, n, hext fun a => (hz 0 a).symm.trans (h.bottom a),
    hext fun a => (hz _ a).symm.trans (h.top a), hz, fun i =>
      ⟨ρi i, X i, tX i, cX i, Pm i, Pp i, E i,
      u i, v i, wW i, (hends i).1 ▸ (hends i).2 ▸ hs i, hT i, hW i, hE i, hn i⟩, ?_⟩
  -- the domains
  have hQoff : ∀ a ∉ H.alphaSet ∪ H.betaSet, ∀ j, a ∉ SymmetricProductSpace.points (Q j) :=
    fun a ha j hmem => ha (Or.inl ((z j).2.1 ((hz j a).1 hmem)).1.1)
  have hwind : ∀ a ∉ H.alphaSet ∪ H.betaSet,
      ∀ᶠ l in atTop, HasWindingAt a (w l) (∑ i, n i a) := fun a ha =>
    hchain.eventually_hasWindingAt he hinj (hQoff a ha)
      fun i => Adjunction.hasWindingAt_domain (hT i) (hn i) ha
  obtain ⟨P, hP, hPoff, hPmeet⟩ := DomainFiniteness.exists_finite_meetsEveryRegion H.1
  filter_upwards [hP.eventually_all.2 fun a ha =>
    hwind a fun hh => disjoint_left.1 hPoff ha hh] with l hl X _ _ x' y' ρs Pm Pp E u v N hc hw hN
  intro a ha
  obtain ⟨b, hb, hab⟩ := hPmeet a ha
  have hboff : b ∉ H.alphaSet ∪ H.betaSet := fun hh => disjoint_left.1 hPoff hb hh
  rw [← Adjunction.domain_eq_of_mem hc hN ha hab,
    (Adjunction.hasWindingAt_domain hw hN hboff).unique (hl b hb), Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => Adjunction.domain_eq_of_mem (hs i) (hn i) ha hab

end BorderedFloer.Isotopy

end
