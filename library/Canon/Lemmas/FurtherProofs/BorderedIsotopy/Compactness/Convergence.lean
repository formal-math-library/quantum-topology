/-
Limits of tautological maps of the twisted curves of a birth.
-/
import Canon.Lemmas.BorderedFloer.Strips.Compactness.LevelLimits
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.Equicontinuity
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Compactness.LimitSheets

/-!
# Subsequences of tautological maps of twisted curves

The tautological maps of the twisted curves of a birth with bounded multiplicities are
equicontinuous on the closed strip, and so are their translates by any heights.  So every sequence
of such translates has a subsequence that converges on compact parts of the closed strip, and if the
moved twists tend to a twist and the coincidences are few this is a limit of tautological maps.

## Main results

* `BorderedFloer.Isotopy.TwistedDiagram.IsBirth.exists_matched_radius`: nearby tuples are matched
  closely.
* `BorderedFloer.Isotopy.BirthDisc.exists_isLimitMap`: limits exist.
-/

open scoped Manifold ContDiff Topology
open Set Filter HeegaardFloer Metric FloerAnalysis

noncomputable section

namespace BorderedFloer.Isotopy

open Strips

variable {k : ℕ} {Z : PointedMatchedCircle k}

/-- **Nearby tuples are matched.**  For the twisted curves of a birth with multiplicities at most
`M` there is, for every `ε`, a radius within which the tuples of the tautological maps are matched
up to `ε`. -/
theorem TwistedDiagram.IsBirth.exists_matched_radius {H : TwistedDiagram Z} (hH : H.IsBirth)
    {J : H.StructureFamily} {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]
    {e : H.Surface → G} {g : Bundle.ContMDiffRiemannianMetric 𝓘(ℝ, ℂ) ∞ ℂ
      fun p : H.Surface => TangentSpace 𝓘(ℝ, ℂ) p}
    (hg : IsInvariantI g) {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, G) 1 e) (hinj : Function.Injective e) (M : ℕ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ δ > 0, ∀ (x y : H.Generator) (ρs : List (Finset (Fin (4 * k) × Fin (4 * k))))
      (w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)),
      IsCurveMap H J x y ρs M w → ∀ p ∈ closedStrip, ∀ p' ∈ closedStrip, dist p p' < δ →
        IsMatched e ε (stripForm w p) (stripForm w p') := by
  obtain ⟨δ, hδ, hequi⟩ := hH.exists_equicontinuity_radius hg hJ he hinj M hε
  refine ⟨δ / 4, by positivity, fun x y ρs w hw p hp p' hp' hpp => ?_⟩
  obtain ⟨X, _, _, Pm, Pp, E, u, v, n, h, hn, hM, hT⟩ := hw
  exact isMatched_of_image_small h hT he.continuous hδ hp
    (hequi x y ρs X inferInstance inferInstance Pm Pp E u v n (isSimpleCurve_of_isCurve h) hn hM _)
      hp' hpp

/-- A sequence of discs whose tuples at nearby points of the strip are matched closely has a
subsequence converging to a continuous map of the closed strip, near every point uniformly. -/
theorem exists_subseq_tendsto_of_matched {H : AnalyticBorderedDiagram Z} {G : Type*}
    [NormedAddCommGroup G] {e : H.Surface → G} (he : Continuous e) (hinj : Function.Injective e)
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : ∀ ε > (0 : ℝ), ∃ δ > 0, ∀ n, ∀ p ∈ closedStrip, ∀ p' ∈ closedStrip, dist p p' < δ →
      IsMatched e ε (stripForm (w n) p) (stripForm (w n) p')) :
    ∃ (φ : ℕ → ℕ) (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus), StrictMono φ ∧
      ContinuousOn W closedStrip ∧ ∀ p ∈ closedStrip,
        Tendsto (fun a : ℕ × (ℝ × ℝ) => stripForm (w (φ a.1)) a.2)
          (atTop ×ˢ 𝓝[closedStrip] p) (𝓝 (W p)) := by
  let : MetricSpace H.Surface := (he.isClosedEmbedding hinj).isEmbedding.comapMetricSpace e
  have : SecondCountableTopology H.Surface := EMetric.secondCountable_of_sigmaCompact H.Surface
  have : CompactSpace (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.mk_surjective.compactSpace SymmetricProductSpace.mk.continuous
  have : SecondCountableTopology (SymmetricProductSpace H.Surface H.genus) :=
    SymmetricProductSpace.isOpenQuotientMap_mk.isQuotientMap.secondCountableTopology
      SymmetricProductSpace.isOpenMap_mk
  let : MetricSpace (SymmetricProductSpace H.Surface H.genus) :=
    TopologicalSpace.metrizableSpaceMetric _
  have huc : UniformContinuous (SymmetricProductSpace.mk : (Fin H.genus → H.Surface) →
      SymmetricProductSpace H.Surface H.genus) :=
    CompactSpace.uniformContinuous_of_continuous SymmetricProductSpace.mk.continuous
  have hequi : Equicontinuous fun n (p : closedStrip) => stripForm (w n) p := by
    refine fun p₀ => Metric.equicontinuousAt_iff.2 fun ε hε => ?_
    obtain ⟨η, hη, hηε⟩ := Metric.uniformContinuous_iff.1 huc ε hε
    obtain ⟨δ, hδ, hδm⟩ := hw _ (half_pos hη)
    refine ⟨δ, hδ, fun p hp n => ?_⟩
    obtain ⟨P, P', h1, h2, h3⟩ := hδm n p₀ p₀.2 p p.2 (by rwa [dist_comm] at hp)
    show dist (stripForm (w n) p₀) (stripForm (w n) p) < ε
    rw [← h1, ← h2]
    exact hηε ((dist_pi_lt_iff hη).2 fun i => (h3 i).trans_lt (half_lt_self hη))
  obtain ⟨φ, W₀, hφ, hW₀, hlim⟩ := FloerAnalysis.exists_subseq_tendstoLocallyUniformly hequi
  refine ⟨φ, fun p => if h : p ∈ closedStrip then W₀ ⟨p, h⟩ else stripForm (w 0) p, hφ, ?_,
    fun p hp => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    exact hW₀.congr fun a => by simp [Set.domRestrict]
  · simp only [dif_pos hp]
    rw [← map_nhds_subtype_val ⟨p, hp⟩, ← Filter.map_id (f := (atTop : Filter ℕ)),
      Filter.prod_map_map_eq, tendsto_map'_iff]
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    obtain ⟨U, hU, hev⟩ := Metric.tendstoLocallyUniformly_iff.1 hlim (ε / 2) (half_pos hε) ⟨p, hp⟩
    have hU' : ∀ᶠ q in 𝓝 (⟨p, hp⟩ : closedStrip), dist (W₀ q) (W₀ ⟨p, hp⟩) < ε / 2 :=
      Metric.tendsto_nhds.1 hW₀.continuousAt _ (half_pos hε)
    filter_upwards [prod_mem_prod hev (inter_mem hU hU')] with a ha
    simp only [Function.comp_apply, id_eq]
    have h1 := ha.1 a.2 ha.2.1
    have h2 : dist (W₀ a.2) (W₀ ⟨p, hp⟩) < ε / 2 := ha.2.2
    rw [dist_comm] at h1
    linarith [dist_triangle (stripForm (w (φ a.1)) a.2) (W₀ a.2) (W₀ ⟨p, hp⟩)]

/-- **Limits exist.**  Let the moved twists of a birth tend to the twist of a diagram that does
nothing far up or there what it does far down.  A sequence of tautological maps of curves for the
moved twists, with bounded multiplicities and few coincidences, has a subsequence with a limit. -/
theorem BirthDisc.exists_isLimitMap {H : TwistedDiagram Z} (D : BirthDisc H.1)
    {J : H.StructureFamily} {V : Set H.Surface}
    (hJ : (J : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) {M N : ℕ}
    {r : ℕ → ℝ} (hr : D.twist.TendsTo r H.twist)
    (htop : (∀ z a, H.twist.top z a = a) ∨ ∀ z, H.twist.top z = H.twist.bot z)
    {w : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : ∀ n, ∃ x y ρs, IsCurveMap (D.twisted.shift (r n)) J x y ρs M (w n))
    (hB : ∀ n, HasFewCoincidences H.1 N (w n)) :
    ∃ (φ : ℕ → ℕ) (W : ℝ × ℝ → SymmetricProductSpace H.Surface H.genus) (B : Set ℂ),
      StrictMono φ ∧ B.ncard ≤ N ∧ IsLimitMap H J M (fun n => w (φ n)) W B := by
  obtain ⟨g, hg⟩ := Diag.exists_hermitianMetric (S := H.Surface)
  obtain ⟨L, e, he, hemb, -⟩ :=
    exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, ℂ)) (M := H.Surface)
  have he1 : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, EuclideanSpace ℝ (Fin L)) 1 e := he.of_le (by simp)
  obtain ⟨φ, W, hφ, hW, hlim⟩ := exists_subseq_tendsto_of_matched he.continuous hemb.injective
    (w := w) fun ε hε => by
      obtain ⟨δ, hδ, h⟩ := TwistedDiagram.IsBirth.exists_matched_radius (H := D.twisted)
        ⟨_, D, rfl⟩ hg hJ he1 hemb.injective M hε
      refine ⟨δ, hδ, fun n p hp p' hp' hpp => ?_⟩
      obtain ⟨x, y, ρs, hn⟩ := hw n
      have hst : ∀ q ∈ closedStrip, stripForm (w n) q =
          stripForm (translate (r n) (w n)) (q.1, q.2 - r n) := fun q hq => by
        rw [stripForm_translate_apply _ _ (p := (q.1, q.2 - r n)) ⟨hq.1, mem_univ _⟩,
          sub_add_cancel]
      rw [hst p hp, hst p' hp']
      exact h x y ρs (translate (r n) (w n)) (hn.translate_of_eq fun z => rfl)
        (p.1, p.2 - r n) ⟨hp.1, mem_univ _⟩ (p'.1, p'.2 - r n) ⟨hp'.1, mem_univ _⟩
        (by simpa [Prod.dist_eq, dist_sub_right] using hpp)
  choose S hSf hSN hS hSp using hB
  obtain ⟨ψ, B, hψ, hBf, hBN, hmiss⟩ :=
    FiniteSets.exists_subseq_disjoint (fun n => hSf (φ n)) fun n => hSN (φ n)
  refine ⟨φ ∘ ψ, W, B, hφ.comp hψ, hBN, ⟨⟨D, _, hr.comp (hφ.comp hψ), fun n => hw _⟩, htop, hW,
    fun p hp => ?_, hBf, fun z _ hz => ?_, fun τ hτ => ?_⟩⟩
  · exact (hlim p hp).comp ((hψ.tendsto_atTop.comp tendsto_fst).prodMk tendsto_snd)
  · obtain ⟨U, hU, hev⟩ := hmiss z hz
    exact ⟨U, hU, hev.mono fun n hn z' hz' hre => hS _ z' hre (disjoint_left.1 hn hz')⟩
  · obtain ⟨U, hU, hev⟩ := hmiss _ hτ
    obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨η, hη, hev.mono fun n hn t ht => hSp _ t (disjoint_left.1 hn (hηU ?_))⟩
    rw [mem_ball_iff_norm, show (1 + t * Complex.I : ℂ) - (1 + τ * Complex.I) =
      ((t - τ : ℝ) : ℂ) * Complex.I by push_cast; ring, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_eq_abs]
    exact ht

end BorderedFloer.Isotopy
