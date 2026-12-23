/-
The twisted curves of a stratum near one of them are values of small zeros of a model.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumCover
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.ModelPiece
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.NearbyZeros
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.StratumLate

/-!
# Zeros cover a stratum of twisted curves

In a model at a twisted curve of a stratum the parameters of the stratum and the sections carry, for
every structure near that of the curve, small zeros of the equation whose tautological maps are all
the members of the stratum for that structure near the map of the curve: such members would
otherwise come in a sequence, which is transferred to the deformed source and gives small zeros.

## Main results

* `BorderedFloer.Isotopy.CurveModel.exists_stratum_cover`: **the cover**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.CurveModel

open Strips Strips.Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι] {t : StratumType H.1}
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin t.chords.length)) {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **The cover.**  Members of the stratum near that of a curve, for structures near its structure,
are the tautological maps of small zeros on the parameters of the stratum and the sections. -/
theorem exists_stratum_cover (J₀ : H.structuresSplitOver V)
    (h : IsSimpleCurve H (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) t.bottom t.top t.chords Pm Pp
      E u v)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (ht : IsInStratum H.1 t u v)
    (hD : range M.data.value = criticalValues v) (hV : V ∈ 𝓝 H.puncture)
    (hne : ∀ ρ ∈ t.chords, ρ.Nonempty) (hord : ∀ i, 2 ≤ M.data.order i)
    {s : Fin t.chords.length → ℝ} (hs : StrictMono s)
    (hcentre : ∀ l, M.data.centre l = 1 + s l * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q)
    {δ η₀ : ℝ} (hδ : 0 < δ) (hη₀ : 0 < η₀)
    (hclose : ∀ i, Disjoint (M.cover.nbhd i) E → ∀ q ∈ closure (M.cover.nbhd i),
      let c := M.cover.readingChart i
      u q ∈ c.source ∧ (M.centre q, u q) ∈ M.system.domain ∧ ∀ z : ℂ, ‖z - c (u q)‖ < η₀ →
        z ∈ c.target ∧ (M.centre q, c.symm z) ∈ M.system.domain ∧
          ‖flatDifference M.system c (M.centre q) (c.symm z)‖ < δ ∧
          M.expMap i (c (M.centre q))
            (flatDifference M.system c (M.centre q) (c.symm z)) = z)
    (hp2 : 2 < p) (hp : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    (ξ : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p)
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p →L[ℝ]
      (M.cover.system h.isStripMap hL').values p)
    (hDeriv : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') (M.pathLead J₀.1) (M.pathZero J₀.1)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (Set.range D)) :
    ∃ Φ : M.data.stratumParameters ×
        (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p →
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
      ∀ r > (0 : ℝ), ∀ᶠ q : H.structuresSplitOver V ×
          C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus) in 𝓝 (J₀, w),
        q.2 ∈ stratumMaps H t (q.1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) →
          ∃ η ∈ closedBall (0, ξ) r,
            M.structureEquation h.isStripMap (M.isFrame h.boundary h.isStripMap) hL' hp
              M.data.stratumParameters.subtypeL q.1 η = 0 ∧ Φ η = q.2 := by
  classical
  have := secondCountableTopology_structuresSplitOver (H := H.1) (V := V)
  have := secondCountableTopology_symmetricProduct (H := H.1)
  refine ⟨fun z => if hT : ∃ T, IsTautological H.1 Pm Pp (M.curve z.2.1) (M.data.deform z.1) T
    then hT.choose else w, fun r hr => ?_⟩
  by_contra hnot
  obtain ⟨a, ha, hbad⟩ := exists_seq_forall_of_frequently (not_eventually.1 hnot)
  simp only [Classical.not_imp, not_exists, not_and] at hbad
  choose hmem hno using hbad
  choose Xn tX cX Pmn Ppn En un vn hc hT hin using hmem
  have hA : IsApproximation H.const (J₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)
      (fun n => ((a n).1 : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface)) t.bottom t.top t.chords Pm Pp E
      u v w Pmn Ppn En un vn :=
    ⟨h, hw, hc, fun n => (a n).2, hT, (continuous_snd.tendsto _).comp ha⟩
  obtain ⟨b, Φ, hb, hΦ, hlim⟩ := hA.exists_stratumTransfer_of_stratum ht (.of_forall hin) hD hV
    J₀.2 hne hord hs hcentre hsep fun q hq => (hE q hq).imp fun _ h => h.symm
  obtain ⟨η, hη, hηlim⟩ := M.exists_nearby_zeros h hV J₀.2 hsep hE (fun n => (a n).1.2)
    ((continuous_fst.tendsto _).comp ha) hc (b := fun n => (b n : M.data.Parameter))
    (tendsto_subtype_rng.1 hb) hΦ hlim hδ hη₀ hclose hp2 hp hL' ξ hξ hdom D hDeriv hrange
  have hlim' : Tendsto (fun n => (b n, η n)) atTop (𝓝 (0, ξ)) :=
    hb.prodMk_nhds ((continuous_snd.tendsto _).comp hηlim)
  obtain ⟨n, hclb, ⟨hu, hzero⟩, hh, hm, hP, -, -, hvn⟩ :=
    ((hlim'.eventually (closedBall_mem_nhds _ hr)).and (hη.and hΦ)).exists
  refine hno n (b n, η n) hclb (Subtype.ext hzero) ?_
  have hTn : IsTautological H.1 Pm Pp (M.curve (η n).1) (M.data.deform (b n)) (a n).2 :=
    hu.symm ▸ (hT n).comp_bijective hh.bijective hm hP hvn
  simp only [dif_pos (show ∃ T, IsTautological H.1 Pm Pp (M.curve (η n).1) (M.data.deform (b n)) T
    from ⟨_, hTn⟩)]
  exact IsTautological.unique (Exists.choose_spec (p := fun T => IsTautological H.1 Pm Pp
    (M.curve (η n).1) (M.data.deform (b n)) T) ⟨_, hTn⟩) hTn

end BorderedFloer.Isotopy.CurveModel
