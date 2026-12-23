/-
Late twisted curves near a collision as maps of nearby zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.StratumCover
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsNearby
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsPosition
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsSource

/-!
# Late twisted curves near a collision are maps of nearby zeros

In a model at a twisted curve with the join of two neighbouring sets in place of them in a strongly
boundary monotone sequence, let maps of the class of the sequence tend to the map of the curve.
The lower of the two levels tends to the height of the join, and late maps are maps of zeros of the
equations with offsets, tending to the zero of the curve.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.exists_lateZeros`: the zeros.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer FloerAnalysis StripCover

noncomputable section

namespace BorderedFloer.Isotopy.East

open Strips Strips.East Strips.East.LevelSplit

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {Js : H.StructureFamily} {x y : H.Generator} {n₀ : H.Surface → ℤ}
  {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι : Type} [Fintype ι]

omit [CompactSpace X] in
/-- Late curves have full fibres near the heights of a curve of one level fewer. -/
theorem exists_radius_ncard_fibre {κ : Type*} [Fintype κ] (D : DeformationData v ι κ)
    {W : H.Surface → ℂ} (hW : IsAngularField H W)
    (hc : H.IsCurve Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (hdom : H.IsDomain Pm Pp u v n₀)
    (hlen : L.length + 1 = ρs.length)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    (hord : ∀ i, 2 ≤ D.order i) {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hcn : ∀ n, H.IsCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ R > 0, ∀ᶠ n in atTop, ∀ (t : ℝ) (ζ : ℂ), ‖ζ‖ < R → 0 < ζ.im →
      {q | q ∉ Pmn n ∪ Ppn n ∧ vn n q = eastPoint t ζ}.ncard = H.genus := by
  have hs := isSimpleCurve_of_isCurve hc
  have hre : ∀ i, (D.value i).re < 1 := fun i => by
    have h0 : (0 : ℂ) ∈ (D.disc i).target :=
      D.closedBall_subset i (mem_closedBall_self (D.cut i).rOut_pos.le)
    have h1 := hs.isStripMap.re_mem_Ioo (D.inside i _ ((D.disc i).map_target h0))
    rw [D.eq_pow i _ ((D.disc i).map_target h0), (D.disc i).right_inv h0,
      zero_pow (D.order_pos i).ne', add_zero] at h1
    exact h1.2
  obtain ⟨σ, hσ, hσ1, hσre⟩ : ∃ σ > 0, σ ≤ 1 ∧ ∀ i, 2 * σ ≤ 1 - (D.value i).re := by
    have hev : ∀ᶠ σ in 𝓝[>] (0 : ℝ), σ ≤ 1 ∧ ∀ i, 2 * σ ≤ 1 - (D.value i).re :=
      ((ge_mem_nhds one_pos).filter_mono nhdsWithin_le_nhds).and (eventually_all.2 fun i =>
        (((continuous_const.mul continuous_id).tendsto' (0 : ℝ) 0 (by simp)).eventually
          (ge_mem_nhds (sub_pos.2 (hre i)))).filter_mono nhdsWithin_le_nhds)
    obtain ⟨σ, h1, h2⟩ := (eventually_mem_nhdsWithin.and hev).exists
    exact ⟨σ, h1, h2⟩
  refine ⟨σ, hσ, (eventually_ncard_fibre D hW hV hJ hc hw hdom hlen hindex hord hcn hwn hlim
    hσ).mono fun n hn t ζ hζ hi => ?_⟩
  have him : ζ.im < σ := ((le_abs_self _).trans (Complex.abs_im_le_norm ζ)).trans_lt hζ
  refine hn _ ?_ fun i => ?_
  · rw [eastPoint_re, mem_Icc]
    constructor <;> linarith
  · have h1 := (Complex.re_le_norm (eastPoint t ζ - D.value i))
    rw [Complex.sub_re, eastPoint_re] at h1
    linarith [hσre i]

namespace LevelSplit

open Linear

variable {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι (Fin L.length)}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {l : ℕ}

omit [CompactSpace X] in
/-- **Late sources.**  Late curves are maps of the deformed source with the punctures of the split,
with the lower chords at the lower height. -/
theorem exists_lateSources {t : Fin L.length → ℝ} {hlL : l < L.length}
    (S : LevelSplit M (t ⟨l, hlL⟩)) (hH : H.IsBirth) (hc : H.IsCurve Js x y L Pm Pp E u v)
    (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs) {hl : l + 1 < ρs.length}
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      ρs[l].card + ρs[l + 1].card)
    {pt md tp : X → Fin (4 * k)} (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp)
    (hn₀ : H.IsDomain Pm Pp u v n₀)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (hord : ∀ i, 2 ≤ M.data.order i) (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q)
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    (hcn : ∀ n, H.IsCurve Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hdn : ∀ n, H.IsDomain (Pmn n) (Ppn n) (un n) (vn n) n₀)
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hwn : ∀ n, IsTautological H.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ (b : ℕ → M.data.Parameter) (d : ℕ → ℝ) (Φ : ∀ n, X → Xn n),
      Tendsto b atTop (𝓝 0) ∧ Tendsto d atTop (𝓝 0) ∧
      (∀ n, ∀ q ∈ En n, vn n q = 1 + (t ⟨l, hlL⟩ + (b n).2 ⟨l, hlL⟩ : ℝ) * Complex.I →
        ∀ c, H.HasChord (un n) q c → c ∈ ρs[l]) ∧
      (∀ᶠ n in atTop, 0 < d n ∧ IsHomeomorph (Φ n) ∧
        Φ n '' Pm = Pmn n ∧ Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
        (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
        ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r) ∧
      ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)) := by
  have hV : V ∈ 𝓝 H.puncture := hVo.mem_nhds hpV
  have hlen : L.length + 1 = ρs.length := by
    have e := congrArg List.length hL
    simp only [List.length_append, List.length_take, List.length_cons, List.length_drop] at e
    omega
  choose tn htn hcov hiff _ using fun n =>
    (isSimpleCurve_of_isCurve (hcn n)).exists_height_data (hcn n).nonempty_chords (hwn n)
  obtain ⟨W, hW⟩ := exists_isAngularField hH
  obtain ⟨R, hR, hfull⟩ := exists_radius_ncard_fibre M.data hW hc hV hJ hw hn₀ hlen hindex hord hcn
    hwn hlim
  exact exists_deformedSource hS hW hV hJ hc hw hn₀ hlen hindex hord ht hcentre hsep
    (fun q hq => (hE q hq).imp fun j hj => hj.symm) hcn hwn hlim htn hcov hiff
    (tendsto_collision_height hH hVo hpV hJ hm hL hcard hc hw ht
      (fun q hq => (hE q hq).imp fun j hj => hj.symm.trans (hcentre j))
      (fun j => ⟨R, hR, hfull.mono fun n hn => hn (t j)⟩) hcn hdn hwn hlim htn hcov hiff)

/-- **Late maps of deformed sources.**  Late maps of deformed sources with the punctures of the
split that converge to the curve are maps of zeros tending to the zero of the curve. -/
theorem exists_zeros_of_source {κ : Type} [Fintype κ]
    {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
    (h : IsSimpleCurve H Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
    (hS : S.IsSplitAlong ρ σ pt md tp)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q) {l₀ : κ}
    (hl₀ : M.data.centre l₀ = 1 + t₀ * Complex.I)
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
    {ξ : (M.cover.system h.isStripMap
      (M.isFrame h.boundary h.isStripMap)).sections p}
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading h.isStripMap
        (M.isFrame h.boundary h.isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system h.isStripMap
        (M.isFrame h.boundary h.isStripMap)).sections p →L[ℝ]
      (M.cover.system h.isStripMap hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading h.isStripMap
          (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') (M.pathLead Js)
        (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D))
    {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
    [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
    {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ}
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hn : ∀ n, IsSimpleCurve H Js x y ρs (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hwn : ∀ n, IsTautological H.1 (Pmn n) (Ppn n) (un n) (vn n) (wn n))
    {b : ℕ → M.data.Parameter} {d : ℕ → ℝ} {Φ : ∀ n, X → Xn n}
    (hlow : ∀ᶠ n in atTop, ∀ q ∈ En n, vn n q = 1 + (t₀ + (b n).2 l₀ : ℝ) * Complex.I →
      ∀ c, H.HasChord (un n) q c → c ∈ ρ)
    (hb : Tendsto b atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hsrc : ∀ᶠ n in atTop, 0 < d n ∧ IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧
      Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
      (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r)
    (hlimΦ : ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r))) :
    ∃ e : ℕ → M.data.Parameter ×
        (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      Tendsto e atTop (𝓝 (0, ξ)) ∧
      ∀ᶠ n in atTop, 0 < d n ∧
        S.SolvesEquations h.isStripMap h.boundary ![0, d n] ((p₀, (e n).1), (e n).2.1) ∧
        IsTautological H.1 Pm Pp (S.splitCurve ![0, d n] (e n).2.1) (M.data.deform (e n).1)
          (wn n) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  obtain ⟨η, hη, hηlim⟩ := S.exists_nearby_splitZeros hS h hV hJ hJ₀ hsep hE hl₀ hn hlow hb hd hsrc
    hlimΦ hδ hη₀ hclose hp2 hp hL' ξ hξ hdom D hD hrange
  refine ⟨fun n => (b n, η n), ?_, ?_⟩
  · exact hb.prodMk_nhds hηlim
  filter_upwards [hη, hsrc] with n ⟨hcurve, hsol⟩ ⟨hd0, hhom, hPm, hPp, _, _, hv⟩
  refine ⟨hd0, hsol, ?_⟩
  rw [hcurve]
  exact (hwn n).comp_bijective hhom.bijective hPm hPp hv

/-- **Late maps near a collision.**  Maps of the class of a strongly boundary monotone sequence
that tend to the map of a curve with the join at `l` are maps of zeros with offsets `(0, d)` near
the zero of the curve. -/
theorem exists_lateZeros {t : Fin L.length → ℝ} {hlL : l < L.length}
    (S : LevelSplit M (t ⟨l, hlL⟩)) (hH : H.IsBirth) (hc : H.IsCurve Js x y L Pm Pp E u v)
    (hVo : IsOpen V) (hpV : H.puncture ∈ V)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {o : Finset (Fin (2 * k))} (hm : IsStronglyBoundaryMonotone Z o ρs) {hl : l + 1 < ρs.length}
    (hL : L = ρs.take l ++ joinChordSets ρs[l] ρs[l + 1] :: ρs.drop (l + 2))
    (hcard : (joinChordSets ρs[l] ρs[l + 1]).card + (composablePairs ρs[l] ρs[l + 1]).card =
      ρs[l].card + ρs[l + 1].card)
    {pt md tp : X → Fin (4 * k)} (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp)
    (hn₀ : H.IsDomain Pm Pp u v n₀)
    (hindex : H.embeddedIndex x y n₀ ρs = H.embeddedIndex x y n₀ L + 1)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w) (hord : ∀ i, 2 ≤ M.data.order i) (ht : StrictMono t)
    (hcentre : ∀ j, M.data.centre j = 1 + t j * Complex.I)
    (hsep : Pairwise fun j j' => Disjoint (closedBall (M.data.centre j) (M.data.bump j).rOut)
      (closedBall (M.data.centre j') (M.data.bump j').rOut))
    (hE : ∀ q ∈ E, ∃ j, M.data.centre j = v q)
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
    {ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p}
    (hξ : ∀ i, ∀ q ∈ (M.cover.chart i).source,
      M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q =
        M.cover.fibreReading M.system M.centre i q (u q))
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) M.params
      fun _ => M.radius)
    (D : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p →L[ℝ]
      (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap))
        (M.cover.gluing (isSimpleCurve_of_isCurve hc).isStripMap hL') (M.pathLead Js)
        (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D))
    {wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hmem : ∀ n, wn n ∈ tautMaps H Js x y n₀ ρs) (hlim : Tendsto wn atTop (𝓝 w)) :
    ∃ (d : ℕ → ℝ) (e : ℕ → M.data.Parameter ×
        (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
          (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
      Tendsto d atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 (0, ξ)) ∧
      ∀ᶠ n in atTop, 0 < d n ∧
        S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary ![0, d n]
          ((p₀, (e n).1), (e n).2.1) ∧
        IsTautological H.1 Pm Pp (S.splitCurve ![0, d n] (e n).2.1) (M.data.deform (e n).1)
          (wn n) := by
  choose hwin Xn tXn cXn Pmn Ppn En un vn hcn hwn using hmem
  obtain ⟨b, d, Φ, hb, hd, hlow, hsrc, hlimΦ⟩ := exists_lateSources S hH hc hVo hpV hJ hm hL hcard
    hS hn₀ hindex hw hord ht hcentre hsep hE hcn (fun n => ⟨wn n, hwn n, hwin n⟩) hwn hlim
  exact ⟨d, (exists_zeros_of_source S (isSimpleCurve_of_isCurve hc) (hVo.mem_nhds hpV) hJ hJ₀ hS
    hsep hE (hcentre ⟨l, hlL⟩) hδ hη₀ hclose hp2 hp hL' hξ hdom D hD hrange
    (fun n => isSimpleCurve_of_isCurve (hcn n)) hwn (.of_forall hlow) hb hd hsrc hlimΦ).imp
      fun _ he => ⟨hd, he⟩⟩

end LevelSplit

end BorderedFloer.Isotopy.East

end
