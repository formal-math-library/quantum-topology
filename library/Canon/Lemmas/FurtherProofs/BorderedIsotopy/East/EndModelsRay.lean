/-
The path of maps at a collision of a twisted curve.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsTautological
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.DoubleGap
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsFamily
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsHeights
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsLateCurves

/-!
# The path at a collision

The family of zeros with offsets `(0, d)` of a split of a level gives, for small positive `d`,
tautological maps of twisted curves with the chords of the sequence that tend to the map of the
merged curve.  They are different for different `d`, as the offset is read from the heights, and if
late nearby maps are maps of zeros near the merged curve, they are all the maps very near it.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.exists_collisionPath`: the path at a collision.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis
open BorderedFloer.Strips BorderedFloer.Strips.East BorderedFloer.Strips.East.LevelSplit

noncomputable section

namespace BorderedFloer.Isotopy.East.LevelSplit

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {Js : H.StructureFamily} {x y : H.Generator}
  {L ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {l : ℕ} {n₀ : H.Surface → ℤ}

/-- The offsets `(0, d)` tend to zero. -/
private theorem tendsto_pair {α : Type*} {f : Filter α} {d : α → ℝ} (hd : Tendsto d f (𝓝 0)) :
    Tendsto (fun a => (![0, d a] : Fin 2 → ℝ)) f (𝓝 0) := by
  refine tendsto_pi_nhds.2 fun j => ?_
  fin_cases j
  · exact tendsto_const_nhds
  · simpa using hd

/-- Small positive offsets on the family give maps of the class and their heights. -/
private theorem eventually_mem_tautMaps (hc : H.IsCurve Js x y L Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {pt md tp : X → Fin (4 * k)} (hl : l + 1 < ρs.length)
    (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hray : ∀ δ : Fin 2 → ℝ, δ 0 < δ 1 → S.IsRayOffset δ)
    {J' : Finset (Fin (4 * k) × Fin (4 * k))}
    (hL : L = ρs.take l ++ J' :: ρs.drop (l + 2)) {t : Fin L.length → ℝ}
    {lab : E → Fin L.length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {c | c.2 ∈ L[(c.1 : ℕ)]'c.1.isLt})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < L.length) (ht₀ : t ⟨l, hlL⟩ = t₀) (hn₀ : H.IsDomain Pm Pp u v n₀)
    (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hcr : c < r)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u)
    {b : ℝ → M.data.Parameter} {η : ℝ → Fin M.cover.size → TR.StripSections 1 p}
    {T : ℝ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0)) (hη : Tendsto η (𝓝[>] 0) (𝓝 η₀))
    (hzero : ∀ᶠ d in 𝓝[>] (0 : ℝ), S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap
      hc.boundary ![0, d] ((p₀, b d), η d))
    (hT : ∀ᶠ d in 𝓝[>] (0 : ℝ),
      IsTautological H.1 Pm Pp (S.splitCurve ![0, d] (η d)) (M.data.deform (b d)) (T d)) :
    ∀ᶠ d in 𝓝[>] (0 : ℝ), T d ∈ tautMaps H Js x y n₀ ρs ∧
      ∀ s : ℝ, s ∈ eastHeights H.1 (T d) ↔
      ∃ z ∈ S.splitEast ![0, d], M.data.deform (b d) z = 1 + s * Complex.I := by
  rw [eventually_iff_seq_eventually]
  intro dn hdn
  obtain ⟨N, hN⟩ := eventually_atTop.1
    ((hdn.eventually (eventually_mem_nhdsWithin.and hzero)).and (hdn.eventually hT))
  have hdn' : Tendsto (fun n => dn (n + N)) atTop (𝓝[>] 0) := hdn.comp (tendsto_add_atTop_nat N)
  have hmem : ∀ n, (0 : ℝ) < dn (n + N) := fun n => (hN _ (Nat.le_add_left N n)).1.1
  have hev := S.eventually_isCurve hc hV hJ hJ₀ hl hS hne hL ht hlab hch hlL ht₀ hn₀ hp hp' hr hcr
    hη₀ hu (δ := fun n => ![0, dn (n + N)]) (z := fun n => ((p₀, b (dn (n + N))), η (dn (n + N))))
    (tendsto_pair (hdn'.mono_right nhdsWithin_le_nhds)) (fun n => by simpa using hmem n)
    (fun n => hray _ (by simpa using hmem n))
    ((tendsto_const_nhds.prodMk_nhds (hb.comp hdn')).prodMk_nhds (hη.comp hdn'))
    (fun n => hJ₀) fun n => (hN _ (Nat.le_add_left N n)).1.2
  obtain ⟨N', hN'⟩ := eventually_atTop.1 hev
  refine eventually_atTop.2 ⟨N' + N, fun n hn => ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + N := ⟨n - N, by omega⟩
  obtain ⟨hdom, ⟨C, hC⟩, hcur⟩ := hN' m (by omega)
  have hc' := hcur C hC
  have hw := (hN _ (Nat.le_add_left N m)).2
  obtain ⟨w', hw', hwind⟩ := hdom
  rw [← hw.unique hw'] at hwind
  exact ⟨⟨hwind, X, _, C, Pm, Pp, _, _, _, hc', hw⟩,
    fun s => @mem_eastHeights_iff _ _ _ X _ C _ _ _ _ _ _ _ _ _ _ hc' hw s⟩

/-- The path of maps of a family with offsets of zeros, and what holds on it. -/
private theorem exists_path (hc : H.IsCurve Js x y L Pm Pp E u v)
    (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {pt md tp : X → Fin (4 * k)} (hl : l + 1 < ρs.length)
    (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hray : ∀ δ : Fin 2 → ℝ, δ 0 < δ 1 → S.IsRayOffset δ)
    {J' : Finset (Fin (4 * k) × Fin (4 * k))}
    (hL : L = ρs.take l ++ J' :: ρs.drop (l + 2)) {t : Fin L.length → ℝ}
    {lab : E → Fin L.length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {c | c.2 ∈ L[(c.1 : ℕ)]'c.1.isLt})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < L.length) (ht₀ : t ⟨l, hlL⟩ = t₀) (hn₀ : H.IsDomain Pm Pp u v n₀)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w)
    {c₀ : κ} (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hcr : c < r)
    {η₀ : Fin M.cover.size → TR.StripSections 1 p}
    (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p η₀ i) x‖ ≤ c)
    (hu : M.curve η₀ = u)
    {b : ℝ → M.data.Parameter} {η : ℝ → Fin M.cover.size → TR.StripSections 1 p} {R : ℝ}
    (hR : 0 < R) (hb : ContinuousOn b (ball 0 R)) (hη : ContinuousOn η (ball 0 R)) (hb0 : b 0 = 0)
    (hη0 : η 0 = η₀)
    (hzero : ∀ d ∈ ball (0 : ℝ) R, S.SolvesEquations
      (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary ![0, d] ((p₀, b d), η d)) :
    ∃ (T : ℝ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (a ε : ℝ),
      0 < a ∧ a < R ∧ ContinuousOn T (Icc 0 a) ∧ T 0 = w ∧
      ∀ d ∈ Ioc 0 a, T d ∈ tautMaps H Js x y n₀ ρs ∧
        IsHeightPair (eastHeights H.1 (T d)) ε t₀ ((b d).2 c₀) d ∧
        IsTautological H.1 Pm Pp (S.splitCurve ![0, d] (η d))
          (M.data.deform (b d)) (T d) := by
  have hfin : E.Finite := hc.punctures.1.subset subset_union_right
  have hPm : Pm.ncard = H.genus := by
    rw [← hc.asymptotic.1.1.ncard_image, hc.asymptotic.1.2, CurveProjection.ncard_generator]
  obtain ⟨W, hW, T, hTc, hT⟩ := Strips.East.LevelSplit.exists_continuousOn_tautological S
    (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary hfin hPm hp hp' hr hcr hη₀
  set P' := fun d : ℝ => (((![0, d] : Fin 2 → ℝ), b d), η d)
  have hPc : ∀ d ∈ ball (0 : ℝ) R, ContinuousAt P' d := fun d hd => by
    refine ((continuousAt_pi.2 fun j => ?_).prodMk
      (hb.continuousAt (isOpen_ball.mem_nhds hd))).prodMk
      (hη.continuousAt (isOpen_ball.mem_nhds hd))
    fin_cases j <;> simp <;> fun_prop
  have h0 := mem_ball_self (x := (0 : ℝ)) hR
  have hP0 : P' 0 = (((0 : Fin 2 → ℝ), (0 : M.data.Parameter)), η₀) :=
    Prod.ext (Prod.ext (by ext j; fin_cases j <;> rfl) hb0) hη0
  have h1 : Tendsto b (𝓝 0) (𝓝 0) := hb0 ▸ (hb.continuousAt (ball_mem_nhds _ hR)).tendsto
  have hPW : ∀ᶠ d in 𝓝 (0 : ℝ), P' d ∈ W :=
    (hPc 0 h0).eventually_mem (hP0.symm ▸ hW)
  have hclass := S.eventually_mem_tautMaps hc hV hJ hJ₀ hl hS hne hray hL ht hlab hch hlL ht₀ hn₀
    hp hp' hr hcr hη₀ hu (T := fun d => T (P' d)) (h1.mono_left nhdsWithin_le_nhds)
    ((hη0 ▸ (hη.continuousAt (ball_mem_nhds _ hR)).tendsto).mono_left nhdsWithin_le_nhds)
    (Filter.mem_of_superset (mem_nhdsWithin_of_mem_nhds (ball_mem_nhds (0 : ℝ) hR))
      fun d hd => hzero d hd)
    ((hPW.mono fun d hd => hT _ hd).filter_mono nhdsWithin_le_nhds)
  obtain ⟨ε, hε, hheights⟩ := exists_eventually_heights S hfin
    (fun q hq => by simp [(hch ⟨q, hq⟩).1]) hsep hc₀
    (hS.exists_exps_ne_zero (hne _ (List.getElem_mem _)) (hne _ (List.getElem_mem _)))
  have hall : ∀ᶠ d in 𝓝[>] (0 : ℝ), (T (P' d) ∈ tautMaps H Js x y n₀ ρs ∧
      IsHeightPair (eastHeights H.1 (T (P' d))) ε t₀ ((b d).2 c₀) d) ∧
      P' d ∈ W ∧ d ∈ ball (0 : ℝ) R := by
    filter_upwards [hclass, (((tendsto_id.prodMk_nhds h1).eventually hheights).and
      (hPW.and (ball_mem_nhds _ hR))).filter_mono nhdsWithin_le_nhds] with d hd ⟨hh, hdW, hdR⟩
    exact ⟨⟨hd.1, hh _ hd.2⟩, hdW, hdR⟩
  obtain ⟨η₁, hη₁, hη₁all⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1 hall
  have ha : 0 < min η₁ R / 2 := half_pos (lt_min hη₁ hR)
  have hgood : ∀ d ∈ Ioc 0 (min η₁ R / 2), d ∈ Ioo (0 : ℝ) η₁ := fun d hd =>
    ⟨hd.1, by linarith [hd.2, min_le_left η₁ R]⟩
  refine ⟨fun d => T (P' d), min η₁ R / 2, ε, ha, by linarith [min_le_right η₁ R], ?_, ?_,
    fun d hd => ?_⟩
  · have hmaps : ∀ d ∈ Icc 0 (min η₁ R / 2), P' d ∈ W ∧ d ∈ ball (0 : ℝ) R := fun d hd => by
      rcases hd.1.eq_or_lt with rfl | hpos
      · exact ⟨hP0.symm ▸ mem_of_mem_nhds hW, h0⟩
      · exact (hη₁all (hgood d ⟨hpos, hd.2⟩)).2
    exact hTc.comp (fun d hd => (hPc d (hmaps d hd).2).continuousWithinAt) fun d hd =>
      (hmaps d hd).1
  · have h := hT _ (mem_of_mem_nhds hW)
    simp only [funext (S.splitCurve_zero η₀), hu, DeformationData.deform_zero] at h
    show T (P' 0) = w
    rw [hP0]
    exact h.unique hw
  · obtain ⟨⟨hd1, hd2⟩, hdW, -⟩ := hη₁all (hgood d hd)
    refine ⟨hd1, hd2, ?_⟩
    have h3 := hT _ hdW
    simp only [P'] at h3 ⊢
    exact h3

/-- **The path at a collision.**  At a zero of the merged curve with bijective derivative the zeros
with offsets give a path of maps of the class into its map, which has all maps very near it if late
nearby maps are maps of nearby zeros. -/
theorem exists_collisionPath (hc : H.IsCurve Js x y L Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJ₀ : J p₀ = Js)
    {pt md tp : X → Fin (4 * k)} (hl : l + 1 < ρs.length)
    (hS : S.IsSplitAlong ρs[l] ρs[l + 1] pt md tp) (hne : ∀ ρ ∈ ρs, ρ.Nonempty)
    (hray : ∀ δ : Fin 2 → ℝ, δ 0 < δ 1 → S.IsRayOffset δ)
    {J' : Finset (Fin (4 * k) × Fin (4 * k))}
    (hL : L = ρs.take l ++ J' :: ρs.drop (l + 2)) {t : Fin L.length → ℝ}
    {lab : E → Fin L.length × (Fin (4 * k) × Fin (4 * k))} (ht : StrictMono t)
    (hlab : BijOn lab univ {c | c.2 ∈ L[(c.1 : ℕ)]'c.1.isLt})
    (hch : ∀ q : E, v q = 1 + t (lab q).1 * Complex.I ∧ H.HasChord u q (lab q).2)
    (hlL : l < L.length) (ht₀ : t ⟨l, hlL⟩ = t₀) (hn₀ : H.IsDomain Pm Pp u v n₀)
    {w : C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)}
    (hw : IsTautological H.1 Pm Pp u v w)
    {c₀ : κ} (hc₀ : M.data.centre c₀ = 1 + t₀ * Complex.I)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hp : 2 < p) (hp' : p ≠ ⊤) {r c : ℝ} (hr : M.IsChangeRadius r) (hcr : c < r)
    {ξ : (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p}
    (hξ : ∀ i x, ‖CR.rep (combine (M.cover.reading (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)) p ξ.1 i) x‖ ≤ c)
    (hu : M.curve ξ.1 = u)
    {K : Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hK : M.cover.IsFibreStructure (M.cover.frameChange M.centre) K)
    (hKeq : ∀ i, ∀ q ∈ (M.cover.chart i).source, q ∈ tsupport (M.cover.psi i) → q ∉ E →
      M.lead i (Complex.equivRealProdCLM ((M.cover.chart i).toFun q))
        (M.base, M.cover.patch (M.cover.frameChange M.centre) ξ.1 i q) = K i q)
    (hdom : ((0 : M.data.Parameter), ξ) ∈ M.structureDomain (p := p)
      (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (ContinuousLinearMap.id ℝ M.data.Parameter))
    (hzero : M.structureEquation (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ) = 0)
    (hbij : Function.Bijective (M.structureDeriv (isSimpleCurve_of_isCurve hc).isStripMap
      (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)
      (SourceCover.isFrame_valueFrame (isSimpleCurve_of_isCurve hc).isStripMap
        (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap) hK) hp'
      (ContinuousLinearMap.id ℝ M.data.Parameter) ⟨_, hJ⟩ (0, ξ)))
    (hnear : ∀ wn : ℕ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus),
      (∀ n, wn n ∈ tautMaps H Js x y n₀ ρs) → Tendsto wn atTop (𝓝 w) →
      ∃ (d : ℕ → ℝ) (e : ℕ → M.data.Parameter ×
          (M.cover.system (isSimpleCurve_of_isCurve hc).isStripMap
            (M.isFrame hc.boundary (isSimpleCurve_of_isCurve hc).isStripMap)).sections p),
        Tendsto d atTop (𝓝 0) ∧ Tendsto e atTop (𝓝 (0, ξ)) ∧
        ∀ᶠ n in atTop, 0 < d n ∧
          S.SolvesEquations (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary ![0, d n]
            ((p₀, (e n).1), (e n).2.1) ∧
          IsTautological H.1 Pm Pp (S.splitCurve ![0, d n] (e n).2.1)
            (M.data.deform (e n).1) (wn n)) :
    ∃ (T : ℝ → C(closedBall (0 : ℂ) 1, SymmetricProductSpace H.Surface H.genus)) (a : ℝ),
      0 < a ∧ ContinuousOn T (Icc 0 a) ∧ T 0 = w ∧
      (∀ d ∈ Ioc 0 a, T d ∈ tautMaps H Js x y n₀ ρs) ∧ InjOn T (Ioc 0 a) ∧
      ∀ᶠ w' in 𝓝 w, w' ∈ tautMaps H Js x y n₀ ρs → ∃ d ∈ Ioo 0 a, w' = T d := by
  obtain ⟨g, hg0, ρ, hρ, R, hR, hgc, hg⟩ := S.exists_splitFamily
    (isSimpleCurve_of_isCurve hc).isStripMap hc.boundary hp hp' hr hcr hξ hK hKeq ⟨_, hJ⟩ hJ₀
    hdom hzero hbij
  obtain ⟨T, a, ε, ha, haR, hTc, hT0, hT⟩ := S.exists_path hc hV hJ hJ₀ hl hS hne hray hL ht
    hlab hch hlL ht₀ hn₀ hw hc₀ hsep hp hp' hr hcr hξ hu (b := fun d => (g d).1)
    (η := fun d => (g d).2.1) hR hgc.fst (continuous_subtype_val.comp_continuousOn hgc.snd)
    (congrArg Prod.fst hg0) (congrArg (fun e => e.2.1) hg0) fun d hd => (hg d hd).1
  refine ⟨T, a, ha, hTc, hT0, fun d hd => (hT d hd).1, fun d hd d' hd' he => ?_, ?_⟩
  · exact (hT d hd).2.1.eq (he ▸ (hT d' hd').2.1) hd.1 hd'.1
  · -- covering
    have := secondCountableTopology_symmetricProduct (H := H.1)
    rw [eventually_iff_seq_eventually]
    intro wn hwn
    by_contra hbad
    obtain ⟨ψ, hψ, hψbad⟩ := extraction_of_frequently_atTop (not_eventually.1 hbad)
    simp only [Classical.not_imp, not_exists, not_and] at hψbad
    obtain ⟨d, e, hd, he, hall⟩ := hnear (fun n => wn (ψ n)) (fun n => (hψbad n).1)
      (hwn.comp hψ.tendsto_atTop)
    obtain ⟨n, ⟨hdn, hsol, htaut⟩, heρ, hdη⟩ := (hall.and
      ((he.eventually (ball_mem_nhds _ hρ)).and (hd.eventually (gt_mem_nhds ha)))).exists
    have hdR : d n ∈ ball (0 : ℝ) R := by
      rw [mem_ball_zero_iff, Real.norm_of_nonneg hdn.le]
      linarith
    have heq : e n = g (d n) := (hg _ hdR).2 _ heρ hsol
    rw [heq] at htaut
    exact (hψbad n).2 (d n) ⟨hdn, hdη⟩ (htaut.unique (hT (d n) ⟨hdn, hdη.le⟩).2.2)

end BorderedFloer.Isotopy.East.LevelSplit
