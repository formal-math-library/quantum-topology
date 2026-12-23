/-
Late twisted curves through a collision as nearby zeros.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsNearby
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsNearbyValues
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsZeros
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Generic.NearbyZeros

/-!
# Late twisted curves through a collision are nearby zeros

Let a split of the level of a model at the merged twisted curve be given, and late curves on the
deformed sources whose punctures at east infinity are the split ones, the lower level at the height
to which the merged one is moved, converging to the merged curve.  Late terms are the maps of zeros
of the equations with offsets, and these zeros tend to that of the merged curve in the norm of the
sections.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.exists_nearby_splitZeros`: the zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric MeasureTheory HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.East.LevelSplit

open Strips Strips.East Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X] [CompactSpace X]
  [BorderedRiemannSurface X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {Js : H.StructureFamily} {x y : H.Generator}
  {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {p : ℝ≥0∞} [Fact (1 ≤ p)] {t₀ : ℝ}
  {Xn : ℕ → Type} [∀ n, TopologicalSpace (Xn n)]
  [∀ n, ChartedSpace (EuclideanHalfSpace 2) (Xn n)] {Pmn Ppn En : ∀ n, Set (Xn n)}
  {un : ∀ n, Xn n → H.Surface} {vn : ∀ n, Xn n → ℂ} {xn yn : ℕ → H.Generator}
  {ρn : ℕ → List (Finset (Fin (4 * k) × Fin (4 * k)))} {b : ℕ → M.data.Parameter} {d : ℕ → ℝ}
  {Φ : ∀ n, X → Xn n}

/-- The identification of the plane with the complex numbers. -/
private abbrev toC := Complex.equivRealProdCLM.symm

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- A point of a half disc, seen in its chart. -/
private theorem chartPoint_mergeRegion (S : LevelSplit M t₀) {q : X} (hq : q ∈ S.level) {r : ℝ}
    (hr : r ≤ S.radius) {x : ℝ × ℝ} (hx : x ∈ mergeRegion t₀ r) :
    chartPoint (M.cover.chart (S.chart q)) x ∈ S.disc q ∧
      Complex.equivRealProdCLM ((M.cover.chart (S.chart q)).toFun
        (chartPoint (M.cover.chart (S.chart q)) x)) = x ∧
      S.coord q (chartPoint (M.cover.chart (S.chart q)) x) = edgeCoord t₀ x := by
  have hd := S.isMergeDisc hq
  have hxm : x ∈ mergeRegion t₀ S.radius := ⟨hx.1, hx.2.trans_le hr⟩
  have h := (M.chartPoint_mem (i := S.chart q)
    ⟨mem_strip_of_mem_mergeRegion hd.radius.2 hxm, (hd.part x hxm).1⟩).2
  refine ⟨(S.disc_eq_image hq).symm.subset (mem_image_of_mem _ hxm), ?_, ?_⟩
  · rw [h, ContinuousLinearEquiv.apply_symm_apply]
  · rw [Strips.East.LevelSplit.coord, h, ContinuousLinearEquiv.apply_symm_apply]

/-- **The reading of a family in a disc.**  Values in the frame of the disc that are a continuous
exponent off the puncture give the reading on the whole half disc. -/
private theorem rep_eq_exponent (S : LevelSplit M t₀) (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hp : p ≠ ⊤) {q : X} (hq : q ∈ S.level)
    {r : ℝ} (hr : r ≤ S.radius) {η : Fin M.cover.size → TR.StripSections 1 p} {w : ℂ → ℂ}
    (hw : ContinuousOn w (ball 0 r))
    (hη : ∀ z ∈ S.disc q, ‖S.coord q z‖ < r → z ≠ q →
      M.cover.patch (M.cover.frameChange M.centre) η (S.chart q) z =
        scalarEquiv.symm (w (S.coord q z)))
    {x : ℝ × ℝ} (hx : x ∈ mergeRegion t₀ r) :
    CR.rep (combine (M.cover.reading hv hL) p η (S.chart q)) x =
      scalarEquiv.symm (w (edgeCoord t₀ x)) := by
  have hd := S.isMergeDisc hq
  have core : ∀ y ∈ mergeRegion t₀ r, edgeCoord t₀ y ≠ 0 →
      CR.rep (combine (M.cover.reading hv hL) p η (S.chart q)) y =
        scalarEquiv.symm (w (edgeCoord t₀ y)) := fun y hy hne => by
    obtain ⟨hmem, hinv, hco⟩ := chartPoint_mergeRegion S hq hr hy
    have hψ := (S.psi_ne_zero_iff hq hmem _).2 rfl
    have h1 := M.patch_eq_rep hv hp hL η hmem.1 (subset_tsupport _ hψ)
    rw [hinv] at h1
    rw [h1, hη _ hmem (hco ▸ hy.2) (fun e => hne ?_), hco]
    refine (hd.east y ⟨hy.1, hy.2.trans_le hr⟩).1.1 ?_
    rw [e]
    exact hq.1
  by_cases he : edgeCoord t₀ x = 0
  swap
  · exact core x hx he
  set γ : ℝ → ℝ × ℝ := fun t => (x.1, x.2 + t)
  have hγ : ∀ t, edgeCoord t₀ (γ t) = t := fun t => by
    have : edgeCoord t₀ (γ t) = edgeCoord t₀ x + t := by
      apply Complex.ext <;> simp [edgeCoord, γ]; ring
    rw [this, he, zero_add]
  have hxs : x ∈ strip := mem_strip_of_mem_mergeRegion ((hr.trans hd.radius.2)) hx
  have hγs : ∀ t, γ t ∈ strip := fun t => ⟨hxs.1, mem_univ _⟩
  have h0 : γ 0 = x := by simp [γ]
  have hcont : Continuous γ := continuous_const.prodMk (continuous_const.add continuous_id)
  have h1 : Tendsto (fun t => CR.rep (combine (M.cover.reading hv hL) p η (S.chart q)) (γ t))
      (𝓝[≠] (0 : ℝ)) (𝓝 (CR.rep (combine (M.cover.reading hv hL) p η (S.chart q)) x)) := by
    have := ((CR.continuousOn_rep (combine (M.cover.reading hv hL) p η (S.chart q))).comp_continuous
      hcont hγs).tendsto 0
    simp only [Function.comp_apply, h0] at this
    exact this.mono_left nhdsWithin_le_nhds
  have hr0 : 0 < r := (norm_nonneg _).trans_lt hx.2
  have h2 : Tendsto (fun t : ℝ => scalarEquiv.symm (w (t : ℂ))) (𝓝[≠] (0 : ℝ))
      (𝓝 (scalarEquiv.symm (w (edgeCoord t₀ x)))) := by
    have h0' : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[≠] (0 : ℝ)) (𝓝 (edgeCoord t₀ x)) := by
      rw [he]
      simpa using (Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds
    exact (scalarEquiv.symm.continuous.tendsto _).comp
      ((hw.continuousAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hx.2))).tendsto.comp h0')
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [nhdsWithin_le_nhds (ball_mem_nhds (0 : ℝ) hr0), self_mem_nhdsWithin] with t ht hne
  have hyt : γ t ∈ mergeRegion t₀ r := ⟨hx.1, by
    rw [hγ, Complex.norm_real]
    exact mem_ball_zero_iff.1 ht⟩
  rw [core _ hyt (by rw [hγ]; exact_mod_cast hne), hγ]

/-- **The equation of an exponent.**  A family whose reading in a half disc is an exponent that
solves the equation up to the term solves the equation with the offsets there. -/
private theorem ae_jetExpr_eq_zero_of_exponent (S : LevelSplit M t₀) (hv : IsStripMap v Pm Pp)
    (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) {q : X} (hq : q ∈ S.level)
    {r : ℝ} (hr : r ≤ S.radius) {η : Fin M.cover.size → TR.StripSections 1 p} {w : ℂ → ℂ}
    (hw : ContDiffOn ℝ ∞ w (ball 0 r)) {δ : Fin 2 → ℝ}
    (hrep : ∀ x ∈ mergeRegion t₀ r, CR.rep (combine (M.cover.reading hv hL) p η (S.chart q)) x =
      scalarEquiv.symm (w (edgeCoord t₀ x)))
    (heq : ∀ x ∈ openMergeRegion t₀ r,
      fderiv ℝ (fun a => w (edgeCoord t₀ a)) x (1, 0) +
        Complex.I * fderiv ℝ (fun a => w (edgeCoord t₀ a)) x (0, 1) = -S.term δ (S.chart q) x)
    {b : P × M.data.Parameter} (hb : b ∈ M.domain) :
    ∀ᵐ x ∂volume.restrict (openMergeRegion t₀ r),
      TR.jetExpr (M.lead (S.chart q)) (S.zero δ (S.chart q)) x
        (b, CR.jet (combine (M.cover.reading hv hL) p η (S.chart q)) x) = 0 := by
  set O := openMergeRegion t₀ r
  set ξ := combine (M.cover.reading hv hL) p η (S.chart q)
  have hO : IsOpen O := isOpen_openMergeRegion t₀ r
  have hOs : O ⊆ strip := fun x hx => mem_strip_of_mem_mergeRegion
    (hr.trans (S.isMergeDisc hq).radius.2) (openMergeRegion_spec hx).1
  obtain ⟨-, ⟨hs, ht⟩, hLp⟩ := hasWeakPartial_comp_section ξ hO hOs isOpen_univ
    (Φ := fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => scalarEquiv a.2)
    (scalarEquiv.contDiff.comp contDiff_snd).contDiffOn fun _ _ => mem_univ _
  have hae : (fun x => scalarEquiv (CR.rep ξ x)) =ᵐ[volume.restrict O]
      fun x => w (edgeCoord t₀ x) := (ae_restrict_mem hO.measurableSet).mono fun x hx => by
    simp only [hrep x (openMergeRegion_spec hx).1, ContinuousLinearEquiv.apply_symm_apply]
  have hW : ContDiffOn ℝ 1 (fun x => w (edgeCoord t₀ x)) O :=
    (hw.of_le (by simp)).comp (contDiff_edgeCoord.contDiffOn) fun x hx =>
      mem_ball_zero_iff.2 hx.2
  have h1 := ae_eq_fderiv_of_hasWeakPartial hO hW (hs.congr hae EventuallyEq.rfl)
    fun K hK hKc => (hLp K hK hKc).1
  have h2 := ae_eq_fderiv_of_hasWeakPartial hO hW (ht.congr hae EventuallyEq.rfl)
    fun K hK hKc => (hLp K hK hKc).2
  have hF : ∀ z e, fderiv ℝ (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => scalarEquiv a.2) z e =
      scalarEquiv e.2 := fun z e => by
    rw [show (fun a : (ℝ × ℝ) × (Fin 1 → ℂ) => scalarEquiv a.2) =
      ⇑(scalarEquiv.toContinuousLinearMap.comp
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ) (Fin 1 → ℂ))) from rfl, ContinuousLinearMap.fderiv]
    rfl
  filter_upwards [h1, h2, ae_restrict_mem hO.measurableSet] with x e1 e2 hx
  rw [hF] at e1 e2
  obtain ⟨ha, hz⟩ := S.lead_zero_eq hq ⟨hx.1, hx.2.trans_le hr⟩ hb (CR.jet ξ x).1
  rw [← M.lead_of_east (S.not_disjoint_chart hq)] at ha
  rw [← M.zero_of_east (S.not_disjoint_chart hq)] at hz
  refine (map_eq_zero_iff _ scalarEquiv.injective).1 ?_
  simp only [TR.jetExpr, zero, ha, hz, zero_add, map_add, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.apply_symm_apply, e1, e2, smul_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul]
  rw [heq x hx, neg_add_cancel]

omit [BorderedRiemannSurface X] [CompactSpace X] in
/-- An edge of the strip is negligible. -/
private theorem ae_fst_lt_one : ∀ᵐ x ∂volume.restrict strip, x.1 < 1 := by
  have h : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1 := by
    rw [ae_iff]
    refine measure_mono_null (t := ({1} : Set ℝ) ×ˢ (univ : Set ℝ))
      (fun x hx => ⟨not_not.1 hx, mem_univ _⟩) ?_
    rw [Measure.volume_eq_prod, Measure.prod_prod]
    simp
  filter_upwards [ae_restrict_of_ae h, TR.ae_mem_stripSet] with x hx hxs
  exact lt_of_le_of_ne hxs.1.2 hx

/-- The equation of a strip depends on the coefficients only at its parameter. -/
private theorem stripMap_congr {n : ℕ} {Q Q' : Type} [NormedAddCommGroup Q] [NormedSpace ℝ Q]
    [NormedAddCommGroup Q'] [NormedSpace ℝ Q'] {a : TR.LeadCoeff n Q} {b : TR.ZeroCoeff n Q}
    {a' : TR.LeadCoeff n Q'} {b' : TR.ZeroCoeff n Q'} {c : Q} {c' : Q'}
    {ξ : TR.StripSections n p}
    (h : ∀ x, a x (c, (CR.jet ξ x).1) = a' x (c', (CR.jet ξ x).1) ∧
      b x (c, (CR.jet ξ x).1) = b' x (c', (CR.jet ξ x).1)) :
    TR.stripMap a b (c, ξ) = TR.stripMap a' b' (c', ξ) := by
  have e : (fun x => TR.jetExpr a b x (c, CR.jet ξ x)) =
      fun x => TR.jetExpr a' b' x (c', CR.jet ξ x) :=
    funext fun x => by simp only [TR.jetExpr, (h x).1, (h x).2]
  unfold TR.stripMap
  revert e
  generalize (fun x => TR.jetExpr a b x (c, CR.jet ξ x)) = g
  rintro rfl
  rfl

/-- **Coefficients that agree at two parameters** have the same glued equation and derivative in
the families there. -/
private theorem gluedMap_congr {m : Type*} [Fintype m] {n : ℕ} {Q Q' : Type} [NormedAddCommGroup Q]
    [NormedSpace ℝ Q] [FiniteDimensional ℝ Q] [NormedAddCommGroup Q'] [NormedSpace ℝ Q']
    [FiniteDimensional ℝ Q'] {r G : m → m → Transfer n} {a : m → TR.LeadCoeff n Q}
    {b : m → TR.ZeroCoeff n Q} {a' : m → TR.LeadCoeff n Q'} {b' : m → TR.ZeroCoeff n Q'}
    {U : Set Q} {U' : Set Q'} {ρ R R' : m → ℝ} (hp2 : 2 < p) (hp : p ≠ ⊤)
    (h : ∀ j, TR.IsSmoothStripCoeff U (ρ j) (R j) (a j) (b j))
    (h' : ∀ j, TR.IsSmoothStripCoeff U' (ρ j) (R' j) (a' j) (b' j)) (hU : IsOpen U)
    (hU' : IsOpen U') {c : Q} {c' : Q'}
    (hab : ∀ j x y, a j x (c, y) = a' j x (c', y) ∧ b j x (c, y) = b' j x (c', y))
    {ξ : m → TR.StripSections n p} (hc : c ∈ U) (hz' : (c', ξ) ∈ gluedDomain r U' ρ) :
    (c, ξ) ∈ gluedDomain r U ρ ∧ gluedMap r G a b (c, ξ) = gluedMap r G a' b' (c', ξ) ∧
      ∀ ζ : m → TR.StripSections n p,
      fderiv ℝ (gluedMap r G a b) (c, ξ) (0, ζ) =
        fderiv ℝ (gluedMap r G a' b') (c', ξ) (0, ζ) := by
  let iG : NormedAddCommGroup (TR.StripSections n p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections n p) := inferInstance
  have heq : ∀ η : m → TR.StripSections n p,
      gluedMap r G a b (c, η) = gluedMap r G a' b' (c', η) := fun η => by
    refine congrArg (combineValue G p) (funext fun j => ?_)
    rw [readAt_apply, readAt_apply]
    exact stripMap_congr fun x => hab j x _
  have hz : (c, ξ) ∈ gluedDomain r U ρ := by
    refine ⟨hc, fun j => ⟨hc, ?_⟩⟩
    have h2 := (hz'.2 j).2
    rw [readAt_apply] at h2 ⊢
    exact h2
  refine ⟨hz, heq ξ, fun ζ => ?_⟩
  have hd := ((contDiffOn_gluedMap (p := p) (r := r) (G := G) hp2 hp h).contDiffAt
    ((isOpen_gluedDomain hp2 hp r hU ρ).mem_nhds hz)).differentiableAt (by simp) |>.hasFDerivAt
  have hd' := ((contDiffOn_gluedMap (p := p) (r := r) (G := G) hp2 hp h').contDiffAt
    ((isOpen_gluedDomain hp2 hp r hU' ρ).mem_nhds hz')).differentiableAt (by simp) |>.hasFDerivAt
  have h1 := hd.hasLineDerivAt (0, ζ)
  have h2 := hd'.hasLineDerivAt (0, ζ)
  simp only [HasLineDerivAt, Prod.smul_mk, smul_zero, Prod.mk_add_mk, add_zero] at h1 h2
  exact h1.unique (h2.congr_of_eventuallyEq (.of_forall fun t => heq (ξ + t • ζ)))

/-- **Uniformly convergent zeros with offsets converge in the norm.** -/
private theorem tendsto_of_solvesEquations (S : LevelSplit M t₀) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (Js : H.structuresSplitOver V) (hJp : J p₀ = Js.1) (hp2 : 2 < p) (hp : p ≠ ⊤)
    {L' : Fin M.cover.size → Fin M.cover.size → X → (Fin 1 → ℂ) →L[ℝ] (Fin 1 → ℂ)}
    (hL' : M.cover.IsFrame L')
    {ξ : (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hdom : ((0 : M.data.Parameter), ξ.1) ∈ gluedDomain
      (M.cover.reading hv (M.isFrame hbd hv)) M.params fun _ => M.radius)
    (hzero : gluedMap (M.cover.reading hv (M.isFrame hbd hv)) (M.cover.gluing hv hL')
      (M.pathLead Js.1) (M.pathZero Js.1) ((0 : M.data.Parameter), ξ.1) = 0)
    (D : (M.cover.system hv (M.isFrame hbd hv)).sections p →L[ℝ]
      (M.cover.system hv hL').values p)
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading hv (M.isFrame hbd hv))
        (M.cover.gluing hv hL') (M.pathLead Js.1) (M.pathZero Js.1)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D))
    {c : ℕ → M.data.Parameter} {δ : ℕ → ℝ} (hc : Tendsto c atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0))
    {η : ℕ → (M.cover.system hv (M.isFrame hbd hv)).sections p}
    (hsup : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ z ∈ HeegaardFloer.strip,
      ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p ((η n).1 - ξ.1) i) z‖ ≤ m)
    (hsolve : ∀ᶠ n in atTop, S.SolvesEquations hv hbd ![0, δ n] ((p₀, c n), (η n).1)) :
    Tendsto η atTop (𝓝 ξ) := by
  let iG : NormedAddCommGroup (TR.StripSections 1 p) := inferInstance
  let iS : NormedSpace ℝ (TR.StripSections 1 p) := inferInstance
  have hL := M.isFrame hbd hv
  let R := M.cover.reading hv hL
  let G := M.cover.gluing hv hL'
  let U : Set (M.data.Parameter × (Fin 2 → ℝ)) := M.params ×ˢ ball 0 S.innerRadius
  let a : Fin M.cover.size → TR.LeadCoeff 1 (M.data.Parameter × (Fin 2 → ℝ)) :=
    fun i x z => M.pathLead Js.1 i x (z.1.1, z.2)
  let b : Fin M.cover.size → TR.ZeroCoeff 1 (M.data.Parameter × (Fin 2 → ℝ)) :=
    fun i x z => M.pathZero Js.1 i x (z.1.1, z.2) + scalarEquiv.symm (S.term z.1.2 i x)
  have hsm : ∀ i, TR.IsSmoothStripCoeff U M.radius
      (max (M.height + 1) (|t₀| + S.radius + 1)) (a i) (b i) := fun i =>
    S.isSmoothStripCoeff_term (M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure Js) i) i
  have hU : IsOpen U := M.isOpen_params.2.2.1.prod isOpen_ball
  have h00 : (![0, (0 : ℝ)] : Fin 2 → ℝ) = 0 := by ext j; fin_cases j <;> rfl
  let c₀ : M.data.Parameter × (Fin 2 → ℝ) := (0, ![0, 0])
  have hc₀ : c₀ ∈ U :=
    ⟨M.isOpen_params.2.2.2, h00 ▸ mem_ball_self S.innerRadius_spec.1⟩
  have hab : ∀ j x y, a j x (c₀, y) = M.pathLead Js.1 j x ((0 : M.data.Parameter), y) ∧
      b j x (c₀, y) = M.pathZero Js.1 j x ((0 : M.data.Parameter), y) := fun j x y => by
    refine ⟨rfl, ?_⟩
    have h := congrFun (congrFun (S.zero_zero j) x) ((p₀, (0 : M.data.Parameter)), y)
    simp only [zero, M.zero_eq_pathZero, hJp] at h
    simp only [b, c₀, h00]
    exact h
  obtain ⟨hz₀, he, hder⟩ := gluedMap_congr (r := R) (G := G) hp2 hp hsm
    (M.isSmoothStripCoeff_path (contDiffOn_coefficients_structure Js)) hU
    M.isOpen_params.2.2.1 hab hc₀ hdom
  have hzero' : gluedMap R G a b (c₀, ξ.1) = 0 := he.trans hzero
  have hD' : ∀ ζ, (D ζ).1 = fderiv ℝ (gluedMap R G a b) (c₀, ξ.1) (0, ζ.1) := fun ζ =>
    (hD ζ).trans (hder ζ.1).symm
  obtain ⟨k, hk, hle⟩ := eventually_readings_le hdom hsup
  have hδ' : Tendsto (fun n => (![0, δ n] : Fin 2 → ℝ)) atTop (𝓝 ![0, 0]) :=
    tendsto_pi_nhds.2 fun j => by
      fin_cases j
      · exact tendsto_const_nhds
      · exact hδ
  refine tendsto_sections_of_gluedMap_eq_zero hp2 hp hsm hU
    (M.eq_zero_of_reading hv hL hp2 hp) hz₀ hzero' D hD' hrange (hc.prodMk_nhds hδ') hsup ?_
  filter_upwards [hsolve, hle, (hc.prodMk_nhds hδ').eventually (hU.mem_nhds hz₀.1)]
    with n hn hlen hnU
  refine M.cover.gluedMap_eq_zero_of_forall hv hL hL' hp2 hp hsm
    (mem_gluedDomain_of_bound hnU hk hlen) fun i => ?_
  filter_upwards [hn i] with x hx h1 h2
  have := hx h1 h2
  simp only [TR.jetExpr, zero, M.lead_eq_pathLead, M.zero_eq_pathZero, hJp] at this
  exact this

/-- **The parts of the equations with offsets.**  The equation of the structure off the inner
parts and exponents in the discs give the equations with the offsets. -/
private theorem solvesEquations_of_parts (S : LevelSplit M t₀) (hv : IsStripMap v Pm Pp)
    (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
      ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
    (hJp : J p₀ = Js) (hfin : S.level.Finite) {r : ℝ} (hr₁ : S.cut.rOut < r) (hr₂ : r < S.radius)
    {η : Fin M.cover.size → TR.StripSections 1 p} {δ : Fin 2 → ℝ} {b : M.data.Parameter}
    {w : X → ℂ → ℂ} (hb : ((p₀, b) : P × M.data.Parameter) ∈ M.domain)
    (hoff : ∀ i, ∀ᵐ z ∂volume.restrict strip, toC z ∈ (M.cover.chart i).target →
      M.cover.psi i (chartPoint (M.cover.chart i) z) ≠ 0 →
      chartPoint (M.cover.chart i) z ∈ (⋃ q ∈ S.level, S.rim q)ᶜ →
      TR.jetExpr (M.pathLead Js i) (M.pathZero Js i) z
        (b, CR.jet (combine (M.cover.reading hv (M.isFrame hbd hv)) p η i) z) = 0)
    (hdisc : ∀ q ∈ S.level, ContDiffOn ℝ ∞ (w q) (ball 0 r) ∧
      (∀ z ∈ mergeRegion t₀ r,
        CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η (S.chart q)) z =
          scalarEquiv.symm (w q (edgeCoord t₀ z))) ∧
      ∀ x ∈ openMergeRegion t₀ r,
        fderiv ℝ (fun a => w q (edgeCoord t₀ a)) x (1, 0) +
          Complex.I * fderiv ℝ (fun a => w q (edgeCoord t₀ a)) x (0, 1) =
            -S.term δ (S.chart q) x) :
    S.SolvesEquations hv hbd δ ((p₀, b), η) := fun i => by
  have hL := M.isFrame hbd hv
  have hdiscs : ∀ q ∈ S.level, ∀ᵐ z ∂volume.restrict strip, z ∈ openMergeRegion t₀ r →
      TR.jetExpr (M.lead (S.chart q)) (S.zero δ (S.chart q)) z
        ((p₀, b), CR.jet (combine (M.cover.reading hv hL) p η (S.chart q)) z) = 0 :=
    fun q hq => by
      have hO := isOpen_openMergeRegion t₀ r
      refine (ae_restrict_iff' hO.measurableSet).1 ?_
      rw [Measure.restrict_restrict hO.measurableSet, inter_eq_left.2 fun z hz =>
        mem_strip_of_mem_mergeRegion (hr₂.le.trans (S.isMergeDisc hq).radius.2)
          (openMergeRegion_spec hz).1]
      exact ae_jetExpr_eq_zero_of_exponent S hv hL hq hr₂.le (hdisc q hq).1 (hdisc q hq).2.1
        (hdisc q hq).2.2 hb
  filter_upwards [hoff i, hfin.eventually_all.2 hdiscs, TR.ae_mem_stripSet, ae_fst_lt_one]
    with z hz1 hz2 hzs hz1' ht hψ
  by_cases hzr : ∃ q ∈ S.level, chartPoint (M.cover.chart i) z ∈ S.rim q
  · obtain ⟨q, hq, hzq⟩ := hzr
    have hzd := (S.rim_spec hq).2 hzq
    obtain rfl := (S.psi_ne_zero_iff hq hzd i).1 hψ
    refine hz2 q hq ⟨hz1', ?_⟩
    have hlt := ((S.mem_rim_iff hq hzd).1 hzq).trans_lt hr₁
    rwa [Strips.East.LevelSplit.coord, show (M.cover.chart (S.chart q)).toFun
        (chartPoint (M.cover.chart (S.chart q)) z) = toC z from (M.cover.chart _).right_inv' ht,
      ContinuousLinearEquiv.apply_symm_apply] at hlt
  · push Not at hzr
    have h0 := hz1 ht hψ (by simpa using hzr)
    simp only [zero, M.lead_eq_pathLead, M.zero_eq_pathZero, hJp, TR.jetExpr,
      S.term_eq_zero_of_notMem_rim _ hzs hzr, map_zero, add_zero] at h0 ⊢
    exact h0

/-- Small readings that stand for a map stand for the maps that agree with it. -/
private theorem reading_stands
    (hv : IsStripMap v Pm Pp) (hL : M.cover.IsFrame (M.cover.frameChange M.centre)) (hp : p ≠ ⊤)
    {η : Fin M.cover.size → TR.StripSections 1 p} {i : Fin M.cover.size} {c : ℝ}
    (hc : c < M.radius)
    (hle : ∀ z, ‖CR.rep (combine (M.cover.reading hv hL) p η i) z‖ ≤ c) {f g : X → H.Surface}
    (hpoint : ∀ a ∈ (M.cover.chart i).source, a ∉ E →
      M.point i a (M.cover.patch (M.cover.frameChange M.centre) η i a) = f a)
    {Ω : Set X} (hfg : ∀ a ∈ Ω, f a = g a) {z : ℝ × ℝ} (hz : z ∈ M.weightPart i)
    (hzΩ : chartPoint (M.cover.chart i) z ∈ Ω) :
    ‖CR.rep (combine (M.cover.reading hv hL) p η i) z‖ < M.radius ∧
      M.point i (chartPoint (M.cover.chart i) z)
        (CR.rep (combine (M.cover.reading hv hL) p η i) z) =
          g (chartPoint (M.cover.chart i) z) := by
  obtain ⟨hq, hqE, hrep⟩ := M.rep_weightPart hv hL hp η hz
  exact ⟨(hle z).trans_lt hc, by rw [hrep, hpoint _ hq hqE, hfg _ hzΩ]⟩

/-- **Late curves through a collision are nearby zeros.**  The lower level is at the height to which
the parameter moves the merged one, the upper one `d n` higher; the chords at the lower height are
chords of the lower set. -/
theorem exists_nearby_splitZeros (S : LevelSplit M t₀)
    {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
    (hS : S.IsSplitAlong ρ σ pt md tp)
    (h : IsSimpleCurve H Js x y ρs Pm Pp E u v) (hV : V ∈ 𝓝 H.puncture)
    (hJ : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V) (hJp : J p₀ = Js)
    (hsep : Pairwise fun l l' => Disjoint (closedBall (M.data.centre l) (M.data.bump l).rOut)
      (closedBall (M.data.centre l') (M.data.bump l').rOut))
    (hE : ∀ q ∈ E, ∃ l, M.data.centre l = v q) {l₀ : κ}
    (hl₀ : M.data.centre l₀ = 1 + t₀ * Complex.I)
    (hn : ∀ n, IsSimpleCurve H Js (xn n) (yn n) (ρn n) (Pmn n) (Ppn n) (En n) (un n) (vn n))
    (hlow : ∀ᶠ n in atTop, ∀ q ∈ En n, vn n q = 1 + (t₀ + (b n).2 l₀ : ℝ) * Complex.I →
      ∀ c, H.HasChord (un n) q c → c ∈ ρ)
    (hb : Tendsto b atTop (𝓝 0)) (hd : Tendsto d atTop (𝓝 0))
    (hsrc : ∀ᶠ n in atTop, 0 < d n ∧ IsHomeomorph (Φ n) ∧ Φ n '' Pm = Pmn n ∧
      Φ n '' Pp = Ppn n ∧ Φ n '' S.splitEast ![0, d n] = En n ∧
      (∀ r, Φ n r ∈ (𝓡∂ 2).boundary (Xn n) ↔ r ∈ (𝓡∂ 2).boundary X) ∧
      ∀ r ∉ Pm ∪ Pp, vn n (Φ n r) = M.data.deform (b n) r)
    (hlim : ∀ r, Tendsto (fun a : ℕ × X => un a.1 (Φ a.1 a.2)) (atTop ×ˢ 𝓝 r) (𝓝 (u r)))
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
    (hD : ∀ η, (D η).1 = fderiv ℝ
      (gluedMap (M.cover.reading h.isStripMap (M.isFrame h.boundary h.isStripMap))
        (M.cover.gluing h.isStripMap hL') (M.pathLead Js) (M.pathZero Js)) (0, ξ.1) (0, η.1))
    [FiniteDimensional ℝ D.ker] (hrange : IsClosed (range D)) :
    ∃ η : ℕ → (M.cover.system h.isStripMap (M.isFrame h.boundary h.isStripMap)).sections p,
      (∀ᶠ n in atTop, S.splitCurve ![0, d n] (η n).1 = (fun q => un n (Φ n q)) ∧
        S.SolvesEquations h.isStripMap h.boundary ![0, d n] ((p₀, b n), (η n).1)) ∧
      Tendsto η atTop (𝓝 ξ) := by
  have hv := h.isStripMap
  have hL := M.isFrame h.boundary hv
  obtain ⟨r, f, w, hr₁, hr₂, hf, hlimf, hdf, hgood⟩ :=
    exists_late_values S hS h hV hJ hsep hE hl₀ hn hlow hb hd hsrc hlim
  obtain ⟨η, hη, hsup⟩ :=
    M.exists_nearby_sections_of_maps h hJ hf hlimf hdf hδ hη₀ hclose hp2 hp ξ hξ
  have hsup' : ∀ m > (0 : ℝ), ∀ᶠ n in atTop, ∀ i, ∀ z ∈ HeegaardFloer.strip,
      ‖CR.rep (combine (M.cover.reading hv hL) p ((η n).1 - ξ.1) i) z‖ ≤ m :=
    fun m hm => (hsup m hm).mono fun n hn' i => (hn' i).2
  obtain ⟨c, hc, hle⟩ := eventually_readings_le hdom hsup'
  have hfin : S.level.Finite :=
    (h.punctures.1.subset subset_union_right).subset fun q hq => hq.1
  let Λ : Set X := ⋃ q ∈ S.level, S.rim q
  have hΛ : IsClosed Λ := hfin.isClosed_biUnion fun q hq => (S.rim_spec hq).1
  have hΛiff : ∀ z, z ∈ Λᶜ ↔ ∀ q ∈ S.level, z ∉ S.rim q := fun z => by simp [Λ]
  have hsolve : ∀ᶠ n in atTop, S.splitCurve ![0, d n] (η n).1 = (fun q => un n (Φ n q)) ∧
      S.SolvesEquations hv h.boundary ![0, d n] ((p₀, b n), (η n).1) := by
    filter_upwards [hη, hle, hgood, hsrc, hb.eventually M.data.eventually_regular,
      hb.eventually (M.data.eventually_exists_adapted hv),
      hb.eventually (M.isOpen_params.2.2.1.mem_nhds M.isOpen_params.2.2.2)]
      with n ⟨hcurve, hpatch⟩ hlen ⟨hoff, hdisc⟩ ⟨_, hΦ, hPm, hPp, _, hside, hvn⟩ hreg hada hbn
    have hrep : ∀ q ∈ S.level, ∀ z ∈ mergeRegion t₀ r,
        CR.rep (combine (M.cover.reading hv hL) p (η n).1 (S.chart q)) z =
          scalarEquiv.symm (w q n (edgeCoord t₀ z)) := fun q hq z hz => by
      obtain ⟨hwd, -, hform⟩ := hdisc q hq
      refine rep_eq_exponent S hv hL hp hq hr₂.le hwd.continuousOn (fun a ha hlt hne => ?_) hz
      rw [((hpatch _ a ha.1).2 fun haE => hne ((S.mem_east_iff_of_mem_disc hq ha).1 haE)).1]
      exact (hform a ha hlt).1 hne
    refine ⟨funext fun z => ?_, ?_⟩
    · by_cases hz : ∃ q ∈ S.level, z ∈ S.rim q
      · obtain ⟨q, hq, hzq⟩ := hz
        have hzd := (S.rim_spec hq).2 hzq
        have hlt : ‖S.coord q z‖ < r := ((S.mem_rim_iff hq hzd).1 hzq).trans_lt hr₁
        have hψ := (S.psi_ne_zero_iff hq hzd _).2 rfl
        rw [S.splitCurve_of_mem _ _ hq hzd, ((hdisc q hq).2.2 z hzd hlt).2,
          ← M.patch_eq_rep hv hp hL (η n).1 hzd.1 (subset_tsupport _ hψ),
          hrep q hq _ ⟨hzd.2.1, hlt⟩, ContinuousLinearEquiv.apply_symm_apply]
        rfl
      · push Not at hz
        rw [S.splitCurve_of_notMem_rim _ _ hz, hcurve]
        exact hoff z hz
    refine solvesEquations_of_parts S hv h.boundary hJp hfin hr₁ hr₂ ⟨M.isOpen_params.2.1, hbn⟩
      (fun i => M.ae_jetExpr_eq_zero_of_lift hv hJ (hn n) hreg (hada.imp fun _ hC => hC.1)
        hΛ.isOpen_compl hΦ.continuous.continuousOn hΦ.injective.injOn
        (fun z _ => ⟨hPm ▸ hΦ.injective.mem_set_image, hPp ▸ hΦ.injective.mem_set_image⟩)
        (fun z _ => hside z) (fun z _ => hvn z) h.boundary
        (h.punctures.1.subset subset_union_right) hbn (η n).1 i fun z hz hzΩ =>
          reading_stands hv hL hp (hc i) (hlen i) (fun a ha haE => ((hpatch i a ha).2 haE).2)
            (g := fun a => un n (Φ n a)) (fun a ha => hoff a ((hΛiff a).1 ha)) hz hzΩ)
      (fun q hq => ⟨(hdisc q hq).1, hrep q hq, (hdisc q hq).2.1⟩)
  refine ⟨η, hsolve, tendsto_of_solvesEquations S hv h.boundary ⟨_, hJ⟩ hJp hp2 hp hL' hdom
    ?_ D hD hrange hb hd hsup' (hsolve.mono fun n hn' => hn'.2)⟩
  exact M.gluedMap_curveSection_eq_zero h hJ (fun i hi q hq => by
    obtain ⟨hs, -, hz⟩ := hclose i hi q (subset_closure hq)
    have h4 := (hz _ (by rw [sub_self, norm_zero]; exact hη₀)).2.2.2
    rwa [(M.cover.readingChart i).left_inv hs] at h4) hp2 hp hL' ξ.1
    (fun i q hq _ => hξ i q hq) hdom

end BorderedFloer.Isotopy.East.LevelSplit
