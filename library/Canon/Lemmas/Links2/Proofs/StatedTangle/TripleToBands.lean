/-
A Kauffman triple of framed curves comes from a skein triple of bands.
-/
import Canon.Lemmas.Links2.Proofs.StatedTangle.ColumnWindows
import Canon.Lemmas.Links2.Proofs.StatedTangle.CommonBands
import Canon.Lemmas.Links2.Proofs.StatedTangle.ThinCube
import Canon.Other.Proofs.Lemmas.Skein.TangleResolution.Regular

/-!
# Kauffman triples of framed curves are skein triples of bands

A crossing of a stated tangle and its two smoothings agree outside a column over a disc.  Thin bands
made of the same strips across the common points agree there too, and in the column they are
vertical ribbons.  A ball in the column, thin in the vertical direction, sees them as the standard
crossing of ribbons and its two smoothings.

## Main results

* `Published2.Links.StatedTangle.exists_isSkeinTriple`.
-/

noncomputable section

open Set Filter Function Canon Canon.Skein Skein Skein.MarkedBridge Skein.KRel
open scoped Manifold ContDiff Topology

namespace Published2.Links.StatedTangle

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]

/-- Every strip across a point of `A` is vertical over the open column `χ` or misses its middle. -/
def IsUpright (χ : EuclideanSpace ℝ (Fin 3) → F × ℝ) (R : F × ℝ → ℝ → F × ℝ) (w : ℝ)
    (A : Set (F × ℝ)) : Prop :=
  ∀ z ∈ A, (z ∈ χ '' modelBox ∧ ∀ s, R z s = (z.1, z.2 + s)) ∨
    ∀ s, |s| ≤ w → R z s ∉ χ '' {p | ∀ i, |p i| ≤ 3 / 4}

variable {ψ : EuclideanSpace ℝ (Fin 2) → F} {c r : ℝ}

omit [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- A vertical step in a column. -/
theorem column_add_vertical (ψ : EuclideanSpace ℝ (Fin 2) → F) (c r s : ℝ)
    (q : EuclideanSpace ℝ (Fin 3)) :
    column (ψ ∘ Canon.Skein.planePoint) c r (q + s • Canon.Skein.vertical) =
      ((column (ψ ∘ Canon.Skein.planePoint) c r q).1,
        (column (ψ ∘ Canon.Skein.planePoint) c r q).2 + r * s) := by
  have e : Canon.Skein.planePoint (q + s • Canon.Skein.vertical) = Canon.Skein.planePoint q := by
    ext i
    fin_cases i <;> simp [Canon.Skein.planePoint, Canon.Skein.vertical]
  refine Prod.ext (congrArg ψ e) ?_
  simp [column, Canon.Skein.vertical]
  ring

variable [IsManifold (𝓡∂ 2) ∞ F] {K : Set (FramedPoint F)} {E : Set ((F × ℝ) × ℤˣ)}
  {M M' P : Set (EuclideanSpace ℝ (Fin 3))} {β β' : Canon.Skein.StatedTangle F}
  {R : F × ℝ → ℝ → F × ℝ} {ε : ℝ}

/-- **The bands in the ball of a column** are the ribbons over the model. -/
theorem sweep_inter_ball (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K)
    (hβ : AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E M ∅ β)
    (hM : IsAxialOutside M) (hε : 0 < ε) (hε' : ε ≤ 1)
    (hP : thinCube ε '' P = ribbonOver (ε / 128) M) (hR0 : ∀ z, R z 0 = z)
    (hR : IsUpright (column (ψ ∘ Canon.Skein.planePoint) c r) R (r * (ε / 128))
      (Bundle.TotalSpace.proj '' β.support)) :
    sweep R (r * (ε / 128)) (Bundle.TotalSpace.proj '' β.support) ∩
        (column (ψ ∘ Canon.Skein.planePoint) c r ∘ thinCube ε) '' standardBall =
      (column (ψ ∘ Canon.Skein.planePoint) c r ∘ thinCube ε) '' (P ∩ standardBall) := by
  obtain ⟨hr, -, -, hd⟩ := hK
  have hinj := column_injective (c := c) hψ hr.ne'
  have hadd := column_add_vertical ψ c r
  set χ := column (ψ ∘ Canon.Skein.planePoint) c r
  -- the model in the column
  have hmodel : ∀ q ∈ modelBox, χ q ∈ Bundle.TotalSpace.proj '' β.support ↔ q ∈ M := by
    intro q hq
    constructor
    · rintro ⟨z, hz, e⟩
      rcases hβ.1.subset hz with hzK | ⟨q', hq', rfl⟩
      · exact absurd ⟨q, hq, e.symm⟩ (disjoint_left.1 hd ⟨z, hzK, rfl⟩)
      · exact hinj e ▸ hq'.1
    · exact fun h => ⟨_, hβ.1.symm.subset (.inr ⟨q, ⟨h, hq⟩, rfl⟩), rfl⟩
  apply Subset.antisymm
  · rintro _ ⟨⟨z, hz, s, hs, rfl⟩, p, hp, e⟩
    rcases hR z hz with ⟨⟨q, hq, rfl⟩, hv⟩ | h
    · have hs' : |s / r| ≤ ε / 128 := by
        rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm]
        exact hs
      obtain ⟨p', hp', e'⟩ := hP.symm.subset ⟨q, (hmodel q hq).1 hz, s / r, hs', rfl⟩
      have e2 : χ (thinCube ε p') = R (χ q) s := by
        rw [e', hadd, hv, mul_div_cancel₀ s hr.ne']
      obtain rfl := injective_thinCube hε hε' (hinj (e2.trans e.symm))
      exact ⟨p', ⟨hp', hp⟩, e⟩
    · exact absurd ⟨_, abs_thinCube_le hε hε' hp, e⟩ (h s hs)
  · rintro _ ⟨p, ⟨hpP, hp⟩, rfl⟩
    refine ⟨?_, p, hp, rfl⟩
    obtain ⟨q, hq, s, hs, e⟩ := hP.subset (mem_image_of_mem _ hpP)
    have h0 : q 0 = thinCube ε p 0 := by simp [e, Canon.Skein.vertical]
    have h1 : q 1 = thinCube ε p 1 := by simp [e, Canon.Skein.vertical]
    have hb : ∀ i, |q i| ≤ 3 / 4 := by
      intro i
      fin_cases i
      · exact h0 ▸ abs_thinCube_le hε hε' hp 0
      · exact h1 ▸ abs_thinCube_le hε hε' hp 1
      · exact (hM.1 q hq).trans (by norm_num)
    have hqb : q ∈ modelBox := fun i => (hb i).trans_lt (by norm_num)
    have hz := (hmodel q hqb).2 hq
    have hs' : |r * s| ≤ r * (ε / 128) := by
      rw [abs_mul, abs_of_pos hr]
      exact mul_le_mul_of_nonneg_left hs hr.le
    refine ⟨χ q, hz, r * s, hs', ?_⟩
    rcases hR _ hz with ⟨-, hv⟩ | h
    · rw [hv, comp_apply, e, hadd]
    · exact absurd ⟨q, hb, (hR0 _).symm⟩ (h 0 (by rw [abs_zero]; positivity))

/-- **The bands outside the ball of a column** are those of every other model. -/
theorem sweep_sdiff_ball_subset
    (hK : IsColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K)
    (hβ : AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E M ∅ β)
    (hβ' : AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E M' ∅ β')
    (hM : IsAxialOutside M) (hM' : IsAxialOutside M') (hε : 0 < ε)
    (hP : thinCube ε '' P = ribbonOver (ε / 128) M) (hP2 : ∀ p ∈ P, |p 2| ≤ 3)
    (hR0 : ∀ z, R z 0 = z)
    (hR : IsUpright (column (ψ ∘ Canon.Skein.planePoint) c r) R (r * (ε / 128))
      (Bundle.TotalSpace.proj '' β.support)) :
    sweep R (r * (ε / 128)) (Bundle.TotalSpace.proj '' β.support) \
        (column (ψ ∘ Canon.Skein.planePoint) c r ∘ thinCube ε) '' standardBall ⊆
      sweep R (r * (ε / 128)) (Bundle.TotalSpace.proj '' β'.support) := by
  obtain ⟨hr, -, -, hd⟩ := hK
  have hadd := column_add_vertical ψ c r
  set χ := column (ψ ∘ Canon.Skein.planePoint) c r
  rintro _ ⟨⟨_, ⟨z, hz, rfl⟩, s, hs, rfl⟩, hout⟩
  refine ⟨z.proj, ?_, s, hs, rfl⟩
  rcases hβ.1.subset hz with hzK | ⟨q, ⟨hq, hbox⟩, rfl⟩
  · exact ⟨z, hβ'.1.symm.subset (.inl hzK), rfl⟩
  · have hfar : 3 / 4 < |q 0| ∨ 3 / 4 < |q 1| := by
      by_contra hh
      rw [not_or, not_lt, not_lt] at hh
      have hb : ∀ i, |q i| ≤ 3 / 4 := by
        intro i
        fin_cases i
        exacts [hh.1, hh.2, (hM.1 q hq).trans (by norm_num)]
      have hs' : |s / r| ≤ ε / 128 := by
        rw [abs_div, abs_of_pos hr, div_le_iff₀ hr, mul_comm]
        exact hs
      obtain ⟨p, hp, e⟩ := hP.symm.subset ⟨q, hq, s / r, hs', rfl⟩
      refine hout ⟨p, fun i => ?_, ?_⟩
      · have h0 : p 0 / 4 = q 0 := by
          simpa [thinCube, Canon.Skein.vertical] using congrArg (fun v => v 0) e
        have h1 : p 1 / 4 = q 1 := by
          simpa [thinCube, Canon.Skein.vertical] using congrArg (fun v => v 1) e
        fin_cases i
        · have := hh.1
          rw [← h0, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at this
          show |p 0| ≤ 3
          linarith
        · have := hh.2
          rw [← h1, abs_div, abs_of_pos (show (0 : ℝ) < 4 by norm_num)] at this
          show |p 1| ≤ 3
          linarith
        · exact hP2 p hp
      · have ez : (χ q : F × ℝ) ∈ Bundle.TotalSpace.proj '' β.support := ⟨_, hz, rfl⟩
        rcases hR _ ez with ⟨-, hv⟩ | h
        · show χ (thinCube ε p) = R (χ q) s
          rw [e, hadd, hv, mul_div_cancel₀ s hr.ne']
        · exact absurd ⟨q, hb, (hR0 _).symm⟩ (h 0 (by rw [abs_zero]; positivity))
    exact ⟨_, hβ'.1.symm.subset (.inr ⟨q, ⟨(hM'.2 q hfar).2 ((hM.2 q hfar).1 hq), hbox⟩, rfl⟩), rfl⟩

/-- Strips which are vertical over a closed column are upright there at every small width. -/
theorem eventually_isUpright [T2Space F] (hψ : IsPlaneChartMap ψ) (hr : r ≠ 0)
    (β : Canon.Skein.StatedTangle F) {U : Set (F × ℝ)} (hU : IsOpen U)
    (hβ : ∀ p ∈ β.support, p.proj ∈ U)
    (hR : ContinuousOn (fun q : (F × ℝ) × ℝ => R q.1 q.2) (U ×ˢ univ)) (hR0 : ∀ z, R z 0 = z)
    (hW : ∀ z ∈ U, z ∈ column (ψ ∘ Canon.Skein.planePoint) c r '' OtherBridge.displacementBox →
      ∀ s, R z s = (z.1, z.2 + s)) :
    ∀ᶠ w in 𝓝[>] (0 : ℝ), IsUpright (column (ψ ∘ Canon.Skein.planePoint) c r) R w
      (Bundle.TotalSpace.proj '' β.support) := by
  have hemb := (isOpenEmbedding_columnChart (c := c) hψ hr).1
  set χ := column (ψ ∘ Canon.Skein.planePoint) c r
  have hopen : IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| < 7 / 8} := by
    simp only [ofPred_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_lt (by fun_prop) continuous_const
  have hclosed : IsClosed {p : EuclideanSpace ℝ (Fin 3) | ∀ i, |p i| ≤ 3 / 4} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hmid : IsClosed (χ '' {p | ∀ i, |p i| ≤ 3 / 4}) :=
    ((OtherBridge.isCompact_displacementBox.of_isClosed_subset hclosed fun p hp i =>
      (hp i).trans (by norm_num)).image hemb.continuous).isClosed
  have hcpt := β.isCompact_image.diff (hemb.isOpenMap _ hopen)
  have hfar := hcpt.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun s z => R z s ∉ χ '' {p | ∀ i, |p i| ≤ 3 / 4}) fun z hz => by
      have hzU : z ∈ U := by
        obtain ⟨p, hp, rfl⟩ := hz.1
        exact hβ p hp
      have hc : ContinuousAt (fun q : ℝ × (F × ℝ) => R q.2 q.1) (0, z) :=
        (hR.continuousAt ((hU.prod isOpen_univ).mem_nhds ⟨hzU, mem_univ (0 : ℝ)⟩)).comp
          (f := Prod.swap) continuous_swap.continuousAt
      refine hc.eventually (hmid.isOpen_compl.mem_nhds ?_)
      show R z 0 ∉ _
      rw [hR0]
      exact fun h => hz.2 (image_mono (fun p hp i => (hp i).trans_lt (by norm_num)) h)
  obtain ⟨ρ, hρ, h⟩ := Metric.eventually_nhds_iff.1 hfar
  filter_upwards [Ioo_mem_nhdsGT hρ] with w hw z hz
  by_cases hzV : z ∈ χ '' {p | ∀ i, |p i| < 7 / 8}
  · obtain ⟨q, hq, rfl⟩ := hzV
    obtain ⟨p, hp, e⟩ := id hz
    exact .inl ⟨⟨q, fun i => (hq i).trans (by norm_num), rfl⟩,
      hW _ (e ▸ hβ p hp) ⟨q, fun i => (hq i).le, rfl⟩⟩
  · exact .inr fun s hs => h (by rw [Real.dist_eq, sub_zero]; exact hs.trans_lt hw.2) z ⟨hz, hzV⟩

/-- **The crossing in the ball of a column** is made of lengthwise pieces of the bands. -/
theorem crossStrip_of_isWindows {ι : Fin 2 → Fin β.numLoops ⊕ Fin β.numArcs} {τ v : Fin 2 → ℝ}
    (h : IsWindows (column (ψ ∘ Canon.Skein.planePoint) c r ∘ cubeMap (1 / 4))
      (curvePoint β.loop β.arc) ι τ v)
    (hR : ∀ p ∈ β.support, p.proj ∈
      column (ψ ∘ Canon.Skein.planePoint) c r '' OtherBridge.displacementBox →
        ∀ s, R p.proj s = (p.proj.1, p.proj.2 + s))
    {cb : Fin β.numLoops → ℝ × ℝ → F × ℝ} {ab : Fin β.numArcs → ℝ × ℝ → F × ℝ}
    (hc : ∀ k t s, cb k (t, s) = R (β.loop k t).proj (r * (ε / 128) * s))
    (ha : ∀ k, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s, ab k (t, s) = R (β.arc k t).proj (r * (ε / 128) * s))
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {u : Fin 2}
    (hσ : ∀ X s : ℝ, |s| ≤ 1 → thinCube ε (σ (X, s)) =
      cubeMap (1 / 4) (crossStrip u (X, 0)) + (ε / 128 * s) • Canon.Skein.vertical) :
    IsCrossStrip cb (column (ψ ∘ Canon.Skein.planePoint) c r ∘ thinCube ε) σ ∨
      IsArcCrossStrip ab (column (ψ ∘ Canon.Skein.planePoint) c r ∘ thinCube ε) σ := by
  have hadd := column_add_vertical ψ c r
  set χ := column (ψ ∘ Canon.Skein.planePoint) c r
  have key : ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      R (curvePoint β.loop β.arc (ι u) (τ u + v u * X)) (r * (ε / 128) * (1 * s)) =
        (χ ∘ thinCube ε) (σ (X, s)) := by
    intro X hX s hs
    have hX' : |X| ≤ 39 / 10 := (abs_le.2 hX).trans (by norm_num)
    obtain ⟨p, hp, e⟩ := exists_proj_eq_curvePoint β (interior_subset (h.mem u X hX'))
    have e' := e.trans (h.core_eq u X hX')
    rw [← e, hR p hp ⟨_, cubeMap_crossStrip_mem_displacementBox u (abs_le.2 hX), e'.symm⟩, e',
      comp_apply, comp_apply, hσ X s (abs_le.2 hs), hadd]
    ring_nf
  cases hι : ι u with
  | inl k =>
    refine .inl ⟨k, τ u, v u, 1, h.v_ne u, abs_one, fun X hX s hs => ?_⟩
    rw [hc, ← key X hX s hs, hι]
    rfl
  | inr k =>
    refine .inr ⟨k, τ u, v u, 1, h.v_ne u, abs_one, fun X hX s hs => ?_⟩
    have ht := interior_subset (h.mem u X ((abs_le.2 hX).trans (by norm_num)))
    rw [hι] at ht
    refine ⟨ht.1, ht.2, ?_⟩
    rw [ha k _ ht, ← key X hX s hs, hι]
    rfl

variable [T2Space F]

/-- **A Kauffman triple of framed curves is represented by a skein triple** of bands. -/
theorem exists_isSkeinTriple (o : ManifoldOrientation (𝓡∂ 2) F)
    {α αA αB : Canon.Skein.StatedTangle F} (h : IsStatedKauffmanTriple o α αA αB) :
    ∃ T TA TB : StatedSurfaceTangle (𝓡∂ 2) F, Represents α T ∧ Represents αA TA ∧
      Represents αB TB ∧
      Skein.StatedTangle.IsSkeinTriple (Manifold.Orientation.ofOther o) T TA TB := by
  obtain ⟨ψ, c, r, K, E, hψo, hK, k0, kA, kB⟩ := h
  have hψ := hψo.isPlaneChartMap
  have hr := hK.1
  have hQ := isProfile_cube (k := 1 / 4) (by norm_num) (by norm_num)
  -- the crossing at constant speed and the smoothings of the standard crossing
  obtain ⟨β₀, i₀, a₀, ι, τ, v, hwin⟩ := exists_isWindows hψ hK k0
  rw [OtherBridge.smoothingModelA_eq, smoothingModel_eq_profileModel] at kA
  rw [OtherBridge.smoothingModelB_eq, smoothingModel_eq_profileModel] at kB
  obtain ⟨βA, iA, aA⟩ := exists_agreesInColumn_profile hψ hK (.inl rfl) isProfile_bendExcess hQ kA
  obtain ⟨βB, iB, aB⟩ := exists_agreesInColumn_profile hψ hK (.inr rfl) isProfile_bendExcess hQ kB
  have hx₀ := isAxialOutside_crossingModel
  have hxA := isAxialOutside_profileModel (κ := 1) (.inl rfl) (k := 1 / 4) (by norm_num)
    (by norm_num)
  have hxB := isAxialOutside_profileModel (κ := -1) (.inr rfl) (k := 1 / 4) (by norm_num)
    (by norm_num)
  let β : Fin 3 → Canon.Skein.StatedTangle F := ![β₀, βA, βB]
  let M : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) := ![crossingModel,
    profileModel 1 (cubeExcess (1 / 4)) (cubePlane (1 / 4)),
    profileModel (-1) (cubeExcess (1 / 4)) (cubePlane (1 / 4))]
  let P : Fin 3 → Set (EuclideanSpace ℝ (Fin 3)) :=
    ![ribbonCrossing, ribbonASmoothing, ribbonBSmoothing]
  have hag : ∀ k, AgreesInColumn (ψ ∘ Canon.Skein.planePoint) modelBox c r K E (M k) ∅ (β k) := by
    intro k
    fin_cases k
    exacts [a₀, aA, aB]
  have hax : ∀ k, IsAxialOutside (M k) := by
    intro k
    fin_cases k
    exacts [hx₀, hxA, hxB]
  have hP2 : ∀ k, ∀ p ∈ P k, |p 2| ≤ 3 := by
    intro k p hp
    fin_cases k
    · have h0 := Real.smoothTransition.nonneg (1 - p 0 * p 0)
      have h1 := Real.smoothTransition.le_one (1 - p 0 * p 0)
      have h2 := Real.smoothTransition.nonneg (1 - p 1 * p 1)
      have h3 := Real.smoothTransition.le_one (1 - p 1 * p 1)
      rcases hp with ⟨-, hp⟩ | ⟨-, hp⟩ <;> rw [abs_le] at hp ⊢ <;> constructor <;> linarith
    all_goals exact hp.1.trans (by norm_num)
  have hP : ∀ ε : ℝ, 0 < ε → ∀ k, thinCube ε '' P k = ribbonOver (ε / 128) (M k) := by
    intro ε hε k
    fin_cases k
    exacts [thinCube_image_ribbonCrossing hε, thinCube_image_ribbonASmoothing hε,
      thinCube_image_ribbonBSmoothing hε]
  -- common strips
  have hemb := (isOpenEmbedding_columnChart (c := c) hψ hr.ne').1
  have hadd := column_add_vertical ψ c r
  set χ := column (ψ ∘ Canon.Skein.planePoint) c r with hχ
  have hinj := hemb.injective
  have hpt : ∀ k, ∀ p ∈ (β k).support, p ∈ K ∨ ∃ q ∈ modelBox, p = columnPoint ψ c r q := by
    intro k p hp
    rcases (hag k).1.subset hp with h | ⟨q, hq, rfl⟩
    exacts [.inl h, .inr ⟨q, hq.2, rfl⟩]
  have hKd : ∀ p ∈ K, ∀ q ∈ modelBox, p.proj ≠ χ q := fun p hp q hq e =>
    disjoint_left.1 hK.2.2.2 ⟨p, hp, rfl⟩ ⟨q, hq, e.symm⟩
  obtain ⟨U, R, hU, hs, hR, hR0, hRW, hev⟩ := exists_commonBands o β
    (W := χ '' OtherBridge.displacementBox)
    (OtherBridge.isCompact_displacementBox.image hemb.continuous).isClosed
    (fun k p hp hpW => by
      obtain ⟨q, hq, e⟩ := hpW
      rcases hpt k p hp with h | ⟨q', -, rfl⟩
      · exact absurd e.symm (hKd p h q (OtherBridge.displacementBox_subset hq))
      · exact ⟨r, hr, rfl⟩)
    (fun k p hp l q hq e => by
      rcases hpt k p hp with h | ⟨p', hp', rfl⟩ <;> rcases hpt l q hq with h' | ⟨q', hq', rfl⟩
      · rw [(β k).eq_of_mem_support hp ((hag k).1.symm.subset (.inl h')) e]
      · exact absurd e (hKd p h q' hq')
      · exact absurd e.symm (hKd q h' p' hp')
      · rfl)
  have hup := eventually_all.2 fun k => eventually_isUpright hψ hr.ne' (β k) hU (hs k) hR hR0 hRW
  obtain ⟨w, ⟨hw, hwup⟩, hw0⟩ := ((hev.and hup).and
    (Ioc_mem_nhdsGT (show 0 < r / 128 by positivity))).exists
  obtain ⟨ε, hε, hε', rfl⟩ : ∃ ε, 0 < ε ∧ ε ≤ 1 ∧ w = r * (ε / 128) := by
    refine ⟨128 * w / r, by have := hw0.1; positivity, ?_, by field_simp⟩
    rw [div_le_one hr]
    linarith [hw0.2]
  choose cb ab hp hbands hc ha using hw
  have hset : ∀ k, bandSystemSet (cb k) (ab k) =
      sweep R (r * (ε / 128)) (Bundle.TotalSpace.proj '' (β k).support) := fun k =>
    bandSystemSet_eq_sweep hw0.1 (hc k) (ha k)
  have hends : ∀ k l, (bandEnds (ab k) fun j b => (β k).state (j, b)) =
      bandEnds (ab l) fun j b => (β l).state (j, b) := fun k l => funext fun x => by
    rw [bandEnds_eq_sweep hw0.1 (ha k), bandEnds_eq_sweep hw0.1 (ha l), (hag k).2, (hag l).2]
  have hin : ∀ k, bandSystemSet (cb k) (ab k) ∩ (χ ∘ thinCube ε) '' standardBall =
      (χ ∘ thinCube ε) '' (P k ∩ standardBall) := fun k =>
    (hset k).symm ▸ sweep_inter_ball hψ hK (hag k) (hax k) hε hε' (hP ε hε k) hR0 (hwup k)
  have hsub : ∀ k l, bandSystemSet (cb k) (ab k) \ (χ ∘ thinCube ε) '' standardBall ⊆
      bandSystemSet (cb l) (ab l) \ (χ ∘ thinCube ε) '' standardBall := fun k l x hx =>
    ⟨(hset l).symm ▸ sweep_sdiff_ball_subset hK (hag k) (hag l) (hax k) (hax l) hε (hP ε hε k)
      (hP2 k) hR0 (hwup k) ((hset k) ▸ hx), hx.2⟩
  have hout : ∀ k l, bandSystemSet (cb k) (ab k) \ (χ ∘ thinCube ε) '' standardBall =
      bandSystemSet (cb l) (ab l) \ (χ ∘ thinCube ε) '' standardBall := fun k l =>
    (hsub k l).antisymm (hsub l k)
  refine ⟨_, _, _, ⟨β₀, _, i₀, hbands 0, .refl _⟩, ⟨βA, _, iA, hbands 1, .refl _⟩,
    ⟨βB, _, iB, hbands 2, .refl _⟩, χ ∘ thinCube ε, isOrientedBall_thinCube o hψo hr hε hε',
    ⟨_, _, cb 0, ab 0, hp 0, rfl, ?_, ?_⟩, hin 0, hin 1, hin 2, hout 0 1, hout 0 2, hends 0 1,
    hends 0 2⟩
  · refine crossStrip_of_isWindows hwin (fun p hp => hRW _ (hs 0 p hp)) (hc 0) (ha 0) (u := 0)
      fun X s hs => ?_
    rw [thinCube_overRibbon X s hs, crossStrip_zero, cubeMap_over]
    ext i
    fin_cases i <;> simp [Canon.Skein.vertical] <;> ring_nf
  · refine crossStrip_of_isWindows hwin (fun p hp => hRW _ (hs 0 p hp)) (hc 0) (ha 0) (u := 1)
      fun X s hs => ?_
    rw [thinCube_underRibbon X s hs, crossStrip_one, cubeMap_under]
    ext i
    fin_cases i <;> simp [Canon.Skein.vertical] <;> ring_nf

end Published2.Links.StatedTangle
