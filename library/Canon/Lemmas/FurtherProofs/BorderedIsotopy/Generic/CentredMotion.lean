/-
Values of one model of twisted curves compared with translates seen in another.
-/
import Canon.Lemmas.BorderedFloer.Strips.Generic.CentredMotion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Gluing.ModelMotion
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.ModelFibre
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Source.Matching

/-!
# Values of nearby families against translates of a twisted curve

Let families in a model pass near families whose maps lie on translates of an embedded curve, at
a distance of less order than the time, and let values at a moving point over the strip be values
of the first.  Then these are the values of the translates up to less than the time.

## Main results

* `BorderedFloer.Isotopy.CurveModel.isLittleO_values_of_translates`: **the comparison**.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric Asymptotics HeegaardFloer FloerAnalysis StripCover BorderedRiemannSurface

noncomputable section

set_option maxSynthPendingDepth 3

namespace BorderedFloer.Isotopy

open BorderedFloer.Strips

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}

namespace CurveModel

open BorderedFloer.Strips.CurveModel

open Linear

variable {X : Type} [TopologicalSpace X] [cs : ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X] {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  (M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hp : 2 < p) (hp' : p ≠ ⊤) {δ δ' : ℝ} (hδ : M.IsChangeRadius δ) (hδ' : 0 ≤ δ') (hlt : δ' < δ)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ δ')

include hp hp' hδ hδ' hlt hη₀

/-- **The comparison.**  Values at a moving point over the strip that are values of families
nearer than the time to families on translates of an embedded curve are, up to less than the
time, those of the translates. -/
theorem isLittleO_values_of_translates {Y : Type} [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace 2) Y] {Js : H.StructureFamily} {x y : H.Generator}
    {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))} {Qm Qp F : Set Y} {f : Y → H.Surface}
    {g : Y → ℂ} (hJs : (Js : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface) ∈ H.structuresSplitOver V)
    (h : H.IsCurve Js x y ρs Qm Qp F f g) {c : StripChart g}
    (hc : Disjoint c.source (Qm ∪ Qp)) (hcv : EqOn c.toFun g c.source) {r : Y} (hr : r ∈ c.source)
    (hrb : r ∉ (𝓡∂ 2).boundary Y) {ψ : OpenPartialHomeomorph H.Surface ℂ}
    (hψ : ψ ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ H.Surface) (hψr : f r ∈ ψ.source) {τ : ℝ → ℝ}
    (hτ : Tendsto τ (𝓝 0) (𝓝 0)) {d : ℝ → ℂ} (hd : Tendsto d (𝓝 0) (𝓝 (g r)))
    {a : ℝ → H.Surface} (ha : Tendsto a (𝓝 0) (𝓝 (f r))) {b₀ : M.data.Parameter}
    (hb₀ : let w := M.data.deform b₀
      ∃ C : ChartedSpace (EuclideanHalfSpace 2) X,
        BorderedRiemannSurface.IsAdapted C (cy := cs) w ∧ @IsStripMap X _ C w Pm Pp)
    (hEb : E ⊆ (𝓡∂ 2).boundary X)
    {z z' : ℝ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p)}
    (hz : Tendsto z (𝓝 0) (𝓝 (b₀, η₀)))
    (hrate : (fun s => z s - z' s) =o[𝓝 0] fun s : ℝ => s)
    (hhit : ∀ᶠ s in 𝓝 0, ∃ q, completion (M.data.deform (z s).1) Pm Pp q = toDisc (d s) ∧
      M.curve (z s).2 q = a s)
    (hback : ∀ᶠ s in 𝓝 0, ∀ q ∉ Pm ∪ Pp, (M.data.deform (z' s).1 q).re ∈ Icc (0 : ℝ) 1 →
      ∃ o ∉ Qm ∪ Qp, g o = M.data.deform (z' s).1 q + τ s * Complex.I ∧
        f o = M.curve (z' s).2 q) :
    (fun s => ψ (a s) - ψ (f (c.invFun (d s + τ s * Complex.I)))) =o[𝓝 0] fun s : ℝ => s := by
  classical
  have hs := isSimpleCurve_of_isCurve h
  have := h.source.1
  have := h.source.2
  have : T2Space H.Surface := RiemannSurface.toT2Space
  have hgs := hs.isStripMap
  have hrQ : r ∉ Qm ∪ Qp := disjoint_left.1 hc hr
  have hrF : r ∉ F := fun hE => hrb (h.punctures.2.1 (.inr hE))
  have hre : (g r).re ∈ Ioo (0 : ℝ) 1 := by
    rw [← hcv hr]
    exact not_not.1 fun h' => hrb ((c.mem_boundary_iff r hr).2 h')
  obtain ⟨Cd, hCd⟩ := M.data.exists_norm_deform_sub_le
  obtain ⟨hstrip, hcont₀⟩ : (∀ q ∉ Pm ∪ Pp, (M.data.deform b₀ q).re ∈ Icc (0 : ℝ) 1) ∧
      ContinuousOn (M.data.deform b₀) (Pm ∪ Pp)ᶜ := by
    obtain ⟨C, -, hC⟩ := hb₀
    exact ⟨@IsStripMap.strip X _ C _ _ _ hC, @IsStripMap.continuousOn X _ C _ _ _ hC⟩
  let dz := fun s => ‖z s - z' s‖
  have hz' : Tendsto z' (𝓝 0) (𝓝 (b₀, η₀)) := by
    have h0 : Tendsto (fun s => z s - z' s) (𝓝 0) (𝓝 0) :=
      hrate.trans_tendsto (tendsto_id : Tendsto (fun s : ℝ => s) (𝓝 0) (𝓝 0))
    simpa using hz.sub h0
  -- the reading of the curve is Lipschitz
  let G := fun w : ℂ => ψ (f (c.invFun w))
  have hGr : c.invFun (g r) = r := by rw [← hcv hr]; exact c.left_inv' hr
  obtain ⟨Kg, tg, htg, hKg⟩ : ∃ K : NNReal, ∃ t ∈ 𝓝 (g r), LipschitzOnWith K G t := by
    have hsm := contDiffAt_reading hJs hs hc hr hrb hψ hψr
    rw [hcv hr] at hsm
    exact (hsm.of_le (m := 1) (by simp)).exists_lipschitzOnWith
  -- near a point of the source the bound holds
  suffices hmain : ∃ C : ℝ, ∀ᶠ s in 𝓝 0, ∀ q ∈ (univ : Set X),
      completion (M.data.deform (z s).1) Pm Pp q = toDisc (d s) → M.curve (z s).2 q = a s →
        ‖ψ (a s) - G (d s + τ s * Complex.I)‖ ≤ C * dz s by
    obtain ⟨C, hC⟩ := hmain
    refine (IsBigO.of_bound C ?_).trans_isLittleO hrate.norm_left
    filter_upwards [hC, hhit] with s hs' ⟨q, hq, hqa⟩
    rw [norm_norm]
    exact hs' q (mem_univ q) hq hqa
  refine isCompact_univ.induction_on (p := fun S => ∃ C : ℝ, ∀ᶠ s in 𝓝 0, ∀ q ∈ S,
      completion (M.data.deform (z s).1) Pm Pp q = toDisc (d s) → M.curve (z s).2 q = a s →
        ‖ψ (a s) - G (d s + τ s * Complex.I)‖ ≤ C * dz s) ⟨0, by simp⟩
    (fun S T hST hT => hT.imp fun C hC => hC.mono fun s hs q hq => hs q (hST hq))
    (fun S T ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', ?_⟩) fun q₀ _ => ?_
  · filter_upwards [hC, hC'] with s h1 h2 q hq e1 e2
    rcases hq with hq | hq
    · exact (h1 q hq e1 e2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
    · exact (h2 q hq e1 e2).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
  suffices hloc : ∃ C : ℝ, ∀ᶠ t : ℝ × X in 𝓝 0 ×ˢ 𝓝 q₀,
      completion (M.data.deform (z t.1).1) Pm Pp t.2 = toDisc (d t.1) →
        M.curve (z t.1).2 t.2 = a t.1 → ‖ψ (a t.1) - G (d t.1 + τ t.1 * Complex.I)‖ ≤ C * dz t.1 by
    obtain ⟨C, hC⟩ := hloc
    obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hC
    exact ⟨{q | pb q}, mem_nhdsWithin_of_mem_nhds hpb, C, hpa.mono fun s hs' q hq => hab hs' hq⟩
  have hz1 : Tendsto (fun t : ℝ × X => ((z t.1).1, t.2)) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (b₀, q₀)) :=
    (((continuous_fst.tendsto _).comp hz).comp tendsto_fst).prodMk_nhds tendsto_snd
  have hcomp := (M.data.tendsto_completion_deform_at hv
    hstrip q₀).comp hz1
  have hdisc : Tendsto (fun t : ℝ × X => toDisc (d t.1)) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (toDisc (g r))) := by
    refine ((ContinuousAt.tendsto ?_).comp hd).comp tendsto_fst
    refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (Ioo_subset_Icc_self hre)) <;> fun_prop
  by_cases hcand : completion (M.data.deform b₀) Pm Pp q₀ = toDisc (g r)
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [(hcomp.prodMk_nhds hdisc).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hcand)] with t ht e1
    exact absurd e1 ht
  -- candidates are inside
  have hq₀P : q₀ ∉ Pm ∪ Pp := by
    rintro (h' | h')
    · rw [IsStripMap.completion_of_mem_bot h'] at hcand
      exact (toDisc_ne (Ioo_subset_Icc_self hre)).1 hcand.symm
    · rw [completion, if_neg (disjoint_right.1 hv.disjoint h'), if_pos h'] at hcand
      exact (toDisc_ne (Ioo_subset_Icc_self hre)).2 hcand.symm
  rw [IsStripMap.completion_of_notMem hq₀P] at hcand
  have hq₀v : M.data.deform b₀ q₀ = g r :=
    toDisc_inj (hstrip _ hq₀P) (Ioo_subset_Icc_self hre) hcand
  have hqb : q₀ ∉ (𝓡∂ 2).boundary X := fun hb => by
    have h1 := M.data.deform_of_mem_boundary b₀ hb
    rw [hq₀v] at h1
    have h2 := hv.boundary q₀ hb hq₀P
    rw [← re_heightShift M.data.bump b₀.2 (v q₀), ← h1] at h2
    rcases h2 with h2 | h2 <;> simp [h2] at hre
  obtain ⟨hcont, hlip⟩ := M.exists_lipschitz_curve hv hbd hp hp' hδ hδ' hlt hη₀ hqb
    fun hE => hqb (hEb hE)
  have hz2 : ∀ y : ℝ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p),
      Tendsto y (𝓝 0) (𝓝 (b₀, η₀)) →
      Tendsto (fun t : ℝ × X => ((y t.1).2, t.2)) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (η₀, q₀)) := fun y hy =>
    (((continuous_snd.tendsto _).comp hy).comp tendsto_fst).prodMk_nhds tendsto_snd
  by_cases hval : M.curve η₀ q₀ = f r
  swap
  · refine ⟨0, ?_⟩
    filter_upwards [((hcont.tendsto.comp (hz2 z hz)).prodMk_nhds (ha.comp tendsto_fst)).eventually
      ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hval)] with t ht _ e2
    exact absurd e2 ht
  obtain ⟨Cl, hCl⟩ := hlip ψ hψ (by rw [hval]; exact hψr)
  -- the deformed projections tend to the height of the point
  have hdef : ∀ y : ℝ → M.data.Parameter × (Fin M.cover.size → TR.StripSections 1 p),
      Tendsto y (𝓝 0) (𝓝 (b₀, η₀)) →
      Tendsto (fun t : ℝ × X => M.data.deform (y t.1).1 t.2) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) := by
    intro y hy
    have h1 : ContinuousAt (M.data.deform b₀) q₀ :=
      hcont₀.continuousAt
        (hv.finite.isClosed.isOpen_compl.mem_nhds hq₀P)
    have h2 : Tendsto (fun t : ℝ × X => M.data.deform (y t.1).1 t.2 - M.data.deform b₀ t.2)
        (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 0) := by
      refine squeeze_zero_norm (fun t => hCd _ _ _) ?_
      simpa [Function.comp_def] using ((((continuous_fst.tendsto _).comp hy).sub_const
        b₀).norm.const_mul Cd).comp tendsto_fst
    simpa [hq₀v] using h2.add (h1.tendsto.comp tendsto_snd)
  -- the companion point
  let π := fun o => (completion g Qm Qp o, f o)
  have hπ : IsClosed (π '' c.sourceᶜ) :=
    (c.open_source.isClosed_compl.isCompact.image
      (hgs.continuous_completion.prodMk hs.continuous.1)).isClosed
  have hnot : (toDisc (g r), f r) ∉ π '' c.sourceᶜ := by
    rintro ⟨o, ho, he⟩
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 he
    exact ho (eq_of_completion_eq h h2.symm (show completion g Qm Qp r = completion g Qm Qp o by
      rw [IsStripMap.completion_of_notMem hrQ]; exact h1.symm) hrF ▸ hr)
  let ζ := fun t : ℝ × X => M.data.deform (z' t.1).1 t.2 + τ t.1 * Complex.I
  have hshift : ∀ {w : ℝ × X → ℂ}, Tendsto w (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) →
      Tendsto (fun t => w t + τ t.1 * Complex.I) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) := fun hw => by
    simpa using hw.add ((((Complex.continuous_ofReal.tendsto 0).comp hτ).comp
      tendsto_fst).mul_const Complex.I)
  have hζ : Tendsto ζ (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) := hshift (hdef z' hz')
  have hfar : ∀ᶠ t in 𝓝 0 ×ˢ 𝓝 q₀,
      (toDisc (ζ t), M.curve (z' t.1).2 t.2) ∈ (π '' c.sourceᶜ)ᶜ := by
    refine (Tendsto.prodMk_nhds ?_ ?_).eventually (hπ.isOpen_compl.mem_nhds hnot)
    · refine (ContinuousAt.tendsto ?_).comp hζ
      refine ContinuousAt.div ?_ ?_ (exp_add_I_ne_zero (Ioo_subset_Icc_self hre)) <;> fun_prop
    · exact hval ▸ hcont.tendsto.comp (hz2 z' hz')
  have hd1 : Tendsto (fun t : ℝ × X => d t.1 + τ t.1 * Complex.I) (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) :=
    hshift (hd.comp tendsto_fst)
  have hin : ∀ {w : ℝ × X → ℂ}, Tendsto w (𝓝 0 ×ˢ 𝓝 q₀) (𝓝 (g r)) →
      ∀ᶠ t in 𝓝 0 ×ˢ 𝓝 q₀, (w t).re ∈ Icc (0 : ℝ) 1 := fun hw =>
    hw.eventually (mem_of_superset (((isOpen_Ioo (a := (0 : ℝ)) (b := 1)).preimage
      Complex.continuous_re).mem_nhds hre) fun w hw =>
        show w.re ∈ Icc (0 : ℝ) 1 from Ioo_subset_Icc_self hw)
  have hpair : Tendsto (fun t : ℝ × X => (((z t.1).2, (z' t.1).2), t.2)) (𝓝 0 ×ˢ 𝓝 q₀)
      (𝓝 ((η₀, η₀), q₀)) :=
    (((((continuous_snd.tendsto _).comp hz).prodMk_nhds
      ((continuous_snd.tendsto _).comp hz')).comp tendsto_fst)).prodMk_nhds tendsto_snd
  refine ⟨|Cl| + Kg * |Cd|, ?_⟩
  filter_upwards [hpair.eventually hCl, hfar, hin (hdef z hz), hin (hdef z' hz'),
    hin (hd.comp tendsto_fst), hd1.eventually htg, hζ.eventually htg, tendsto_fst.eventually hback,
    tendsto_snd.eventually (hv.finite.isClosed.isOpen_compl.mem_nhds hq₀P)]
    with t hl hf hi hi' hid hg1 hg2 hb hP e1 e2
  rw [IsStripMap.completion_of_notMem hP] at e1
  have hdt : M.data.deform (z t.1).1 t.2 = d t.1 := toDisc_inj hi hid e1
  obtain ⟨o, ho, hgo, hfo⟩ := hb t.2 hP hi'
  have hoc : o ∈ c.source := by
    by_contra hoc
    refine hf ⟨o, hoc, ?_⟩
    simp only [π, ζ, IsStripMap.completion_of_notMem ho, hgo, hfo]
  have hGo : G (ζ t) = ψ (M.curve (z' t.1).2 t.2) := by
    show ψ (f (c.invFun _)) = _
    rw [show ζ t = c.toFun o by rw [hcv hoc, hgo], c.left_inv' hoc, hfo]
  have hn : ‖(z t.1).2 - (z' t.1).2‖ ≤ dz t.1 := norm_snd_le (z t.1 - z' t.1)
  have hn' : ‖(z t.1).1 - (z' t.1).1‖ ≤ dz t.1 := norm_fst_le (z t.1 - z' t.1)
  rw [← e2]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (ψ (M.curve (z' t.1).2 t.2)) _).trans ?_
  rw [add_mul]
  refine add_le_add (hl.trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hn (abs_nonneg _)))) ?_
  rw [← hGo, mul_assoc]
  refine (lipschitzOnWith_iff_norm_sub_le.1 hKg hg2 hg1).trans
    (mul_le_mul_of_nonneg_left ?_ Kg.coe_nonneg)
  rw [show ζ t - (d t.1 + τ t.1 * Complex.I) =
    M.data.deform (z' t.1).1 t.2 - M.data.deform (z t.1).1 t.2 by simp only [ζ, ← hdt]; ring,
    norm_sub_rev]
  exact (hCd _ _ _).trans ((mul_le_mul_of_nonneg_right (le_abs_self _) (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left hn' (abs_nonneg _)))

end CurveModel

end BorderedFloer.Isotopy
