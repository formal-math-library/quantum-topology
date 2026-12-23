/-
Late twisted maps through a collision separate the points.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsSeparation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.Nonlinear.PerturbedEast

/-!
# Late twisted maps through a collision are separated

Late maps with offsets in order near a twisted curve of a collision separate the points near two
punctures of one height, and meet no arc twice at one height near a puncture: in the discs of the
level nothing is twisted.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.separates`: the points are separated.
* `BorderedFloer.Isotopy.East.LevelSplit.arcs`: no arc is met twice.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis SectorPuncture
open StableMappingClass.Moduli
open BorderedFloer.Strips BorderedFloer.Strips.East BorderedFloer.Strips.East.LevelSplit

noncomputable section

namespace BorderedFloer.Isotopy.East

namespace LevelSplit

open Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  [BorderedRiemannSurface X] [CompactSpace X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : Strips.CurveModel H.1 V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ}
  {S : Strips.East.LevelSplit M t₀} {p : ℝ≥0∞} [Fact (1 ≤ p)] (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hfin : E.Finite) (hp : 2 < p) (hp' : p ≠ ⊤)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ < M.radius)
  {δ : ℕ → Fin 2 → ℝ} {η : ℕ → Fin M.cover.size → TR.StripSections 1 p}
  (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 η₀))

variable {ρ σ : Finset (Fin (4 * k) × Fin (4 * k))} {pt md tp : X → Fin (4 * k)}
  (hS : S.IsSplitAlong ρ σ pt md tp) (hord : ∀ n, δ n 0 < δ n 1)
  {P₀ : EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {Pn : ℕ → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface}
  {b : ℕ → M.data.Parameter}
  (hU : IsPerturbationFamily H.1 M.data V P₀ u Pm Pp (fun n => S.splitEast (δ n)) Pn b
    (fun n => S.splitCurve (δ n) (η n)))
  {x y : H.Generator} {ρs : List (Finset (Fin (4 * k) × Fin (4 * k)))}
  (hR : IsEmbeddedReference H M.data x y ρs Pm Pp E u)

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- Two late sheets of the level separate the points. -/
theorem separates_level {q q' : X} (hq : q ∈ S.level) (hq' : q' ∈ S.level) (hne : q ≠ q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ≠ S.splitCurve (δ a.1) (η a.1) a.2.2 := by
  have hπ := Real.pi_pos
  obtain ⟨ha, hb₁, hb₀⟩ := hS.angles q hq
  obtain ⟨ha', hb₁', hb₀'⟩ := hS.angles q' hq'
  set d : Fin 2 → ℝ := fun j => S.exps q j - S.exps q' j
  have hA1 : S.angle q - S.angle q' + π * d 1 = H.angle (md q) - H.angle (md q') := by
    simp only [d, mul_sub]; linarith
  have hA0 : S.angle q - S.angle q' + π * (d 0 + d 1) = H.angle (pt q) - H.angle (pt q') := by
    simp only [d, mul_add, mul_sub]; linarith
  have hdiff : ∀ {f : X → Fin (4 * k)}, InjOn (Z.matching ∘ f) S.level →
      H.angle (f q) - H.angle (f q') ≠ 0 ∧ |H.angle (f q) - H.angle (f q')| < 2 * π := fun {f} hf
        => by
    obtain ⟨h1, h2⟩ := H.angle_spec.2 (f q)
    obtain ⟨h3, h4⟩ := H.angle_spec.2 (f q')
    exact ⟨sub_ne_zero.2 fun e => hne (hf hq hq' (congrArg Z.matching (H.angle_spec.1.injective
      e))),
      abs_lt.2 ⟨by linarith, by linarith⟩⟩
  obtain ⟨c, hc, R, hR', hapart⟩ := exp_sum_log_ne_one (A := S.angle q - S.angle q') (d := d)
    (by rw [ha, ha']; exact hdiff hS.apart.2.2) (hA1 ▸ hdiff hS.apart.2.1)
    (hA0 ▸ hdiff hS.apart.1)
    (fun ⟨h1, h2, h3⟩ => by
      rw [hA1] at h2; rw [hA0] at h3; rw [ha, ha'] at h1
      exact hS.uncrossed q hq q' hq' ⟨H.angle_spec.1.lt_iff_gt.1 (by linarith),
        H.angle_spec.1.lt_iff_gt.1 (by linarith), H.angle_spec.1.lt_iff_gt.1 (by linarith)⟩)
    (fun ⟨h1, h2, h3⟩ => by
      rw [hA1] at h2; rw [hA0] at h3; rw [ha, ha'] at h1
      exact hS.uncrossed q' hq' q hq ⟨H.angle_spec.1.lt_iff_gt.1 (by linarith),
        H.angle_spec.1.lt_iff_gt.1 (by linarith), H.angle_spec.1.lt_iff_gt.1 (by linarith)⟩)
    ((eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq).choose +
      (eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq').choose)
  have h₁ := (eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq).choose_spec (c / 2)
    (half_pos hc) R hR'
  have h₂ := (eventually_splitCurve_exp hv hbd hfin hp hp' hη₀ hδ hη hq').choose_spec (c / 2)
    (half_pos hc) R hR'
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  filter_upwards [hfst.eventually h₁, hsnd.eventually h₂,
    eventually_eq_of_deform_eq hU.tendsto_param (hR.punctures.2.1 (.inr hq.1))
      (hR.punctures.2.1 (.inr hq'.1)),
    tendsto_fst.eventually (hδ.eventually (ball_mem_nhds (0 : Fin 2 → ℝ) hR'))]
    with a ⟨_, hei, heR, hve, hWK, hWc, hform⟩ ⟨_, _, _, hve', hWK', hWc', hform'⟩ hveq
      hδR hz hz' hd heq
  set e := S.coord q a.2.1
  set W := S.remainder (η a.1) q a.2.1
  set W' := S.remainder (η a.1) q' a.2.2
  rw [← eastPoint_injective t₀ (hve.symm.trans ((hveq hd).trans hve'))] at hform'
  obtain ⟨hne₁, hf⟩ := hform hz
  obtain ⟨hne₂, hf'⟩ := hform' hz'
  refine hapart (δ a.1) e (W - W') (hord _)
    (fun j => (norm_le_pi_norm (δ a.1) j).trans_lt (mem_ball_zero_iff.1 hδR)) hei heR
    (fun j hj => ?_) ((norm_sub_le _ _).trans (add_le_add hWK hWK'))
    (by
      rw [Complex.sub_im]
      exact (abs_sub _ _).trans_lt (by linarith)) ?_
  · by_cases h : S.exps q j = 0
    · exact hne₂ j fun h' => hj (by simp [d, h, h'])
    · exact hne₁ j h
  have h := congrArg H.endChart heq
  rw [hf, hf'] at h
  have h' := congrArg (fun z => z / Complex.exp ((S.angle q' : ℂ) * Complex.I +
    ∑ j, (S.exps q' j : ℂ) * upperLog (e - δ a.1 j) + W')) h
  simp only [div_self (Complex.exp_ne_zero _), ← Complex.exp_sub] at h'
  rw [← h']
  congr 1
  simp only [Fin.sum_univ_two, d]
  push_cast
  ring

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- Near a puncture of the level no late sheet meets an arc that another meets at that height. -/
theorem arcs_level (i : Fin (2 * k)) {q q' : X} (hq : q ∈ S.level) (hq' : q' ∉ Pm ∪ Pp)
    (hne : q ≠ q') (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → (v a.2.1).re = 1 →
      M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ∈ range (H.arc i) →
          S.splitCurve (δ a.1) (η a.1) a.2.2 ∉ range (H.arc i) := by
  have hfst : Tendsto (fun a : ℕ × X × X => (a.1, a.2.1)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q) :=
    tendsto_fst.prodMk ((continuous_fst.tendsto' (q, q') q rfl).comp tendsto_snd)
  have hsnd : Tendsto (fun a : ℕ × X × X => (a.1, a.2.2)) (atTop ×ˢ 𝓝 (q, q'))
      (atTop ×ˢ 𝓝 q') :=
    tendsto_fst.prodMk ((continuous_snd.tendsto' (q, q') q' rfl).comp tendsto_snd)
  have hb : ∀ {r : X}, (v r).re = 1 → r ∈ (𝓡∂ 2).boundary X := fun {r} h => by
    by_contra hr
    exact (hR.isStripMap.re_mem_Ioo hr).2.ne h
  have hq'b : q' ∈ (𝓡∂ 2).boundary X := hb (by rw [← hvv, hq.2]; simp)
  have hveq := eventually_eq_of_deform_eq (M := M) hU.tendsto_param
    (hR.punctures.2.1 (.inr hq.1)) hq'b
  have hsmall := eventually_small hv hbd hfin hp hp' hη₀ hδ hη hq
  by_cases hq'E : q' ∈ E
  · have hq'l : q' ∈ S.level := ⟨hq'E, hvv ▸ hq.2⟩
    filter_upwards [hfst.eventually hsmall,
      hsnd.eventually (eventually_small hv hbd hfin hp hp' hη₀ hδ hη hq'l), hveq]
      with a ⟨hz, hsm, hw⟩ ⟨hz', _, hw'⟩ hveq hzE hzE' hre hd hi hi'
    have e1 := arc_of_mem_disc hv hbd hp' hS hord hsm hq hz (hb hre) hzE hw hi
    have e2 := arc_of_mem_disc hv hbd hp' hS hord hsm hq'l hz'
      (hb (by rw [← hveq hd]; exact hre)) hzE' hw' hi'
    simp only [← hveq hd] at e2
    have e := e1.symm.trans e2
    split_ifs at e
    exacts [hne (hS.apart.1 hq hq'l e), hne (hS.apart.2.1 hq hq'l e),
      hne (hS.apart.2.2 hq hq'l e)]
  have hu : u q' ≠ H.puncture := fun h => hq'E ((hR.eq_puncture_iff q').1 h)
  have hP : ∀ᶠ r in 𝓝 q', r ∉ Pm ∪ Pp :=
    hR.isStripMap.finite.isClosed.isOpen_compl.mem_nhds hq'
  have hclosed : ∀ᶠ r in 𝓝 q', u r ∈ range (H.arc i) → u q' ∈ range (H.arc i) := by
    by_cases h : u q' ∈ range (H.arc i)
    · exact .of_forall fun _ _ => h
    · filter_upwards [hR.continuous.continuousAt.preimage_mem_nhds
        ((isCompact_range (H.arc_spec.1 i).1.continuous).isClosed.isOpen_compl.mem_nhds h)]
        with r hr h' using absurd h' hr
  filter_upwards [hfst.eventually hsmall, hsnd.eventually (hR.eventually_label hU hu),
    tendsto_snd.eventually ((hP.and hclosed).prod_inr_nhds q), hveq]
    with a ⟨hz, hsm, hw⟩ hlab ⟨hP', hcl⟩ hveq hzE _ hre hd hi hi'
  have hre' : (v a.2.2).re = 1 := hveq hd ▸ hre
  have hiu := hcl (((hlab (hb hre') hP' hre').2.2.2 i).1 hi')
  obtain ⟨n₀, n₁, n₂⟩ := hS.free q' (fun h => h.elim hq' hq'E) (hvv ▸ hq.2) i hiu q hq
  have e := arc_of_mem_disc hv hbd hp' hS hord hsm hq hz (hb hre) hzE hw hi
  simp only at e
  split_ifs at e
  exacts [n₀ e, n₁ e, n₂ e]

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- **The points are separated**, if off the level the maps are exponentially near the curve. -/
theorem separates (hexp : IsExpNear H.1 (E \ S.level) u fun n => S.splitCurve (δ n) (η n))
    {q q' : X} (hq : q ∈ E) (hq' : q' ∈ E) (hne : q ≠ q') (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ≠ S.splitCurve (δ a.1) (η a.1) a.2.2 := by
  by_cases hl : q ∈ S.level
  · exact separates_level hv hbd hfin hp hp' hη₀ hδ hη hS hord hU hR hl ⟨hq', hvv ▸ hl.2⟩ hne
  have hl' : q' ∉ S.level := fun h => hl ⟨hq, hvv.symm ▸ h.2⟩
  have hfar : ∀ {r}, r ∈ E → r ∉ S.level → ∀ᶠ z in 𝓝 r, ∀ n, z ∈ E → z ∈ S.splitEast (δ n) := by
    intro r hr hrl
    filter_upwards [((hfin.subset (sdiff_subset : E \ {r} ⊆ E)).isClosed.isOpen_compl).mem_nhds
      fun h => h.2 rfl] with z hz n hzE
    refine .inl ⟨hzE, fun h => hrl ?_⟩
    by_cases e : z = r
    · exact e ▸ h
    · exact absurd ⟨hzE, e⟩ hz
  filter_upwards [hR.separates_of_isExpNear hU hexp hq hq' ⟨hq, hl⟩ ⟨hq', hl'⟩ hne hvv,
    tendsto_snd.eventually (((hfar hq hl).prod_inl_nhds q').and ((hfar hq' hl').prod_inr_nhds q))]
    with a ha hf h1 h2 hd
  exact ha (fun h => h1 (hf.1 a.1 h)) (fun h => h2 (hf.2 a.1 h)) hd

include hfin hp hp' hη₀ hδ hη hS hord hU hR in
/-- **No arc is met twice**, if off the level the maps are exponentially near the curve. -/
theorem arcs (hexp : IsExpNear H.1 (E \ S.level) u fun n => S.splitCurve (δ n) (η n))
    (i : Fin (2 * k)) {q q' : X} (hq : q ∈ E) (hq' : q' ∉ Pm ∪ Pp) (hne : q ≠ q')
    (hvv : v q = v q') :
    ∀ᶠ a : ℕ × X × X in atTop ×ˢ 𝓝 (q, q'), a.2.1 ∉ S.splitEast (δ a.1) →
      a.2.2 ∉ S.splitEast (δ a.1) → (v a.2.1).re = 1 →
      M.data.deform (b a.1) a.2.1 = M.data.deform (b a.1) a.2.2 →
        S.splitCurve (δ a.1) (η a.1) a.2.1 ∈ range (H.arc i) →
          S.splitCurve (δ a.1) (η a.1) a.2.2 ∉ range (H.arc i) := by
  by_cases hl : q ∈ S.level
  · exact arcs_level hv hbd hfin hp hp' hη₀ hδ hη hS hord hU hR i hl hq' hne hvv
  have hl' : q' ∉ S.level := fun h => hl ⟨hq, hvv.symm ▸ h.2⟩
  have hnear : ∀ {r}, r ∉ S.level → ∀ᶠ z in 𝓝 r, ∀ n, z ∈ E → z ∈ S.splitEast (δ n) := by
    intro r hrl
    filter_upwards [((hfin.subset fun z (hz : z ∈ S.level) => hz.1).isClosed.isOpen_compl).mem_nhds
      hrl] with z hz n hzE using .inl ⟨hzE, hz⟩
  filter_upwards [hR.arcs_of_isExpNear hU hexp i hq hq' ⟨hq, hl⟩ (fun h => ⟨h, hl'⟩) hne,
    tendsto_snd.eventually (((hnear hl).prod_inl_nhds q').and ((hnear hl').prod_inr_nhds q))]
    with a ha hf h1 h2 hre hd
  exact ha (fun h => h1 (hf.1 a.1 h)) (fun h => h2 (hf.2 a.1 h)) hre hd

end LevelSplit

end BorderedFloer.Isotopy.East
