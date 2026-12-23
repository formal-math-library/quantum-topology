/-
Zeros through a collision tending to the merged twisted curve are perturbations of it.
-/
import Canon.Lemmas.BorderedFloer.Strips.East.EndModelsPerturbation
import Canon.Lemmas.FurtherProofs.BorderedIsotopy.East.EndModelsEquation

/-!
# Perturbations of a twisted curve through a collision

Zeros of the equations with offsets that tend to no offset and to the family of the merged twisted
curve give a perturbation of that curve, whose punctures at east infinity are the split ones.

## Main results

* `BorderedFloer.Isotopy.East.LevelSplit.isPerturbationFamily_splitCurve`: the maps of families.
* `BorderedFloer.Isotopy.East.LevelSplit.exists_isPerturbation`: converging zeros.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Filter Metric HeegaardFloer StripCover FloerAnalysis BorderedRiemannSurface

noncomputable section

namespace BorderedFloer.Isotopy.East.LevelSplit

open Strips Strips.East Linear

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : TwistedDiagram Z}
  {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {V : Set H.Surface} {J : P → EndomorphismPath 𝓘(ℝ, ℂ) H.Surface} {U₀ : Set P} {p₀ : P}
  {u : X → H.Surface} {v : X → ℂ} {Pm Pp E : Set X} {ι κ : Type} [Fintype ι] [Fintype κ]
  {M : CurveModel H V J U₀ p₀ u v Pm Pp E ι κ} {t₀ : ℝ} (S : LevelSplit M t₀)
  [BorderedRiemannSurface X] [CompactSpace X] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hv : IsStripMap v Pm Pp)
  (hbd : ∀ q ∈ (𝓡∂ 2).boundary X \ (Pm ∪ Pp ∪ E),
    ((v q).re = 1 ∧ u q ∈ H.alphaSet) ∨ ((v q).re = 0 ∧ u q ∈ H.betaSet))
  (hV : V ∈ 𝓝 H.puncture) (hE : E ⊆ (𝓡∂ 2).boundary X) (hfin : E.Finite) (hp : 2 < p)
  (hp' : p ≠ ⊤) {r d : ℝ} (hr : M.IsChangeRadius r) (hd : d < r)
  {η₀ : Fin M.cover.size → TR.StripSections 1 p}
  (hη₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ d)
  (hu : M.curve η₀ = u)
include hbd hV hE hfin hp hp' hr hd hη₀ hu

/-- **The maps of families.**  With small offsets on rays of arcs families tending to that of the
curve give maps with the split punctures and the boundary conditions that tend to the curve. -/
theorem isPerturbationFamily_splitCurve {c : ℕ → P} {b : ℕ → M.data.Parameter}
    {δ : ℕ → Fin 2 → ℝ} {η : ℕ → Fin M.cover.size → TR.StripSections 1 p} (hc : ∀ n, c n ∈ U₀)
    (hJ : Tendsto (fun n => J (c n)) atTop (𝓝 (J p₀))) (hb : Tendsto b atTop (𝓝 0))
    (hδ : Tendsto δ atTop (𝓝 0)) (hη : Tendsto η atTop (𝓝 η₀))
    (hn : ∀ n, S.IsSmallOffset (δ n) ∧ S.IsRayOffset (δ n) ∧
      ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p (η n) i) x‖ ≤ d) :
    IsPerturbationFamily H.1 M.data V (J p₀) u Pm Pp (fun n => S.splitEast (δ n))
      (fun n => J (c n)) b (fun n => S.splitCurve (δ n) (η n)) := by
  have hdr := hd.trans_le hr.le_radius
  have : T2Space X := BorderedRiemannSurface.toT2Space
  have hL := M.isFrame hbd hv
  have hM := fun n => M.curve_facts hv hbd hp' hr hd (hn n).2.2
  have hpatch : ∀ {η' : Fin M.cover.size → TR.StripSections 1 p},
      (∀ i x, ‖CR.rep (combine (M.cover.reading hv hL) p η' i) x‖ ≤ d) →
      ∀ q ∈ S.level, ∀ z ∈ S.disc q,
        ‖M.cover.patch (M.cover.frameChange M.centre) η' (S.chart q) z‖ < M.radius := by
    intro η' h q hq z hz
    rw [← M.patch_eq_rep hv hp' hL η' hz.1 (subset_tsupport _
      (show M.cover.psi (S.chart q) z ≠ 0 from (S.psi_ne_zero_iff hq hz _).2 rfl))]
    exact (h _ _).trans_lt hdr
  have hdiscP : ∀ q z, z ∈ S.disc q → z ∉ Pm ∪ Pp := fun q z hz =>
    disjoint_left.1 (M.cover.disjoint_source _) hz.1
  exact
  { split := ⟨hV, M.split p₀ M.isOpen_params.2.1, fun n => M.split _ (hc n)⟩
    tendsto_structure := hJ
    tendsto_param := hb
    tendsto := fun z => by
      have hcon := Strips.East.LevelSplit.continuousAt_splitCurve
        (S.eventually_isSmallOffset hfin).self_of_nhds hp hp' hL
        (M.continuousAt_curve hv hbd hp hp' hr hd hη₀ z) hfin fun q hq hz => hpatch hη₀ q hq z hz
      have h0 : S.splitCurve 0 η₀ z = u z := (S.splitCurve_zero η₀ z).trans (congrFun hu z)
      rw [← h0]
      exact hcon.tendsto.comp (f := fun a : ℕ × X => (δ a.1, η a.1, a.2))
        ((hδ.comp tendsto_fst).prodMk_nhds ((hη.comp tendsto_fst).prodMk_nhds tendsto_snd))
    continuous := fun n => continuous_iff_continuousAt.2 fun z =>
      (Strips.East.LevelSplit.continuousAt_splitCurve (hn n).1 hp hp' hL
        (M.continuousAt_curve hv hbd hp hp' hr hd (hn n).2.2 z) hfin fun q hq hz =>
          hpatch (hn n).2.2 q hq z hz).comp (f := fun a : X => (δ n, η n, a)) (x := z)
        (by fun_prop : Continuous fun a : X => (δ n, η n, a)).continuousAt
    eq_of_puncture := fun n z hz => by
      show S.splitCurve (δ n) (η n) z = u z
      rw [S.splitCurve_of_notMem _ _ fun q _ hzq => hdiscP q z hzq hz]
      exact M.curve_of_puncture _ hz
    eq_puncture_iff := fun n z => Strips.East.LevelSplit.splitCurve_eq_puncture_iff (hn n).1
      (fun z _ => (hM n).1 z) (hpatch (hn n).2.2) z
    subset_boundary := fun n => S.splitEast_subset_boundary
      ((hn n).1.1.trans (by linarith [S.innerRadius_spec.1, S.innerRadius_spec.2.2])) hE
    boundary := fun n z hz => by
      obtain ⟨hzb, hzn⟩ := hz
      by_cases hdisc : ∃ q ∈ S.level, z ∈ S.disc q
      · obtain ⟨q, hq, hzq⟩ := hdisc
        exact .inl (S.splitCurve_mem_alphaSet hv hbd hp' (hn n).1 (hn n).2.1 hq hzq
          hzb (fun h => hzn (.inr h)) (hpatch (hn n).2.2 q hq z hzq))
      · push Not at hdisc
        rw [S.splitCurve_of_notMem (δ n) (η n) hdisc]
        refine (hM n).2 z ⟨hzb, ?_⟩
        rintro (h | h)
        · exact hzn (.inl h)
        · exact hzn (.inr (.inl ⟨h, fun hl => hdisc z hl (S.mem_disc_self hl)⟩)) }

/-- **Converging zeros are perturbations.**  Late zeros with offsets on rays of arcs, tending to
no offset and to a family of the merged curve, form a perturbation of it. -/
theorem exists_isPerturbation (δ : ℕ → Fin 2 → ℝ)
    (z : ℕ → (P × M.data.Parameter) × (Fin M.cover.size → TR.StripSections 1 p))
    (hδ : Tendsto δ atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 (M.base, η₀)))
    (hJ : Tendsto (fun n => J (z n).1.1) atTop (𝓝 (J p₀)))
    (hray : ∀ n, S.IsRayOffset (δ n)) (hzero : ∀ n, S.SolvesEquations hv hbd (δ n) (z n)) :
        ∃ N, IsPerturbation H M.data V (J p₀) u Pm Pp (fun n => S.splitEast (δ (n + N)))
          (fun n => J (z (n + N)).1.1) (fun n => (z (n + N)).1.2)
          (fun n => S.splitCurve (δ (n + N)) (z (n + N)).2) := by
  obtain ⟨d', hd', hdr'⟩ := exists_between (max_lt hd hr.pos)
  have hlim : Tendsto (fun n => (z n).2) atTop (𝓝 η₀) := (continuous_snd.tendsto _).comp hz
  have hb : Tendsto (fun n => (z n).1.2) atTop (𝓝 0) :=
    ((continuous_snd.comp continuous_fst).tendsto _).comp hz
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (((hlim.eventually (M.eventually_rep_le hv hbd hp hp' (le_max_right d 0) hd'
        fun i x => (hη₀ i x).trans (le_max_left d 0))).and
          (hδ.eventually (S.eventually_isSmallOffset hfin))).and
      ((((continuous_fst.tendsto _).comp hz).eventually
          (M.isOpen_domain.1.mem_nhds M.isOpen_domain.2)).and
        (hb.eventually (M.data.eventually_regular.and
          (M.data.eventually_re_deform_mem_Ioo hv)))))
  replace hN := fun n => hN (n + N) (Nat.le_add_left N n)
  have h₀ : ∀ i x, ‖CR.rep (combine (M.cover.reading hv (M.isFrame hbd hv)) p η₀ i) x‖ ≤ d' :=
    fun i x => ((hη₀ i x).trans (le_max_left d 0)).trans hd'.le
  have hshift : Tendsto (fun n => n + N) atTop atTop := tendsto_add_atTop_nat N
  exact ⟨N, {
    toIsPerturbationFamily := S.isPerturbationFamily_splitCurve hv hbd hV hE hfin hp hp' hr hdr'
      h₀ hu (fun n => (hN n).2.1.1) (hJ.comp hshift) (hb.comp hshift) (hδ.comp hshift)
      (hlim.comp hshift) fun n => ⟨(hN n).1.2, hray _, (hN n).1.1⟩
    solvesAt := fun n => S.solvesAt_splitCurve hv hbd hp hp' (hN n).2.1 (hN n).2.2.2 (hN n).1.1
      (hzero _) hE hfin hr hdr' (hN n).1.2 (hN n).2.2.1 }⟩

end BorderedFloer.Isotopy.East.LevelSplit
