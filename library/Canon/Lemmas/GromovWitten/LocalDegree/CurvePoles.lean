/-
Principal parts of functions with poles at the marks.
-/
import Canon.Lemmas.GromovWitten.BranchMap.FrameCoordinates
import Canon.Lemmas.GromovWitten.LocalDegree.PoleExpansion
import Canon.Lemmas.GromovWitten.LocalDegree.PrincipalParts
import Canon.Lemmas.GromovWitten.LocalDegree.SimpleCover

/-!
# Principal parts of functions with poles at the marks

A function with poles at the marks has principal parts there in given coordinates.  On a model curve
their coefficients are integrals over circles in the discs of the marks.

## Main results

* `GromovWitten.HasMarkPoles.exists_isPolarFunction`,
  `GromovWitten.IsSimpleCover.exists_isPolarFunction`.
* `GromovWitten.IsPolarFunction.contourCoefficient_eq`.
-/

open Set Filter Topology Metric Function
open StableMappingClass.Moduli StableMappingClass.Recon
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section Surface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {n k : ℕ}
  {m : Fin n → X} {μ : Fin n → ℕ} {f f' : X → ℂ} {c : Fin k → X}

/-- The values at the marks do not matter. -/
theorem IsSimpleCover.congr [T1Space X] (h : IsSimpleCover m μ f c)
    (he : ∀ x, (∀ i, m i ≠ x) → f' x = f x) : IsSimpleCover m μ f' c := by
  have hn : ∀ x, ∀ᶠ y in 𝓝[≠] x, f' y = f y := fun x => by
    have hfin : (range m \ {x}).Finite := (finite_range m).sdiff
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hy'
    exact he y fun i hi => hy' ⟨⟨i, hi⟩, hy⟩
  have hn' : ∀ x, (∀ i, m i ≠ x) → f' =ᶠ[𝓝 x] f := fun x hx =>
    eventuallyEq_nhds_of_eventuallyEq_nhdsNE (hn x) (he x hx)
  have hord : ∀ x (a : ℂ), RiemannSurface.order (fun y => f' y - a) x =
      RiemannSurface.order (fun y => f y - a) x := fun x a => by
    refine meromorphicOrderAt_congr ?_
    filter_upwards [(tendsto_chartAt_symm_punctured x).eventually (hn x)] with w hw
    simp only [comp_apply, hw]
  refine ⟨h.pos, h.injective, fun x hx => (h.mdifferentiableAt x hx).congr_of_eventuallyEq
    (hn' x hx), fun i => ?_, fun j => ?_, fun x hx hx' => ?_⟩
  · have := hord (m i) 0
    simp only [sub_zero] at this
    exact this.trans (h.order_mark i)
  · rw [hord, he _ fun i => h.mark_ne i j]
    exact h.order_crit j
  · rw [hord, he _ hx]
    exact h.order_eq_one x hx hx'

end Surface

variable {g n k : ℕ} {C : StableNodalCurve g n} {μ : Fin n → ℕ}

/-- **Principal parts of functions with poles at the marks**, in given coordinates there.  The
values at the poles are changed. -/
theorem HasMarkPoles.exists_isPolarFunction {f : C.carrier → ℂ} {u : Fin n → ℂ}
    (h : HasMarkPoles C μ u f) {z : Fin n → C.carrier → ℂ}
    (hz : ∀ i, ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) y)
    (h0 : ∀ i, z i (C.mark i) = 0) (h1 : ∀ i, curveDeriv (z i) (C.mark i) 1 ≠ 0) :
    ∃ (p : ∀ i, Fin (μ i) → ℂ) (f' : C.carrier → ℂ), (∀ i, u i = 0 → p i = 0) ∧
      (∀ y, (∀ i, u i ≠ 0 → C.mark i ≠ y) → f' y = f y) ∧
        IsPolarFunction C (principalParts p z) f' := by
  classical
  have key : ∀ i, ∃ (p : ℕ → ℂ) (H : C.carrier → ℂ), (u i = 0 → p = 0 ∧ H = f) ∧
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) H (C.mark i) ∧ ∀ᶠ y in 𝓝[≠] (C.mark i),
        f y = (∑ k ∈ Finset.range (μ i), p k * (z i y ^ (k + 1))⁻¹) + H y := fun i => by
    by_cases hi : u i = 0
    · exact ⟨0, f, fun _ => ⟨rfl, rfl⟩, h.mdifferentiableAt _ fun j hj he =>
        hj (C.injective_mark he ▸ hi), Eventually.of_forall fun y => by simp⟩
    set φ := chartAt ℂ (C.mark i)
    set x := φ (C.mark i)
    have hx : φ.symm x = C.mark i := φ.left_inv (mem_chart_source ℂ (C.mark i))
    have hne : meromorphicOrderAt (f ∘ φ.symm) x = ((-(μ i : ℤ) : ℤ) : WithTop ℤ) :=
      h.order_mark i hi
    have hm : MeromorphicAt (f ∘ φ.symm) x := meromorphicAt_of_meromorphicOrderAt_ne_zero (by
      rw [hne]
      have := h.pos i
      exact_mod_cast (by omega : -(μ i : ℤ) ≠ 0))
    obtain ⟨G, hG, -, hGe⟩ := (meromorphicOrderAt_eq_int_iff hm).1 hne
    have hT : AnalyticAt ℂ (z i ∘ φ.symm) x := analyticAt_chart (mem_chart_source ℂ _) (hz i)
    have hT1 : deriv (z i ∘ φ.symm) x ≠ 0 := by
      rw [← curveDeriv_eq_deriv (hz i).self_of_nhds]
      exact h1 i
    obtain ⟨p, H, hH, hp⟩ := exists_eq_sum_inv_pow hT (by rw [comp_apply, hx, h0]) hT1 (μ i) hG
      (φ := f ∘ φ.symm) (hGe.mono fun ζ hζ => by
        rw [hζ, smul_eq_mul, zpow_neg, zpow_natCast, div_eq_inv_mul])
    refine ⟨p, H ∘ φ, fun h' => absurd h' hi,
      (mdifferentiableAt_iff_differentiableAt.2 hH.differentiableAt).comp _
        (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) (mem_chart_source ℂ _)), ?_⟩
    have hφ : Tendsto φ (𝓝[≠] (C.mark i)) (𝓝[≠] x) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(φ.continuousAt (mem_chart_source ℂ _)).tendsto.mono_left
        nhdsWithin_le_nhds, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (φ.open_source.mem_nhds (mem_chart_source ℂ (C.mark i)))] with y hy hys he
      exact hy (φ.injOn hys (mem_chart_source ℂ _) he)
    filter_upwards [hφ.eventually hp, mem_nhdsWithin_of_mem_nhds
      (φ.open_source.mem_nhds (mem_chart_source ℂ (C.mark i)))] with y hy hys
    simpa only [comp_apply, φ.left_inv hys] using hy
  choose p H hu hH hp using key
  set f' : C.carrier → ℂ := fun y => if h : ∃ i, C.mark i = y then H h.choose y else f y
  have hon : ∀ i, f' (C.mark i) = H i (C.mark i) := fun i => by
    have hex : ∃ j, C.mark j = C.mark i := ⟨i, rfl⟩
    have : hex.choose = i := C.injective_mark hex.choose_spec
    simp only [f']
    rw [dif_pos hex, this]
  have hoff : ∀ y, (∀ i, u i ≠ 0 → C.mark i ≠ y) → f' y = f y := fun y hy => by
    by_cases hex : ∃ i, C.mark i = y
    · obtain ⟨i, rfl⟩ := hex
      rw [hon, (hu i (by_contra fun hi => hy i hi rfl)).2]
    · exact dif_neg hex
  have hoff' : ∀ y ∉ range C.mark, f' y = f y := fun y hy => hoff y fun i _ hi => hy ⟨i, hi⟩
  refine ⟨fun i j => p i j, f', fun i hi => funext fun j => by simp [(hu i hi).1], hoff,
    fun y hy => ?_, fun k => ?_, fun i => ?_⟩
  · refine (h.mdifferentiableAt y fun i _ => hy i).congr_of_eventuallyEq ?_
    filter_upwards [(finite_range C.mark).isClosed.isOpen_compl.mem_nhds
      (show y ∉ range C.mark from fun ⟨i, hi⟩ => hy i hi)] with v hv
    exact hoff' v hv
  · rw [hoff' _ fun ⟨i, hi⟩ => C.mark_ne_branch i (k, false) (by simpa using hi),
      hoff' _ fun ⟨i, hi⟩ => C.mark_ne_branch i (k, true) (by simpa using hi), h.node_eq]
  · refine (hH i).congr_of_eventuallyEq (eventuallyEq_nhds_of_eventuallyEq_nhdsNE ?_ ?_)
    · have hfin : (range C.mark \ {C.mark i}).Finite := (finite_range _).sdiff
      filter_upwards [hp i, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        (hfin.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)] with y hy hyi hy'
      rw [hoff' y fun hj => hy' ⟨hj, hyi⟩, hy, principalParts, Finset.sum_range,
        add_sub_cancel_left]
    · rw [hon, principalParts, Finset.sum_eq_zero fun j _ => by simp [h0], sub_zero]

/-- **Principal parts of simple covers** of the sphere by smooth curves, in given coordinates at the
marks.  The values at the marks are changed. -/
theorem IsSimpleCover.exists_isPolarFunction {f : C.carrier → ℂ} {c : Fin k → C.carrier}
    (h : IsSimpleCover C.mark μ f c) (hC : C.nodes = 0) {z : Fin n → C.carrier → ℂ}
    (hz : ∀ i, ∀ᶠ y in 𝓝 (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) y)
    (h0 : ∀ i, z i (C.mark i) = 0) (h1 : ∀ i, curveDeriv (z i) (C.mark i) 1 ≠ 0) :
    ∃ (p : ∀ i, Fin (μ i) → ℂ) (f' : C.carrier → ℂ), (∀ y, (∀ i, C.mark i ≠ y) → f' y = f y) ∧
      IsPolarFunction C (principalParts p z) f' := by
  have : IsEmpty (Fin C.nodes) := by rw [hC]; infer_instance
  have hf : HasMarkPoles C μ 1 f :=
    ⟨h.pos, fun x hx => h.mdifferentiableAt x fun i => hx i one_ne_zero, fun i _ => h.order_mark i,
      isEmptyElim⟩
  obtain ⟨p, f', -, hf', hp⟩ := hf.exists_isPolarFunction hz h0 h1
  exact ⟨p, f', fun y hy => hf' y fun i _ => hy i, hp⟩

variable {F : CoverDiscs C} {w : Param F.crit C.nodes n} {hw : ‖w‖ < 1 / 8}
  {hN : ∃ f P r, F.Normalises f P r}

/-- The points of the disc of a mark in the coordinate with the mark in its middle. -/
theorem norm_mark_add_lt_two (hw : ‖w‖ < 1 / 8) (i : Fin n) {s : ℂ} (hs : ‖s‖ < 15 / 8) :
    ‖w.2.2 i + s‖ < 2 := by
  linarith [norm_add_le (w.2.2 i) s, Param.norm_mark_lt hw i]

/-- They are not marks. -/
theorem markPoint_ne_discPoint (hw : ‖w‖ < 1 / 8) (i j : Fin n) {s : ℂ} (hs : ‖s‖ < 15 / 8)
    (h0 : s ≠ 0) : F.markPoint w hw j ≠ discPoint F w hw i (w.2.2 i + s) := fun h => by
  rw [← discPoint_mark hw] at h
  obtain ⟨rfl, he⟩ := discPoint_injective hw
    ((Param.norm_mark_lt hw j).le.trans (by norm_num)) (norm_mark_add_lt_two hw i hs).le h
  exact h0 (by simpa using he.symm)

/-- They depend holomorphically on the coordinate. -/
theorem mdifferentiableAt_discPoint_add (hw : ‖w‖ < 1 / 8) (i : Fin n) {s : ℂ} (hs : ‖s‖ < 15 / 8) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun s => discPoint F w hw i (w.2.2 i + s)) s :=
  (mdifferentiableAt_discPoint hw (norm_mark_add_lt_two hw i hs)).comp s
    (mdifferentiableAt_iff_differentiableAt.2 (by fun_prop))

/-- Functions with poles at the marks are holomorphic on the disc of a mark off the mark. -/
theorem IsPolarFunction.differentiableOn_disc {R : Fin n → F.Carrier w hw → ℂ}
    {f : F.Carrier w hw → ℂ} (h : IsPolarFunction (F.curve w hN hw) R f) (i : Fin n) :
    DifferentiableOn ℂ (fun s => f (discPoint F w hw i (w.2.2 i + s)))
      (closedBall 0 (7 / 4) \ {0}) :=
  fun s hs => by
    have hs' : ‖s‖ < 15 / 8 := (mem_closedBall_zero_iff.1 hs.1).trans_lt (by norm_num)
    exact (mdifferentiableAt_iff_differentiableAt.1 ((h.mdifferentiableAt _ fun j =>
      markPoint_ne_discPoint hw i j hs' hs.2).comp s
        (mdifferentiableAt_discPoint_add hw i hs'))).differentiableWithinAt

/-- **The coefficients of the principal parts on a model curve are integrals.** -/
theorem IsPolarFunction.contourCoefficient_eq {p : ∀ i, Fin (μ i) → ℂ}
    {z : Fin n → F.Carrier w hw → ℂ} {f : F.Carrier w hw → ℂ}
    (h : IsPolarFunction (F.curve w hN hw) (principalParts p z) f)
    (hz : ∀ i, ∀ᶠ P in 𝓝 (F.markPoint w hw i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (z i) P)
    (h0 : ∀ i, z i (F.markPoint w hw i) = 0)
    (h1 : ∀ i, curveDeriv (z i) (F.markPoint w hw i) 1 ≠ 0) {m : ℕ}
    (hm : ∀ i, μ i ≤ m) (i : Fin n) (j : Fin (μ i)) :
    contourCoefficient (m + 1) (fun j => iteratedDeriv j
      (fun ζ => z i (discPoint F w hw i ζ)) (w.2.2 i) / j.factorial)
        (fun s => f (discPoint F w hw i (w.2.2 i + s))) j = p i j := by
  have hcongr : ∀ {R R' : Fin n → F.Carrier w hw → ℂ}, R = R' →
      IsPolarFunction (F.curve w hN hw) R f → IsPolarFunction (F.curve w hN hw) R' f := by
    rintro R _ rfl h
    exact h
  have h1' := fun i => deriv_comp_discPoint_ne_zero hw (hz i).self_of_nhds (h1 i)
  have h2 := ((hcongr (funext (principalParts_eq_polarPart p z)) h).taylorCoord hz h0 h1'
    fun i => (natDegree_sum_le (p i)).trans (hm i)).sub i
  refine GromovWitten.contourCoefficient_eq m.succ_pos (by simpa using h1' i)
    (h.differentiableOn_disc i) ?_ j
  have h3 : (F.curve w hN hw).mark i = discPoint F w hw i (w.2.2 i + 0) := by
    rw [add_zero]
    exact (discPoint_mark hw).symm
  have h4 := MDifferentiableAt.comp (f := fun s => discPoint F w hw i (w.2.2 i + s)) (0 : ℂ)
    (h3 ▸ h2) (mdifferentiableAt_discPoint_add hw i (by norm_num))
  refine (mdifferentiableAt_iff_differentiableAt.1 h4).congr_of_eventuallyEq ?_
  filter_upwards [ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 15 / 8)] with s hs
  have h5 : ∀ c : ℕ → ℂ, GromovWitten.taylorCoord (m + 1) c (w.2.2 i) (w.2.2 i + s) =
      GromovWitten.taylorCoord (m + 1) c 0 s := fun c => by simp [GromovWitten.taylorCoord]
  change _ = f (discPoint F w hw i (w.2.2 i + s)) - polarPart _ 1 (GromovWitten.taylorCoord _ _ _)
    (markCoord F w hw i (discPoint F w hw i (w.2.2 i + s)))
  rw [markCoord_discPoint hw (norm_mark_add_lt_two hw i (mem_ball_zero_iff.1 hs)).le]
  simp [polarPart, h5, Polynomial.eval_finsetSum]

end GromovWitten
