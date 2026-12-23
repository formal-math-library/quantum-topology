/-
The pairing of polar parts at the marks of a stable curve with regular differentials.
-/
import Canon.Geometry.Manifold.RiemannSurface.RegularForms
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.PolarDimension
import Canon.Lemmas.TopologicalRecursion.ResidueCalculus

/-!
# Polar parts and regular differentials

For functions `R i` meromorphic at the marks of a stable curve and a regular differential `θ` we
add the residues of `R i θ` at the marks.  For a function on the normalisation with these polar
parts the residue theorem gives the sum as one over the nodes, of the residue of `θ` times the
difference of the two values of the function.

## Main definitions

* `GromovWitten.residueAt`: the residue at a point of a form given by coefficients in the charts.
* `GromovWitten.polarPairing`: the sum over the marks.

## Main results

* `GromovWitten.sum_residueAt_eq_zero`: the residue theorem.
* `GromovWitten.polarPairing_add_sum_node`: the pairing as a sum over the nodes.
-/

open Set Filter Topology RiemannSurface TopologicalRecursion StableMappingClass.Moduli
open scoped Manifold ContDiff

noncomputable section

namespace GromovWitten

section

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]

/-- The residue at `x` of a form given by its coefficients in the charts. -/
def residueAt (θ : atlas ℂ X → ℂ → ℂ) (x : X) : ℂ :=
  residue (θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x)

/-- **The residue theorem** for a meromorphic form. -/
theorem sum_residueAt_eq_zero [RiemannSurface X] [CompactSpace X] (P : Finset X)
    {θ : atlas ℂ X → ℂ → ℂ}
    (hθ : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∉ P → AnalyticAt ℂ (θ e) z)
    (hθt : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source, e'.1.symm z ∉ P →
      θ e' z = θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z)
    (hm : ∀ x ∈ P, _root_.MeromorphicAt (θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩) (chartAt ℂ x x)) :
    ∑ x ∈ P, residueAt θ x = 0 := by
  have h' : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ x ∈ P,
      (∮ z in C(chartAt ℂ x x, r), θ ⟨chartAt ℂ x, chart_mem_atlas ℂ x⟩ z) =
        2 * Real.pi * Complex.I * residueAt θ x :=
    (Finset.eventually_all P).2 fun x hx =>
      (hasCircleResidue_residue (hm x hx)).mono fun r hr => hr.2
  obtain ⟨r, hr, hr'⟩ := ((sum_circleIntegral_eq_zero P hθ hθt).and h').exists
  rw [Finset.sum_congr rfl hr', ← Finset.mul_sum] at hr
  exact (mul_eq_zero.1 hr).resolve_left Complex.two_pi_I_ne_zero

end

/-- A function holomorphic next to a point whose product with the coordinate has a limit has at
most a simple pole there. -/
theorem exists_eq_div_of_tendsto {θ : ℂ → ℂ} {c r : ℂ}
    (hd : ∀ᶠ z in 𝓝[≠] c, DifferentiableAt ℂ θ z)
    (h : Tendsto (fun z => (z - c) * θ z) (𝓝[≠] c) (𝓝 r)) :
    ∃ G : ℂ → ℂ, AnalyticAt ℂ G c ∧ G c = r ∧ θ =ᶠ[𝓝[≠] c] fun z => G z / (z - c) := by
  classical
  set G := Function.update (fun z => (z - c) * θ z) c r
  have he : G =ᶠ[𝓝[≠] c] fun z => (z - c) * θ z :=
    eventually_mem_nhdsWithin.mono fun z hz => Function.update_of_ne hz _ _
  have hGc : G c = r := Function.update_self ..
  refine ⟨G, Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_, hGc, ?_⟩
  · filter_upwards [eventually_eventually_nhdsWithin.2 he, hd, self_mem_nhdsWithin]
      with z hz hz' (hzc : z ≠ c)
    rw [(isOpen_compl_singleton (x := c)).nhdsWithin_eq hzc] at hz
    exact DifferentiableAt.congr_of_eventuallyEq (by fun_prop) hz
  · rw [continuousAt_iff_punctured_nhds, hGc]
    exact h.congr' (he.mono fun _ h => h.symm)
  · filter_upwards [he, self_mem_nhdsWithin] with z hz (hzc : z ≠ c)
    rw [hz, mul_div_cancel_left₀ _ (sub_ne_zero.2 hzc)]

variable {g n : ℕ} {C : StableNodalCurve g n} {R : Fin n → C.carrier → ℂ}

/-- The marks and the branches of the nodes. -/
private def special (C : StableNodalCurve g n) :
    Fin n ⊕ (Fin C.nodes ⊕ Fin C.nodes) → C.carrier :=
  Sum.elim C.mark (Sum.elim (fun k => (C.node k).1) fun k => (C.node k).2)

private theorem injective_special (C : StableNodalCurve g n) : Function.Injective (special C) := by
  have hb : ∀ k l : Fin C.nodes, ∀ a b : Bool, (if a then (C.node k).2 else (C.node k).1) =
      (if b then (C.node l).2 else (C.node l).1) → k = l ∧ a = b := fun k l a b h =>
    Prod.mk.inj (C.injective_branch (a₁ := (k, a)) (a₂ := (l, b)) h)
  refine C.injective_mark.sumElim (Function.Injective.sumElim (fun k l h => ?_) (fun k l h => ?_)
    fun k l h => ?_) ?_
  · exact (hb k l false false h).1
  · exact (hb k l true true h).1
  · exact Bool.false_ne_true (hb k l false true h).2
  · rintro i (k | k)
    · exact C.mark_ne_branch i (k, false)
    · exact C.mark_ne_branch i (k, true)

/-- Next to a point there are no marks and no branches. -/
theorem eventually_ne_mark_and_ne_node (C : StableNodalCurve g n) (x : C.carrier) :
    ∀ᶠ y in 𝓝[≠] x, (∀ i, C.mark i ≠ y) ∧ ∀ k, (C.node k).1 ≠ y ∧ (C.node k).2 ≠ y := by
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    ((((finite_range (special C)).subset (sdiff_subset (t := {x}))).isClosed.isOpen_compl).mem_nhds
      fun h => h.2 rfl)] with y hy hy'
  exact ⟨fun i hi => hy' ⟨⟨.inl i, hi⟩, hy⟩, fun k =>
    ⟨fun hk => hy' ⟨⟨.inr (.inl k), hk⟩, hy⟩, fun hk => hy' ⟨⟨.inr (.inr k), hk⟩, hy⟩⟩⟩

variable (C R) in
/-- The sum of the residues at the marks of the products of the functions `R i` with a form. -/
def polarPairing (θ : atlas ℂ C.carrier → ℂ → ℂ) : ℂ :=
  ∑ i, residueAt (fun e w => R i (e.1.symm w) * θ e w) (C.mark i)

/-- Off the branches a regular differential is analytic. -/
theorem analyticAt_of_mem_regularOneForms {θ : atlas ℂ C.carrier → ℂ → ℂ}
    (hθ : θ ∈ regularOneForms C.node) (e : atlas ℂ C.carrier) {w : ℂ} (hw : w ∈ e.1.target)
    (hb : ∀ k, (C.node k).1 ≠ e.1.symm w ∧ (C.node k).2 ≠ e.1.symm w) :
    AnalyticAt ℂ (θ e) w := by
  have ho : IsOpen (e.1.target ∩ e.1.symm ⁻¹' (branches C.node)ᶜ) :=
    e.1.isOpen_inter_preimage_symm
      ((finite_range _).union (finite_range _)).isClosed.isOpen_compl
  refine (hθ.1 e e).1.analyticAt (ho.mem_nhds ⟨hw, ?_⟩)
  rintro (⟨k, hk⟩ | ⟨k, hk⟩)
  · exact (hb k).1 hk
  · exact (hb k).2 hk

/-- The residue at a node of a regular differential times a function analytic there. -/
private theorem residueAt_node {θ : atlas ℂ C.carrier → ℂ → ℂ} (hθ : θ ∈ regularOneForms C.node)
    {f : C.carrier → ℂ} {b : C.carrier} {r : ℂ} (hr : HasSimpleResidue θ b r)
    (hf : ∀ᶠ y in 𝓝 b, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y) :
    _root_.MeromorphicAt (fun w => f ((chartAt ℂ b).symm w) *
      θ ⟨chartAt ℂ b, chart_mem_atlas ℂ b⟩ w) (chartAt ℂ b b) ∧
    residueAt (fun e w => f (e.1.symm w) * θ e w) b = f b * r := by
  have hct := mem_chart_target ℂ b
  obtain ⟨G, hG, hGr, hGe⟩ := exists_eq_div_of_tendsto (θ := θ ⟨chartAt ℂ b, chart_mem_atlas ℂ b⟩)
    (by
      filter_upwards [(tendsto_chartAt_symm_punctured b).eventually
        (eventually_ne_mark_and_ne_node C b),
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ b).open_target.mem_nhds hct)] with w hw hwt
      exact (analyticAt_of_mem_regularOneForms hθ ⟨chartAt ℂ b, chart_mem_atlas ℂ b⟩ hwt
        hw.2).differentiableAt) hr
  have hfa : AnalyticAt ℂ (f ∘ (chartAt ℂ b).symm) (chartAt ℂ b b) :=
    analyticAt_comp_symm ⟨chartAt ℂ b, chart_mem_atlas ℂ b⟩ hct (by
      rwa [(chartAt ℂ b).left_inv (mem_chart_source ℂ b)])
  have he : (fun w => f ((chartAt ℂ b).symm w) * θ ⟨chartAt ℂ b, chart_mem_atlas ℂ b⟩ w)
      =ᶠ[𝓝[≠] (chartAt ℂ b b)]
      fun w => (f ((chartAt ℂ b).symm w) * G w) / (w - chartAt ℂ b b) :=
    hGe.mono fun w hw => by simp only [hw, mul_div_assoc]
  have ha := hfa.mul hG
  refine ⟨(ha.meromorphicAt.div (by fun_prop)).congr (he.mono fun w h => h.symm), ?_⟩
  refine (residue_congr he).trans ((residue_div_sub ha).trans ?_)
  rw [Pi.mul_apply, hGr, Function.comp_apply, (chartAt ℂ b).left_inv (mem_chart_source ℂ b)]

/-- The residue at a mark of a regular differential times a function with the polar part `R i`. -/
private theorem residueAt_mark {θ : atlas ℂ C.carrier → ℂ → ℂ} (hθ : θ ∈ regularOneForms C.node)
    {f : C.carrier → ℂ} {i : Fin n} (hf : ∀ᶠ y in 𝓝[≠] (C.mark i), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hs : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f y - R i y) (C.mark i))
    (hR : RiemannSurface.MeromorphicAt (R i) (C.mark i)) :
    _root_.MeromorphicAt (fun w => f ((chartAt ℂ (C.mark i)).symm w) *
      θ ⟨chartAt ℂ (C.mark i), chart_mem_atlas ℂ (C.mark i)⟩ w)
        (chartAt ℂ (C.mark i) (C.mark i)) ∧
    residueAt (fun e w => f (e.1.symm w) * θ e w) (C.mark i) =
      residueAt (fun e w => R i (e.1.symm w) * θ e w) (C.mark i) := by
  set φ := chartAt ℂ (C.mark i)
  set c := φ (C.mark i)
  set t := θ ⟨φ, chart_mem_atlas ℂ (C.mark i)⟩
  have hct : c ∈ φ.target := mem_chart_target ℂ (C.mark i)
  have hci : φ.symm c = C.mark i := φ.left_inv (mem_chart_source ℂ (C.mark i))
  have hta : AnalyticAt ℂ t c := analyticAt_of_mem_regularOneForms hθ _ hct fun k => by
    rw [hci]
    exact ⟨(C.mark_ne_branch i (k, false)).symm, (C.mark_ne_branch i (k, true)).symm⟩
  have hd : AnalyticAt ℂ (fun w => f (φ.symm w) - R i (φ.symm w)) c := by
    refine Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt ?_ ?_
    · filter_upwards [(tendsto_chartAt_symm_punctured (C.mark i)).eventually hf,
        hR.eventually_analyticAt, mem_nhdsWithin_of_mem_nhds (φ.open_target.mem_nhds hct)]
        with w hw hw' hwt
      exact (mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (I' := 𝓘(ℂ)) w hw
        (((contMDiffOn_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas
          (C.mark i))).mdifferentiableOn (n := ω) (by simp) w hwt).mdifferentiableAt
            (φ.open_target.mem_nhds hwt)))).sub hw'.differentiableAt
    · exact ContinuousAt.comp (f := φ.symm) (g := fun y => f y - R i y)
        (hci.symm ▸ hs.continuousAt) (φ.continuousAt_symm hct)
  have he : (fun w => f (φ.symm w) * t w) = fun w => R i (φ.symm w) * t w +
      (f (φ.symm w) - R i (φ.symm w)) * t w := by
    funext w
    ring
  have hm : _root_.MeromorphicAt (fun w => R i (φ.symm w) * t w) c := hR.mul hta.meromorphicAt
  have ha : AnalyticAt ℂ (fun w => (f (φ.symm w) - R i (φ.symm w)) * t w) c := hd.mul hta
  refine ⟨?_, ?_⟩
  · rw [he]
    exact hm.add ha.meromorphicAt
  · change residue (fun w => f (φ.symm w) * t w) c = residue (fun w => R i (φ.symm w) * t w) c
    rw [he, residue_add hm ha.meromorphicAt, residue_eq_zero_of_analyticAt ha, add_zero]

/-- **The residue theorem for functions with poles at the marks**: the polar parts paired with a
regular differential give the sum over the nodes of its residue times the jump of the function. -/
theorem polarPairing_add_sum_node {f : C.carrier → ℂ}
    (hf : ∀ y, (∀ i, C.mark i ≠ y) → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hs : ∀ i, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => f y - R i y) (C.mark i))
    (hR : ∀ i, RiemannSurface.MeromorphicAt (R i) (C.mark i))
    {θ : atlas ℂ C.carrier → ℂ → ℂ} (hθ : θ ∈ regularOneForms C.node) {r : Fin C.nodes → ℂ}
    (hr : ∀ k, HasSimpleResidue θ (C.node k).1 (r k) ∧ HasSimpleResidue θ (C.node k).2 (-r k)) :
    polarPairing C R θ + ∑ k, r k * (f (C.node k).1 - f (C.node k).2) = 0 := by
  classical
  have := C.compactSpace
  have hoff : ∀ x, (∀ i, C.mark i ≠ x) → ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y := by
    intro x hx
    filter_upwards [((finite_range C.mark).isClosed.isOpen_compl).mem_nhds
      (show x ∉ _ from fun ⟨i, hi⟩ => hx i hi)] with y hy
    exact hf y fun i hi => hy ⟨i, hi⟩
  have hmark := fun i => residueAt_mark (R := R) hθ (i := i) (f := f)
    ((eventually_ne_mark_and_ne_node C (C.mark i)).mono fun y hy => hf y hy.1) (hs i) (hR i)
  have hnode₁ := fun k => residueAt_node hθ (f := f) (hr k).1
    (hoff _ fun i => C.mark_ne_branch i (k, false))
  have hnode₂ := fun k => residueAt_node hθ (f := f) (hr k).2
    (hoff _ fun i => C.mark_ne_branch i (k, true))
  have key := sum_residueAt_eq_zero (Finset.univ.image (special C))
    (θ := fun e w => f (e.1.symm w) * θ e w) (fun e z hz hzP => ?_) (fun e e' z hz _ => ?_)
    fun x hx => ?_
  · rw [Finset.sum_image fun a _ b _ h => injective_special C h, Fintype.sum_sum_type,
      Fintype.sum_sum_type] at key
    rw [← key, polarPairing, ← Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => (hmark i).2.symm
    · refine Finset.sum_congr rfl fun k _ => ?_
      refine Eq.trans ?_ (congrArg₂ (· + ·) (hnode₁ k).2 (hnode₂ k).2).symm
      ring
  · have hz' : ∀ s, special C s ≠ e.1.symm z := fun s hs =>
      hzP (hs ▸ Finset.mem_image_of_mem _ (Finset.mem_univ s))
    exact (analyticAt_comp_symm e hz (hoff _ fun i => hz' (.inl i))).mul
      (analyticAt_of_mem_regularOneForms hθ e hz fun k =>
        ⟨hz' (.inr (.inl k)), hz' (.inr (.inr k))⟩)
  · simp only [symm_transition e e' hz, (hθ.1 e e').2.2 z hz, mul_assoc]
  · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 hx
    rcases s with i | k | k
    · exact (hmark i).1
    · exact (hnode₁ k).1
    · exact (hnode₂ k).1

end GromovWitten
