/-
Sections with given polar parts of a line bundle that is pulled back to a nodal curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineFormResidues
import Canon.Lemmas.GromovWitten.FixedMaps.LocalConditions
import Canon.Lemmas.GromovWitten.FixedMaps.PolarSections

/-!
# Sections with given polar parts

Let `φ` be a map of a nodal curve to the sphere.  A frame of `φ^* O(l)` off a finite set turns the
regular differentials with values in `φ^* O(-l)` into differentials with simple poles, and the
sections of `φ^* O(l)` into functions.  By the duality for local conditions there is a section with
given polar parts if and only if they are orthogonal to the regular differentials.

## Main definitions

* `GromovWitten.FixedMaps.IsLineFrame.toForms`: the differentials, by means of a frame.

## Main results

* `GromovWitten.FixedMaps.IsLineFrame.exists_toForms_eq`: the image.
* `GromovWitten.FixedMaps.IsLineFrame.exists_polarSection`: sections with given polar parts.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace RiemannSurface

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {U : Set X}
  {u : atlas ℂ X → ℂ → ℂ}

omit [RiemannSurface X] in
/-- A differential, set to zero off an open set where it is holomorphic. -/
theorem indicator_mem_formsOn_of_differentiableAt (hU : IsOpen U)
    (hu : ∀ e : atlas ℂ X, ∀ z ∈ e.1.target, e.1.symm z ∈ U → DifferentiableAt ℂ (u e) z)
    (h0 : ∀ e : atlas ℂ X, ∀ z ∉ e.1.target, u e z = 0)
    (ht : ∀ e e' : atlas ℂ X, ∀ z ∈ (e'.1.symm.trans e.1).source,
      u e' z = u e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) :
    (fun e => (e.1.symm ⁻¹' U).indicator (u e) : atlas ℂ X → ℂ → ℂ) ∈ formsOn U := by
  refine fun e e' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · refine ((hu e z hz.1 hz.2).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [(e.1.isOpen_inter_preimage_symm hU).mem_nhds hz] with w hw
    exact indicator_of_mem hw.2 _
  · by_cases hzU : z ∈ e.1.symm ⁻¹' U
    · exact (indicator_of_mem hzU _).trans (h0 e z fun h => hz ⟨h, hzU⟩)
    · exact indicator_of_notMem hzU _
  · have h1 : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := symm_transition e e' hz
    beta_reduce
    by_cases hzU : e'.1.symm z ∈ U
    · rw [indicator_of_mem (s := e'.1.symm ⁻¹' U) hzU, ht e e' z hz,
        indicator_of_mem (s := e.1.symm ⁻¹' U) (by rwa [mem_preimage, h1])]
    · rw [indicator_of_notMem (s := e'.1.symm ⁻¹' U) hzU,
        indicator_of_notMem (s := e.1.symm ⁻¹' U) (by rwa [mem_preimage, h1]), zero_mul]

end RiemannSurface

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {v s : Bool → Y → ℂ} {A Q : Finset Y}
  {θ : Bool → atlas ℂ Y → ℂ → ℂ}

/-- Next to a point the frame has no zeros. -/
theorem IsLineFrame.eventually_ne_zero (hs : IsLineFrame φ l s Q) (hφ : Continuous φ) (x : Y) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, s (frameAt φ x) ((chartAt ℂ x).symm z) ≠ 0 := by
  filter_upwards [eventually_chartAt_symm_notMem Q.finite_toSet x,
    ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
      (eventually_ne_framePole hφ (ne_framePole_frameAt φ x))] with z h1 h2
  exact (hs.mdifferentiableAt _ _ h1 h2).2

theorem IsLineFrame.meromorphicAt (hs : IsLineFrame φ l s Q) (hφ : Continuous φ) (x : Y) :
    _root_.MeromorphicAt (s (frameAt φ x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) := by
  by_cases hx : x ∈ Q
  · obtain ⟨G, hG, h⟩ := hs.exists_analyticAt x hx
    refine (hG.meromorphicAt.div (g := fun z => z - chartAt ℂ x x) (by fun_prop)).congr ?_
    filter_upwards [h, self_mem_nhdsWithin] with z hz hzc
    rw [Pi.div_apply, ← hz, mul_div_cancel_left₀ _ (sub_ne_zero.2 hzc), Function.comp_apply]
  · refine meromorphicAt_of_eventually ?_
    filter_upwards [Q.finite_toSet.isClosed.isOpen_compl.mem_nhds hx,
      eventually_ne_framePole hφ (ne_framePole_frameAt φ x)] with y h1 h2
    exact (hs.mdifferentiableAt _ y h1 h2).1

theorem IsLineFrame.indicator_mem [Finite κ] (hs : IsLineFrame φ l s Q) (hφ : Continuous φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hQ : Disjoint (Q : Set Y) (branches node))
    (hA : branches node ∪ Q ⊆ A) (hθ : θ ∈ lineForms node φ (-l)) :
    (fun e => (e.1.symm ⁻¹' (A : Set Y)ᶜ).indicator (lineProduct φ s θ e) : atlas ℂ Y → ℂ → ℂ) ∈
      simplePoleForms A := by
  refine ⟨?_, fun k => k.elim, fun x hx => ?_⟩
  · rw [branches_empty, empty_union]
    refine indicator_mem_formsOn_of_differentiableAt A.finite_toSet.isClosed.isOpen_compl
      (fun e z hz hzA => (analyticAt_lineProduct hs.eq_zpow_mul hθ hφ hz
        (fun h => hzA (hA (.inl h))) ?_).differentiableAt)
      (fun e z hz => mul_eq_zero_of_right _ ((hθ.1 _ e e).2.1 fun h => hz h.1))
      fun e e' z hz => lineProduct_transition hθ hz
    filter_upwards [Q.finite_toSet.isClosed.isOpen_compl.mem_nhds fun h => hzA (hA (.inr h))]
      with y hy b hb using (hs.mdifferentiableAt b y hy hb).1
  · suffices h : ∃ r, HasSimpleResidue (lineProduct φ s θ) x r from h.imp fun r hr =>
      hasSimpleResidue_congr A.finite_toSet (fun e z _ hzA => indicator_of_mem
        (s := e.1.symm ⁻¹' (A : Set Y)ᶜ) hzA _) hr
    have hb := ne_framePole_frameAt φ x
    by_cases hxQ : x ∈ Q
    · obtain ⟨G, hG, h⟩ := hs.exists_analyticAt x hxQ
      have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
        (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
      have hθx := analyticAt_of_mem_lineForms hφ hθ (b := frameAt φ x) (e := chartMem x)
        (z := chartAt ℂ x x) ⟨mem_chart_target ℂ x, by
          rw [mem_preimage, hxx]
          exact not_or.2 ⟨disjoint_left.1 hQ hxQ, hb⟩⟩
      refine ⟨_, ((hG.mul hθx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
      filter_upwards [h, mem_nhdsWithin_of_mem_nhds (lineProduct_eventuallyEq (e := chartMem x)
        hs.eq_zpow_mul hθ hφ (mem_chart_target ℂ x) (by rwa [hxx]))] with z h1 h2
      rw [h2, Pi.mul_apply, ← h1, mul_assoc]
    · obtain ⟨r, hr, -⟩ := exists_hasSimpleResidue_of_mem_lineForms hφ hn hθ hb
      exact ⟨_, hasSimpleResidue_lineProduct hs.eq_zpow_mul hθ hφ hb
        (hs.mdifferentiableAt _ x hxQ hb).1.continuousAt hr⟩

/-- A differential with simple poles, divided by a frame, is a differential with values in the line
bundle that is holomorphic off `N`, if the quotient has no residues there. -/
theorem IsLineFrame.exists_forms (hs : IsLineFrame φ l s Q) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    {N : Set Y} (hN : N ⊆ A) (hQA : (Q : Set Y) ⊆ A) {ω : simplePoleForms A}
    (h0 : ∀ x ∈ A, x ∉ N → HasSimpleResidue
      (fun e z => (s (frameAt φ x) (e.1.symm z))⁻¹ * ω.1 e z) x 0) :
    ∃ θ : Bool → atlas ℂ Y → ℂ → ℂ, (∀ b, θ b ∈ formsOn (N ∪ φ ⁻¹' {framePole b})ᶜ) ∧
      (∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, ∀ c : ℂ, c ≠ 0 → φ (e.1.symm z) = c →
        θ false e z = c ^ (-l) * θ true e z) ∧
      (∀ {b b' x r}, φ x ≠ framePole b → φ x ≠ framePole b' →
        HasSimpleResidue (fun e z => (s b' (e.1.symm z))⁻¹ * ω.1 e z) x r →
          HasSimpleResidue (θ b) x (frameRatio (-l) b b' (φ x) * r)) ∧
      ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A → φ (e.1.symm z) ≠ framePole b →
        θ b e z = (s b (e.1.symm z))⁻¹ * ω.1 e z := by
  have hinv : ∀ y (z : ℂ), z ≠ 0 → φ y = z → (s false y)⁻¹ = z ^ (-l) * (s true y)⁻¹ :=
    fun y z hz hy => by rw [hs.eq_zpow_mul y z hz hy, mul_inv, zpow_neg]
  have hU : ∀ b, IsOpen ((A : Set Y) ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    (A.finite_toSet.isClosed.union (isClosed_singleton.preimage hφ.continuous)).isOpen_compl
  have hV : ∀ b, IsOpen (N ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    ((A.finite_toSet.subset hN).isClosed.union
      (isClosed_singleton.preimage hφ.continuous)).isOpen_compl
  have hω := mem_formsOn_of_mem_simplePoleForms ω.2
  -- the residues in any frame
  have hframe : ∀ {b b' x r}, φ x ≠ framePole b → φ x ≠ framePole b' →
      HasSimpleResidue (fun e z => (s b' (e.1.symm z))⁻¹ * ω.1 e z) x r →
        HasSimpleResidue (fun e z => (s b (e.1.symm z))⁻¹ * ω.1 e z) x
          (frameRatio (-l) b b' (φ x) * r) := fun {b b' x r} hb hb' hr => by
    have h1 := (mdifferentiableAt_frameRatio (l := -l) hφ hb hb').continuousAt.tendsto.comp
      ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
    refine (h1.mul hr).congr' ?_
    filter_upwards [((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
      ((eventually_ne_framePole hφ.continuous hb).and
        (eventually_ne_framePole hφ.continuous hb'))] with z hz
    have h2 := eq_frameRatio_mul (u := fun b => (s b ((chartAt ℂ x).symm z))⁻¹) (hinv _) hz.1 hz.2
    simp only [Function.comp_apply, h2]
    ring
  have hres : ∀ b, ∀ x ∈ A, φ x ≠ framePole b → x ∉ N →
      HasSimpleResidue (fun e z => (s b (e.1.symm z))⁻¹ * ω.1 e z) x 0 := fun b x hx hb hxn => by
    simpa using hframe hb (ne_framePole_frameAt φ x) (h0 x hx hxn)
  have hform : ∀ b, (fun e => (e.1.symm ⁻¹' ((A : Set Y) ∪ φ ⁻¹' {framePole b})ᶜ).indicator
      fun z => (s b (e.1.symm z))⁻¹ * ω.1 e z : atlas ℂ Y → ℂ → ℂ) ∈
        formsOn ((A : Set Y) ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    indicator_mem_formsOn_of_differentiableAt (hU b) (fun e z hz hzU => by
      rw [mem_compl_iff, mem_union, not_or] at hzU
      have h1 := hs.mdifferentiableAt b _ (fun h => hzU.1 (hQA h)) hzU.2
      have h2 := differentiableAt_comp_symm h1.1 e (e.1.map_target hz)
      rw [e.1.right_inv hz] at h2
      exact (h2.inv h1.2).mul (analyticAt_of_mem_simplePoleForms ω.2 hz hzU.1).differentiableAt)
      (fun e z hz => mul_eq_zero_of_right _ ((hω e e).2.1 fun h => hz h.1)) fun e e' z hz => by
        rw [(hω e e').2.2 z hz, symm_transition e e' hz, mul_assoc]
  have hval : ∀ b (e : atlas ℂ Y) z, e.1.symm z ∉ A → φ (e.1.symm z) ≠ framePole b →
      (e.1.symm ⁻¹' ((A : Set Y) ∪ φ ⁻¹' {framePole b})ᶜ).indicator
        (fun z => (s b (e.1.symm z))⁻¹ * ω.1 e z) z = (s b (e.1.symm z))⁻¹ * ω.1 e z :=
    fun b e z hz hb => indicator_of_mem
      (s := e.1.symm ⁻¹' ((A : Set Y) ∪ φ ⁻¹' {framePole b})ᶜ) (not_or.2 ⟨hz, hb⟩) _
  have hnear : ∀ {b} {e : atlas ℂ Y} {z}, z ∈ e.1.target → φ (e.1.symm z) ≠ framePole b →
      ∀ᶠ w in 𝓝[≠] z, w ∈ e.1.target ∧ e.1.symm w ∉ A ∧ φ (e.1.symm w) ≠ framePole b :=
    fun {b e z} hz hb => by
      filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).preimage_mem_nhds
          ((A.finite_toSet.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h =>
            h.2 rfl)), mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz),
        mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).eventually
          (eventually_ne_framePole hφ.continuous hb)), self_mem_nhdsWithin] with w h1 h2 h3 h4
      exact ⟨h2, fun h => h1 ⟨h, fun h5 => h4 (e.1.symm.injOn h2 hz h5)⟩, h3⟩
  have hnearx : ∀ {b x}, φ x ≠ framePole b → ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, z ∈ (chartAt ℂ x).target ∧
      (chartAt ℂ x).symm z ∉ A ∧ φ ((chartAt ℂ x).symm z) ≠ framePole b := fun {b x} hb =>
    hnear (e := chartMem x) (mem_chart_target ℂ x) (by
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])
  choose θ hθ hθu using fun b => exists_mem_formsOn (hU b) (hV b)
    (A.finite_toSet.subset fun x hx => (not_not.1 hx.2).resolve_right fun h => hx.1 (.inr h))
    (hform b) fun x hx => (hres b x ((not_not.1 hx.2).resolve_right fun h => hx.1 (.inr h))
      (fun h => hx.1 (.inr h)) fun h => hx.1 (.inl h)).congr' <| by
        filter_upwards [hnearx fun h => hx.1 (.inr h)] with z hz
        exact congrArg _ (hval b (chartMem x) z hz.2.1 hz.2.2).symm
  have hθv : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A → φ (e.1.symm z) ≠ framePole b →
      θ b e z = (s b (e.1.symm z))⁻¹ * ω.1 e z := fun b e z hz hzA hb =>
    (hθu b e z hz (not_or.2 ⟨hzA, hb⟩) (not_or.2 ⟨fun h => hzA (hN h), hb⟩)).trans
      (hval b e z hzA hb)
  refine ⟨θ, hθ, fun e z hz c hc hzc => ?_, fun {b b' x r} hb hb' hr =>
    (hframe hb hb' hr).congr' ?_, hθv⟩
  · have hb : ∀ b, φ (e.1.symm z) ≠ framePole b := fun b => by
      cases b <;> simp [hzc, framePole, hc]
    by_cases hzn : e.1.symm z ∈ N
    · rw [(hθ _ e e).2.1 fun h => h.2 (.inl hzn), (hθ _ e e).2.1 fun h => h.2 (.inl hzn)]
      exact (mul_zero _).symm
    have ha : ∀ b, ContinuousAt (θ b e) z := fun b => ((hθ b e e).1.differentiableAt
      ((e.1.isOpen_inter_preimage_symm (hV b)).mem_nhds ⟨hz, not_or.2 ⟨hzn, hb b⟩⟩)).continuousAt
    have h1 : ContinuousAt (fun w => frameRatio (-l) false true (φ (e.1.symm w)) * θ true e w) z :=
      ContinuousAt.mul (ContinuousAt.comp (g := fun y => frameRatio (-l) false true (φ y))
        (mdifferentiableAt_frameRatio hφ (hb _) (hb _)).continuousAt (e.1.continuousAt_symm hz))
        (ha true)
    have h2 := (((ha false).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h1).1 (by
      filter_upwards [hnear hz (hb false), hnear hz (hb true)] with w h2 h3
      rw [hθv _ e w h2.1 h2.2.1 h2.2.2, hθv _ e w h2.1 h2.2.1 h3.2.2, ← mul_assoc,
        eq_frameRatio_mul (u := fun b => (s b (e.1.symm w))⁻¹) (hinv _) h2.2.2
          h3.2.2])).self_of_nhds
    beta_reduce at h2
    rw [h2, hzc, frameRatio, if_neg Bool.false_ne_true, frameCoord_coe hc,
      if_neg Bool.false_ne_true]
  · filter_upwards [hnearx hb] with z hz
    exact congrArg _ (hθv b (chartMem x) z hz.1 hz.2.1 hz.2.2).symm

omit [RiemannSurface Y] in
/-- Next to a zero of a function its product with the frame has a limit. -/
theorem IsLineFrame.exists_tendsto_mul (hs : IsLineFrame φ l s Q) {x : Y}
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (chartAt ℂ x x)) (h0 : H (chartAt ℂ x x) = 0) :
    ∃ c, Tendsto (fun z => H z * s (frameAt φ x) ((chartAt ℂ x).symm z)) (𝓝[≠] chartAt ℂ x x)
      (𝓝 c) ∧ (x ∉ Q → c = 0) := by
  by_cases hxQ : x ∈ Q
  · obtain ⟨G, hG, hGs⟩ := hs.exists_analyticAt x hxQ
    refine ⟨_, (((continuousAt_dslope_same.2 hH.differentiableAt).mul
      hG.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_, fun h => absurd hxQ h⟩
    filter_upwards [hGs] with z h2
    have h3 : H z = (z - chartAt ℂ x x) * dslope H (chartAt ℂ x x) z := by
      rw [← smul_eq_mul, sub_smul_dslope, h0, sub_zero]
    rw [h3, Pi.mul_apply, ← h2]
    exact mul_left_comm _ _ _ |>.trans (mul_assoc _ _ _).symm
  · have hb := ne_framePole_frameAt φ x
    have h1 := (hs.mdifferentiableAt _ x hxQ hb).1.continuousAt.tendsto.comp
      ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
    have h2 := (hH.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).mul h1
    rw [h0, zero_mul] at h2
    exact ⟨0, h2, fun _ => rfl⟩

/-- A meromorphic function has at most a simple pole if its products with the positive powers of the
coordinate have no residues. -/
theorem tendsto_sub_mul_of_residue_eq_zero {u : ℂ → ℂ} {c : ℂ} (hu : _root_.MeromorphicAt u c)
    (h : ∀ k ≥ 1, residue (fun z => u z * (z - c) ^ k) c = 0) :
    Tendsto (fun z => (z - c) * u z) (𝓝[≠] c) (𝓝 (residue u c)) := by
  obtain ⟨H, hH, hHu⟩ := exists_eq_principalPart_add hu
  have h1 := (((continuous_sub_right c).tendsto c).mul hH.continuousAt.tendsto).const_add
    (residue u c)
  rw [sub_self, zero_mul, add_zero] at h1
  refine (h1.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [hHu, self_mem_nhdsWithin] with z hz hzc
  rw [hz, principalPart_eq_sum h, Finset.sum_range_one]
  simp only [pow_zero, mul_one, zero_add, pow_one]
  rw [mul_add, mul_div_cancel₀ _ (sub_ne_zero.2 hzc)]

open Classical in
/-- If the pairing of a differential with the sections is given by their values at the points of `D`
then the quotient of the differential by the frame has poles in `D` alone, but for opposite residues
at the branches of the nodes. -/
theorem IsLineFrame.hasSimpleResidue_div (hs : IsLineFrame φ l s Q) (hφ : Continuous φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) (hA : branches node ⊆ A)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {D : Finset Y} (hD : Disjoint (branches node) D) {r : Y → ℂ} {ω : simplePoleForms A}
    (hω : ∀ (w : meromorphicGerms A) (L : Y → ℂ),
      (∀ x ∈ A, Tendsto (fun z => w.1 x z * s (frameAt φ x) ((chartAt ℂ x).symm z))
        (𝓝[≠] chartAt ℂ x x) (𝓝 (L x))) → (∀ k, L (node k).1 = L (node k).2) →
          germPairing A w ω = ∑ x ∈ D, r x * L x) :
    (∀ x ∈ A, x ∉ branches node → HasSimpleResidue
      (fun e z => (s (frameAt φ x) (e.1.symm z))⁻¹ * ω.1 e z) x (if x ∈ D then r x else 0)) ∧
    ∀ k, ∃ c, HasSimpleResidue
        (fun e z => (s (frameAt φ (node k).1) (e.1.symm z))⁻¹ * ω.1 e z) (node k).1 c ∧
      HasSimpleResidue
        (fun e z => (s (frameAt φ (node k).1) (e.1.symm z))⁻¹ * ω.1 e z) (node k).2 (-c) := by
  set σ : Y → ℂ → ℂ := fun x => s (frameAt φ x) ∘ (chartAt ℂ x).symm
  have hσm : ∀ x, _root_.MeromorphicAt (σ x) (chartAt ℂ x x) := hs.meromorphicAt hφ
  have hσ0 : ∀ x, ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, σ x z ≠ 0 := hs.eventually_ne_zero hφ
  have hK : ∀ K : Y → ℂ → ℂ, (∀ x, AnalyticAt ℂ (K x) (chartAt ℂ x x)) →
      (∀ k, K (node k).1 (chartAt ℂ _ (node k).1) = K (node k).2 (chartAt ℂ _ (node k).2)) →
        ∑ x ∈ A, residue (fun z => K x z * ((σ x z)⁻¹ * ω.1 (chartMem x) z)) (chartAt ℂ x x) =
          ∑ x ∈ D, r x * K x (chartAt ℂ x x) := fun K hK hKn => by
    have h := hω ⟨fun x z => K x z * (σ x z)⁻¹, fun x _ => (hK x).meromorphicAt.mul (hσm x).inv⟩
      (fun x => K x (chartAt ℂ x x)) (fun x _ =>
        ((hK x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' <| by
          filter_upwards [hσ0 x] with z hz using (inv_mul_cancel_right₀ hz _).symm) hKn
    rw [germPairing_apply] at h
    simpa only [mul_assoc] using h
  have hu : ∀ x ∈ A, _root_.MeromorphicAt (fun z => (σ x z)⁻¹ * ω.1 (chartMem x) z)
      (chartAt ℂ x x) := fun x hx =>
    (hσm x).inv.mul (meromorphicAt_of_mem_simplePoleForms ω.2 hx)
  -- a function that lives next to one point
  have h1 : ∀ x ∈ A, ∀ K : ℂ → ℂ, AnalyticAt ℂ K (chartAt ℂ x x) →
      (x ∈ branches node → K (chartAt ℂ x x) = 0) →
        residue (fun z => K z * ((σ x z)⁻¹ * ω.1 (chartMem x) z)) (chartAt ℂ x x) =
          if x ∈ D then r x * K (chartAt ℂ x x) else 0 := fun x hx K hKa hK0 => by
    have h2 : ∀ y, AnalyticAt ℂ ((Pi.single x K : Y → ℂ → ℂ) y) (chartAt ℂ y y) := fun y => by
      obtain rfl | hyx := eq_or_ne y x
      · rwa [Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hyx]
        exact analyticAt_const
    have h3 : ∀ y ∈ branches node, (Pi.single x K : Y → ℂ → ℂ) y (chartAt ℂ y y) = 0 :=
      fun y hy => by
        obtain rfl | hyx := eq_or_ne y x
        · rw [Pi.single_eq_same, hK0 hy]
        · rw [Pi.single_eq_of_ne hyx, Pi.zero_apply]
    have h := hK (Pi.single x K) h2 fun k =>
      (h3 _ (.inl ⟨k, rfl⟩)).trans (h3 _ (.inr ⟨k, rfl⟩)).symm
    rw [Finset.sum_eq_single_of_mem x hx fun y _ hyx => ?_] at h
    · rw [Pi.single_eq_same] at h
      rw [h]
      by_cases hxD : x ∈ D
      · rw [if_pos hxD, Finset.sum_eq_single_of_mem x hxD fun y _ hyx => by
          rw [Pi.single_eq_of_ne hyx, Pi.zero_apply, mul_zero], Pi.single_eq_same]
      · rw [if_neg hxD]
        refine Finset.sum_eq_zero fun y hy => ?_
        rw [Pi.single_eq_of_ne (ne_of_mem_of_not_mem hy hxD), Pi.zero_apply, mul_zero]
    · simp only [Pi.single_eq_of_ne hyx, Pi.zero_apply, zero_mul]
      exact residue_eq_zero_of_analyticAt analyticAt_const
  have h2 : ∀ x ∈ A, HasSimpleResidue (fun e z => (s (frameAt φ x) (e.1.symm z))⁻¹ * ω.1 e z) x
      (residue (fun z => (σ x z)⁻¹ * ω.1 (chartMem x) z) (chartAt ℂ x x)) := fun x hx =>
    tendsto_sub_mul_of_residue_eq_zero (hu x hx) fun k hk => by
      have h3 := h1 x hx (fun z => (z - chartAt ℂ x x) ^ k) (by fun_prop) fun _ => by
        rw [sub_self, zero_pow (by omega)]
      rw [sub_self, zero_pow (by omega), mul_zero, ite_self] at h3
      exact (residue_congr (.of_forall fun z => mul_comm _ _)).trans h3
  refine ⟨fun x hx hxn => ?_, fun k => ⟨_, h2 _ (hA (.inl ⟨k, rfl⟩)), ?_⟩⟩
  · have h3 := h1 x hx (fun _ => 1) analyticAt_const fun h => absurd h hxn
    simp only [one_mul, mul_one] at h3
    exact h3 ▸ h2 x hx
  · set x₁ := (node k).1
    set x₂ := (node k).2
    have hx₁ : x₁ ∈ branches node := .inl ⟨k, rfl⟩
    have hx₂ : x₂ ∈ branches node := .inr ⟨k, rfl⟩
    have hne : x₁ ≠ x₂ := fun h => by
      simpa using hinj (a₁ := (k, false)) (a₂ := (k, true)) h
    have h3 := hK (fun x _ => if x = x₁ ∨ x = x₂ then 1 else 0) (fun x => analyticAt_const)
      fun j => ?_
    · rw [← Finset.sum_subset (s₁ := {x₁, x₂}) (fun x hx => ?_) fun x _ hx => ?_,
        Finset.sum_pair hne, Finset.sum_eq_zero fun x hx => ?_] at h3
      · simp only [true_or, or_true, if_true, one_mul] at h3
        rw [← eq_neg_of_add_eq_zero_right h3, frameAt_congr (hn k)]
        exact h2 _ (hA hx₂)
      · have h4 : ∀ y ∈ branches node, x ≠ y := fun y hy h => disjoint_left.1 hD hy (h ▸ hx)
        rw [if_neg (not_or.2 ⟨h4 x₁ hx₁, h4 x₂ hx₂⟩), mul_zero]
      · obtain rfl | hx := Finset.mem_insert.1 hx
        exacts [hA hx₁, Finset.mem_singleton.1 hx ▸ hA hx₂]
      · rw [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [if_neg hx, zero_mul]
        exact residue_eq_zero_of_analyticAt analyticAt_const
    · obtain rfl | hjk := eq_or_ne j k
      · simp [x₁, x₂]
      · have h4 := fun b b' h => hjk (congrArg Prod.fst (hinj (a₁ := (j, b)) (a₂ := (k, b')) h))
        exact (if_neg (not_or.2 ⟨h4 false false, h4 false true⟩)).trans
          (if_neg (not_or.2 ⟨h4 true false, h4 true true⟩)).symm

section Forms

variable [Finite κ] (hs : IsLineFrame φ l s Q) (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
  (hn : ∀ k, φ (node k).1 = φ (node k).2) (hQ : Disjoint (Q : Set Y) (branches node))
  (hA : branches node ∪ Q ⊆ A)

/-- The regular differentials with values in `φ^* O(-l)` as differentials with poles, by means of a
frame. -/
def IsLineFrame.toForms : lineForms node φ (-l) →ₗ[ℂ] simplePoleForms A where
  toFun θ := ⟨_, hs.indicator_mem hφ.continuous hn hQ hA θ.2⟩
  map_add' _ _ := Subtype.ext (funext fun _ => (congrArg _ (funext fun _ =>
    mul_add _ _ _)).trans (indicator_add _ _ _))
  map_smul' c _ := Subtype.ext (funext fun _ => (congrArg (indicator _) (funext fun _ =>
    mul_left_comm _ c _)).trans (indicator_const_smul _ c _))

theorem IsLineFrame.toForms_apply (θ : lineForms node φ (-l)) {e : atlas ℂ Y} {z : ℂ}
    (hz : e.1.symm z ∉ A) :
    (hs.toForms hφ hn hQ hA θ : atlas ℂ Y → ℂ → ℂ) e z = lineProduct φ s θ e z :=
  indicator_of_mem (s := e.1.symm ⁻¹' (A : Set Y)ᶜ) hz _

theorem IsLineFrame.toForms_injective : Function.Injective (hs.toForms hφ hn hQ hA) := by
  refine (injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext
    (eq_zero_off_finite_of_mem_lineForms hφ.continuous θ.2 A.finite_toSet fun b e z hz hzA => ?_)
  by_cases hb : φ (e.1.symm z) = framePole b
  · exact (θ.2.1 b e e).2.1 fun h => h.2 (.inr hb)
  · have h1 := hs.toForms_apply hφ hn hQ hA θ hzA
    rw [hθ, lineProduct_apply hs.eq_zpow_mul θ.2 hz hb] at h1
    exact (mul_eq_zero.1 h1.symm).resolve_left (hs.mdifferentiableAt b _
      (fun h => hzA (hA (.inr h))) hb).2

/-- **The differentials with values in the line bundle** among those with poles. -/
theorem IsLineFrame.exists_toForms_eq {ω : simplePoleForms A}
    (h0 : ∀ x ∈ A, x ∉ branches node → HasSimpleResidue
      (fun e z => (s (frameAt φ x) (e.1.symm z))⁻¹ * ω.1 e z) x 0)
    (hk : ∀ k, ∃ r, HasSimpleResidue
        (fun e z => (s (frameAt φ (node k).1) (e.1.symm z))⁻¹ * ω.1 e z) (node k).1 r ∧
      HasSimpleResidue
        (fun e z => (s (frameAt φ (node k).1) (e.1.symm z))⁻¹ * ω.1 e z) (node k).2 (-r)) :
    ∃ θ, hs.toForms hφ hn hQ hA θ = ω := by
  obtain ⟨θ, hθ, hθc, hθr, hθv⟩ := hs.exists_forms hφ (subset_union_left.trans hA)
    (subset_union_right.trans hA) h0
  refine ⟨⟨θ, hθ, hθc, fun b k hb => ?_⟩, Subtype.ext (funext₂ fun e z => ?_)⟩
  · obtain ⟨r, h1, h2⟩ := hk k
    have h3 := ne_framePole_frameAt φ (node k).1
    refine ⟨_, hθr hb h3 h1, ?_⟩
    have h4 := hθr (hn k ▸ hb) (hn k ▸ h3) h2
    rwa [mul_neg, ← hn k] at h4
  · have hω := mem_formsOn_of_mem_simplePoleForms ω.2
    by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (A : Set Y)ᶜ
    · have hb := ne_framePole_frameAt φ (e.1.symm z)
      refine (hs.toForms_apply hφ hn hQ hA _ hz.2).trans ?_
      change _ * θ _ e z = _
      rw [hθv _ e z hz.1 hz.2 hb,
        mul_inv_cancel_left₀ (hs.mdifferentiableAt _ _ (fun h => hz.2 (hA (.inr h))) hb).2]
    · rw [(hω e e).2.1 hz,
        (mem_formsOn_of_mem_simplePoleForms (hs.toForms hφ hn hQ hA _).2 e e).2.1 hz]

/-- **Sections with given polar parts**: those that are orthogonal to the regular differentials. -/
theorem IsLineFrame.exists_polarSection [CompactSpace Y]
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {R : Finset Y} (hRA : R ⊆ A) {g : meromorphicGerms A} (hgR : ∀ x ∉ R, g.1 x = 0)
    (hg : ∀ θ, germPairing A g (hs.toForms hφ hn hQ hA θ) = 0) :
    ∃ v ∈ polarSections node φ l R, ∀ x ∈ R, ∃ c, Tendsto (fun z =>
      v (frameAt φ x) ((chartAt ℂ x).symm z) - g.1 x z * s (frameAt φ x) ((chartAt ℂ x).symm z))
        (𝓝[≠] chartAt ℂ x x) (𝓝 c) := by
  classical
  set σ : Y → ℂ → ℂ := fun x => s (frameAt φ x) ∘ (chartAt ℂ x).symm
  have hσm : ∀ x, _root_.MeromorphicAt (σ x) (chartAt ℂ x x) := hs.meromorphicAt hφ.continuous
  have hσ0 : ∀ x, ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, σ x z ≠ 0 := hs.eventually_ne_zero hφ.continuous
  -- the germs of sections that extend to the nodal curve
  let W : Submodule ℂ (meromorphicGerms A) :=
    { carrier := {w | ∃ L : Y → ℂ, (∀ x ∈ A, Tendsto (fun z => w.1 x z * σ x z)
        (𝓝[≠] chartAt ℂ x x) (𝓝 (L x))) ∧ ∀ k, L (node k).1 = L (node k).2}
      zero_mem' := ⟨0, fun x _ => by simp, fun _ => rfl⟩
      add_mem' := by
        rintro w w' ⟨L, hL, hLn⟩ ⟨L', hL', hLn'⟩
        exact ⟨L + L', fun x hx => ((hL x hx).add (hL' x hx)).congr fun z => (add_mul _ _ _).symm,
          fun k => congrArg₂ (· + ·) (hLn k) (hLn' k)⟩
      smul_mem' := by
        rintro c w ⟨L, hL, hLn⟩
        exact ⟨c • L, fun x hx => ((hL x hx).const_mul c).congr fun z => (mul_assoc _ _ _).symm,
          fun k => congrArg (c * ·) (hLn k)⟩ }
  have hW : ∀ w : meromorphicGerms A, (∀ x ∈ A, ∃ H : ℂ → ℂ, AnalyticAt ℂ H (chartAt ℂ x x) ∧
      H (chartAt ℂ x x) = 0 ∧ w.1 x =ᶠ[𝓝[≠] chartAt ℂ x x] H) → w ∈ W := fun w hw => by
    have h1 : ∀ x ∈ A, ∃ c, Tendsto (fun z => w.1 x z * σ x z) (𝓝[≠] chartAt ℂ x x) (𝓝 c) ∧
        (x ∈ branches node → c = 0) := fun x hx => by
      obtain ⟨H, hH, hH0, hwH⟩ := hw x hx
      obtain ⟨c, hc, hcQ⟩ := hs.exists_tendsto_mul hH hH0
      exact ⟨c, hc.congr' (hwH.mono fun z hz => congrArg (· * σ x z) hz.symm),
        fun h => hcQ (disjoint_right.1 hQ h)⟩
    choose! L hL hLn using h1
    exact ⟨L, hL, fun k => (hLn _ (hA (.inl (.inl ⟨k, rfl⟩))) (.inl ⟨k, rfl⟩)).trans
      (hLn _ (hA (.inl (.inr ⟨k, rfl⟩))) (.inr ⟨k, rfl⟩)).symm⟩
  obtain ⟨f, hf, w, ⟨L, hL, hLn⟩, hfw⟩ := exists_function_of_conditions hW (g := g) fun ω hω => by
    suffices h : ∃ θ, hs.toForms hφ hn hQ hA θ = ω by
      obtain ⟨θ, rfl⟩ := h
      exact hg θ
    obtain ⟨h1, h2⟩ := hs.hasSimpleResidue_div (D := ∅) (r := 0) hφ.continuous hn
      (subset_union_left.trans hA) hinj (by simp) fun w L hL hLn => hω w ⟨L, hL, hLn⟩
    exact hs.exists_toForms_eq hφ hn hQ hA (fun x hx hxn => h1 x hx hxn) h2
  have hsQ : ∀ {b y}, y ∉ A → φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (s b) y :=
    fun hy hb => (hs.mdifferentiableAt _ _ (fun h => hy (hA (.inr h))) hb).1
  have hfL : ∀ x ∈ (A : Set Y) \ R,
      Tendsto (fun y => f y * s (frameAt φ x) y) (𝓝[≠] x) (𝓝 (L x)) := fun x hx => by
    refine ((hL x hx.1).comp (tendsto_chartAt_punctured x)).congr' ?_
    filter_upwards [(tendsto_chartAt_punctured x).eventually (hfw x hx.1),
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x))]
      with y h1 h2
    rw [Function.comp_apply, (chartAt ℂ x).left_inv h2, hgR x hx.2, Pi.zero_apply, zero_add] at h1
    simp only [σ, Function.comp_apply, (chartAt ℂ x).left_inv h2, h1]
  obtain ⟨v, hv, hvf⟩ := exists_mem_polarSections (l := l) (v := fun b y => f y * s b y) hφ hn
    A.finite_toSet R.finite_toSet
    (fun b y hy hb => (hf y fun h => hy (.inl h)).mul (hsQ (fun h => hy (.inl h)) hb))
    (fun y z hz hy => by rw [hs.eq_zpow_mul y z hz hy, mul_left_comm])
    (fun x hx => (((g.2 x (hRA hx)).add (w.2 x (hRA hx))).congr (hfw x (hRA hx)).symm).mul (hσm x))
    (L := fun y => if y ∈ A then L y else f y * s (frameAt φ y) y)
    (fun x hx => by rw [if_pos (Finset.mem_coe.1 hx.1)]; exact hfL x hx) (fun y hy => if_neg hy)
    fun k => by
      have h1 : (node k).1 ∈ A := hA (.inl (.inl ⟨k, rfl⟩))
      have h2 : (node k).2 ∈ A := hA (.inl (.inr ⟨k, rfl⟩))
      rw [if_pos h1, if_pos h2, hLn k]
  refine ⟨v, hv, fun x hx => ⟨L x, (hL x (hRA hx)).congr' ?_⟩⟩
  filter_upwards [hfw x (hRA hx), eventually_chartAt_symm_notMem A.finite_toSet x,
    (tendsto_chartAt_symm_punctured x).eventually (mem_nhdsWithin_of_mem_nhds
      (eventually_ne_framePole hφ.continuous (ne_framePole_frameAt φ x)))] with z h1 h2 h3
  rw [hvf _ _ h2 h3, show f ((chartAt ℂ x).symm z) = _ from h1]
  simp only [σ, Function.comp_apply]
  ring

end Forms

/-- The residue of the product may be read off the polar part of the section. -/
theorem IsLineFrame.residueAt_lineProduct [Finite κ] (hs : IsLineFrame φ l s Q)
    (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hQ : Disjoint (Q : Set Y) (branches node)) (hA : branches node ∪ Q ⊆ A) {R : Set Y}
    (hv : v ∈ polarSections node φ l R) (θ : lineForms node φ (-l)) {x : Y} (hxA : x ∈ A)
    (hx : x ∉ branches node) {g : ℂ → ℂ} (hg : _root_.MeromorphicAt g (chartAt ℂ x x)) {c : ℂ}
    (hc : Tendsto (fun z => v (frameAt φ x) ((chartAt ℂ x).symm z) -
      g z * s (frameAt φ x) ((chartAt ℂ x).symm z)) (𝓝[≠] chartAt ℂ x x) (𝓝 c)) :
    residueAt (lineProduct φ v θ.1) x =
      residue (fun z => g z * (hs.toForms hφ hn hQ hA θ).1 (chartMem x) z) (chartAt ℂ x x) := by
  have hb := ne_framePole_frameAt φ x
  have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have hθ := analyticAt_of_mem_lineForms hφ.continuous θ.2 (b := frameAt φ x) (e := chartMem x)
    (z := chartAt ℂ x x) ⟨mem_chart_target ℂ x, by
      rw [mem_preimage, hxx]
      exact not_or.2 ⟨hx, hb⟩⟩
  have h1 : _root_.MeromorphicAt (v (frameAt φ x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    ((hv.1 _ x).1 hb).1
  -- the difference of the two products is holomorphic
  have h2 := ((continuous_sub_right (chartAt ℂ x x)).tendsto (chartAt ℂ x x)).mono_left
    (nhdsWithin_le_nhds (s := {chartAt ℂ x x}ᶜ)) |>.mul
      (hc.mul (hθ.continuousAt.tendsto.mono_left nhdsWithin_le_nhds))
  rw [sub_self, zero_mul] at h2
  obtain ⟨G, hG, hGv⟩ := exists_analyticAt_of_tendsto_mul (((h1.sub (hg.mul
    (hs.meromorphicAt hφ.continuous x))).mul hθ.meromorphicAt).eventually_analyticAt.mono
      fun z hz => hz.differentiableAt) h2
  have h3 := hg.mul (meromorphicAt_of_mem_simplePoleForms (hs.toForms hφ hn hQ hA θ).2 hxA)
  rw [← add_zero (residue _ _), ← residue_eq_zero_of_analyticAt hG]
  refine Eq.trans (residue_congr ?_) (residue_add h3 hG.meromorphicAt)
  have hev : ∀ u : Bool → Y → ℂ, (∀ y (z : ℂ), z ≠ 0 → φ y = z → u false y = z ^ l * u true y) →
      ∀ᶠ z in 𝓝[≠] chartAt ℂ x x, lineProduct φ u θ.1 (chartMem x) z =
        u (frameAt φ x) ((chartAt ℂ x).symm z) * θ.1 (frameAt φ x) (chartMem x) z := fun u hu =>
    nhdsWithin_le_nhds (lineProduct_eventuallyEq (e := chartMem x) hu θ.2 hφ.continuous
      (mem_chart_target ℂ x) (by rwa [hxx]))
  filter_upwards [hGv, hev v hv.2.1, hev s hs.eq_zpow_mul,
    eventually_chartAt_symm_notMem A.finite_toSet x] with z h4 h5 h6 h7
  refine h5.trans ?_
  rw [← h4, hs.toForms_apply hφ hn hQ hA θ h7, h6]
  simp only [Pi.mul_apply, Pi.sub_apply, Function.comp_apply]
  ring

end GromovWitten.FixedMaps
