/-
Division of differentials with values in a line bundle by a section.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.AssemblyForms
import Canon.Lemmas.GromovWitten.VirtualClass.FibreMultiplicity

/-!
# Division by `z - z₀`

Let `φ` be a map of a nodal curve to the sphere that is not ramified over the point `z₀`.  The
function `z - z₀` is a section of `O(1)` with a simple zero.  So the regular differentials with
values in `φ^* O(1)`, divided by it, are those with simple poles at the points over `z₀`.

## Main definitions

* `GromovWitten.FixedMaps.divideForm`: the quotient of a differential by `z - z₀`.
* `GromovWitten.FixedMaps.IsUnramifiedOver.divideForms`: the isomorphism.
-/

open Filter Function Set Topology OnePoint StableMappingClass.Moduli RiemannSurface
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace RiemannSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] {V : Set Y}
  {u : Y → ℂ} {η : atlas ℂ Y → ℂ → ℂ}

/-- The product of a function and a differential. -/
theorem mul_mem_formsOn (hu : ∀ y ∈ V, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u y) (hη : η ∈ formsOn V) :
    (fun e z => u (e.1.symm z) * η e z : atlas ℂ Y → ℂ → ℂ) ∈ formsOn V := by
  refine fun e e' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩
  · have h := differentiableAt_comp_symm (hu _ hz.2) e (e.1.map_target hz.1)
    rw [e.1.right_inv hz.1] at h
    exact h.differentiableWithinAt.mul ((hη e e').1 z hz)
  · exact mul_eq_zero_of_right _ ((hη e e').2.1 hz)
  · have h1 : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := symm_transition e e' hz
    change u _ * η e' z = u _ * η e _ * _
    rw [(hη e e').2.2 z hz, h1, mul_assoc]

end RiemannSurface

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {node : κ → Y × Y}
  {φ : Y → OnePoint ℂ} {z₀ : ℂ} {b : Bool} {q : OnePoint ℂ} {θ : Bool → atlas ℂ Y → ℂ → ℂ}

/-- One of the frames is defined at any point. -/
theorem exists_ne_framePole (q : OnePoint ℂ) : ∃ b, q ≠ framePole b := by
  by_cases h : q = ∞
  · exact ⟨true, h ▸ OnePoint.infty_ne_coe 0⟩
  · exact ⟨false, h⟩

/-- The section `z - z₀` of the line bundle `O(1)` in its two frames. -/
def frameSub (z₀ : ℂ) (b : Bool) (q : OnePoint ℂ) : ℂ :=
  if b then 1 - z₀ * chartInfty q else coordinate q - z₀

/-- The section `z - z₀` vanishes at `z₀`. -/
theorem frameSub_eq_zero_iff (hq : q ≠ framePole b) : frameSub z₀ b q = 0 ↔ q = z₀ := by
  induction q using OnePoint.rec with
  | infty =>
    cases b with
    | false => exact absurd rfl hq
    | true => simp [frameSub, chartInfty_apply]
  | coe c =>
    cases b with
    | false => simp [frameSub, sub_eq_zero]
    | true =>
      have hc : c ≠ 0 := fun h => hq (by rw [h]; rfl)
      have h : (1 : ℂ) - z₀ * c⁻¹ = 0 ↔ c = z₀ := by
        rw [sub_eq_zero, ← div_eq_mul_inv, eq_comm, div_eq_one_iff_eq hc, eq_comm]
      simpa [frameSub, chartInfty_apply, sphereInv_coe, hc] using h

/-- The section `z - z₀` in the two frames. -/
theorem frameSub_false (h : q ≠ framePole false) (h' : q ≠ framePole true) :
    frameSub z₀ false q = coordinate q * frameSub z₀ true q := by
  obtain ⟨c, rfl⟩ := OnePoint.ne_infty_iff_exists.1 h
  have hc : c ≠ 0 := fun h => h' (by rw [h]; rfl)
  simp [frameSub, chartInfty_apply, sphereInv_coe, hc, mul_sub, mul_left_comm c]

/-- The **quotient of a differential** with values in the pull back of `O(1)` **by `z - z₀`**, with
the value `0` at the points over `z₀`. -/
def divideForm (φ : Y → OnePoint ℂ) (z₀ : ℂ) :
    (Bool → atlas ℂ Y → ℂ → ℂ) →ₗ[ℂ] atlas ℂ Y → ℂ → ℂ where
  toFun θ e z := (φ (e.1.symm z)).elim (θ true e z) fun c => θ false e z / (c - z₀)
  map_add' θ η := by
    funext e z
    simp only [Pi.add_apply]
    cases φ (e.1.symm z) using OnePoint.rec
    exacts [rfl, add_div _ _ _]
  map_smul' c θ := by
    funext e z
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    cases φ (e.1.symm z) using OnePoint.rec
    exacts [rfl, mul_div_assoc _ _ _]

/-- The quotient in any frame. -/
theorem divideForm_apply (hθ : θ ∈ lineForms node φ 1) {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target)
    (hb : φ (e.1.symm z) ≠ framePole b) :
    divideForm φ z₀ θ e z = θ b e z / frameSub z₀ b (φ (e.1.symm z)) := by
  have h := hθ.2.1 e z hz
  change (φ (e.1.symm z)).elim _ _ = _
  generalize φ (e.1.symm z) = q at hb h
  induction q using OnePoint.rec with
  | infty =>
    cases b with
    | false => exact absurd rfl hb
    | true => simp [frameSub, chartInfty_apply]
  | coe c =>
    cases b with
    | false => simp [frameSub]
    | true =>
      have hc : c ≠ 0 := fun h => hb (by rw [h]; rfl)
      change θ false e z / frameSub z₀ false c = _
      rw [h c hc rfl, zpow_one, frameSub_false (OnePoint.coe_ne_infty c) hb, coordinate_coe,
        mul_div_mul_left _ _ hc]

/-- The quotients by `z - z₁` and by `z - z₀`. -/
theorem divideForm_eq_mul (z₁ : ℂ) (hθ : θ ∈ lineForms node φ 1) {e : atlas ℂ Y} {z : ℂ}
    (hz : z ∈ e.1.target) (hb : φ (e.1.symm z) ≠ framePole b) (h : φ (e.1.symm z) ≠ z₀) :
    divideForm φ z₁ θ e z = frameSub z₀ b (φ (e.1.symm z)) / frameSub z₁ b (φ (e.1.symm z)) *
      divideForm φ z₀ θ e z := by
  rw [divideForm_apply hθ hz hb, divideForm_apply hθ hz hb, div_mul_eq_mul_div,
    mul_div_cancel₀ _ (mt (frameSub_eq_zero_iff hb).1 h)]

variable [RiemannSurface Y]

omit [RiemannSurface Y] in
/-- The section `z - z₀` is holomorphic. -/
theorem mdifferentiableAt_frameSub (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {y : Y}
    (hb : φ y ≠ framePole b) : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun x => frameSub z₀ b (φ x)) y := by
  cases b with
  | false => exact (mdifferentiableAt_coordinate (hφ y) hb).sub mdifferentiableAt_const
  | true =>
    refine mdifferentiableAt_const.sub ((((mdifferentiableAt_atlas chartInfty_mem_atlas ?_).comp y
      (hφ y))).const_smul z₀)
    rw [chartInfty_source, mem_preimage]
    generalize φ y = q at hb
    induction q using OnePoint.rec with
    | infty => exact ⟨0, sphereInv_infty.symm⟩
    | coe c => exact ⟨c⁻¹, by rw [sphereInv_coe, if_neg fun h => hb (by rw [h]; rfl)]⟩

/-- The values of `z - z₀` near a point. -/
theorem tendsto_frameSub (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) {y : Y} (hb : φ y ≠ framePole b) :
    Tendsto (fun z => frameSub z₀ b (φ ((chartAt ℂ y).symm z))) (𝓝[≠] chartAt ℂ y y)
      (𝓝 (frameSub z₀ b (φ y))) := by
  have h := (differentiableAt_comp_symm (mdifferentiableAt_frameSub (z₀ := z₀) hφ hb)
    ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ (mem_chart_source ℂ y)).continuousAt.tendsto
  rw [Function.comp_apply, (chartAt ℂ y).left_inv (mem_chart_source ℂ y)] at h
  exact h.mono_left nhdsWithin_le_nhds

omit [RiemannSurface Y] in
/-- The frames are defined near a point where they are. -/
theorem eventually_ne_framePole_symm (hφ : Continuous φ) {y : Y} (hb : φ y ≠ framePole b) :
    ∀ᶠ z in 𝓝[≠] chartAt ℂ y y, z ∈ (chartAt ℂ y).target ∧
      φ ((chartAt ℂ y).symm z) ≠ framePole b := by
  filter_upwards [mem_nhdsWithin_of_mem_nhds ((chartAt ℂ y).open_target.mem_nhds
      (mem_chart_target ℂ y)), (tendsto_chartAt_symm_punctured y).eventually
      (mem_nhdsWithin_of_mem_nhds ((isOpen_ne.preimage hφ).mem_nhds hb))] with z h1 h2
  exact ⟨h1, h2⟩

/-- The residues of the quotient by `z - z₀`, off the points over `z₀`. -/
theorem hasSimpleResidue_divideForm (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hθ : θ ∈ lineForms node φ 1) {y : Y} (hb : φ y ≠ framePole b) (hy : φ y ≠ z₀) {r : ℂ}
    (hr : HasSimpleResidue (θ b) y r) :
    HasSimpleResidue (divideForm φ z₀ θ) y (r / frameSub z₀ b (φ y)) := by
  refine (Tendsto.div hr (tendsto_frameSub hφ hb) (mt (frameSub_eq_zero_iff hb).1 hy)).congr' ?_
  filter_upwards [eventually_ne_framePole_symm hφ.continuous hb] with z hz
  rw [divideForm_apply (e := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩) hθ hz.1 hz.2]
  exact mul_div_assoc _ _ _

/-- A map `φ` of a nodal curve to the sphere is **not ramified over `z₀`**: over `z₀` there are
finitely many points, none of them a branch of a node, and `φ - z₀` has simple zeros there. -/
structure IsUnramifiedOver (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (z₀ : ℂ) : Prop where
  mdifferentiable : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ
  node_eq : ∀ k, φ (node k).1 = φ (node k).2
  finite : (φ ⁻¹' {(z₀ : OnePoint ℂ)}).Finite
  notMem_branches : ∀ y, φ y = z₀ → y ∉ branches node
  order_eq_one : ∀ y, φ y = z₀ → RiemannSurface.order (fun x => coordinate (φ x) - z₀) y = 1

namespace IsUnramifiedOver

variable [Finite κ]

/-- The quotient by `z - z₀` has simple poles over `z₀`. -/
theorem exists_hasSimpleResidue (h : IsUnramifiedOver node φ z₀) (hθ : θ ∈ lineForms node φ 1)
    {y : Y} (hy : φ y = z₀) : ∃ r, HasSimpleResidue (divideForm φ z₀ θ) y r := by
  set e : atlas ℂ Y := ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩
  have hb : φ y ≠ framePole false := by rw [hy]; exact OnePoint.coe_ne_infty z₀
  have hey : e.1.symm (e.1 y) = y := e.1.left_inv (mem_chart_source ℂ y)
  have hm : _root_.MeromorphicAt ((fun x => coordinate (φ x) - z₀) ∘ (chartAt ℂ y).symm)
      (chartAt ℂ y y) := (order_coordinate h.mdifferentiable y).1.sub (MeromorphicAt.const _ _)
  obtain ⟨g, hg, hg0, hgz⟩ := (meromorphicOrderAt_eq_int_iff (n := 1) hm).1 (h.order_eq_one y hy)
  have hθa := analyticAt_of_mem_lineForms h.mdifferentiable.continuous hθ (b := false) (e := e)
    (z := e.1 y) ⟨mem_chart_target ℂ y, by
      rw [mem_preimage, hey]
      exact not_or.2 ⟨h.notMem_branches y hy, hb⟩⟩
  refine ⟨θ false e (e.1 y) / g (e.1 y), ((hθa.continuousAt.div hg.continuousAt
    hg0).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_⟩
  filter_upwards [eventually_ne_framePole_symm h.mdifferentiable.continuous hb, hgz,
    self_mem_nhdsWithin] with z h1 h2 h3
  have h4 : frameSub z₀ false (φ (e.1.symm z)) = (z - e.1 y) * g z := by
    simpa [frameSub] using h2
  rw [divideForm_apply (e := e) hθ h1.1 h1.2, h4]
  change θ false e z / g z = (z - e.1 y) * (θ false e z / ((z - e.1 y) * g z))
  rw [← mul_div_assoc, mul_div_mul_left _ _ (sub_ne_zero.2 h3)]

/-- The quotient by `z - z₀` is a differential with simple poles over `z₀`. -/
theorem divideForm_mem (h : IsUnramifiedOver node φ z₀) (hθ : θ ∈ lineForms node φ 1) :
    divideForm φ z₀ θ ∈ poleForms node (φ ⁻¹' {(z₀ : OnePoint ℂ)}) := by
  have hc := h.mdifferentiable.continuous
  refine ⟨fun e e' => ⟨fun z hz => ?_, fun z hz => ?_, fun z hz => ?_⟩, fun k => ?_,
    fun y hy => h.exists_hasSimpleResidue hθ hy⟩
  · obtain ⟨b, hb⟩ := exists_ne_framePole (φ (e.1.symm z))
    have hd := (analyticAt_of_mem_lineForms hc hθ (b := b) (e := e) (z := z)
      ⟨hz.1, not_or.2 ⟨fun h => hz.2 (.inl h), hb⟩⟩).differentiableAt
    have hs := differentiableAt_comp_symm (mdifferentiableAt_frameSub (z₀ := z₀) h.mdifferentiable
      hb) e (e.1.map_target hz.1)
    rw [e.1.right_inv hz.1] at hs
    have hne := mt (frameSub_eq_zero_iff hb).1 fun h => hz.2 (.inr h)
    refine ((hd.div hs hne).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [e.1.open_target.mem_nhds hz.1, (e.1.continuousAt_symm hz.1).preimage_mem_nhds
      ((isOpen_ne.preimage hc).mem_nhds hb)] with w hw1 hw2
    exact divideForm_apply hθ hw1 hw2
  · by_cases hzt : z ∈ e.1.target
    · obtain ⟨b, hb⟩ := exists_ne_framePole (φ (e.1.symm z))
      rw [divideForm_apply hθ hzt hb]
      rcases not_not.1 fun h => hz ⟨hzt, h⟩ with hy | hy
      · rw [(hθ.1 b e e).2.1 fun h => h.2 (.inl hy), Pi.zero_apply, zero_div]
      · rw [(frameSub_eq_zero_iff hb).2 hy, div_zero, Pi.zero_apply]
    · have h0 b : θ b e z = 0 := (hθ.1 b e e).2.1 fun h => hzt h.1
      change (φ (e.1.symm z)).elim (θ true e z) (fun c => θ false e z / (c - z₀)) = 0
      cases φ (e.1.symm z) using OnePoint.rec
      exacts [h0 true, (congrArg (· / _) (h0 false)).trans (zero_div _)]
  · obtain ⟨b, hb⟩ := exists_ne_framePole (φ (e'.1.symm z))
    have h1 : e.1.symm ((e'.1.symm.trans e.1) z) = e'.1.symm z := symm_transition e e' hz
    have h2 : (e'.1.symm.trans e.1) z ∈ e.1.target := e.1.map_source hz.2
    rw [divideForm_apply hθ hz.1 hb, divideForm_apply hθ h2 (h1 ▸ hb), (hθ.1 b e e').2.2 z hz, h1,
      mul_div_right_comm]
  · obtain ⟨b, hb⟩ := exists_ne_framePole (φ (node k).1)
    obtain ⟨r, h1, h2⟩ := hθ.2.2 b k hb
    have hne : φ (node k).1 ≠ z₀ := fun h' => h.notMem_branches _ h' (.inl ⟨k, rfl⟩)
    refine ⟨_, hasSimpleResidue_divideForm h.mdifferentiable hθ hb hne h1, ?_⟩
    rw [h.node_eq] at hb hne
    rw [← neg_div, h.node_eq]
    exact hasSimpleResidue_divideForm h.mdifferentiable hθ hb hne h2

/-- A differential is determined by its quotient. -/
theorem eq_zero_of_divideForm (h : IsUnramifiedOver node φ z₀) (hθ : θ ∈ lineForms node φ 1)
    (h0 : divideForm φ z₀ θ = 0) : θ = 0 := by
  refine eq_zero_off_finite_of_mem_lineForms h.mdifferentiable.continuous hθ h.finite
    fun b e z hz hzS => ?_
  by_cases hb : φ (e.1.symm z) = framePole b
  · exact (hθ.1 b e e).2.1 fun h => h.2 (.inr hb)
  · have h1 := divideForm_apply (z₀ := z₀) hθ hz hb
    rw [h0] at h1
    exact (div_eq_zero_iff.1 h1.symm).resolve_right (mt (frameSub_eq_zero_iff hb).1 hzS)

/-- **Every differential with simple poles over `z₀`** is a quotient by `z - z₀`. -/
theorem exists_divideForm_eq (h : IsUnramifiedOver node φ z₀) {η : atlas ℂ Y → ℂ → ℂ}
    (hη : η ∈ poleForms node (φ ⁻¹' {(z₀ : OnePoint ℂ)})) :
    ∃ θ ∈ lineForms node φ 1, divideForm φ z₀ θ = η := by
  have hc := h.mdifferentiable.continuous
  set S := φ ⁻¹' {(z₀ : OnePoint ℂ)}
  have hO b : IsOpen (formPoles node φ b)ᶜ := (isClosed_formPoles node hc b).isOpen_compl
  have hV b : IsOpen (formPoles node φ b ∪ S)ᶜ :=
    ((isClosed_formPoles node hc b).union h.finite.isClosed).isOpen_compl
  -- the products with the section
  have hω b := mul_mem_formsOn (u := fun y => frameSub z₀ b (φ y)) (V := (formPoles node φ b ∪ S)ᶜ)
    (fun y hy => mdifferentiableAt_frameSub h.mdifferentiable fun h' => hy (.inl (.inr h')))
    (indicator_mem_formsOn hη.1
      (compl_subset_compl.2 (union_subset_union_left S subset_union_left)))
  -- the residues of the products
  have hres b {y : Y} (hy : φ y ≠ framePole b) {r : ℂ} (hr : HasSimpleResidue η y r)
      {ω : atlas ℂ Y → ℂ → ℂ} (hω : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target,
        φ (e.1.symm z) ≠ framePole b → e.1.symm z ∉ S →
          ω e z = frameSub z₀ b (φ (e.1.symm z)) * η e z) :
      HasSimpleResidue ω y (frameSub z₀ b (φ y) * r) := by
    refine ((tendsto_frameSub (z₀ := z₀) h.mdifferentiable hy).mul hr).congr' ?_
    filter_upwards [eventually_ne_framePole_symm hc hy,
      (tendsto_chartAt_symm_punctured y).eventually (mem_nhdsWithin_of_mem_nhds
        ((h.finite.sdiff (t := {y})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
      (tendsto_chartAt_symm_punctured y).eventually self_mem_nhdsWithin] with z h1 h2 h3
    rw [hω ⟨chartAt ℂ y, chart_mem_atlas ℂ y⟩ z h1.1 h1.2 fun h4 => h2 ⟨h4, h3⟩]
    ring
  have h0 {e : atlas ℂ Y} {z : ℂ} (hz : e.1.symm z ∈ branches node ∪ S) : η e z = 0 :=
    (hη.1 e e).2.1 fun h => h.2 hz
  choose θ hθ hθω using fun b => exists_mem_formsOn (hV b) (hO b)
    (h.finite.subset fun y hy => (not_not.1 hy.2).resolve_left hy.1) (hω b) fun y hy => by
      have hyS : φ y = z₀ := (not_not.1 hy.2).resolve_left hy.1
      have hyb : φ y ≠ framePole b := fun h' => hy.1 (.inr h')
      obtain ⟨r, hr⟩ := hη.2.2 y hyS
      have h1 := hres b hyb hr (ω := fun e z => frameSub z₀ b (φ (e.1.symm z)) *
        (e.1.symm ⁻¹' (formPoles node φ b ∪ S)ᶜ).indicator (η e) z) fun e z hz hzb hzS => by
          by_cases hz' : e.1.symm z ∈ branches node
          · rw [h0 (.inl hz'), indicator_apply_eq_zero.2 fun _ => h0 (.inl hz')]
          · rw [indicator_of_mem]
            rintro ((h | h) | h)
            exacts [hz' h, hzb h, hzS h]
      rwa [(frameSub_eq_zero_iff hyb).2 hyS, zero_mul] at h1
  have hval b (e : atlas ℂ Y) (z : ℂ) (hz : z ∈ e.1.target) (hzb : φ (e.1.symm z) ≠ framePole b)
      (hzS : e.1.symm z ∉ S) : θ b e z = frameSub z₀ b (φ (e.1.symm z)) * η e z := by
    by_cases hz' : e.1.symm z ∈ branches node
    · rw [h0 (.inl hz'), mul_zero]
      exact (hθ b e e).2.1 fun h => h.2 (.inl hz')
    · have h1 : e.1.symm z ∉ formPoles node φ b := not_or.2 ⟨hz', hzb⟩
      have h2 : e.1.symm z ∈ (formPoles node φ b ∪ S)ᶜ := not_or.2 ⟨h1, hzS⟩
      rw [hθω b e z hz h2 h1, indicator_of_mem (s := e.1.symm ⁻¹' (formPoles node φ b ∪ S)ᶜ) h2]
  have hmem : θ ∈ lineForms node φ 1 := by
    refine ⟨hθ, fun e z hz c hc' hzc => ?_, fun b k hb => ?_⟩
    · by_cases hzb : e.1.symm z ∈ branches node
      · exact ((hθ false e e).2.1 fun h => h.2 (.inl hzb)).trans
          (((congrArg _ ((hθ true e e).2.1 fun h => h.2 (.inl hzb))).trans (mul_zero _)).symm)
      have hb b : φ (e.1.symm z) ≠ framePole b := by
        rw [hzc]
        cases b
        exacts [OnePoint.coe_ne_infty c, fun h => hc' (OnePoint.coe_injective h)]
      have ha b : ContinuousAt (θ b e) z := ((hθ b e e).1.differentiableAt
        ((e.1.isOpen_inter_preimage_symm (hO b)).mem_nhds ⟨hz, not_or.2 ⟨hzb, hb b⟩⟩)).continuousAt
      have hu := (differentiableAt_comp_symm (mdifferentiableAt_coordinate (h.mdifferentiable _)
        (hb false)) e (e.1.map_target hz)).continuousAt
      rw [e.1.right_inv hz] at hu
      have h1 : coordinate (φ (e.1.symm z)) = c := by rw [hzc, coordinate_coe]
      rw [zpow_one, ← h1]
      refine tendsto_nhds_unique ((ha false).tendsto.mono_left (nhdsWithin_le_nhds (s := {z}ᶜ)))
        (((hu.mul (ha true)).tendsto.mono_left nhdsWithin_le_nhds).congr' ?_)
      have hnear b := (e.1.continuousAt_symm hz).preimage_mem_nhds
        ((isOpen_ne.preimage hc).mem_nhds (hb b))
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hnear false),
        mem_nhdsWithin_of_mem_nhds (hnear true),
        mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).preimage_mem_nhds
          ((h.finite.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
        mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz), self_mem_nhdsWithin]
        with w h2 h3 h4 h5 h6
      have hwS : e.1.symm w ∉ S := fun h7 => h4 ⟨h7, fun h8 => h6 (e.1.symm.injOn h5 hz h8)⟩
      rw [hval false e w h5 h2 hwS]
      change coordinate (φ (e.1.symm w)) * θ true e w = _
      rw [hval true e w h5 h3 hwS, ← mul_assoc, frameSub_false h2 h3]
    · obtain ⟨r, h1, h2⟩ := hη.2.1 k
      refine ⟨_, hres b hb h1 (hval b), ?_⟩
      rw [h.node_eq] at hb
      rw [h.node_eq, ← mul_neg]
      exact hres b hb h2 (hval b)
  refine ⟨θ, hmem, funext fun e => funext fun z => ?_⟩
  by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S)ᶜ
  · obtain ⟨b, hb⟩ := exists_ne_framePole (φ (e.1.symm z))
    have hzS : φ (e.1.symm z) ≠ z₀ := fun h => hz.2 (.inr h)
    rw [divideForm_apply hmem hz.1 hb, hval b e z hz.1 hb hzS,
      mul_div_cancel_left₀ _ (mt (frameSub_eq_zero_iff hb).1 hzS)]
  · rw [((h.divideForm_mem hmem).1 e e).2.1 hz, (hη.1 e e).2.1 hz]

/-- **Division by `z - z₀`** is an isomorphism of the regular differentials with values in
`φ^* O(1)` and the differentials with simple poles at the points over `z₀`. -/
def divideForms (h : IsUnramifiedOver node φ z₀) :
    lineForms node φ 1 ≃ₗ[ℂ] poleForms node (φ ⁻¹' {(z₀ : OnePoint ℂ)}) :=
  .ofBijective ((divideForm φ z₀ ∘ₗ Submodule.subtype _).codRestrict _ fun θ =>
      h.divideForm_mem θ.2)
    ⟨(injective_iff_map_eq_zero _).2 fun θ hθ => Subtype.ext (h.eq_zero_of_divideForm θ.2
      (congrArg Subtype.val hθ)), fun η => by
        obtain ⟨θ, hθ, hη⟩ := h.exists_divideForm_eq η.2
        exact ⟨⟨θ, hθ⟩, Subtype.ext hη⟩⟩

theorem coe_divideForms (h : IsUnramifiedOver node φ z₀) (θ : lineForms node φ 1) :
    (h.divideForms θ : atlas ℂ Y → ℂ → ℂ) = divideForm φ z₀ θ :=
  rfl

end IsUnramifiedOver

end GromovWitten.FixedMaps
