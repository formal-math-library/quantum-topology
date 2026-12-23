/-
Differentials of a nodal curve with values in a line bundle and poles at marked points.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.SerreDuality

/-!
# Differentials with poles at marked points

Let `φ` be a map of a nodal curve to the sphere.  The regular differentials with values in the line
bundle `φ^* O(l)` may also be allowed to have simple poles at the points of a finite set `S`, with
any residues.  Their products with the sections of `φ^* O(-l)` are differentials on the
normalisation, for which the residue theorem holds.

## Main definitions

* `GromovWitten.FixedMaps.markForms`: the differentials with poles in `S`.
* `GromovWitten.FixedMaps.markResidues`: the residues at the points of `S`.
* `GromovWitten.FixedMaps.toMarkForms`: the regular differentials among them.
* `GromovWitten.FixedMaps.markPairing`: the sum of the residues of the products.

## Main results

* `GromovWitten.FixedMaps.range_toMarkForms`: the differentials without residues in `S`.
* `GromovWitten.FixedMaps.sum_residueAt_markProduct`: the residue theorem.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {R S : Set Y} {v : Bool → Y → ℂ}
  {θ : Bool → atlas ℂ Y → ℂ → ℂ}

/-- The **regular differentials with values in `φ^* O(l)` and poles in `S`**: pairs of differentials
as in `GromovWitten.FixedMaps.lineForms` that may also have simple poles at the points of `S`, with
any residues. -/
def markForms (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (l : ℤ) (S : Set Y) :
    Submodule ℂ (Bool → atlas ℂ Y → ℂ → ℂ) where
  carrier := {θ | (∀ b, θ b ∈ formsOn (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ) ∧
    (∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, ∀ c : ℂ, c ≠ 0 → φ (e.1.symm z) = c →
      θ false e z = c ^ l * θ true e z) ∧
    (∀ b k, φ (node k).1 ≠ framePole b → ∃ r,
      HasSimpleResidue (θ b) (node k).1 r ∧ HasSimpleResidue (θ b) (node k).2 (-r)) ∧
    ∀ b, ∀ x ∈ S, φ x ≠ framePole b → ∃ r, HasSimpleResidue (θ b) x r}
  zero_mem' := by
    refine ⟨fun b => zero_mem _, fun e z _ c _ _ => ?_, fun b k _ => ⟨0, ?_⟩,
      fun b x _ _ => ⟨0, ?_⟩⟩
    · simp only [Pi.zero_apply, mul_zero]
    all_goals
      simp only [HasSimpleResidue, Pi.zero_apply, mul_zero, neg_zero, tendsto_const_nhds_iff,
        and_self]
  add_mem' {θ η} hθ hη := by
    refine ⟨fun b => add_mem (hθ.1 b) (hη.1 b), fun e z hz c hc h => ?_, fun b k h => ?_,
      fun b x hx h => ?_⟩
    · simp only [Pi.add_apply, hθ.2.1 e z hz c hc h, hη.2.1 e z hz c hc h, mul_add]
    · obtain ⟨⟨r, h₁, h₂⟩, ⟨s, h₃, h₄⟩⟩ := And.intro (hθ.2.2.1 b k h) (hη.2.2.1 b k h)
      refine ⟨r + s, (h₁.add h₃).congr fun z => ?_, ?_⟩
      · simp only [Pi.add_apply, mul_add]
      · rw [neg_add]
        exact (h₂.add h₄).congr fun z => by simp only [Pi.add_apply, mul_add]
    · obtain ⟨⟨r, hr⟩, s, hs⟩ := And.intro (hθ.2.2.2 b x hx h) (hη.2.2.2 b x hx h)
      exact ⟨r + s, (hr.add hs).congr fun z => by simp only [Pi.add_apply, mul_add]⟩
  smul_mem' a θ hθ := by
    refine ⟨fun b => Submodule.smul_mem _ a (hθ.1 b), fun e z hz c hc h => ?_, fun b k h => ?_,
      fun b x hx h => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, hθ.2.1 e z hz c hc h, mul_left_comm]
    · obtain ⟨r, h₁, h₂⟩ := hθ.2.2.1 b k h
      refine ⟨a * r, (h₁.const_mul a).congr fun z => ?_, ?_⟩
      · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
      · rw [← mul_neg]
        exact (h₂.const_mul a).congr fun z => by
          simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]
    · obtain ⟨r, hr⟩ := hθ.2.2.2 b x hx h
      exact ⟨a * r, (hr.const_mul a).congr fun z => by
        simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm]⟩

variable (node φ l S) in
/-- The **residues** at the points of `S`, in a frame that is defined there. -/
def markResidues : markForms node φ l S →ₗ[ℂ] S → ℂ where
  toFun θ x := (θ.2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose
  map_add' θ η := funext fun x =>
    ((θ + η).2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose_spec.unique
      (((θ.2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose_spec.add
        (η.2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose_spec).congr fun z => by
          simp [mul_add])
  map_smul' c θ := funext fun x =>
    ((c • θ).2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose_spec.unique
      (((θ.2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose_spec.const_mul c).congr fun z => by
        simp [mul_left_comm])

theorem hasSimpleResidue_markResidues (θ : markForms node φ l S) (x : S) :
    HasSimpleResidue (θ.1 (frameAt φ x)) x (markResidues node φ l S θ x) :=
  (θ.2.2.2.2 _ x x.2 (ne_framePole_frameAt φ _)).choose_spec

variable [RiemannSurface Y]

section Product

variable {b : Bool} {e e' : atlas ℂ Y} {z : ℂ} {x : Y}
  (hv : ∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y)
  (hθ : θ ∈ markForms node φ (-l) S)

include hθ

omit [RiemannSurface Y] in
theorem markProduct_transition (hz : z ∈ (e'.1.symm.trans e.1).source) :
    lineProduct φ v θ e' z =
      lineProduct φ v θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
  simp only [lineProduct, symm_transition e e' hz]
  rw [(hθ.1 _ e e').2.2 z hz, mul_assoc]

include hv

omit [RiemannSurface Y] in
/-- The product may be read in any frame. -/
theorem markProduct_apply (hz : z ∈ e.1.target) (hb : φ (e.1.symm z) ≠ framePole b) :
    lineProduct φ v θ e z = v b (e.1.symm z) * θ b e z := by
  have h := ne_framePole_frameAt φ (e.1.symm z)
  rw [lineProduct, eq_frameRatio_mul (u := fun b => v b (e.1.symm z)) (hv _) h hb,
    eq_frameRatio_mul (u := fun b => θ b e z) (hθ.2.1 e z hz) h hb, mul_mul_mul_comm,
    frameRatio_mul_neg h hb, one_mul]

omit [RiemannSurface Y] in
theorem markProduct_eventuallyEq (hφ : Continuous φ) (hz : z ∈ e.1.target)
    (hb : φ (e.1.symm z) ≠ framePole b) :
    lineProduct φ v θ e =ᶠ[𝓝 z] fun w => v b (e.1.symm w) * θ b e w := by
  filter_upwards [e.1.open_target.mem_nhds hz,
    (e.1.continuousAt_symm hz).eventually (eventually_ne_framePole hφ hb)] with w h1 h2
  exact markProduct_apply hv hθ h1 h2

omit [RiemannSurface Y] in
/-- The residue of the product. -/
theorem hasSimpleResidue_markProduct (hφ : Continuous φ) (hb : φ x ≠ framePole b)
    (hvx : ContinuousAt (v b) x) {r : ℂ} (hr : HasSimpleResidue (θ b) x r) :
    HasSimpleResidue (lineProduct φ v θ) x (v b x * r) := by
  have hx : (chartMem x).1.symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h1 := hvx.tendsto.comp ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
  refine (h1.mul hr).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (markProduct_eventuallyEq (e := chartMem x) hv hθ hφ
    (mem_chart_target ℂ x) (by rwa [hx]))] with z hz
  rw [hz]
  exact mul_left_comm _ _ _

end Product

variable [Finite κ] {e : atlas ℂ Y} {z : ℂ} {x : Y}

/-- The coefficients of a differential are analytic. -/
theorem analyticAt_of_mem_markForms (hφ : Continuous φ) (hS : S.Finite)
    (hθ : θ ∈ markForms node φ l S) {b : Bool} (hz : z ∈ e.1.target)
    (hzS : e.1.symm z ∉ branches node ∪ S) (hb : φ (e.1.symm z) ≠ framePole b) :
    AnalyticAt ℂ (θ b e) z :=
  (hθ.1 b e e).1.analyticAt ((e.1.isOpen_inter_preimage_symm
    (((((finite_range _).union (finite_range _)).union hS).isClosed).union
      (isClosed_singleton.preimage hφ)).isOpen_compl).mem_nhds ⟨hz, not_or.2 ⟨hzS, hb⟩⟩)

theorem meromorphicAt_of_mem_markForms (hφ : Continuous φ) (hS : S.Finite)
    (hθ : θ ∈ markForms node φ l S) {b : Bool} (hx : x ∉ branches node)
    (hb : φ x ≠ framePole b) : _root_.MeromorphicAt (θ b (chartMem x)) (chartAt ℂ x x) := by
  have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  by_cases hxS : x ∈ S
  · obtain ⟨r, hr⟩ := hθ.2.2.2 b x hxS hb
    obtain ⟨G, hG, -, h⟩ := exists_eq_div_of_tendsto (by
      filter_upwards [eventually_chartAt_symm_notMem
          (((finite_range _).union (finite_range _)).union hS : (branches node ∪ S).Finite) x,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x)),
        ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
          (eventually_ne_framePole hφ hb)] with z h1 h2 h3
      exact (analyticAt_of_mem_markForms hφ hS hθ (e := chartMem x) h2 h1 h3).differentiableAt) hr
    exact (hG.meromorphicAt.div (by fun_prop)).congr h.symm
  · exact (analyticAt_of_mem_markForms hφ hS hθ (mem_chart_target ℂ x)
      (by rw [hxx]; exact not_or.2 ⟨hx, hxS⟩) (by rwa [hxx])).meromorphicAt

/-- The product is holomorphic where the section and the differential are. -/
theorem analyticAt_markProduct (hφ : Continuous φ) (hS : S.Finite)
    (hv : ∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y)
    (hθ : θ ∈ markForms node φ (-l) S) (hz : z ∈ e.1.target)
    (hzS : e.1.symm z ∉ branches node ∪ S) (hd : ∀ᶠ y in 𝓝 (e.1.symm z), ∀ b, φ y ≠ framePole b →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v b) y) : AnalyticAt ℂ (lineProduct φ v θ e) z := by
  have hb := ne_framePole_frameAt φ (e.1.symm z)
  refine ((analyticAt_comp_symm e hz ?_).mul (analyticAt_of_mem_markForms hφ hS hθ hz hzS
    hb)).congr (markProduct_eventuallyEq hv hθ hφ hz hb).symm
  filter_upwards [hd, eventually_ne_framePole hφ hb] with y h1 h2 using h1 _ h2

/-- The product is meromorphic off the branches of the nodes. -/
theorem meromorphicAt_markProduct (hφ : Continuous φ) (hS : S.Finite)
    (hv : v ∈ polarSections node φ l R) (hθ : θ ∈ markForms node φ (-l) S)
    (hx : x ∉ branches node) :
    _root_.MeromorphicAt (lineProduct φ v θ (chartMem x)) (chartAt ℂ x x) := by
  have hb := ne_framePole_frameAt φ x
  have h1 : _root_.MeromorphicAt (v (frameAt φ x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    ((hv.1 _ x).1 hb).1
  exact (h1.mul (meromorphicAt_of_mem_markForms hφ hS hθ hx hb)).congr
    ((markProduct_eventuallyEq (e := chartMem x) hv.2.1 hθ hφ (mem_chart_target ℂ x) (by
      rwa [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)])).symm.filter_mono nhdsWithin_le_nhds)

/-- A simple residue is the residue. -/
theorem residueAt_eq_of_hasSimpleResidue {η : atlas ℂ Y → ℂ → ℂ} {A : Set Y} (hA : A.Finite)
    (hη : ∀ (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ A → AnalyticAt ℂ (η e) z) {r : ℂ}
    (hr : HasSimpleResidue η x r) :
    _root_.MeromorphicAt (η (chartMem x)) (chartAt ℂ x x) ∧ residueAt η x = r := by
  obtain ⟨G, hG, hGr, h⟩ := exists_eq_div_of_tendsto (by
    filter_upwards [eventually_chartAt_symm_notMem hA x,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
      with z h1 h2
    exact (hη (chartMem x) z h2 h1).differentiableAt) hr
  exact ⟨(hG.meromorphicAt.div (by fun_prop)).congr h.symm,
    (residue_congr h).trans ((residue_div_sub hG).trans hGr)⟩

/-- **The residue theorem** for the product of a section with poles and a differential with poles
at marked points. -/
theorem sum_residueAt_markProduct [CompactSpace Y] (hφ : Continuous φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {T : Finset Y} (hT : Disjoint (branches node) T) (hST : S ⊆ T)
    (hv : v ∈ polarSections node φ l T) (hθ : θ ∈ markForms node φ (-l) S) :
    ∑ x ∈ T, residueAt (lineProduct φ v θ) x = 0 := by
  classical
  have := Fintype.ofFinite κ
  have hS : S.Finite := T.finite_toSet.subset hST
  set B : κ × Bool → Y := fun p => if p.2 then (node p.1).2 else (node p.1).1
  have hB : ∀ p, B p ∈ branches node := by
    rintro ⟨k, _ | _⟩
    exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩]
  have hB' : ∀ {x}, x ∈ branches node → x ∈ Finset.univ.image B := by
    rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [Finset.mem_image_of_mem B (Finset.mem_univ (k, false)),
      Finset.mem_image_of_mem B (Finset.mem_univ (k, true))]
  have hd : ∀ y ∉ T, ∀ᶠ x in 𝓝 y, ∀ b, φ x ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v b) x :=
    fun y hy => by
      filter_upwards [T.finite_toSet.isClosed.isOpen_compl.mem_nhds hy] with x hx b hb
      exact ((hv.1 b x).1 hb).2 hx
  set η := lineProduct φ v θ
  have ha : ∀ (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ T ∪ Finset.univ.image B →
      AnalyticAt ℂ (η e) z := fun e z hz h => by
    rw [Finset.mem_union, not_or] at h
    exact analyticAt_markProduct hφ hS hv.2.1 hθ hz
      (fun h' => h'.elim (fun h' => h.2 (hB' h')) fun h' => h.1 (hST h')) (hd _ h.1)
  have hres : ∀ {x r}, HasSimpleResidue η x r → _root_.MeromorphicAt (η (chartMem x))
      (chartAt ℂ x x) ∧ residueAt η x = r := fun hr =>
    residueAt_eq_of_hasSimpleResidue (T ∪ Finset.univ.image B).finite_toSet ha hr
  -- the residues at the branches
  have hk : ∀ k, ∃ r, HasSimpleResidue η (node k).1 r ∧ HasSimpleResidue η (node k).2 (-r) :=
    fun k => by
      have h1 : ∀ {b x r}, x ∈ branches node → φ x ≠ framePole b → HasSimpleResidue (θ b) x r →
          HasSimpleResidue η x (v b x * r) := fun {b x r} hx hb hr =>
        hasSimpleResidue_markProduct hv.2.1 hθ hφ hb
          (((hv.1 b x).1 hb).2 (disjoint_left.1 hT hx)).continuousAt hr
      have h2 := ne_framePole_frameAt φ (node k).1
      obtain ⟨r, hr, hr'⟩ := hθ.2.2.1 _ k h2
      refine ⟨_, h1 (.inl ⟨k, rfl⟩) h2 hr, ?_⟩
      have h3 := h1 (x := (node k).2) (.inr ⟨k, rfl⟩) (hn k ▸ h2) hr'
      rwa [mul_neg, ← hv.2.2] at h3
  choose r hr hr' using hk
  have hk' : ∀ p, HasSimpleResidue η (B p) (if p.2 then -r p.1 else r p.1) := by
    rintro ⟨k, _ | _⟩
    exacts [hr k, hr' k]
  have hsum := sum_residueAt_eq_zero (T ∪ Finset.univ.image B) ha
    (fun e e' z hz _ => markProduct_transition hθ hz) fun x hx => by
      obtain hx | hx := Finset.mem_union.1 hx
      · exact meromorphicAt_markProduct hφ hS hv hθ (disjoint_right.1 hT hx)
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hres (hk' p)).1
  rw [Finset.sum_union, Finset.sum_image fun p _ q _ h => hinj h, Fintype.sum_prod_type] at hsum
  · rw [← hsum, eq_comm]
    refine add_eq_left.2 (Finset.sum_eq_zero fun k _ => ?_)
    rw [Fintype.sum_bool, (hres (hk' _)).2, (hres (hk' _)).2]
    simp
  · refine Finset.disjoint_left.2 fun x hx hxB => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hxB
    exact disjoint_left.1 hT (hB p) hx

omit [RiemannSurface Y] [Finite κ] in
/-- The residue in another frame. -/
theorem hasSimpleResidue_frameRatio (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hθ : θ ∈ markForms node φ l S) {b b' : Bool} {r : ℂ} (hb : φ x ≠ framePole b)
    (hb' : φ x ≠ framePole b') (hr : HasSimpleResidue (θ b') x r) :
    HasSimpleResidue (θ b) x (frameRatio l b b' (φ x) * r) := by
  have h1 := (mdifferentiableAt_frameRatio (l := l) hφ hb hb').continuousAt.tendsto.comp
    ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
  refine (h1.mul hr).congr' ?_
  filter_upwards [((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds).eventually
      ((eventually_ne_framePole hφ.continuous hb).and
        (eventually_ne_framePole hφ.continuous hb')),
    mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
    with z hz hzt
  have h2 := eq_frameRatio_mul (u := fun b => θ b (chartMem x) z)
    (hθ.2.1 (chartMem x) z hzt) hz.1 hz.2
  simp only [Function.comp_apply]
  rw [mul_left_comm]
  exact congrArg _ h2.symm

omit [RiemannSurface Y] [Finite κ] in
theorem indicator_markPoles (hθ : θ ∈ lineForms node φ l) {b : Bool} (hzS : e.1.symm z ∉ S) :
    (e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ).indicator (θ b e) z = θ b e z := by
  by_cases hzb : e.1.symm z ∈ branches node ∪ S ∪ φ ⁻¹' {framePole b}
  · refine (indicator_of_notMem (not_not.2 hzb) _).trans ((hθ.1 b e e).2.1 fun h => h.2 ?_).symm
    exact hzb.imp_left fun h => h.resolve_right hzS
  · exact indicator_of_mem (s := e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ) hzb _

variable (node l) in
/-- **The regular differentials** among those with poles in `S`: they are set to `0` at the points
of `S`. -/
def toMarkForms (hφ : Continuous φ) (hn : ∀ k, φ (node k).1 = φ (node k).2) (hS : S.Finite) :
    lineForms node φ l →ₗ[ℂ] markForms node φ l S where
  toFun θ := ⟨fun b e =>
      (e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ).indicator (θ.1 b e), by
    have hval : ∀ b, ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, e.1.symm z ∉ S → (e.1.symm ⁻¹'
        (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ).indicator (θ.1 b e) z = θ.1 b e z :=
      fun b e z _ hzS => indicator_markPoles θ.2 hzS
    refine ⟨fun b => indicator_mem_formsOn (fun e e' => θ.2.1 b e e')
        (compl_subset_compl.2 (union_subset_union_left _ subset_union_left)),
      fun e z hz c hc h => ?_, fun b k hb => ?_, fun b x hx hb => ?_⟩
    · beta_reduce
      by_cases hzS : e.1.symm z ∈ branches node ∪ S
      · rw [indicator_of_notMem (not_not.2 (.inl hzS)), indicator_of_notMem (not_not.2 (.inl hzS)),
          mul_zero]
      · rw [hval _ e z hz fun h => hzS (.inr h), hval _ e z hz fun h => hzS (.inr h)]
        exact θ.2.2.1 e z hz c hc h
    · exact (θ.2.2.2 b k hb).imp fun r h =>
        ⟨hasSimpleResidue_congr hS (hval b) h.1, hasSimpleResidue_congr hS (hval b) h.2⟩
    · exact (exists_hasSimpleResidue_of_mem_lineForms hφ hn θ.2 hb).imp fun r h =>
        hasSimpleResidue_congr hS (hval b) h.1⟩
  map_add' θ η := Subtype.ext (funext₂ fun b e => indicator_add _ _ _)
  map_smul' c θ := Subtype.ext (funext₂ fun b e => indicator_const_smul _ c _)

section

variable (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
  (hS : S.Finite)

theorem toMarkForms_apply (θ : lineForms node φ l) {b : Bool} (hzS : e.1.symm z ∉ S) :
    (toMarkForms node l hφ.continuous hn hS θ).1 b e z = θ.1 b e z :=
  indicator_markPoles θ.2 hzS

/-- **The differentials without residues in `S`** are the regular ones. -/
theorem range_toMarkForms (hd : Disjoint (branches node) S) :
    LinearMap.range (toMarkForms node l hφ.continuous hn hS) =
      LinearMap.ker (markResidues node φ l S) := by
  refine le_antisymm ?_ fun θ hθ => ?_
  · rintro _ ⟨θ, rfl⟩
    refine LinearMap.mem_ker.2 (funext fun x => ?_)
    obtain ⟨r, hr, hr0⟩ := exists_hasSimpleResidue_of_mem_lineForms hφ.continuous hn θ.2
      (ne_framePole_frameAt φ x)
    refine (hasSimpleResidue_markResidues _ x).unique ?_
    rw [Pi.zero_apply, ← hr0 (disjoint_right.1 hd x.2)]
    exact hasSimpleResidue_congr hS (fun e z _ hzS => toMarkForms_apply hφ hn hS θ hzS) hr
  · have hO : ∀ b, IsOpen (branches node ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
      (isClosed_formPoles node hφ.continuous b).isOpen_compl
    have hO' : ∀ b, IsOpen (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
      (((((finite_range _).union (finite_range _)).union hS).isClosed).union
        (isClosed_singleton.preimage hφ.continuous)).isOpen_compl
    choose η hη hηθ using fun b => exists_mem_formsOn (hO' b) (hO b)
      (hS.subset fun x hx => ((not_not.1 hx.2).resolve_right fun h => hx.1 (.inr h)).resolve_left
        fun h => hx.1 (.inl h)) (θ.2.1 b) fun x hx => by
        have hb : φ x ≠ framePole b := fun h => hx.1 (.inr h)
        have hxS : x ∈ S := ((not_not.1 hx.2).resolve_right hb).resolve_left
          fun h => hx.1 (.inl h)
        have h := hasSimpleResidue_frameRatio hφ θ.2 hb (ne_framePole_frameAt φ x)
          (hasSimpleResidue_markResidues θ ⟨x, hxS⟩)
        rwa [LinearMap.mem_ker.1 hθ, Pi.zero_apply, mul_zero] at h
    have hval : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S → η b e z = θ.1 b e z :=
      fun b e z hz hzS => by
        by_cases hzb : e.1.symm z ∈ branches node ∪ φ ⁻¹' {framePole b}
        · rw [(hη b e e).2.1 fun h => h.2 hzb,
            (θ.2.1 b e e).2.1 fun h => h.2 (hzb.imp_left .inl)]
        · exact hηθ b e z hz (fun h => hzb (h.imp_left fun h => h.resolve_right hzS)) hzb
    refine ⟨⟨η, fun b e e' => hη b e e', fun e z hz c hc hzc => ?_, fun b k hb =>
      (θ.2.2.2.1 b k hb).imp fun r h =>
        ⟨hasSimpleResidue_congr hS (hval b) h.1, hasSimpleResidue_congr hS (hval b) h.2⟩⟩,
      Subtype.ext (funext₂ fun b e => funext fun z => ?_)⟩
    · have hb : ∀ b, φ (e.1.symm z) ≠ framePole b := fun b => by
        cases b <;> simp [hzc, framePole, hc]
      by_cases hzn : e.1.symm z ∈ branches node
      · rw [(hη _ e e).2.1 fun h => h.2 (.inl hzn), (hη _ e e).2.1 fun h => h.2 (.inl hzn)]
        exact (mul_zero _).symm
      have ha : ∀ b, ContinuousAt (η b e) z := fun b => ((hη b e e).1.differentiableAt
        ((e.1.isOpen_inter_preimage_symm (hO b)).mem_nhds
          ⟨hz, not_or.2 ⟨hzn, hb b⟩⟩)).continuousAt
      have h1 : ContinuousAt (fun w => frameRatio l false true (φ (e.1.symm w)) * η true e w) z :=
        ContinuousAt.mul (ContinuousAt.comp (g := fun y => frameRatio l false true (φ y))
          (mdifferentiableAt_frameRatio hφ (hb _) (hb _)).continuousAt (e.1.continuousAt_symm hz))
          (ha true)
      have h2 := (((ha false).eventuallyEq_nhds_iff_eventuallyEq_nhdsNE h1).1 (by
        filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).preimage_mem_nhds
            ((hS.sdiff (t := {e.1.symm z})).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl)),
          mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz),
          mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).eventually
            (eventually_ne_framePole hφ.continuous (hb false))),
          mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).eventually
            (eventually_ne_framePole hφ.continuous (hb true))), self_mem_nhdsWithin]
          with w h1 h2 h3 h4 h5
        have h6 : e.1.symm w ∉ S := fun h => h1 ⟨h, fun h7 => h5 (e.1.symm.injOn h2 hz h7)⟩
        rw [hval _ e w h2 h6, hval _ e w h2 h6]
        exact eq_frameRatio_mul (u := fun b => θ.1 b e w) (θ.2.2.1 e w h2) h3
          h4)).self_of_nhds
      beta_reduce at h2
      rw [h2, hzc, frameRatio, if_neg Bool.false_ne_true, frameCoord_coe hc,
        if_neg Bool.false_ne_true]
    · by_cases hz : z ∈ e.1.target ∩ e.1.symm ⁻¹' (branches node ∪ S ∪ φ ⁻¹' {framePole b})ᶜ
      · have hzS : e.1.symm z ∉ S := fun h => hz.2 (.inl (.inr h))
        exact (toMarkForms_apply hφ hn hS _ hzS).trans (hval b e z hz.1 hzS)
      · rw [(θ.2.1 b e e).2.1 hz, ((toMarkForms node l hφ.continuous hn hS _).2.1 b e e).2.1 hz]

end

variable (node φ l S) in
/-- The **sum of the residues** at the points of `T` of the products of the sections of `φ^* O(l)`
with poles in `R` and the differentials with poles in `S` and values in `φ^* O(-l)`. -/
def markPairing (hφ : Continuous φ) (hS : S.Finite) {T : Finset Y} (hT : Disjoint (branches node) T)
    (R : Set Y) : polarSections node φ l R →ₗ[ℂ] Dual ℂ (markForms node φ (-l) S) :=
  LinearMap.mk₂ ℂ (fun v θ => ∑ x ∈ T, residueAt (lineProduct φ v.1 θ.1) x)
    (fun v w θ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      add_mul _ _ _)).trans (residue_add
        (meromorphicAt_markProduct hφ hS v.2 θ.2 (disjoint_right.1 hT hx))
        (meromorphicAt_markProduct hφ hS w.2 θ.2 (disjoint_right.1 hT hx)))).trans
          Finset.sum_add_distrib)
    (fun c v θ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_assoc _ _ _)).trans (residue_const_mul
        (meromorphicAt_markProduct hφ hS v.2 θ.2 (disjoint_right.1 hT hx)) c)).trans
          (Finset.mul_sum _ _ _).symm)
    (fun v θ η => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_add _ _ _)).trans (residue_add
        (meromorphicAt_markProduct hφ hS v.2 θ.2 (disjoint_right.1 hT hx))
        (meromorphicAt_markProduct hφ hS v.2 η.2 (disjoint_right.1 hT hx)))).trans
          Finset.sum_add_distrib)
    fun c v θ => (Finset.sum_congr rfl fun _ hx => (congrArg (residue · _) (funext fun _ =>
      mul_left_comm _ _ _)).trans (residue_const_mul
        (meromorphicAt_markProduct hφ hS v.2 θ.2 (disjoint_right.1 hT hx)) c)).trans
          (Finset.mul_sum _ _ _).symm

theorem markPairing_apply (hφ : Continuous φ) (hS : S.Finite) {T : Finset Y}
    (hT : Disjoint (branches node) T) {R : Set Y} (v : polarSections node φ l R)
    (θ : markForms node φ (-l) S) :
    markPairing node φ l S hφ hS hT R v θ = ∑ x ∈ T, residueAt (lineProduct φ v.1 θ.1) x :=
  rfl

/-- The residue of the product at a point where the section has no pole. -/
theorem residueAt_markProduct (hφ : Continuous φ) (hS : S.Finite) (hR : R.Finite)
    (hv : v ∈ polarSections node φ l R) (hθ : θ ∈ markForms node φ (-l) S) (hx : x ∉ R) {b : Bool}
    (hb : φ x ≠ framePole b) {r : ℂ} (hr : HasSimpleResidue (θ b) x r) :
    residueAt (lineProduct φ v θ) x = v b x * r := by
  refine (residueAt_eq_of_hasSimpleResidue
    ((((finite_range _).union (finite_range _)).union hS).union hR : (branches node ∪ S ∪ R).Finite)
    (fun e z hz h => ?_) (hasSimpleResidue_markProduct hv.2.1 hθ hφ hb
      (((hv.1 b x).1 hb).2 hx).continuousAt hr)).2
  refine analyticAt_markProduct hφ hS hv.2.1 hθ hz (fun h' => h (.inl h')) ?_
  filter_upwards [hR.isClosed.isOpen_compl.mem_nhds fun h' => h (.inr h')] with y hy b hb
  exact ((hv.1 b y).1 hb).2 hy

/-- The regular differentials have the same residues. -/
theorem residueAt_toMarkForms (hφ : Continuous φ) (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hS : S.Finite) (θ : lineForms node φ (-l)) :
    residueAt (lineProduct φ v (toMarkForms node (-l) hφ hn hS θ).1) x =
      residueAt (lineProduct φ v θ.1) x := by
  refine residue_congr ?_
  filter_upwards [eventually_chartAt_symm_notMem hS x] with z hz
  exact congrArg _ (indicator_markPoles θ.2 (e := chartMem x) hz)

end GromovWitten.FixedMaps
