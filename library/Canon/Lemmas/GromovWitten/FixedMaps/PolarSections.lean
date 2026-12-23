/-
Sections with poles of a line bundle that is pulled back to a nodal curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineFrames
import Canon.Lemmas.GromovWitten.FixedMaps.LocalConditions
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Extension

/-!
# Sections with poles

Let `φ` be a map of a nodal curve to the sphere.  The product of a section of `φ^* O(l)` with poles
and a regular differential with values in `φ^* O(-l)` is a differential on the normalisation.  The
sum of its residues at the poles of the section is zero.

## Main definitions

* `GromovWitten.FixedMaps.polarSections`: the sections with poles in a given set.
* `GromovWitten.FixedMaps.lineProduct`: the product of a section and a differential.

## Main results

* `GromovWitten.FixedMaps.lineSections_eq_inf`: the sections without poles.
* `GromovWitten.FixedMaps.exists_mem_polarSections`: extension over points.
* `GromovWitten.FixedMaps.sum_residueAt_lineProduct`: the residue theorem.
-/

open Filter Set Topology Module RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold OnePoint

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
  {node : κ → Y × Y} {φ : Y → OnePoint ℂ} {l : ℤ} {S T : Set Y} {v : Bool → Y → ℂ}
  {θ : Bool → atlas ℂ Y → ℂ → ℂ}

/-- The **sections of `φ^* O(l)` with poles in `S`** over a nodal curve with a map `φ` to the
sphere.  They are pairs of functions as in `GromovWitten.FixedMaps.lineSections`, but meromorphic at
the points of `S`, where their values do not matter. -/
def polarSections (node : κ → Y × Y) (φ : Y → OnePoint ℂ) (l : ℤ) (S : Set Y) :
    Submodule ℂ (Bool → Y → ℂ) where
  carrier := {v | (∀ b y, (φ y ≠ framePole b → RiemannSurface.MeromorphicAt (v b) y ∧
        (y ∉ S → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v b) y)) ∧ (φ y = framePole b → v b y = 0)) ∧
    (∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y) ∧
    ∀ b k, v b (node k).1 = v b (node k).2}
  zero_mem' := ⟨fun _ _ => ⟨fun _ => ⟨MeromorphicAt.const 0 _, fun _ => mdifferentiableAt_const⟩,
    fun _ => rfl⟩, fun _ _ _ _ => (mul_zero _).symm, fun _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun b y => ⟨fun h =>
      ⟨_root_.MeromorphicAt.add ((hv.1 b y).1 h).1 ((hw.1 b y).1 h).1, fun hy =>
        (((hv.1 b y).1 h).2 hy).add (((hw.1 b y).1 h).2 hy)⟩, fun h => by
      rw [Pi.add_apply, Pi.add_apply, (hv.1 b y).2 h, (hw.1 b y).2 h, add_zero]⟩,
    fun y z hz h => by
      simp only [Pi.add_apply, hv.2.1 y z hz h, hw.2.1 y z hz h, mul_add],
    fun b k => by simp only [Pi.add_apply, hv.2.2, hw.2.2]⟩
  smul_mem' c v hv := ⟨fun b y => ⟨fun h =>
      ⟨(MeromorphicAt.const c _).smul ((hv.1 b y).1 h).1, fun hy =>
        (((hv.1 b y).1 h).2 hy).const_smul c⟩, fun h => by
      rw [Pi.smul_apply, Pi.smul_apply, (hv.1 b y).2 h, smul_zero]⟩,
    fun y z hz h => by
      simp only [Pi.smul_apply, smul_eq_mul, hv.2.1 y z hz h, mul_left_comm],
    fun b k => by simp only [Pi.smul_apply, hv.2.2]⟩

theorem polarSections_mono (h : S ⊆ T) : polarSections node φ l S ≤ polarSections node φ l T :=
  fun _ hv => ⟨fun b y => ⟨fun hb => ⟨((hv.1 b y).1 hb).1, fun hy =>
    ((hv.1 b y).1 hb).2 fun hS => hy (h hS)⟩, (hv.1 b y).2⟩, hv.2⟩

/-- A function that is holomorphic near a point is meromorphic there. -/
theorem _root_.RiemannSurface.meromorphicAt_of_eventually {f : Y → ℂ} {y : Y}
    (hf : ∀ᶠ x in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) : RiemannSurface.MeromorphicAt f y :=
  (analyticAt_comp_symm (chartMem y) (mem_chart_target ℂ y) (by
    rwa [(chartAt ℂ y).left_inv (mem_chart_source ℂ y)])).meromorphicAt

/-- A meromorphic function composed with a holomorphic map is meromorphic. -/
theorem _root_.RiemannSurface.MeromorphicAt.comp_mdifferentiable {X Y : Type*} [TopologicalSpace X]
    [ChartedSpace ℂ X] [RiemannSurface X] [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y]
    {i : X → Y} {f : Y → ℂ} {x : X} (hf : RiemannSurface.MeromorphicAt f (i x))
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) i) : RiemannSurface.MeromorphicAt (f ∘ i) x := by
  set ψ := chartAt ℂ (i x)
  set φ := chartAt ℂ x
  have hx : φ.symm (φ x) = x := φ.left_inv (mem_chart_source ℂ x)
  have hψ : ∀ᶠ y in 𝓝 (φ.symm (φ x)), i y ∈ ψ.source := by
    rw [hx]
    exact (hi x).continuousAt.preimage_mem_nhds (ψ.open_source.mem_nhds (mem_chart_source ℂ _))
  have hT : AnalyticAt ℂ ((ψ ∘ i) ∘ φ.symm) (φ x) :=
    analyticAt_comp_symm ⟨φ, chart_mem_atlas ℂ x⟩ (mem_chart_target ℂ x) (hψ.mono fun y hy =>
      (mdifferentiableAt_atlas (chart_mem_atlas ℂ _) hy).comp y (hi y))
  have h := (show _root_.MeromorphicAt (f ∘ ψ.symm) (((ψ ∘ i) ∘ φ.symm) (φ x)) by
    rw [Function.comp_apply, Function.comp_apply, hx]
    exact hf).comp_analyticAt hT
  refine h.congr (Filter.EventuallyEq.filter_mono ?_ nhdsWithin_le_nhds)
  filter_upwards [(φ.continuousAt_symm (mem_chart_target ℂ x)).eventually hψ] with w hw
  exact congrArg f (ψ.left_inv hw)

/-- **The sections over the curve** are those over both of two open sets that cover it. -/
theorem lineSections_eq_inf (hφ : Continuous φ) (hST : Disjoint S T) :
    lineSections node φ l = polarSections node φ l S ⊓ polarSections node φ l T := by
  ext v
  refine ⟨fun hv => ?_, fun hv => ⟨fun b y => ⟨fun hb => ?_, (hv.1.1 b y).2⟩, hv.1.2⟩⟩
  · have h0 : v ∈ polarSections node φ l ∅ := ⟨fun b y => ⟨fun hb =>
      ⟨meromorphicAt_of_eventually ((eventually_ne_framePole hφ hb).mono fun x => (hv.1 b x).1),
        fun _ => (hv.1 b y).1 hb⟩, (hv.1 b y).2⟩, hv.2⟩
    exact ⟨polarSections_mono (empty_subset _) h0, polarSections_mono (empty_subset _) h0⟩
  · by_cases hy : y ∈ S
    · exact ((hv.2.1 b y).1 hb).2 (disjoint_left.1 hST hy)
    · exact ((hv.1.1 b y).1 hb).2 hy

/-- **Extension of sections** over finitely many points where they have limits.  The number `L y` is
the value in the frame at the point `y`. -/
theorem exists_mem_polarSections (hφ : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2) {A : Set Y} (hA : A.Finite) (hS : S.Finite)
    (hd : ∀ b, ∀ y ∉ A ∪ S, φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v b) y)
    (hv : ∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y)
    (hm : ∀ x ∈ S, RiemannSurface.MeromorphicAt (v (frameAt φ x)) x) {L : Y → ℂ}
    (hL : ∀ x ∈ A \ S, Tendsto (v (frameAt φ x)) (𝓝[≠] x) (𝓝 (L x)))
    (hLv : ∀ y ∉ A, L y = v (frameAt φ y) y) (hLn : ∀ k, L (node k).1 = L (node k).2) :
    ∃ w ∈ polarSections node φ l S, ∀ b, ∀ y ∉ A, φ y ≠ framePole b → w b y = v b y := by
  classical
  set w : Bool → Y → ℂ := fun b y =>
    if φ y = framePole b then 0 else frameRatio l b (frameAt φ y) (φ y) * L y
  have hw : ∀ b, ∀ y ∉ A, φ y ≠ framePole b → w b y = v b y := fun b y hy hb => by
    simp only [w, if_neg hb, hLv y hy]
    exact (eq_frameRatio_mul (u := fun b => v b y) (hv y) hb (ne_framePole_frameAt φ y)).symm
  have hnear : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ A ∪ S := fun x =>
    mem_of_superset (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (hA.union hS)) fun _ h => h.2
  -- the section in the frame at a point
  have hev : ∀ b x, φ x ≠ framePole b → ∀ᶠ y in 𝓝[≠] x,
      frameRatio l b (frameAt φ x) (φ y) * v (frameAt φ x) y = w b y := fun b x hb => by
    filter_upwards [hnear x, mem_nhdsWithin_of_mem_nhds (eventually_ne_framePole hφ.continuous hb),
      mem_nhdsWithin_of_mem_nhds (eventually_ne_framePole hφ.continuous
        (ne_framePole_frameAt φ x))] with y h1 h2 h3
    rw [hw b y (fun h => h1 (.inl h)) h2, eq_frameRatio_mul (u := fun b => v b y) (hv y) h2 h3]
  have hdw : ∀ b, ∀ y ∉ A ∪ S, φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w b) y :=
    fun b y hy hb => (hd b y hy hb).congr_of_eventuallyEq (by
      filter_upwards [hA.isClosed.isOpen_compl.mem_nhds fun h => hy (.inl h),
        eventually_ne_framePole hφ.continuous hb] with x h1 h2 using hw b x h1 h2)
  have hdS : ∀ b, ∀ y ∉ S, φ y ≠ framePole b → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w b) y :=
    fun b y hy hb => by
      by_cases hyA : y ∈ A
      · refine mdifferentiableAt_of_eventually (continuousAt_iff_punctured_nhds.2 ?_) ?_
        · have h1 := (mdifferentiableAt_frameRatio (l := l) hφ hb
            (ne_framePole_frameAt φ y)).continuousAt.tendsto
          have h2 : w b y = frameRatio l b (frameAt φ y) (φ y) * L y := if_neg hb
          rw [h2]
          exact ((h1.mono_left nhdsWithin_le_nhds).mul (hL y ⟨hyA, hy⟩)).congr' (hev b y hb)
        · filter_upwards [hnear y, mem_nhdsWithin_of_mem_nhds
            (eventually_ne_framePole hφ.continuous hb)] with x h1 h2 using hdw b x h1 h2
      · exact hdw b y (not_or.2 ⟨hyA, hy⟩) hb
  refine ⟨w, ⟨fun b y => ⟨fun hb => ⟨?_, fun hy => hdS b y hy hb⟩, fun hb => if_pos hb⟩,
    fun y z hz hy => ?_, fun b k => ?_⟩, hw⟩
  · by_cases hyS : y ∈ S
    · refine ((meromorphicAt_of_eventually
        (f := fun x => frameRatio l b (frameAt φ y) (φ x)) ?_).mul (hm y hyS)).congr
          ((tendsto_chartAt_symm_punctured y).eventually (hev b y hb))
      filter_upwards [eventually_ne_framePole hφ.continuous hb,
        eventually_ne_framePole hφ.continuous (ne_framePole_frameAt φ y)] with x h1 h2
      exact mdifferentiableAt_frameRatio hφ h1 h2
    · refine meromorphicAt_of_eventually ?_
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hyS,
        eventually_ne_framePole hφ.continuous hb] with x h1 h2 using hdS b x h1 h2
  · have h0 : φ y ≠ framePole false := hy ▸ OnePoint.coe_ne_infty z
    have h1 : φ y ≠ framePole true := hy ▸ fun h => hz (OnePoint.coe_injective h)
    have h2 : frameAt φ y = false := by simp [frameAt, hy]
    simp only [w, if_neg h0, if_neg h1, h2, hy, frameRatio, if_true, Bool.true_eq_false, if_false,
      frameCoord_coe hz]
    rw [one_mul, ← mul_assoc, ← mul_zpow, mul_inv_cancel₀ hz, one_zpow, one_mul]
  · simp only [w, frameAt_congr (hn k), hn k, hLn k]

/-- A section whose poles off `T` are removed. -/
theorem mem_polarSections_congr (hφ : Continuous φ) (hT : IsClosed T) {u : Bool → Y → ℂ}
    (hv : v ∈ polarSections node φ l S) (hu : u ∈ polarSections node φ l T)
    (h : ∀ b, ∀ y ∉ T, φ y ≠ framePole b → v b y = u b y) : v ∈ polarSections node φ l T :=
  ⟨fun b y => ⟨fun hb => ⟨((hv.1 b y).1 hb).1, fun hy =>
    (((hu.1 b y).1 hb).2 hy).congr_of_eventuallyEq (by
      filter_upwards [hT.isOpen_compl.mem_nhds hy,
        eventually_ne_framePole hφ hb] with x h1 h2 using h b x h1 h2)⟩, (hv.1 b y).2⟩, hv.2⟩

/-- The **product** of a section of `φ^* O(l)` and a differential with values in `φ^* O(-l)`, which
is a differential. -/
def lineProduct (φ : Y → OnePoint ℂ) (v : Bool → Y → ℂ) (θ : Bool → atlas ℂ Y → ℂ → ℂ)
    (e : atlas ℂ Y) (z : ℂ) : ℂ :=
  v (frameAt φ (e.1.symm z)) (e.1.symm z) * θ (frameAt φ (e.1.symm z)) e z

section Product

variable {b : Bool} {e e' : atlas ℂ Y} {z : ℂ} {x : Y}
  (hv : ∀ y (z : ℂ), z ≠ 0 → φ y = z → v false y = z ^ l * v true y)
  (hθ : θ ∈ lineForms node φ (-l))

include hθ

omit [RiemannSurface Y] in
theorem lineProduct_transition (hz : z ∈ (e'.1.symm.trans e.1).source) :
    lineProduct φ v θ e' z =
      lineProduct φ v θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
  simp only [lineProduct, symm_transition e e' hz]
  rw [(hθ.1 _ e e').2.2 z hz, mul_assoc]

include hv

omit [RiemannSurface Y] in
/-- The product may be read in any frame. -/
theorem lineProduct_apply (hz : z ∈ e.1.target) (hb : φ (e.1.symm z) ≠ framePole b) :
    lineProduct φ v θ e z = v b (e.1.symm z) * θ b e z := by
  have h := ne_framePole_frameAt φ (e.1.symm z)
  rw [lineProduct, eq_frameRatio_mul (u := fun b => v b (e.1.symm z)) (hv _) h hb,
    eq_frameRatio_mul (u := fun b => θ b e z) (hθ.2.1 e z hz) h hb, mul_mul_mul_comm,
    frameRatio_mul_neg h hb, one_mul]

omit [RiemannSurface Y] in
theorem lineProduct_eventuallyEq (hφ : Continuous φ) (hz : z ∈ e.1.target)
    (hb : φ (e.1.symm z) ≠ framePole b) :
    lineProduct φ v θ e =ᶠ[𝓝 z] fun w => v b (e.1.symm w) * θ b e w := by
  filter_upwards [e.1.open_target.mem_nhds hz,
    (e.1.continuousAt_symm hz).eventually (eventually_ne_framePole hφ hb)] with w h1 h2
  exact lineProduct_apply hv hθ h1 h2

/-- The product is holomorphic where the section and the differential are. -/
theorem analyticAt_lineProduct [Finite κ] (hφ : Continuous φ) (hz : z ∈ e.1.target)
    (hzn : e.1.symm z ∉ branches node) (hd : ∀ᶠ y in 𝓝 (e.1.symm z), ∀ b, φ y ≠ framePole b →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v b) y) : AnalyticAt ℂ (lineProduct φ v θ e) z := by
  have hb := ne_framePole_frameAt φ (e.1.symm z)
  refine ((analyticAt_comp_symm e hz ?_).mul (analyticAt_of_mem_lineForms hφ hθ
    ⟨hz, not_or.2 ⟨hzn, hb⟩⟩)).congr (lineProduct_eventuallyEq hv hθ hφ hz hb).symm
  filter_upwards [hd, eventually_ne_framePole hφ hb] with y h1 h2 using h1 _ h2

omit [RiemannSurface Y] in
/-- The residue of the product. -/
theorem hasSimpleResidue_lineProduct (hφ : Continuous φ) (hb : φ x ≠ framePole b)
    (hvx : ContinuousAt (v b) x) {r : ℂ} (hr : HasSimpleResidue (θ b) x r) :
    HasSimpleResidue (lineProduct φ v θ) x (v b x * r) := by
  have hx : (chartMem x).1.symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h1 := hvx.tendsto.comp ((tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds)
  refine (h1.mul hr).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lineProduct_eventuallyEq (e := chartMem x) hv hθ hφ
    (mem_chart_target ℂ x) (by rwa [hx]))] with z hz
  rw [hz]
  exact mul_left_comm _ _ _

end Product

/-- The product is meromorphic off the branches of the nodes. -/
theorem meromorphicAt_lineProduct [Finite κ] (hφ : Continuous φ) (hv : v ∈ polarSections node φ l S)
    (hθ : θ ∈ lineForms node φ (-l)) {x : Y} (hx : x ∉ branches node) :
    _root_.MeromorphicAt (lineProduct φ v θ (chartMem x)) (chartAt ℂ x x) := by
  have hb := ne_framePole_frameAt φ x
  have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h1 : _root_.MeromorphicAt (v (frameAt φ x) ∘ (chartAt ℂ x).symm) (chartAt ℂ x x) :=
    ((hv.1 _ x).1 hb).1
  have h2 := analyticAt_of_mem_lineForms hφ hθ (b := frameAt φ x) (e := chartMem x)
    (z := chartAt ℂ x x) ⟨mem_chart_target ℂ x, by
      rw [mem_preimage, hxx]
      exact not_or.2 ⟨hx, hb⟩⟩
  exact (h1.mul h2.meromorphicAt).congr ((lineProduct_eventuallyEq (e := chartMem x) hv.2.1 hθ hφ
    (mem_chart_target ℂ x) (by rwa [hxx])).symm.filter_mono nhdsWithin_le_nhds)

/-- **The residue theorem** for the product of a section with poles and a regular differential. -/
theorem sum_residueAt_lineProduct [CompactSpace Y] [Fintype κ] (hφ : Continuous φ)
    (hn : ∀ k, φ (node k).1 = φ (node k).2)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {T : Finset Y} (hT : Disjoint (branches node) T) (hv : v ∈ polarSections node φ l T)
    (hθ : θ ∈ lineForms node φ (-l)) : ∑ x ∈ T, residueAt (lineProduct φ v θ) x = 0 := by
  classical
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
    exact analyticAt_lineProduct hv.2.1 hθ hφ hz (fun h' => h.2 (hB' h')) (hd _ h.1)
  -- the residues at the branches
  have hres : ∀ {x r}, HasSimpleResidue η x r → _root_.MeromorphicAt (η (chartMem x))
      (chartAt ℂ x x) ∧ residueAt η x = r := fun {x r} hr => by
    obtain ⟨G, hG, hGr, h⟩ := exists_eq_div_of_tendsto (by
      filter_upwards [eventually_chartAt_symm_notMem (T ∪ Finset.univ.image B).finite_toSet x,
        mem_nhdsWithin_of_mem_nhds ((chartAt ℂ x).open_target.mem_nhds (mem_chart_target ℂ x))]
        with z h1 h2
      exact (ha (chartMem x) z h2 h1).differentiableAt) hr
    exact ⟨(hG.meromorphicAt.div (by fun_prop)).congr h.symm,
      (residue_congr h).trans ((residue_div_sub hG).trans hGr)⟩
  set ρ := lineResidues node φ (-l) ⟨θ, hθ⟩
  have hk : ∀ p, HasSimpleResidue η (B p)
      (if p.2 then -(v (frameAt φ (node p.1).1) (node p.1).1 * ρ p.1) else
        v (frameAt φ (node p.1).1) (node p.1).1 * ρ p.1) := by
    have h1 : ∀ {b x r}, x ∈ branches node → φ x ≠ framePole b → HasSimpleResidue (θ b) x r →
        HasSimpleResidue η x (v b x * r) := fun {b x r} hx hb hr =>
      hasSimpleResidue_lineProduct hv.2.1 hθ hφ hb
        (((hv.1 b x).1 hb).2 (disjoint_left.1 hT hx)).continuousAt hr
    have h2 := ne_framePole_frameAt φ
    rintro ⟨k, _ | _⟩
    · exact h1 (x := (node k).1) (.inl ⟨k, rfl⟩) (h2 _)
        (hasSimpleResidue_lineResidues ⟨θ, hθ⟩ k).1
    · have h3 := h1 (x := (node k).2) (.inr ⟨k, rfl⟩) (hn k ▸ h2 (node k).1)
        (hasSimpleResidue_lineResidues ⟨θ, hθ⟩ k).2
      rwa [mul_neg, ← hv.2.2] at h3
  have hsum := sum_residueAt_eq_zero (T ∪ Finset.univ.image B) ha
    (fun e e' z hz _ => lineProduct_transition hθ hz) fun x hx => by
      obtain hx | hx := Finset.mem_union.1 hx
      · exact meromorphicAt_lineProduct hφ hv hθ (disjoint_right.1 hT hx)
      · obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hres (hk p)).1
  rw [Finset.sum_union, Finset.sum_image fun p _ q _ h => hinj h, Fintype.sum_prod_type] at hsum
  · rw [← hsum, eq_comm]
    refine add_eq_left.2 (Finset.sum_eq_zero fun k _ => ?_)
    rw [Fintype.sum_bool, (hres (hk _)).2, (hres (hk _)).2]
    simp
  · refine Finset.disjoint_left.2 fun x hx hxB => ?_
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hxB
    exact disjoint_left.1 hT (hB p) hx

end GromovWitten.FixedMaps
