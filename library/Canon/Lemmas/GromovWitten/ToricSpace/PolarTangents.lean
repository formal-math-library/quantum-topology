/-
Sections with poles of the tangent bundle of a toric threefold, pulled back to a nodal curve.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.PolarSections
import Canon.Lemmas.GromovWitten.ToricSpace.ChangeOfFrame

/-!
# Sections of the pulled back tangent bundle with poles

Let `f` be a map of a nodal curve to the toric threefold `X` of a triangulation.  The product of a
section of `f^*TX` with poles and a regular differential with values in `f^*T^*X` is a differential
on the normalisation.  The sum of its residues at the poles of the section is zero.

## Main definitions

* `GromovWitten.ToricTriangulation.polarTangents`: the sections with poles in a given set.
* `GromovWitten.ToricTriangulation.tangentProduct`: the product of a section and a differential.

## Main results

* `GromovWitten.ToricTriangulation.tangentSections_eq_inf`: the sections without poles.
* `GromovWitten.ToricTriangulation.exists_mem_polarTangents`: extension over points.
* `GromovWitten.ToricTriangulation.sum_residueAt_tangentProduct`: the residue theorem.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli TopologicalRecursion
open scoped Manifold

noncomputable section

namespace GromovWitten.ToricTriangulation

variable {X : ToricTriangulation} {Y κ : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y]
  [RiemannSurface Y] {node : κ → Y × Y} {f : Y → X.ComplexPoints} {S T : Set Y}
  {v : Fin X.numTriangles → Fin 3 → Y → ℂ} {θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ}

/-- The **sections of `f^*TX` with poles in `S`** over a nodal curve with a map `f` to the toric
threefold `X`.  They have coefficients as in `GromovWitten.ToricTriangulation.tangentSections`, but
meromorphic at the points of `S`, where their values do not matter. -/
def polarTangents (node : κ → Y × Y) (f : Y → X.ComplexPoints) (S : Set Y) :
    Submodule ℂ (Fin X.numTriangles → Fin 3 → Y → ℂ) where
  carrier := {v | (∀ σ i y, (f y ∈ (chart σ).source → RiemannSurface.MeromorphicAt (v σ i) y ∧
        (y ∉ S → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v σ i) y)) ∧
      (f y ∉ (chart σ).source → v σ i y = 0)) ∧
    (∀ σ τ y, f y ∈ (chart σ).source → f y ∈ (chart τ).source →
      (v τ · y) = changeOfFrame σ τ (f y) (v σ · y)) ∧
    ∀ σ i k, v σ i (node k).1 = v σ i (node k).2}
  zero_mem' := ⟨fun _ _ _ => ⟨fun _ => ⟨MeromorphicAt.const 0 _, fun _ => mdifferentiableAt_const⟩,
    fun _ => rfl⟩, fun _ _ _ _ _ => (map_zero _).symm, fun _ _ _ => rfl⟩
  add_mem' {v w} hv hw := ⟨fun σ i y => ⟨fun h =>
      ⟨_root_.MeromorphicAt.add ((hv.1 σ i y).1 h).1 ((hw.1 σ i y).1 h).1, fun hy =>
        (((hv.1 σ i y).1 h).2 hy).add (((hw.1 σ i y).1 h).2 hy)⟩, fun h => by
      rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, (hv.1 σ i y).2 h, (hw.1 σ i y).2 h, add_zero]⟩,
    fun σ τ y h h' => (congrArg₂ (· + ·) (hv.2.1 σ τ y h h') (hw.2.1 σ τ y h h')).trans
      (map_add _ _ _).symm,
    fun σ i k => congrArg₂ (· + ·) (hv.2.2 σ i k) (hw.2.2 σ i k)⟩
  smul_mem' c v hv := ⟨fun σ i y => ⟨fun h =>
      ⟨(MeromorphicAt.const c _).smul ((hv.1 σ i y).1 h).1, fun hy =>
        (((hv.1 σ i y).1 h).2 hy).const_smul c⟩, fun h => by
      rw [Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, (hv.1 σ i y).2 h, smul_zero]⟩,
    fun σ τ y h h' => (congrArg (c • ·) (hv.2.1 σ τ y h h')).trans (map_smul _ _ _).symm,
    fun σ i k => congrArg (c • ·) (hv.2.2 σ i k)⟩

theorem polarTangents_mono (h : S ⊆ T) : polarTangents node f S ≤ polarTangents node f T :=
  fun _ hv => ⟨fun σ i y => ⟨fun hσ => ⟨((hv.1 σ i y).1 hσ).1, fun hy =>
    ((hv.1 σ i y).1 hσ).2 fun hS => hy (h hS)⟩, (hv.1 σ i y).2⟩, hv.2⟩

/-- **The sections over the curve** are those over both of two open sets that cover it. -/
theorem tangentSections_eq_inf (hf : Continuous f) (hST : Disjoint S T) :
    tangentSections node f = polarTangents node f S ⊓ polarTangents node f T := by
  ext v
  refine ⟨fun hv => ?_, fun hv => ⟨fun σ i y => ⟨fun hσ => ?_, (hv.1.1 σ i y).2⟩, hv.1.2⟩⟩
  · have h0 : v ∈ polarTangents node f ∅ := ⟨fun σ i y => ⟨fun hσ =>
      ⟨meromorphicAt_of_eventually ((eventually_mem_source hf hσ).mono fun x => (hv.1 σ i x).1),
        fun _ => (hv.1 σ i y).1 hσ⟩, (hv.1 σ i y).2⟩, hv.2⟩
    exact ⟨polarTangents_mono (empty_subset _) h0, polarTangents_mono (empty_subset _) h0⟩
  · by_cases hy : y ∈ S
    · exact ((hv.2.1 σ i y).1 hσ).2 (disjoint_left.1 hST hy)
    · exact ((hv.1.1 σ i y).1 hσ).2 hy

omit [TopologicalSpace Y] [ChartedSpace ℂ Y] [RiemannSurface Y] in
/-- The changes of frames are continuous. -/
theorem continuousAt_changeOfFrame {σ τ : Fin X.numTriangles} {x : X.ComplexPoints}
    (hσ : x ∈ (chart σ).source) (hτ : x ∈ (chart τ).source) : ContinuousAt (changeOfFrame σ τ) x :=
  ContinuousAt.comp (g := fderiv ℂ (chart τ ∘ X.chartMap σ))
    ((contDiffAt_chart_chartMap hσ hτ).fderiv_right (m := 1) le_top).continuousAt
    ((chart σ).continuousAt hσ)

/-- **Extension of sections** over finitely many points where they have limits.  The vector `L y` is
the value in the frame at the point `y`. -/
theorem exists_mem_polarTangents (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin 3 → ℂ) f)
    (hn : ∀ k, f (node k).1 = f (node k).2) {A : Set Y} (hA : A.Finite) (hS : S.Finite)
    (hd : ∀ σ i, ∀ y ∉ A ∪ S, f y ∈ (chart σ).source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v σ i) y)
    (hv : ∀ σ τ y, f y ∈ (chart σ).source → f y ∈ (chart τ).source →
      (v τ · y) = changeOfFrame σ τ (f y) (v σ · y))
    (hm : ∀ x ∈ S, ∀ i, RiemannSurface.MeromorphicAt (v (triangleAt (f x)) i) x)
    {L : Y → Fin 3 → ℂ}
    (hL : ∀ x ∈ A \ S, ∀ i, Tendsto (v (triangleAt (f x)) i) (𝓝[≠] x) (𝓝 (L x i)))
    (hLv : ∀ y ∉ A, L y = (v (triangleAt (f y)) · y)) (hLn : ∀ k, L (node k).1 = L (node k).2) :
    ∃ w ∈ polarTangents node f S, ∀ σ i, ∀ y ∉ A, f y ∈ (chart σ).source → w σ i y = v σ i y := by
  classical
  set w : Fin X.numTriangles → Fin 3 → Y → ℂ := fun σ i y =>
    if f y ∈ (chart σ).source then changeOfFrame (triangleAt (f y)) σ (f y) (L y) i else 0
  have hw0 : ∀ {σ y}, f y ∈ (chart σ).source →
      (w σ · y) = changeOfFrame (triangleAt (f y)) σ (f y) (L y) := fun h =>
    funext fun i => if_pos h
  have hw : ∀ σ i, ∀ y ∉ A, f y ∈ (chart σ).source → w σ i y = v σ i y := fun σ i y hy hσ => by
    have h := congrFun (hv _ σ y (mem_source_triangleAt _) hσ) i
    rw [← hLv y hy] at h
    exact (if_pos hσ).trans h.symm
  have hnear : ∀ x, ∀ᶠ y in 𝓝[≠] x, y ∉ A ∪ S := fun x =>
    mem_of_superset (nhdsNE_of_nhdsNE_sdiff_finite univ_mem (hA.union hS)) fun _ h => h.2
  have hsrc : ∀ {σ x}, f x ∈ (chart σ).source → ∀ᶠ y in 𝓝[≠] x, f y ∈ (chart σ).source :=
    fun h => mem_nhdsWithin_of_mem_nhds (eventually_mem_source hf.continuous h)
  -- the section in the frame at a point
  have hev : ∀ σ i x, f x ∈ (chart σ).source → ∀ᶠ y in 𝓝[≠] x,
      changeOfFrame (triangleAt (f x)) σ (f y) (v (triangleAt (f x)) · y) i = w σ i y :=
    fun σ i x hσ => by
      filter_upwards [hnear x, hsrc hσ, hsrc (mem_source_triangleAt (f x))] with y h1 h2 h3
      rw [hw σ i y (fun h => h1 (.inl h)) h2]
      exact (congrFun (hv _ σ y h3 h2) i).symm
  have hdw : ∀ σ i, ∀ y ∉ A ∪ S, f y ∈ (chart σ).source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w σ i) y := fun σ i y hy hσ =>
    (hd σ i y hy hσ).congr_of_eventuallyEq (by
      filter_upwards [hA.isClosed.isOpen_compl.mem_nhds fun h => hy (.inl h),
        eventually_mem_source hf.continuous hσ] with x h1 h2 using hw σ i x h1 h2)
  have hdS : ∀ σ i, ∀ y ∉ S, f y ∈ (chart σ).source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (w σ i) y :=
    fun σ i y hy hσ => by
      by_cases hyA : y ∈ A
      · refine mdifferentiableAt_of_eventually (continuousAt_iff_punctured_nhds.2 ?_) ?_
        · have h1 := (continuousAt_changeOfFrame (mem_source_triangleAt (f y)) hσ).tendsto.comp
            (hf.continuous.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {y}ᶜ)))
          rw [show w σ i y = _ from if_pos hσ]
          exact (tendsto_pi_nhds.1 ((isBoundedBilinearMap_apply.continuous.tendsto _).comp
            (h1.prodMk_nhds (tendsto_pi_nhds.2 (hL y ⟨hyA, hy⟩)))) i).congr' (hev σ i y hσ)
        · filter_upwards [hnear y, hsrc hσ] with x h1 h2 using hdw σ i x h1 h2
      · exact hdw σ i y (not_or.2 ⟨hyA, hy⟩) hσ
  refine ⟨w, ⟨fun σ i y => ⟨fun hσ => ⟨?_, fun hy => hdS σ i y hy hσ⟩, fun hσ => if_neg hσ⟩,
    fun σ τ y hσ hτ => ?_, fun σ i k => ?_⟩, hw⟩
  · by_cases hyS : y ∈ S
    · have h := tendsto_chartAt_symm_punctured y
      exact (meromorphicAt_changeOfFrame hf (h.eventually (hsrc (mem_source_triangleAt (f y))))
        (h.eventually (hsrc hσ)) (hm y hyS) i).congr (h.eventually (hev σ i y hσ))
    · refine meromorphicAt_of_eventually ?_
      filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hyS,
        eventually_mem_source hf.continuous hσ] with x h1 h2 using hdS σ i x h1 h2
  · rw [hw0 hσ, hw0 hτ, changeOfFrame_changeOfFrame (mem_source_triangleAt _) hσ hτ]
  · simp only [w, hn k, hLn k]

/-- A section whose poles off `T` are removed. -/
theorem mem_polarTangents_congr (hf : Continuous f) (hT : IsClosed T)
    {u : Fin X.numTriangles → Fin 3 → Y → ℂ} (hv : v ∈ polarTangents node f S)
    (hu : u ∈ polarTangents node f T)
    (h : ∀ σ i, ∀ y ∉ T, f y ∈ (chart σ).source → v σ i y = u σ i y) : v ∈ polarTangents node f T :=
  ⟨fun σ i y => ⟨fun hσ => ⟨((hv.1 σ i y).1 hσ).1, fun hy =>
    (((hu.1 σ i y).1 hσ).2 hy).congr_of_eventuallyEq (by
      filter_upwards [hT.isOpen_compl.mem_nhds hy,
        eventually_mem_source hf hσ] with x h1 h2 using h σ i x h1 h2)⟩, (hv.1 σ i y).2⟩, hv.2⟩

/-- The coefficients of a regular differential are holomorphic off the nodes. -/
theorem analyticAt_of_mem_tangentForms [Finite κ] (hf : Continuous f) (hθ : θ ∈ tangentForms node f)
    {σ : Fin X.numTriangles} (i : Fin 3) {e : atlas ℂ Y} {z : ℂ} (hz : z ∈ e.1.target)
    (hzn : e.1.symm z ∉ branches node) (hσ : f (e.1.symm z) ∈ (chart σ).source) :
    AnalyticAt ℂ (θ σ i e) z :=
  (hθ.1.1 σ i e e).1.analyticAt ((e.1.isOpen_inter_preimage_symm (((chart σ).open_source.preimage
    hf).sdiff ((finite_range _).union (finite_range _)).isClosed)).mem_nhds ⟨hz, hσ, hzn⟩)

/-- The **product** of a section of `f^*TX` and a differential with values in `f^*T^*X`, which is a
differential. -/
def tangentProduct (f : Y → X.ComplexPoints) (v : Fin X.numTriangles → Fin 3 → Y → ℂ)
    (θ : Fin X.numTriangles → Fin 3 → atlas ℂ Y → ℂ → ℂ) (e : atlas ℂ Y) (z : ℂ) : ℂ :=
  ∑ i, v (triangleAt (f (e.1.symm z))) i (e.1.symm z) * θ (triangleAt (f (e.1.symm z))) i e z

section Product

variable {σ : Fin X.numTriangles} {e e' : atlas ℂ Y} {z : ℂ} {x : Y}
  (hv : ∀ σ τ y, f y ∈ (chart σ).source → f y ∈ (chart τ).source →
    (v τ · y) = changeOfFrame σ τ (f y) (v σ · y))
  (hθ : θ ∈ tangentForms node f)

include hθ

omit [RiemannSurface Y] in
theorem tangentProduct_transition (hz : z ∈ (e'.1.symm.trans e.1).source) :
    tangentProduct f v θ e' z =
      tangentProduct f v θ e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z := by
  simp only [tangentProduct, symm_transition e e' hz, Finset.sum_mul, mul_assoc]
  exact Finset.sum_congr rfl fun i _ => congrArg _ ((hθ.1.1 _ i e e').2.2 z hz)

include hv

omit [RiemannSurface Y] in
/-- The product may be read in any frame. -/
theorem tangentProduct_apply (hz : z ∈ e.1.target) (hσ : f (e.1.symm z) ∈ (chart σ).source) :
    tangentProduct f v θ e z = ∑ i, v σ i (e.1.symm z) * θ σ i e z := by
  have h := mem_source_triangleAt (f (e.1.symm z))
  have h1 := hθ.1.2.1 σ _ e z hz hσ h (v σ · (e.1.symm z))
  rw [← hv σ _ _ hσ h] at h1
  simp only [tangentProduct, mul_comm (v _ _ _)]
  exact h1.symm

omit [RiemannSurface Y] in
theorem tangentProduct_eventuallyEq (hf : Continuous f) (hz : z ∈ e.1.target)
    (hσ : f (e.1.symm z) ∈ (chart σ).source) :
    tangentProduct f v θ e =ᶠ[𝓝 z] fun w => ∑ i, v σ i (e.1.symm w) * θ σ i e w := by
  filter_upwards [e.1.open_target.mem_nhds hz,
    (e.1.continuousAt_symm hz).eventually (eventually_mem_source hf hσ)] with w h1 h2
  exact tangentProduct_apply hv hθ h1 h2

/-- The product is holomorphic where the section and the differential are. -/
theorem analyticAt_tangentProduct [Finite κ] (hf : Continuous f) (hz : z ∈ e.1.target)
    (hzn : e.1.symm z ∉ branches node) (hd : ∀ᶠ y in 𝓝 (e.1.symm z), ∀ σ i,
      f y ∈ (chart σ).source → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v σ i) y) :
    AnalyticAt ℂ (tangentProduct f v θ e) z := by
  have hσ := mem_source_triangleAt (f (e.1.symm z))
  refine (Finset.univ.analyticAt_fun_sum fun i _ => (analyticAt_comp_symm e hz ?_).mul
    (analyticAt_of_mem_tangentForms hf hθ i hz hzn hσ)).congr
      (tangentProduct_eventuallyEq hv hθ hf hz hσ).symm
  filter_upwards [hd, eventually_mem_source hf hσ] with y h1 h2 using h1 _ i h2

omit [RiemannSurface Y] in
/-- The residue of the product. -/
theorem hasSimpleResidue_tangentProduct (hf : Continuous f) (hσ : f x ∈ (chart σ).source)
    (hvx : ∀ i, ContinuousAt (v σ i) x) {r : Fin 3 → ℂ}
    (hr : ∀ i, HasSimpleResidue (θ σ i) x (r i)) :
    HasSimpleResidue (tangentProduct f v θ) x (∑ i, v σ i x * r i) := by
  have hx : (chartMem x).1.symm (chartAt ℂ x x) = x := (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  have h1 := (tendsto_chartAt_symm_punctured x).mono_right nhdsWithin_le_nhds
  refine (tendsto_finsetSum _ fun i _ => ((hvx i).tendsto.comp h1).mul (hr i)).congr' ?_
  filter_upwards [mem_nhdsWithin_of_mem_nhds (tangentProduct_eventuallyEq (e := chartMem x) hv hθ hf
    (mem_chart_target ℂ x) (by rwa [hx]))] with z hz
  rw [hz, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

end Product

/-- The product is meromorphic off the branches of the nodes. -/
theorem meromorphicAt_tangentProduct [Finite κ] (hf : Continuous f)
    (hv : v ∈ polarTangents node f S) (hθ : θ ∈ tangentForms node f) {x : Y}
    (hx : x ∉ branches node) :
    _root_.MeromorphicAt (tangentProduct f v θ (chartMem x)) (chartAt ℂ x x) := by
  have hσ := mem_source_triangleAt (f x)
  have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
    (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
  refine (MeromorphicAt.fun_sum fun i _ => .mul ((hv.1 _ i x).1 hσ).1
    (analyticAt_of_mem_tangentForms (e := chartMem x) hf hθ i (mem_chart_target ℂ x)
      (by rwa [hxx]) (by rwa [hxx])).meromorphicAt).congr
        ((tangentProduct_eventuallyEq (e := chartMem x) hv.2.1 hθ hf (mem_chart_target ℂ x)
          (by rwa [hxx])).symm.filter_mono nhdsWithin_le_nhds)

/-- **The residue theorem** for the product of a section with poles and a regular differential. -/
theorem sum_residueAt_tangentProduct [CompactSpace Y] [Finite κ] (hf : Continuous f)
    (hn : ∀ k, f (node k).1 = f (node k).2)
    (hinj : Function.Injective fun p : κ × Bool => if p.2 then (node p.1).2 else (node p.1).1)
    {T : Finset Y} (hT : Disjoint (branches node) T) (hv : v ∈ polarTangents node f T)
    (hθ : θ ∈ tangentForms node f) : ∑ x ∈ T, residueAt (tangentProduct f v θ) x = 0 := by
  classical
  cases nonempty_fintype κ
  set B : κ × Bool → Y := fun p => if p.2 then (node p.1).2 else (node p.1).1
  have hB : ∀ p, B p ∈ branches node := by
    rintro ⟨k, _ | _⟩
    exacts [.inl ⟨k, rfl⟩, .inr ⟨k, rfl⟩]
  have hB' : ∀ {x}, x ∈ branches node → x ∈ Finset.univ.image B := by
    rintro x (⟨k, rfl⟩ | ⟨k, rfl⟩)
    exacts [Finset.mem_image_of_mem B (Finset.mem_univ (k, false)),
      Finset.mem_image_of_mem B (Finset.mem_univ (k, true))]
  have hd : ∀ y ∉ T, ∀ᶠ x in 𝓝 y, ∀ σ i, f x ∈ (chart σ).source →
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (v σ i) x := fun y hy => by
    filter_upwards [T.finite_toSet.isClosed.isOpen_compl.mem_nhds hy] with x hx σ i hσ
    exact ((hv.1 σ i x).1 hσ).2 hx
  set η := tangentProduct f v θ
  have ha : ∀ (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ T ∪ Finset.univ.image B →
      AnalyticAt ℂ (η e) z := fun e z hz h => by
    rw [Finset.mem_union, not_or] at h
    exact analyticAt_tangentProduct hv.2.1 hθ hf hz (fun h' => h.2 (hB' h')) (hd _ h.1)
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
  choose ρ hρ using fun k i => hθ.2 (triangleAt (f (node k).1)) i k (mem_source_triangleAt _)
  have hk : ∀ p, HasSimpleResidue η (B p)
      (if p.2 then -∑ i, v (triangleAt (f (node p.1).1)) i (node p.1).1 * ρ p.1 i else
        ∑ i, v (triangleAt (f (node p.1).1)) i (node p.1).1 * ρ p.1 i) := by
    have h1 : ∀ {σ x} {r : Fin 3 → ℂ}, x ∈ branches node → f x ∈ (chart σ).source →
        (∀ i, HasSimpleResidue (θ σ i) x (r i)) → HasSimpleResidue η x (∑ i, v σ i x * r i) :=
      fun {σ x r} hx hσ => hasSimpleResidue_tangentProduct hv.2.1 hθ hf hσ fun i =>
        (((hv.1 σ i x).1 hσ).2 (disjoint_left.1 hT hx)).continuousAt
    rintro ⟨k, _ | _⟩
    · exact h1 (x := (node k).1) (.inl ⟨k, rfl⟩) (mem_source_triangleAt _) fun i => (hρ k i).1
    · have h3 := h1 (x := (node k).2) (.inr ⟨k, rfl⟩)
        (hn k ▸ mem_source_triangleAt (f (node k).1)) fun i => (hρ k i).2
      simp only [mul_neg, Finset.sum_neg_distrib, ← hv.2.2] at h3
      exact h3
  have hsum := sum_residueAt_eq_zero (T ∪ Finset.univ.image B) ha
    (fun e e' z hz _ => tangentProduct_transition hθ hz) fun x hx => by
      obtain hx | hx := Finset.mem_union.1 hx
      · exact meromorphicAt_tangentProduct hf hv hθ (disjoint_right.1 hT hx)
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

end GromovWitten.ToricTriangulation
