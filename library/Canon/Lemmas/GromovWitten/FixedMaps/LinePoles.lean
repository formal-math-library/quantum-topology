/-
Differentials with simple poles and values in a pulled back line bundle.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.LineAction
import Canon.Lemmas.GromovWitten.Hodge.Restriction

/-!
# Differentials with values in a line bundle and given simple poles

A section of the pull back of `O(l)` to a compact Riemann surface, times a differential with simple
poles, is a differential with values in the line bundle.  Sums of such products are used to find
differentials with given residues.

## Main definitions

* `GromovWitten.FixedMaps.HasLinePoles`: differentials with values in `φ^* O(l)`, with given
  residues.

## Main results

* `GromovWitten.FixedMaps.exists_hasLinePoles_mul`: the product of a section and a differential.
-/

open Filter Set Topology RiemannSurface StableMappingClass.Moduli
open scoped Manifold OnePoint

noncomputable section

namespace GromovWitten.FixedMaps

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace ℂ Y] {φ : Y → OnePoint ℂ} {l : ℤ}

/-- The pair `θ` is a differential with values in `φ^* O(l)` that is holomorphic off the set `S` and
has at the points of `S` at most simple poles, with the residue `a b x` at `x` in the frame `b`. -/
structure HasLinePoles (φ : Y → OnePoint ℂ) (l : ℤ) (θ : Bool → atlas ℂ Y → ℂ → ℂ) (S : Set Y)
    (a : Bool → Y → ℂ) : Prop where
  /-- Each of the two differentials is holomorphic off `S` where its frame is defined. -/
  isForm : ∀ b (e e' : atlas ℂ Y),
    DifferentiableOn ℂ (θ b e) (e.1.target ∩ e.1.symm ⁻¹' (S ∪ φ ⁻¹' {framePole b})ᶜ) ∧
      EqOn (θ b e) 0 (e.1.target ∩ e.1.symm ⁻¹' (S ∪ φ ⁻¹' {framePole b})ᶜ)ᶜ ∧
      ∀ z ∈ (e'.1.symm.trans e.1).source,
        θ b e' z = θ b e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z
  /-- The first differential is `φ ^ l` times the second. -/
  eq_zpow_mul : ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target, ∀ c : ℂ, c ≠ 0 → φ (e.1.symm z) = c →
    θ false e z = c ^ l * θ true e z
  /-- The residues. -/
  hasSimpleResidue : ∀ b, ∀ x ∈ S, φ x ≠ framePole b → HasSimpleResidue (θ b) x (a b x)

/-- Sums of differentials with values in a line bundle. -/
theorem HasLinePoles.sum {ι : Type*} {s : Finset ι} {θ : ι → Bool → atlas ℂ Y → ℂ → ℂ} {S : Set Y}
    {a : ι → Bool → Y → ℂ} (h : ∀ i ∈ s, HasLinePoles φ l (θ i) S (a i)) :
    HasLinePoles φ l (∑ i ∈ s, θ i) S (∑ i ∈ s, a i) := by
  have hs : ∀ b (e : atlas ℂ Y) (z : ℂ), (∑ i ∈ s, θ i) b e z = ∑ i ∈ s, θ i b e z :=
    fun b e z => by simp
  refine ⟨fun b e e' => ⟨?_, fun z hz => ?_, fun z hz => ?_⟩, fun e z hz c hc h0 => ?_,
    fun b x hx hb => ?_⟩
  · exact (DifferentiableOn.fun_sum fun i hi => ((h i hi).isForm b e e').1).congr
      fun z _ => hs b e z
  · rw [hs]
    exact Finset.sum_eq_zero fun i hi => ((h i hi).isForm b e e').2.1 hz
  · rw [hs, hs, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i hi => ((h i hi).isForm b e e').2.2 z hz
  · rw [hs, hs, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => (h i hi).eq_zpow_mul e z hz c hc h0
  · have := tendsto_finsetSum s fun i hi => (h i hi).hasSimpleResidue b x hx hb
    simp only [HasSimpleResidue, Finset.sum_apply, Finset.mul_sum]
    exact this

variable [RiemannSurface Y]

/-- **The product of a section and a differential** with simple poles at points of a set `S'` over
`0` and `∞`.  The poles off the smaller set `S` are cancelled by zeros of the section. -/
theorem exists_hasLinePoles_mul (hφ : Continuous φ) {S S' : Set Y} (hS' : S'.Finite) (hS : S ⊆ S')
    (h0 : ∀ x ∈ S', φ x = ((0 : ℂ) : OnePoint ℂ) ∨ φ x = ∞) {m : Bool → Y → ℂ}
    (hm : m ∈ lineSections (Empty.elim : Empty → Y × Y) φ l) {η : atlas ℂ Y → ℂ → ℂ} {a : Y → ℂ}
    (hη : HasPoles η S' a)
    (ha : ∀ b, ∀ x ∈ S' \ S, φ x ≠ framePole b → m b x * a x = 0) :
    ∃ θ, HasLinePoles φ l θ S (fun b x => m b x * a x) ∧ ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target,
      e.1.symm z ∉ S' → φ (e.1.symm z) ≠ framePole b →
        θ b e z = m b (e.1.symm z) * η e z := by
  have hopen : ∀ b, IsOpen (S ∪ φ ⁻¹' {framePole b})ᶜ := fun b =>
    ((hS'.subset hS).isClosed.union (isClosed_singleton.preimage hφ)).isOpen_compl
  have hpole : ∀ b, IsOpen {y | φ y ≠ framePole b} := fun b =>
    (isClosed_singleton.preimage hφ).isOpen_compl
  -- the section and the differential are holomorphic
  have hmd : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, φ (e.1.symm z) ≠ framePole b →
      DifferentiableAt ℂ (fun w => m b (e.1.symm w)) z := fun b e z hz h => by
    simpa [e.1.right_inv hz, Function.comp_def] using
      differentiableAt_comp_symm ((hm.1 b _).1 h) e (e.1.map_target hz)
  have hηd : ∀ (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S' → DifferentiableAt ℂ (η e) z :=
    fun e z hz h => (hη.isForm e e).1.differentiableAt
      ((e.1.isOpen_inter_preimage_symm hS'.isClosed.isOpen_compl).mem_nhds ⟨hz, h⟩)
  have hnear : ∀ (e : atlas ℂ Y), ∀ z ∈ e.1.target, ∀ᶠ w in 𝓝[≠] z,
      w ∈ e.1.target ∧ e.1.symm w ∉ S' := fun e z hz => by
    have h1 : (S' \ {e.1.symm z})ᶜ ∈ 𝓝 (e.1.symm z) :=
      hS'.sdiff.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((e.1.continuousAt_symm hz).preimage_mem_nhds h1),
      mem_nhdsWithin_of_mem_nhds (e.1.open_target.mem_nhds hz), self_mem_nhdsWithin]
      with w hw hwt hne
    exact ⟨hwt, fun h => hw ⟨h, fun he => hne (e.1.symm.injOn hwt hz he)⟩⟩
  have hnearφ : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, φ (e.1.symm z) ≠ framePole b →
      ∀ᶠ w in 𝓝 z, φ (e.1.symm w) ≠ framePole b := fun b e z hz h =>
    (e.1.continuousAt_symm hz).preimage_mem_nhds ((hpole b).mem_nhds h)
  -- the residue of the product
  have hres : ∀ b x, φ x ≠ framePole b → Tendsto (fun z => (z - chartAt ℂ x x) *
      (m b ((chartAt ℂ x).symm z) * η (chartMem x) z)) (𝓝[≠] chartAt ℂ x x)
        (𝓝 (m b x * S'.indicator a x)) := fun b x hx => by
    have ht : chartAt ℂ x x ∈ (chartMem x).1.target := mem_chart_target ℂ x
    have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    have h1 := (hmd b (chartMem x) _ ht (by rwa [hxx])).continuousAt.tendsto
    rw [hxx] at h1
    have h2 : Tendsto (fun z => (z - chartAt ℂ x x) * η (chartMem x) z) (𝓝[≠] chartAt ℂ x x)
        (𝓝 (S'.indicator a x)) := by
      by_cases hxS : x ∈ S'
      · rw [indicator_of_mem hxS]
        exact hη.hasSimpleResidue x hxS
      · rw [indicator_of_notMem hxS]
        have h3 := ((continuous_sub_right (chartAt ℂ x x)).tendsto _).mul
          (hηd (chartMem x) _ ht (by rwa [hxx])).continuousAt.tendsto
        rw [sub_self, zero_mul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
    exact ((h1.mono_left nhdsWithin_le_nhds).mul h2).congr fun z => by ring
  have hloc : ∀ b x, x ∉ S → φ x ≠ framePole b → ∃ G : ℂ → ℂ, AnalyticAt ℂ G (chartAt ℂ x x) ∧
      (fun z => m b ((chartAt ℂ x).symm z) * η (chartMem x) z) =ᶠ[𝓝[≠] chartAt ℂ x x] G :=
    fun b x hxS hx => by
    have ht : chartAt ℂ x x ∈ (chartMem x).1.target := mem_chart_target ℂ x
    have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    refine exists_analyticAt_of_tendsto_mul ?_ ?_
    · filter_upwards [hnear (chartMem x) _ ht, mem_nhdsWithin_of_mem_nhds
        (hnearφ b (chartMem x) _ ht (by rwa [hxx]))] with w hw hwφ
      exact (hmd b (chartMem x) w hw.1 hwφ).mul (hηd _ w hw.1 hw.2)
    · have h := hres b x hx
      rwa [show m b x * S'.indicator a x = 0 from ?_] at h
      by_cases hxS' : x ∈ S'
      · rw [indicator_of_mem hxS', ha b x ⟨hxS', hxS⟩ hx]
      · rw [indicator_of_notMem hxS', mul_zero]
  have hu : ∀ b, ∃ ω : atlas ℂ Y → ℂ → ℂ, (∀ e e' : atlas ℂ Y,
      DifferentiableOn ℂ (ω e) (e.1.target ∩ e.1.symm ⁻¹' (S ∪ φ ⁻¹' {framePole b})ᶜ) ∧
      EqOn (ω e) 0 (e.1.target ∩ e.1.symm ⁻¹' (S ∪ φ ⁻¹' {framePole b})ᶜ)ᶜ ∧
      ∀ z ∈ (e'.1.symm.trans e.1).source,
        ω e' z = ω e ((e'.1.symm.trans e.1) z) * deriv (e'.1.symm.trans e.1) z) ∧
      ∀ e : atlas ℂ Y, ∀ z ∈ e.1.target ∩ e.1.symm ⁻¹' (S ∪ φ ⁻¹' {framePole b})ᶜ,
        ContinuousAt (fun w => m b (e.1.symm w) * η e w) z → ω e z = m b (e.1.symm z) * η e z := by
    refine fun b => exists_isForm (hopen b) (u := fun e w => m b (e.1.symm w) * η e w)
      (fun e z hz => ?_) fun e e' z hz =>
        mem_of_superset
          (mem_nhdsWithin_of_mem_nhds ((e'.1.symm.trans e.1).open_source.mem_nhds hz))
          fun w hw => show _ = _ by
            rw [(hη.isForm e e').2.2 w hw, symm_transition e e' hw, mul_assoc]
    set x := e.1.symm z
    set T := e.1.symm.trans (chartMem x).1
    have hzT : z ∈ T.source := ⟨hz.1, mem_chart_source ℂ x⟩
    obtain ⟨G, hG, hGu⟩ := hloc b x (fun h => hz.2 (Or.inl h)) fun h => hz.2 (Or.inr h)
    have hT := (differentiableOn_transition (chartMem x) e).analyticAt (T.open_source.mem_nhds hzT)
    refine ⟨fun w => G (T w) * deriv T w, (hG.comp (g := G) (f := T) (x := z) hT).mul hT.deriv, ?_⟩
    have hTne : Tendsto T (𝓝[≠] z) (𝓝[≠] T z) := tendsto_nhdsWithin_iff.2
      ⟨(T.continuousAt hzT).tendsto.mono_left nhdsWithin_le_nhds, T.eventually_ne_nhdsWithin hzT⟩
    filter_upwards [hTne.eventually hGu, mem_nhdsWithin_of_mem_nhds (T.open_source.mem_nhds hzT)]
      with w h1 h2
    rw [← h1, (hη.isForm (chartMem x) e).2.2 w h2, ← symm_transition (chartMem x) e h2, mul_assoc]
  choose θ hθ hθu using hu
  have hval : ∀ b (e : atlas ℂ Y), ∀ z ∈ e.1.target, e.1.symm z ∉ S' →
      φ (e.1.symm z) ≠ framePole b → θ b e z = m b (e.1.symm z) * η e z := fun b e z hz hzS h =>
    hθu b e z ⟨hz, fun h' => h'.elim (fun h' => hzS (hS h')) h⟩
      ((hmd b e z hz h).continuousAt.mul (hηd e z hz hzS).continuousAt)
  refine ⟨θ, ⟨hθ, fun e z hz c hc h => ?_, fun b x hx hb => ?_⟩, hval⟩
  · have hzS : e.1.symm z ∉ S' := fun h' => by
      obtain h1 | h1 := h0 _ h' <;> simp_all
    rw [hval false e z hz hzS (by simp [h, framePole]), hval true e z hz hzS (by
      simp [h, framePole, hc]), hm.2.1 _ c hc h, mul_assoc]
  · have h1 := hres b x hb
    rw [indicator_of_mem (hS hx)] at h1
    have ht : chartAt ℂ x x ∈ (chartMem x).1.target := mem_chart_target ℂ x
    have hxx : (chartMem x).1.symm (chartAt ℂ x x) = x :=
      (chartAt ℂ x).left_inv (mem_chart_source ℂ x)
    refine h1.congr' ?_
    filter_upwards [hnear (chartMem x) _ ht, mem_nhdsWithin_of_mem_nhds
      (hnearφ b (chartMem x) _ ht (by rwa [hxx]))] with w hw hwφ
    rw [hval b (chartMem x) w hw.1 hw.2 hwφ]

end GromovWitten.FixedMaps
