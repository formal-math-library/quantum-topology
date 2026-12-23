/-
Generic pairs of sections of a bifold bundle.
-/
import Canon.Lemmas.GaugeAnalysis.Marking.GenericPair
import Canon.Lemmas.GaugeAnalysis.Marking.Sections
import Canon.Lemmas.Manifold.GenericSection
import Canon.Lemmas.FurtherTheorems.DottedFoams.OpenPart

/-!
# Generic pairs of sections

A bifold bundle of dimension at most five has over each open set off the singular set two sections
which are dependent only in a generic way.

## Main results

* `GaugeAnalysis.Marking.exists_genericSections`: the sections.
-/

open scoped Manifold ContDiff Topology
open Set Filter Module TopologicalSpace InstantonWeb FurtherTheorems.DottedFoams

noncomputable section

namespace GaugeAnalysis.Marking

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M] [T2Space M]

/-- **Generic pairs of sections** on a bifold without singular set, in the frames of the sections of
the charts. -/
theorem exists_genericSections_chartSection {A : BifoldAtlas n I M (∅ : Set M)} (P : BifoldBundle A)
    (hn : n < 6) :
    ∃ s : ChartSection A → M → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      (∀ σ, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ (s σ)
        σ.baseSet) ∧
      (∀ σ ρ, ∀ m ∈ σ.baseSet, m ∈ ρ.baseSet →
        Prod.map (cocycle P σ ρ m) (cocycle P σ ρ m) (s ρ m) = s σ m) ∧
      ∀ m, ∃ σ, m ∈ σ.baseSet ∧
        IsGenericPair (s σ m) (fderiv ℝ (s σ ∘ A.chart σ.index) (σ.toFun m)) := by
  have hc : ∀ (σ : ChartSection A) {m}, m ∈ σ.baseSet →
      ContMDiffAt 𝓘(ℝ, Coord n) I ∞ (A.chart σ.index) (σ.toFun m) := fun σ m hm =>
    A.contMDiffAt_chart _ _ (σ.mapsTo hm) (isFree_of_mem_domain (σ.mapsTo hm))
  let T : ChartSection A → ChartSection A → M → Module.End ℝ
      (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) := fun σ ρ m =>
    (cocycle P σ ρ m).toLinearMap.prodMap (cocycle P σ ρ m).toLinearMap
  let Q : ChartSection A → (M → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) → M → Prop :=
    fun σ s m => m ∈ σ.baseSet ∧
      IsGenericPair (s m) (fderiv ℝ (s ∘ A.chart σ.index) (σ.toFun m))
  have hT1 : ∀ σ, ∀ m ∈ σ.baseSet, T σ σ m = LinearMap.id := fun σ m hm => by
    simp only [T, cocycle_self hm]
    rfl
  have hT : ∀ σ ρ θ, ∀ m ∈ σ.baseSet, m ∈ ρ.baseSet → m ∈ θ.baseSet → ∀ v,
      T σ ρ m (T ρ θ m v) = T σ θ m v := fun σ ρ θ m h1 h2 h3 v => by
    simp only [T, ← cocycle_mul h1 h2 h3]
    rfl
  have hTs : ∀ σ ρ v, ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞
      (fun m => T σ ρ m v) (σ.baseSet ∩ ρ.baseSet) :=
    fun σ ρ v m hm => (((contMDiffAt_cocycle hm.1 hm.2).clm_apply contMDiffAt_const).prodMk_space
      ((contMDiffAt_cocycle hm.1 hm.2).clm_apply contMDiffAt_const)).contMDiffWithinAt
  have hcongr : ∀ σ s s' m, s =ᶠ[𝓝 m] s' → Q σ s m → Q σ s' m := fun σ s s' m h hm => by
    have h' : s ∘ A.chart σ.index =ᶠ[𝓝 (σ.toFun m)] s' ∘ A.chart σ.index :=
      Filter.EventuallyEq.comp_tendsto (by rwa [σ.chart_toFun m hm.1]) (hc σ hm.1).continuousAt
    refine ⟨hm.1, ?_⟩
    rw [← h'.fderiv_eq, ← h.self_of_nhds]
    exact hm.2
  have hgen : ∀ σ (s : M → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (β : M → ℝ),
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ s σ.baseSet →
      ContMDiff I 𝓘(ℝ) ∞ β →
      Function.support β ⊆ σ.baseSet → ∃ y, ∀ m, β m ≠ 0 → Q σ (fun z => s z - β z • y) m := by
    intro σ s β hs hβ hsub
    let c := A.chart σ.index
    let Ω := A.domain σ.index ∩ c ⁻¹' Function.support β
    have hΩ : IsOpen Ω := (A.continuousOn_chart _).isOpen_inter_preimage (A.isOpen_domain _)
      hβ.continuous.isOpen_support
    have hcy : ∀ y ∈ Ω, ContMDiffAt 𝓘(ℝ, Coord n) I ∞ c y := fun y hy =>
      A.contMDiffAt_chart _ _ hy.1 (isFree_of_mem_domain hy.1)
    have hβc : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (β ∘ c) y := fun y hy =>
      (hβ.contMDiffAt.comp y (hcy y hy)).contDiffAt
    have hsc : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (s ∘ c) y := fun y hy =>
      ((hs.contMDiffAt (σ.isOpen_baseSet.mem_nhds (hsub hy.2))).comp y (hcy y hy)).contDiffAt
    have hf : ∀ y ∈ Ω, ContDiffAt ℝ ∞ (fun z => ((β ∘ c) z)⁻¹ • (s ∘ c) z) y := fun y hy =>
      ((hβc y hy).inv hy.2).smul (hsc y hy)
    obtain ⟨v, hv⟩ := exists_isGenericPair (by simpa) hΩ fun y hy => (hf y hy).contDiffWithinAt
    refine ⟨v, fun m hm => ⟨hsub hm, ?_⟩⟩
    have hcm : c (σ.toFun m) = m := σ.chart_toFun m (hsub hm)
    have hy : σ.toFun m ∈ Ω := ⟨σ.mapsTo (hsub hm), show β _ ≠ 0 from hcm.symm ▸ hm⟩
    have h1 := (hv _ hy).smul hy.2 (fderiv ℝ (β ∘ c) (σ.toFun m))
    have h2 := ((hβc _ hy).differentiableAt (by simp)).hasFDerivAt.smul
      ((((hf _ hy).differentiableAt (by simp)).hasFDerivAt).sub_const v)
    have h3 : (fun z => s z - β z • v) ∘ c =ᶠ[𝓝 (σ.toFun m)]
        (β ∘ c) • fun z => ((β ∘ c) z)⁻¹ • (s ∘ c) z - v := by
      filter_upwards [hΩ.mem_nhds hy] with z hz
      show s (c z) - β (c z) • v = β (c z) • ((β (c z))⁻¹ • s (c z) - v)
      rw [smul_sub, smul_inv_smul₀ hz.2]
    have h4 := h3.self_of_nhds
    simp only [Function.comp_apply, hcm] at h4
    show IsGenericPair (s m - β m • v) _
    rw [h4, h3.fderiv_eq, h2.fderiv]
    exact h1
  have hzero : ∀ σ (s t : M → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) (β : M → ℝ),
      ∀ m ∈ σ.baseSet,
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ s m →
      ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) ∞ t m →
        ContMDiff I 𝓘(ℝ) ∞ β → (∀ z, 0 ≤ β z) → β m = 0 → Q σ s m →
          Q σ (fun z => s z - β z • t z) m := by
    intro σ s t β m hm hs ht hβ h0 h1 h
    have hcm := σ.chart_toFun m hm
    have hd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : M → V},
        ContMDiffAt I 𝓘(ℝ, V) ∞ f m →
          DifferentiableAt ℝ (f ∘ A.chart σ.index) (σ.toFun m) := fun {V} _ _ f hf =>
      ((hcm.symm ▸ hf).comp (σ.toFun m) (hc σ hm)).contDiffAt.differentiableAt (by simp)
    have h2 : fderiv ℝ (β ∘ A.chart σ.index) (σ.toFun m) = 0 :=
      IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun z => by
        simp only [Function.comp_apply, hcm, h1]
        exact h0 _)
    have h3 := (hd hs).hasFDerivAt.sub ((hd hβ.contMDiffAt).hasFDerivAt.smul (hd ht).hasFDerivAt)
    refine ⟨hm, ?_⟩
    have h4 : fderiv ℝ ((fun z => s z - β z • t z) ∘ A.chart σ.index) (σ.toFun m) =
        fderiv ℝ (s ∘ A.chart σ.index) (σ.toFun m) := h3.fderiv.trans (by
      simp [h2, hcm, h1])
    show IsGenericPair (s m - β m • t m) _
    rw [h4, h1, zero_smul, sub_zero]
    exact h.2
  obtain ⟨s, h1, h2, h3⟩ := Manifold.exists_section_forall (I := I) (fun σ => σ.isOpen_baseSet)
    (exists_chartSection_mem A) hT1 hT hTs hcongr hgen hzero
  exact ⟨s, h1, h2, fun m => (h3 m).imp fun σ h => ⟨h.1, h.2.2⟩⟩

/-- **Generic pairs of sections** over an open set off the singular set, in the orbifold frames. -/
theorem exists_genericSections {S : Set M} {A : BifoldAtlas n I M S} (P : BifoldBundle A)
    (hn : n < 6) {O : Opens M} (hO : Disjoint (O : Set M) S) :
    ∃ s : A.Index → Coord n → EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiffOn ℝ ∞ (s i) {x | A.IsRegularPoint i x ∧ A.chart i x ∈ O}) ∧
      (∀ i j x y, A.IsRegularPoint i x → A.IsRegularPoint j y → A.chart i x = A.chart j y →
        A.chart i x ∈ O →
          s j y = Prod.map (P.transition i j x y) (P.transition i j x y) (s i x)) ∧
      ∀ m ∈ O, ∃ i x, A.IsRegularPoint i x ∧ A.chart i x = m ∧
        IsGenericPair (s i x) (fderiv ℝ (s i) x) := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  have := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  have := O.isOpen.locallyCompactSpace
  obtain ⟨s, h1, h2, h3⟩ := exists_genericSections_chartSection (openBundle hO P) hn
  let i₀ : ChartSection (openAtlas A O hO) → A.Index := fun σ => (σ.index : Patch A O).index
  have hreg : ∀ (σ : ChartSection (openAtlas A O hO)) (m : O), m ∈ σ.baseSet →
      A.IsRegularPoint (i₀ σ) (σ.toFun m) ∧ A.chart (i₀ σ) (σ.toFun m) = m := fun σ m hm =>
    ⟨(Patch.mem_dom σ.index _ (σ.mapsTo hm)).1, (Patch.coe_chart σ.index (σ.mapsTo hm)).symm.trans
      (congrArg Subtype.val (σ.chart_toFun m hm))⟩
  -- the values in the frames of the sections, carried to the orbifold frames
  let F : ChartSection (openAtlas A O hO) → O → A.Index → Coord n →
      EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) := fun σ m i x =>
    Prod.map (P.transition (i₀ σ) i (σ.toFun m) x) (P.transition (i₀ σ) i (σ.toFun m) x) (s σ m)
  have hF : ∀ i x, A.IsRegularPoint i x → ∀ (m : O), A.chart i x = m → ∀ σ ρ, m ∈ σ.baseSet →
      m ∈ ρ.baseSet → F σ m i x = F ρ m i x := fun i x hx m hm σ ρ hσ hρ => by
    simp only [F, ← h2 σ ρ m hσ hρ, ← P.transition_comp _ (i₀ σ) _ _ (σ.toFun m) _ (hreg ρ m hρ).1
      (hreg σ m hσ).1 hx ((hreg ρ m hρ).2.trans (hreg σ m hσ).2.symm)
      ((hreg σ m hσ).2.trans hm.symm)]
    rfl
  have hex : ∀ i x, ∃ v, A.IsRegularPoint i x → ∀ (m : O), A.chart i x = m →
      ∀ σ, m ∈ σ.baseSet → v = F σ m i x := fun i x => by
    by_cases hx : A.IsRegularPoint i x ∧ A.chart i x ∈ O
    · obtain ⟨σ, hσ⟩ := exists_chartSection_mem (openAtlas A O hO) ⟨_, hx.2⟩
      refine ⟨F σ ⟨_, hx.2⟩ i x, fun _ m e ρ hm => ?_⟩
      obtain rfl : m = ⟨_, hx.2⟩ := Subtype.ext e.symm
      exact hF i x hx.1 _ rfl _ _ hσ hm
    · exact ⟨0, fun h m e => absurd ⟨h, e ▸ m.2⟩ hx⟩
  choose s' hs' using hex
  have hloc : ∀ σ, ∀ m ∈ σ.baseSet,
      s' (i₀ σ) =ᶠ[𝓝 (σ.toFun m)] s σ ∘ (openAtlas A O hO).chart σ.index := fun σ m hm => by
    have hb : ∀ᶠ r in 𝓝 (σ.toFun m), (openAtlas A O hO).chart σ.index r ∈ σ.baseSet :=
      (((openAtlas A O hO).continuousOn_chart _).continuousAt
        (((openAtlas A O hO).isOpen_domain _).mem_nhds (σ.mapsTo hm))).preimage_mem_nhds
          (by rw [σ.chart_toFun m hm]; exact σ.isOpen_baseSet.mem_nhds hm)
    filter_upwards [((openAtlas A O hO).isOpen_domain _).mem_nhds (σ.mapsTo hm), hb] with r hr hrb
    have h4 := hreg σ _ hrb
    have h5 : A.chart (i₀ σ) r = (openAtlas A O hO).chart σ.index r :=
      (Patch.coe_chart σ.index hr).symm
    have h6 : σ.toFun ((openAtlas A O hO).chart σ.index r) = r :=
      Patch.injOn_chart σ.index (σ.mapsTo hrb) hr (h4.2.trans h5.symm)
    have h7 : A.IsRegularPoint (i₀ σ) r := (Patch.mem_dom σ.index r hr).1
    rw [hs' _ _ h7 _ h5 σ hrb]
    simp only [F, h6, P.transition_self _ _ h7]
    rfl
  refine ⟨s', fun i x hx => ?_, fun i j x y hx hy e hm => ?_, fun m hm => ?_⟩
  · obtain ⟨a, rfl, hxa, -⟩ := exists_patch (O := O) hx.1 hx.2 univ_mem
    obtain ⟨σ, rfl, hσ, hσx⟩ := exists_chartSection (A := openAtlas A O hO) a hxa
    have h4 := hloc σ _ hσ
    rw [hσx] at h4
    refine (ContDiffAt.congr_of_eventuallyEq ?_ h4).contDiffWithinAt
    exact (((h1 σ).contMDiffAt (σ.isOpen_baseSet.mem_nhds hσ)).comp x
      ((openAtlas A O hO).contMDiffAt_chart _ _ hxa (isFree_of_mem_domain hxa))).contDiffAt
  · obtain ⟨σ, hσ⟩ := exists_chartSection_mem (openAtlas A O hO) ⟨_, hm⟩
    have h4 := hreg σ _ hσ
    rw [hs' i x hx ⟨_, hm⟩ rfl σ hσ, hs' j y hy ⟨_, hm⟩ e.symm σ hσ]
    simp only [F, ← P.transition_comp _ _ _ _ _ _ h4.1 hx hy h4.2 e]
    rfl
  · obtain ⟨σ, hσ, h⟩ := h3 ⟨m, hm⟩
    have h4 := hloc σ _ hσ
    refine ⟨_, _, (hreg σ _ hσ).1, (hreg σ _ hσ).2, ?_⟩
    rwa [h4.fderiv_eq, h4.self_of_nhds, Function.comp_apply, σ.chart_toFun _ hσ]

end GaugeAnalysis.Marking
