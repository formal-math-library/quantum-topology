/-
Links over curves in a plane.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Exchange
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.GrowthLaws
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Tubes

/-!
# Links over curves in a plane

The zeros of a function on a plane in a chart, together with a link off the chart, are a link.  The
regions of such functions grow and shrink, and changes at different places can be exchanged.

## Main results

* `FurtherProofs.SingularCube.PlaneTubes.isLink_planeLink`
* `FurtherProofs.SingularCube.PlaneTubes.exists_isGrowth`
* `FurtherProofs.SingularCube.PlaneTubes.exists_growth_comm`
-/

open Set Filter Function Manifold Metric
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherProofs.SingularCube

/-- Squares of maps which commute up to sign. -/
theorem exists_eq_smul_of_square {G₁ G₂ G₃ G₄ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [AddCommGroup G₃] [AddCommGroup G₄] {m n : G₁ →+ G₂} {m' n' : G₂ →+ G₄} {k l : G₁ →+ G₃}
    {k' l' : G₃ →+ G₄} (h : ∃ s : ℤˣ, ∀ x, n' (n x) = s • l' (l x))
    (hm : ∃ s : ℤˣ, ∀ x, m x = s • n x) (hm' : ∃ s : ℤˣ, ∀ x, m' x = s • n' x)
    (hk : ∃ s : ℤˣ, ∀ x, k x = s • l x) (hk' : ∃ s : ℤˣ, ∀ x, k' x = s • l' x) :
    ∃ s : ℤˣ, ∀ x, m' (m x) = s • k' (k x) := by
  obtain ⟨s, h⟩ := h
  obtain ⟨a, hm⟩ := hm
  obtain ⟨a', hm'⟩ := hm'
  obtain ⟨b, hk⟩ := hk
  obtain ⟨b', hk'⟩ := hk'
  refine ⟨a' * (a * (s * (b' * b))), fun x => ?_⟩
  have h₁ : l x = b • k x := by rw [hk, smul_smul, Int.units_mul_self, one_smul]
  have h₂ (y) : l' y = b' • k' y := by rw [hk', smul_smul, Int.units_mul_self, one_smul]
  rw [hm', hm, Units.smul_def a, map_zsmul, ← Units.smul_def, h, h₂, h₁, Units.smul_def b,
    map_zsmul, ← Units.smul_def]
  simp only [smul_smul]

section Mem

variable {Y : Type*} {K : Set Y} {κ : ℂ × ℝ → Y} {Z : Set ℂ}

/-- The link over a curve in the chart. -/
theorem mem_planeLink_iff (hκ : Injective κ) (hK : Disjoint K (range κ)) {q : ℂ × ℝ} :
    κ q ∈ planeLink κ K Z ↔ q.1 ∈ Z ∧ q.2 = 0 := by
  constructor
  · rintro (h | ⟨z, hz, h⟩)
    · exact (hK.le_bot ⟨h, mem_range_self q⟩).elim
    · obtain rfl := hκ h
      exact ⟨hz, rfl⟩
  · rintro ⟨h, h'⟩
    exact .inr ⟨q.1, h, congrArg κ (Prod.ext rfl h'.symm)⟩

/-- The link over a curve off the chart. -/
theorem mem_planeLink_iff_of_notMem {y : Y} (hy : y ∉ range κ) : y ∈ planeLink κ K Z ↔ y ∈ K :=
  ⟨fun h => h.resolve_right fun ⟨_, _, h⟩ => hy ⟨_, h⟩, .inl⟩

/-- Two functions which agree far away give a change. -/
theorem isChange_planeLink (hκ : Injective κ) (hK : Disjoint K (range κ)) {o f f' : ℂ → ℝ}
    (hf : IsPicture o f) (hf' : IsPicture o f') :
    IsChange κ f f' (planeLink κ K (f ⁻¹' {0})) (planeLink κ K (f' ⁻¹' {0})) where
  contDiff := hf.contDiff
  contDiff' := hf'.contDiff
  fderiv_ne_zero := hf.fderiv_ne_zero
  fderiv_ne_zero' := hf'.fderiv_ne_zero
  eventuallyEq := hf'.eventuallyEq.trans hf.eventuallyEq.symm
  mem_iff _ := mem_planeLink_iff hκ hK
  mem_iff' _ := mem_planeLink_iff hκ hK
  mem_iff_mem hy := (mem_planeLink_iff_of_notMem hy).trans (mem_planeLink_iff_of_notMem hy).symm

/-- Where a function does not change, its surface stands still. -/
theorem mem_changeSurface_planeLink_iff (hκ : Injective κ) (hK : Disjoint K (range κ)) {f φ : ℂ → ℝ}
    {y : Y} (hy : y ∉ κ '' (tsupport φ ×ˢ {0})) (t : ℝ) :
    (t, y) ∈ changeSurface κ f (f + φ) (planeLink κ K (f ⁻¹' {0})) ↔
      y ∈ planeLink κ K (f ⁻¹' {0}) := by
  by_cases h : y ∈ range κ
  · obtain ⟨q, rfl⟩ := h
    rw [mem_changeSurface_iff hκ, mem_planeLink_iff hκ hK]
    refine and_congr_left fun h => ?_
    have h1 : φ q.1 = 0 := image_eq_zero_of_notMem_tsupport fun h1 => hy ⟨q, ⟨h1, h⟩, rfl⟩
    simp [h1]
  · exact mem_changeSurface_iff_of_notMem h

/-- Where the function `ψ` vanishes, the surface of a change is the same when `ψ` is added. -/
theorem mem_changeSurface_planeLink_iff_add (hκ : Injective κ) {f φ ψ : ℂ → ℝ} {y : Y}
    (hy : y ∉ κ '' (tsupport ψ ×ˢ {0})) (t : ℝ) :
    (t, y) ∈ changeSurface κ f (f + φ) (planeLink κ K (f ⁻¹' {0})) ↔
      (t, y) ∈ changeSurface κ (f + ψ) (f + ψ + φ) (planeLink κ K ((f + ψ) ⁻¹' {0})) := by
  by_cases h : y ∈ range κ
  · obtain ⟨q, rfl⟩ := h
    rw [mem_changeSurface_iff hκ, mem_changeSurface_iff hκ]
    refine and_congr_left fun h => ?_
    have h1 : ψ q.1 = 0 := image_eq_zero_of_notMem_tsupport fun h1 => hy ⟨q, ⟨h1, h⟩, rfl⟩
    simp [h1]
  · rw [mem_changeSurface_iff_of_notMem h, mem_changeSurface_iff_of_notMem h,
      mem_planeLink_iff_of_notMem h, mem_planeLink_iff_of_notMem h]

end Mem

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {U L₀ K : Set Y} {κ : ℂ × ℝ → Y} {o : ℂ → ℝ}

/-- A chart after a change of its coordinates. -/
theorem IsChartOff.comp (hκ : IsChartOff U κ) {g : ℂ × ℝ → ℂ × ℝ}
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ g) (hg' : Injective g) :
    IsChartOff U (κ ∘ g) where
  isLocalDiffeomorph p := (hg p).comp _ _ (hκ.isLocalDiffeomorph (g p))
  injective := hκ.injective.comp hg'
  disjoint := hκ.disjoint.mono_left (range_comp_subset_range g κ)

/-- **Links over curves.** -/
theorem IsChartOff.isLink_planeLink [T2Space Y] (hκ : IsChartOff U κ) (hL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f : ℂ → ℝ}
    (hf : IsPicture o f) : IsLink U L₀ (planeLink κ K (f ⁻¹' {0})) where
  isSubmanifoldAt y := by
    by_cases hy : y ∈ range κ
    · obtain ⟨q, rfl⟩ := hy
      refine (hκ.isSubmanifoldAt (F := fun p => f p.2) (t := 0) (hf.contDiff.comp contDiff_snd)
        (D := {p | p.2 ∈ planeLink κ K (f ⁻¹' {0})}) (fun t q => mem_planeLink_iff hκ.injective hK)
        fun h h' => hf.fderiv_ne_zero h ?_).of_eventually (.of_forall fun _ _ => Iff.rfl)
      have h1 : HasFDerivAt (fun p : ℝ × ℂ => f p.2) (0 : ℝ × ℂ →L[ℝ] ℝ) ((0 : ℝ), q.1) :=
        h' ▸ ((hf.contDiff.comp contDiff_snd).differentiable (by simp) _).hasFDerivAt
      exact (h1.comp q.1 (hasFDerivAt_prodMk_right 0 q.1)).fderiv.trans
        (ContinuousLinearMap.zero_comp _)
    · obtain ⟨C, hC, hC'⟩ := mem_cocompact.1 (hf.eventuallyEq.and ho)
      have h1 : IsClosed (κ '' (C ×ˢ {0})) :=
        ((hC.prod isCompact_singleton).image hκ.isLocalDiffeomorph.contMDiff.continuous).isClosed
      refine (hL.isSubmanifoldAt y).congr ?_
      filter_upwards [h1.isOpen_compl.mem_nhds fun ⟨q, _, h⟩ => hy ⟨q, h⟩] with x hx
      refine ⟨.inl, fun h => h.resolve_right ?_⟩
      rintro ⟨z, hz, rfl⟩
      have h2 := hC' fun h3 => hx ⟨(z, 0), ⟨h3, rfl⟩, rfl⟩
      exact h2.2 (h2.1.symm.trans hz)
  mem_iff {y} hy := (mem_planeLink_iff_of_notMem fun h => hκ.disjoint.le_bot ⟨h, hy⟩).trans
    (hL.mem_iff hy)

variable [T2Space Y] {T : LinkGroups U L₀}

/-- **Growing regions have maps.** -/
theorem LinkGroups.exists_isGrowth_planeLink (T : LinkGroups U L₀) (hκ : IsChartOff U κ)
    (hL : IsLink U L₀ K) (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0)
    {Z Z' : Set ℂ} (h : AreInOrder o Z Z Z') :
    ∃ m, T.IsGrowth κ (planeLink κ K Z) (planeLink κ K Z') m := by
  obtain ⟨_, f, f', -, hf, hf', -, rfl, rfl, hff'⟩ := h
  have h1 := hκ.isLink_planeLink hL hK ho hf
  have h2 := isChange_planeLink hκ.injective hK hf hf'
  have h3 : f ≤ f' ∨ f' ≤ f := hff'.imp And.right And.left
  obtain ⟨m, hm⟩ := T.exists_isMap (h2.isSurface hκ h3 h1.isSubmanifoldAt fun _ => h1.mem_iff)
  exact ⟨m, f, f', h2, h3, hm⟩

/-- The map of a growing region is that of any growing function between the two curves. -/
theorem LinkGroups.IsGrowth.exists_isMap_planeLink (hκ : IsChartOff U κ) (hL : IsLink U L₀ K)
    (hK : Disjoint K (range κ)) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {f f' : ℂ → ℝ}
    (hf : IsPicture o f) (hf' : IsPicture o f') (hff' : f ≤ f' ∨ f' ≤ f)
    {m : T.Group (planeLink κ K (f ⁻¹' {0})) →+ T.Group (planeLink κ K (f' ⁻¹' {0}))}
    (hm : T.IsGrowth κ _ _ m) :
    ∃ n, T.IsMap (changeSurface κ f f' (planeLink κ K (f ⁻¹' {0}))) (-1) 2 _ _ n ∧
      ∃ s : ℤˣ, ∀ x, m x = s • n x := by
  have h1 := hκ.isLink_planeLink hL hK ho hf
  have h2 := isChange_planeLink hκ.injective hK hf hf'
  obtain ⟨n, hn⟩ := T.exists_isMap (h2.isSurface hκ hff' h1.isSubmanifoldAt fun _ => h1.mem_iff)
  exact ⟨n, hn, LinkGroups.IsGrowth.exists_eq_smul hκ ⟨_, _, h2, hff', hn⟩ hm⟩

namespace PlaneTubes

variable {part : ∀ L, ZMod 4 → AddSubgroup (T.Group L)} {X : Type*} {V S : X → Set ℂ}
  (𝒯 : PlaneTubes T part K κ V S) (ho : ∀ᶠ z in cocompact ℂ, o z ≠ 0) {Z Z' : Set ℂ}
include 𝒯 ho

/-- The links over curves. -/
theorem isLink_planeLink {f : ℂ → ℝ} (hf : IsPicture o f) :
    IsLink U L₀ (planeLink κ K (f ⁻¹' {0})) :=
  𝒯.isChartOff.isLink_planeLink 𝒯.isLink 𝒯.disjoint ho hf

/-- **Growing regions have maps.** -/
theorem exists_isGrowth (h : AreInOrder o Z Z Z') :
    ∃ m, T.IsGrowth κ (planeLink κ K Z) (planeLink κ K Z') m :=
  T.exists_isGrowth_planeLink 𝒯.isChartOff 𝒯.isLink 𝒯.disjoint ho h

/-- **Changes at different places** can be exchanged. -/
theorem exists_growth_comm [IsManifold (𝓡 3) ∞ Y] [SigmaCompactSpace Y] {Z₁ Z₂ : Set ℂ}
    (h : AreIndependent o Z Z₁ Z₂ Z')
    {m₁ : T.Group (planeLink κ K Z) →+ T.Group (planeLink κ K Z₁)}
    {m₁' : T.Group (planeLink κ K Z₁) →+ T.Group (planeLink κ K Z')}
    {m₂ : T.Group (planeLink κ K Z) →+ T.Group (planeLink κ K Z₂)}
    {m₂' : T.Group (planeLink κ K Z₂) →+ T.Group (planeLink κ K Z')}
    (h₁ : T.IsGrowth κ _ _ m₁) (h₁' : T.IsGrowth κ _ _ m₁') (h₂ : T.IsGrowth κ _ _ m₂)
    (h₂' : T.IsGrowth κ _ _ m₂') : ∃ s : ℤˣ, ∀ a, m₁' (m₁ a) = s • m₂' (m₂ a) := by
  obtain ⟨f, φ, ψ, hf, hf₁, hf₂, hf', rfl, rfl, rfl, rfl, hφ, hψ, hφψ⟩ := h
  have hκ := 𝒯.isChartOff
  have hK := 𝒯.disjoint
  have hc := hκ.isLocalDiffeomorph.contMDiff.continuous
  have hU (A : Set ℂ) : Disjoint (κ '' (A ×ˢ {0})) (closure U) :=
    (hκ.disjoint.closure_right hκ.isLocalDiffeomorph.isOpen_range).mono_left
      (image_subset_range _ _)
  have hA {g χ : ℂ → ℝ} (hg : IsPicture o g) (hg' : IsPicture o (g + χ)) :
      IsClosed (κ '' (tsupport χ ×ˢ {0})) := by
    have h1 : HasCompactSupport χ := by
      rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
      filter_upwards [hg.eventuallyEq, hg'.eventuallyEq] with z hz hz'
      rw [← hz] at hz'
      simpa using hz'
    exact ((h1.isCompact.prod isCompact_singleton).image hc).isClosed
  have hle {g χ : ℂ → ℝ} (h : 0 ≤ χ ∨ χ ≤ 0) : g ≤ g + χ ∨ g + χ ≤ g := by simpa using h
  obtain ⟨n₁, hn₁, hs₁⟩ := h₁.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf hf₁ (hle hφ)
  obtain ⟨n₁', hn₁', hs₁'⟩ := h₁'.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf₁ hf' (hle hψ)
  obtain ⟨n₂, hn₂, hs₂⟩ := h₂.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf hf₂ (hle hψ)
  obtain ⟨n₂', hn₂', hs₂'⟩ := h₂'.exists_isMap_planeLink hκ 𝒯.isLink hK ho hf₂ hf' (by
    rw [add_right_comm]
    exact hle hφ)
  have he : f + ψ + φ = f + φ + ψ := add_right_comm f ψ φ
  exact exists_eq_smul_of_square (T.exists_comm (hA hf hf₁) (hA hf hf₂)
    (disjoint_image_of_injective hκ.injective (hφψ.set_prod_left _ _)) (hU _) (hU _) hn₁ hn₂ hn₂'
    hn₁' (fun t _ y => ⟨fun hy => ⟨mem_changeSurface_planeLink_iff hκ.injective hK hy t,
      he ▸ mem_changeSurface_planeLink_iff hκ.injective hK hy t⟩,
      fun hy => he ▸ mem_changeSurface_planeLink_iff_add hκ.injective hy t⟩)
    fun t _ y => ⟨fun hy => ⟨mem_changeSurface_planeLink_iff hκ.injective hK hy t,
      mem_changeSurface_planeLink_iff hκ.injective hK hy t⟩,
      fun hy => mem_changeSurface_planeLink_iff_add hκ.injective hy t⟩) hs₁ hs₁' hs₂ hs₂'

end PlaneTubes

end FurtherProofs.SingularCube
