/-
Tuples that only constant spheres pass through are in general position.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.SphereFree.Chains
import Canon.Lemmas.FurtherNotions.FibreSphere.Sphere

/-!
# Sphere-free tuples are in general position

When as many points as the genus are not in general position, some function has simple poles at some
of them and no others, and its fibres form a sphere through the tuple.  So a complex structure is
sphere-free at given tuples exactly when they are in general position for it.

## Main results

* `FurtherNotions.isInGeneralPosition_of_sphere`: the points are in general position.
* `FurtherNotions.isSphereFree_iff_isGeneral`: the same for a complex structure on a surface.
* `FurtherNotions.eventually_isSphereFree`: sphere-freeness is open.
-/

open Set Filter Topology Function StableMappingClass.Moduli FloerAnalysis.Diag
open FurtherTheory.FloerNaturality
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X]

/-- A function with at most simple poles at given points, redefined where it has no residue, is
holomorphic but for simple poles at the others. -/
theorem exists_simplePoles {d : ℕ} {a : Fin d → X} (ha : Injective a)
    (F : polarFunctions (κ := Empty) Empty.elim a) (hF : residueMap Empty.elim a F ≠ 0) :
    ∃ (f : X → ℂ) (P : Finset X), (∀ x ∉ P, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f x) ∧
      (∀ p ∈ P, RiemannSurface.order f p = ((-1 : ℤ) : WithTop ℤ)) ∧ P.Nonempty ∧
      (P : Set X) ⊆ range a := by
  classical
  choose g hg hFg using residueMap_apply F
  set f : X → ℂ := fun x => if h : ∃ j, a j = x then g h.choose (chartAt ℂ x x) else F.1 x with hf
  have hfa : ∀ j, f (a j) = g j (chartAt ℂ (a j) (a j)) := fun j => by
    have h : ∃ i, a i = a j := ⟨j, rfl⟩
    rw [hf]
    simp only [dif_pos h, ha h.choose_spec]
  have hoff : ∀ x ∉ range a, f x = F.1 x := fun x hx => dif_neg hx
  have hnear : ∀ j, ∀ᶠ w in 𝓝[≠] (chartAt ℂ (a j) (a j)), (f ∘ (chartAt ℂ (a j)).symm) w =
      residueMap Empty.elim a F j / (w - chartAt ℂ (a j) (a j)) + g j w := fun j => by
    have h1 : (range a \ {a j})ᶜ ∈ 𝓝 ((chartAt ℂ (a j)).symm (chartAt ℂ (a j) (a j))) := by
      rw [(chartAt ℂ (a j)).left_inv (mem_chart_source ℂ (a j))]
      exact ((finite_range a).sdiff).isClosed.isOpen_compl.mem_nhds (by simp)
    have h2 := ((chartAt ℂ (a j)).continuousAt_symm (mem_chart_target ℂ (a j))).eventually h1
    filter_upwards [hFg j, mem_nhdsWithin_of_mem_nhds h2, self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds ((chartAt ℂ (a j)).open_target.mem_nhds
        (mem_chart_target ℂ (a j)))] with w hw hw' hne hwt
    rw [← hw]
    refine hoff _ fun h => hw' ⟨h, fun h' => hne ?_⟩
    rw [mem_singleton_iff, ← (chartAt ℂ (a j)).right_inv hwt, h']
  refine ⟨f, Finset.univ.image a |>.filter fun x => ∃ j, a j = x ∧ residueMap Empty.elim a F j ≠ 0,
    fun x hx => ?_, fun p hp => ?_, ?_, ?_⟩
  · by_cases hxa : x ∈ range a
    · obtain ⟨j, rfl⟩ := hxa
      have h0 : residueMap Empty.elim a F j = 0 := by
        by_contra h
        exact hx (by simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
                     exact ⟨⟨j, rfl⟩, j, rfl, h⟩)
      have h : ∀ᶠ w in 𝓝 (chartAt ℂ (a j) (a j)), (f ∘ (chartAt ℂ (a j)).symm) w = g j w := by
        filter_upwards [eventually_nhdsWithin_iff.1 (hnear j)] with w hw
        by_cases hwc : w = chartAt ℂ (a j) (a j)
        · rw [hwc, comp_apply, (chartAt ℂ (a j)).left_inv (mem_chart_source ℂ (a j)), hfa]
        · rw [hw hwc, h0, zero_div, zero_add]
      have hd : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g j ∘ chartAt ℂ (a j)) (a j) :=
        (mdifferentiableAt_iff_differentiableAt.2 (hg j).differentiableAt).comp (a j)
          (mdifferentiableAt_atlas (chart_mem_atlas ℂ (a j)) (mem_chart_source ℂ (a j)))
      refine hd.congr_of_eventuallyEq ?_
      filter_upwards [((chartAt ℂ (a j)).continuousAt (mem_chart_source ℂ (a j))).eventually h,
        (chartAt ℂ (a j)).open_source.mem_nhds (mem_chart_source ℂ (a j))] with y hy hys
      rw [comp_apply, ← hy, comp_apply, (chartAt ℂ (a j)).left_inv hys]
    · have ho := (finite_range a).isClosed.isOpen_compl.mem_nhds hxa
      exact ((F.2.1 x hxa).mdifferentiableAt ho).congr_of_eventuallyEq
        (eventually_of_mem ho hoff)
  · obtain ⟨j, rfl, hj⟩ := (Finset.mem_filter.1 hp).2
    have hm : MeromorphicAt (f ∘ (chartAt ℂ (a j)).symm) (chartAt ℂ (a j) (a j)) :=
      (((MeromorphicAt.const _ _).div ((MeromorphicAt.id _).sub (MeromorphicAt.const _ _))).add
        (hg j).meromorphicAt).congr ((hnear j).mono fun w hw => hw.symm)
    refine (meromorphicOrderAt_eq_int_iff hm).2 ⟨fun w => residueMap Empty.elim a F j +
      (w - chartAt ℂ (a j) (a j)) * g j w, analyticAt_const.add
        ((analyticAt_id.sub analyticAt_const).mul (hg j)), by simpa using hj, ?_⟩
    filter_upwards [hnear j, self_mem_nhdsWithin] with w hw hne
    have h0 : w - chartAt ℂ (a j) (a j) ≠ 0 := sub_ne_zero.2 hne
    rw [hw, zpow_neg_one, smul_eq_mul, mul_add, inv_mul_cancel_left₀ h0, div_eq_inv_mul]
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hF
    exact ⟨a j, by
      simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨⟨j, rfl⟩, j, rfl, hj⟩⟩
  · intro x hx
    obtain ⟨j, hj, -⟩ := (Finset.mem_filter.1 hx).2
    exact ⟨j, hj⟩

/-- **Points that only constant spheres pass through are in general position**, when they are
distinct and as many as the genus. -/
theorem isInGeneralPosition_of_sphere [CompactSpace X] [ConnectedSpace X] {d : ℕ}
    (hd : Module.finrank ℂ (RiemannSurface.holomorphicOneForms X) = d) {a : Fin d → X}
    (ha : Injective a) (h : ∀ u v : ℂ → SymmetricProductSpace X d,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u → MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v →
      (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) → u 0 = SymmetricProductSpace.mk a → ∀ z, u z = u 0) :
    IsInGeneralPosition a := by
  by_contra hn
  obtain ⟨F, hF⟩ := (not_isInGeneralPosition_iff hd ha).1 hn
  obtain ⟨f, P, hhol, hpole, hP, hPa⟩ := exists_simplePoles ha F hF
  obtain ⟨u, v, hu, hv, huv, h0, z, hz⟩ := exists_sphere hhol hpole hP ha hPa
  exact hz (h u v hu hv huv h0 z)

/-- **A complex structure is sphere-free exactly at the tuples in general position.** -/
theorem isSphereFree_iff_isGeneral {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [CompactSpace S] [ConnectedSpace S] {d : ℕ} (hS : Surface.IsOfType S d 0 0)
    {C : Set (Fin d → S)} (hC : ∀ c ∈ C, Injective c) (X : MarkedSurface S) :
    X.IsSphereFree C ↔ X.IsGeneral C :=
  ⟨fun h c hc => isInGeneralPosition_of_sphere (X.finrank_holomorphicOneForms hS)
    (X.map.injective.comp (hC c hc)) (h c hc), fun h => h.isSphereFree hS⟩

/-- **Sphere-freeness is open.**  In a smooth family of complex structures those near a sphere-free
one are sphere-free. -/
theorem eventually_isSphereFree {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    [RiemannSurface S] [CompactSpace S] [ConnectedSpace S] {d : ℕ} (hS : Surface.IsOfType S d 0 0)
    {C : Set (Fin d → S)} (hfin : C.Finite) (hC : ∀ c ∈ C, Injective c) {X : ℝ → MarkedSurface S}
    (hX : IsSurfaceFamily univ fun t => (X t).map) {t : ℝ} (h : (X t).IsSphereFree C) :
    ∀ᶠ s in 𝓝 t, (X s).IsSphereFree C := by
  have hg := (isSphereFree_iff_isGeneral hS hC (X t)).1 h
  have hev : ∀ᶠ s in 𝓝 t, (X s).IsGeneral C := hfin.eventually_all.2 fun c hc =>
    eventually_isInGeneralPosition (a := fun _ => c) hX.hasFamilyCharts
      (fun t => (X t).finrank_holomorphicOneForms hS) continuousAt_const (hC c hc) (hg c hc)
  exact hev.mono fun s hs => hs.isSphereFree hS

end FurtherNotions
