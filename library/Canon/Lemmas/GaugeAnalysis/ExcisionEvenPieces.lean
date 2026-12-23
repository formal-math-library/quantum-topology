/-
Links and curves with ends in one summand of a disjoint union with a three-torus.
-/
import Canon.Lemmas.TopologicalTheories.Excision.ThreeTorusMaps
import Canon.Lemmas.GaugeAnalysis.EvenCrossings
import Canon.Lemmas.InstantonFloer.CollarSurface
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.Orientation.Sum

/-!
# Two circles and two arcs beside a manifold

The circles and arcs of `GaugeAnalysis.EvenCrossings` placed in the last summand of a disjoint union,
beside a curve without ends, form a link with a curve ending on it, and the surfaces of the
three-torus are surfaces of the union.  Nothing here uses excisions.

## Main results

* `GaugeAnalysis.EvenExample.isLinkLocus_inl_union_inr`: the curve.
* `GaugeAnalysis.EvenExample.isSmoothLink_inr_circles`: the link.
* `GaugeAnalysis.EvenExample.exists_surface_inr`: the surfaces.
-/

noncomputable section

namespace GaugeAnalysis.EvenExample

open scoped Manifold ContDiff Topology
open Set Topology InstantonFloer
open InstantonWeb (Coord)
open FarTopology.Excision.TorusModel (Torus)

attribute [local instance] Manifold.fact_finrank_euclideanSpace_succ finrank_real_complex_fact'

variable {A : Type} [TopologicalSpace A] [ChartedSpace (Coord 3) A] [IsManifold (𝓡 3) ∞ A]

/-- A chart of a summand as a chart of a disjoint union. -/
theorem exists_chart_of_openEmbedding {M : Type} [TopologicalSpace M] [ChartedSpace (Coord 3) M]
    [IsManifold (𝓡 3) ∞ M] {S : Type} [TopologicalSpace S] [ChartedSpace (Coord 3) S]
    [IsManifold (𝓡 3) ∞ S] {ι : S → M} (hι : IsOpenEmbedding ι)
    (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) {φ : OpenPartialHomeomorph S (Coord 3)}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ S) {p : S} (hp : p ∈ φ.source) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, ι p ∈ ψ.source ∧
      ∀ y ∈ ψ.source, ∃ q ∈ φ.source, ι q = y ∧ ψ y = φ q := by
  have : Nonempty (Coord 3) := ⟨0⟩
  have : Nonempty S := ⟨p⟩
  refine ⟨φ.lift_openEmbedding hι, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    ?_, ?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro _ ⟨q, hq, rfl⟩
    refine ContMDiffAt.contMDiffWithinAt ?_
    refine (hld q).contMDiffAt_comp_iff.1 ?_
    have he : ⇑(φ.lift_openEmbedding hι) ∘ ι = φ :=
      funext fun q => OpenPartialHomeomorph.lift_openEmbedding_apply φ hι
    rw [he]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
  · rw [OpenPartialHomeomorph.lift_openEmbedding_target]
    exact (hld.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)).congr
      fun y _ => congrFun (OpenPartialHomeomorph.lift_openEmbedding_symm φ hι) y
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact mem_image_of_mem ι hp
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl, OpenPartialHomeomorph.lift_openEmbedding_apply φ hι⟩

/-- A curve without ends in the first summand and one with ends on a link in the second. -/
theorem isLinkLocus_inl_union_inr {B : Type} [TopologicalSpace B] [ChartedSpace (Coord 3) B]
    [IsManifold (𝓡 3) ∞ B] {C : Set A} {K C' : Set B} (hA : IsLinkLocus ∅ C)
    (hB : IsLinkLocus K C') :
    IsLinkLocus (Sum.inr '' K : Set (A ⊕ B)) (Sum.inl '' C ∪ Sum.inr '' C') := by
  have hinl : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sum.inl : A → A ⊕ B) := fun x =>
    (isLocalDiffeomorphAt_comp_inl_iff (f := id)).2
      ((Diffeomorph.refl (𝓡 3) (A ⊕ B) ∞).isLocalDiffeomorph _)
  have hinr : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (Sum.inr : B → A ⊕ B) := fun x =>
    (isLocalDiffeomorphAt_comp_inr_iff (f := id)).2
      ((Diffeomorph.refl (𝓡 3) (A ⊕ B) ∞).isLocalDiffeomorph _)
  refine ⟨(isClosedMap_inl _ hA.1).union (isClosedMap_inr _ hB.1), ?_, ?_⟩
  · rintro y ⟨hy, hyK⟩
    rcases hy with ⟨p, hp, rfl⟩ | ⟨p, hp, rfl⟩
    · obtain ⟨φ, hφ, hpφ, h⟩ := hA.2.1 p ⟨hp, notMem_empty _⟩
      obtain ⟨ψ, hψ, hpψ, hψe⟩ := exists_chart_of_openEmbedding IsOpenEmbedding.inl hinl hφ hpφ
      refine ⟨ψ, hψ, hpψ, fun y hy => ?_⟩
      obtain ⟨q, hq, rfl, he⟩ := hψe y hy
      rw [he, ← h q hq]
      simp
    · obtain ⟨φ, hφ, hpφ, h⟩ := hB.2.1 p ⟨hp, fun hK => hyK ⟨p, hK, rfl⟩⟩
      obtain ⟨ψ, hψ, hpψ, hψe⟩ := exists_chart_of_openEmbedding IsOpenEmbedding.inr hinr hφ hpφ
      refine ⟨ψ, hψ, hpψ, fun y hy => ?_⟩
      obtain ⟨q, hq, rfl, he⟩ := hψe y hy
      rw [he, ← h q hq]
      simp
  · rintro _ ⟨hy, p, hpK, rfl⟩
    have hp : p ∈ C' := by simpa using hy
    obtain ⟨φ, hφ, hpφ, h⟩ := hB.2.2 p ⟨hp, hpK⟩
    obtain ⟨ψ, hψ, hpψ, hψe⟩ := exists_chart_of_openEmbedding IsOpenEmbedding.inr hinr hφ hpφ
    refine ⟨ψ, hψ, hpψ, fun y hy => ?_⟩
    obtain ⟨q, hq, rfl, he⟩ := hψe y hy
    rw [he, ← (h q hq).1, ← (h q hq).2]
    simp

/-- The two circles in the last summand are a smooth link. -/
theorem isSmoothLink_inr_circles [T2Space A] :
    IsSmoothLink (Sum.inr '' TorusWink.link : Set (A ⊕ Torus)) := by
  let a : Fin 2 → EuclideanSpace ℝ (Fin 3) := fun i =>
    EuclideanSpace.single 1 (if i = 0 then 0 else 1 / 2)
  let g : A ⊕ Torus → Torus := Sum.elim (fun _ => 0) id
  have hg : ContMDiff (𝓡 3) (𝓡 3) ∞ g := contMDiff_const.sumElim contMDiff_id
  refine ⟨2, fun i u => Sum.inr (TorusAxis.circle 0 (a i) u), fun i => ?_, ?_, ?_⟩
  · have he := TorusAxis.isSmoothEmbedding_circle 0 (a i)
    have hf : ContMDiff (𝓡 1) (𝓡 3) ∞ fun u => (Sum.inr (TorusAxis.circle 0 (a i) u) : A ⊕ Torus) :=
      ContMDiff.inr.comp he.isImmersion.contMDiff
    refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp) hf
      (Sum.inr_injective.comp he.isEmbedding.injective) fun u => ?_
    have hd : Function.Injective (mfderiv (𝓡 1) (𝓡 3) (TorusAxis.circle 0 (a i)) u) :=
      (((Manifold.isImmersion_iff_injective_mfderiv (by simp)).1 he.isImmersion).2 u)
    intro v w hvw
    refine hd ?_
    have hcomp : ∀ z, mfderiv (𝓡 1) (𝓡 3) (TorusAxis.circle 0 (a i)) u z =
        mfderiv (𝓡 3) (𝓡 3) g (Sum.inr (TorusAxis.circle 0 (a i) u))
          (mfderiv (𝓡 1) (𝓡 3)
            (fun u => (Sum.inr (TorusAxis.circle 0 (a i) u) : A ⊕ Torus)) u z) :=
      DFunLike.congr_fun
        (mfderiv_comp u ((hg _).mdifferentiableAt (by simp)) ((hf u).mdifferentiableAt (by simp)))
    exact (hcomp v).trans ((congrArg _ hvw).trans (hcomp w).symm)
  · intro i j hij
    have hne : ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) ≠ 0 := fun h => by
      have := (TorusSlice.coe_eq_zero_iff (show |(1 / 2 : ℝ)| < 1 by norm_num)).1 h
      norm_num at this
    refine disjoint_left.2 ?_
    rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
    have hu : TorusAxis.circle 0 (a i) u ∈ range (TorusAxis.circle 0 (a i)) := mem_range_self u
    have hv' : TorusAxis.circle 0 (a i) u ∈ range (TorusAxis.circle 0 (a j)) :=
      ⟨v, Sum.inr_injective hv⟩
    rw [TorusAxis.range_circle_zero] at hu hv'
    have h := hu.1.symm.trans hv'.1
    fin_cases i <;> fin_cases j <;>
      first
        | exact hij rfl
        | exact hne (by simpa [a] using h)
        | exact hne (by simpa [a] using h.symm)
  · ext y
    rcases y with y | q
    · simp
    · simp only [mem_iUnion, mem_range, Sum.inr.injEq, Sum.inr_injective.mem_set_image]
      show (∃ i, q ∈ range (TorusAxis.circle 0 (a i))) ↔ _
      simp [TorusAxis.range_circle_zero, Fin.exists_fin_two, a, TorusWink.link, or_and_right]


omit [ChartedSpace (Coord 3) A] [IsManifold (𝓡 3) ∞ A] in
/-- A surface of the last summand is one of the disjoint union. -/
theorem exists_surface_inr {C : Set Torus} {S : Set Torus} {G : Finset S}
    (h : IsTransverseSurface C S G) {C₁ : Set (A ⊕ Torus)} (hC : ∀ q, Sum.inr q ∈ C₁ ↔ q ∈ C) :
    ∃ G' : Finset (Sum.inr '' S : Set (A ⊕ Torus)), IsTransverseSurface C₁ (Sum.inr '' S) G' ∧
      G'.card = G.card := by
  obtain ⟨hS, hν, hT, c, hc, h0, hpre⟩ := h
  have he : IsEmbedding (Sum.inr : Torus → A ⊕ Torus) := IsOpenEmbedding.inr.isEmbedding
  let σ : S ≃ₜ (Sum.inr '' S : Set (A ⊕ Torus)) := he.homeomorphImage S
  refine ⟨G.map σ.toEquiv.toEmbedding, ⟨hS.image continuous_inr,
    nonempty_rOrientation_of_homeomorph σ.symm hν, fun x => ?_,
    fun p => Sum.inr (c (σ.symm p.1, p.2)), ?_, fun x => ?_, ?_⟩, Finset.card_map _⟩
  · obtain ⟨φ, hφ, u, hu⟩ := hT (σ.symm x)
    exact ⟨σ ∘ φ, σ.isOpenEmbedding.comp hφ, u, by simp [hu]⟩
  · exact IsOpenEmbedding.inr.comp
      (hc.comp (σ.symm.prodCongr (Homeomorph.refl ℝ)).isOpenEmbedding)
  · exact (congrArg Sum.inr (h0 (σ.symm x))).trans (congrArg Subtype.val (σ.apply_symm_apply x))
  · ext ⟨x, s⟩
    show Sum.inr (c (σ.symm x, s)) ∈ C₁ ↔ _
    rw [hC, show c (σ.symm x, s) ∈ C ↔ (σ.symm x, s) ∈ c ⁻¹' C from Iff.rfl, hpre]
    simp only [mem_prod, mem_univ, and_true, Finset.mem_coe, Finset.mem_map_equiv]
    rfl

end GaugeAnalysis.EvenExample

end
