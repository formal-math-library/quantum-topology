/-
Twisted links in the 3-sphere and their disjoint unions.
-/
import Canon.TopologicalTheories.Excision.Setting
import Canon.Lemmas.InstantonFloer.ArcLinkLocus
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Lemmas.Manifold.LocalDiffeomorphSum
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Manifold.Orientation.Sum
import Canon.Manifold.Orientation.Sphere

/-!
# Twisted links in the 3-sphere and disjoint unions

A link of the 3-sphere with an arc is a twisted link, and two twisted links have a disjoint union.

## Main definitions

* `SingularInstanton.ArcLink.toTwistedLink`: a link with an arc in the 3-sphere.
* `FarTopology.Excision.TwistedLink.ofCurve`: a closed manifold with a closed curve.
* `FarTopology.Excision.TwistedLink.sum`: the disjoint union.
-/

open scoped Manifold ContDiff
open Set Topology Metric

noncomputable section

/-- A link with an arc in the 3-sphere as a twisted link. -/
def SingularInstanton.ArcLink.toTwistedLink {n : ℕ}
    (Γ : SingularInstanton.ArcLink (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n) :
    FarTopology.Excision.TwistedLink where
  Y := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1
  orientation := Manifold.sphereOrientation 3
  link := Γ.link.carrier
  curve := Γ.arc '' Icc 0 1
  isSmoothLink := Γ.isSmoothLink_carrier
  isLinkLocus := Γ.isLinkLocus_arc

namespace FarTopology.Excision

namespace TwistedLink

variable {A B : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) A]
  [TopologicalSpace B] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) B] [IsManifold (𝓡 3) ∞ B]

/-- An open embedding that is a local diffeomorphism carries charts to charts. -/
theorem exists_chart_image {ι : A → B} (hι : IsOpenEmbedding ι)
    (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι)
    {φ : OpenPartialHomeomorph A (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ A) {p : A} (hp : p ∈ φ.source) :
    ∃ ψ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ B, ι p ∈ ψ.source ∧
      ∀ y ∈ ψ.source, ∃ q ∈ φ.source, ι q = y ∧ ψ y = φ q := by
  have : Nonempty (EuclideanSpace ℝ (Fin 3)) := ⟨0⟩
  have : Nonempty A := ⟨p⟩
  refine ⟨φ.lift_openEmbedding hι, OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _ ?_ ?_,
    ?_, ?_⟩
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro _ ⟨q, hq, rfl⟩
    refine (ContMDiffAt.contMDiffWithinAt ?_)
    refine (hld q).contMDiffAt_comp_iff.1 ?_
    have he : ⇑(φ.lift_openEmbedding hι) ∘ ι = φ :=
      funext fun q => OpenPartialHomeomorph.lift_openEmbedding_apply φ hι
    rw [he]
    exact (contMDiffOn_of_mem_maximalAtlas hφ).contMDiffAt (φ.open_source.mem_nhds hq)
  · rw [OpenPartialHomeomorph.lift_openEmbedding_target]
    exact (hld.contMDiff.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas hφ)).congr
      fun y _ => congrFun (OpenPartialHomeomorph.lift_openEmbedding_symm φ hι) y
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    exact mem_image_of_mem _ hp
  · rw [OpenPartialHomeomorph.lift_openEmbedding_source]
    rintro _ ⟨q, hq, rfl⟩
    exact ⟨q, hq, rfl, OpenPartialHomeomorph.lift_openEmbedding_apply φ hι⟩

/-- A curve with ends on a link is one near the points of an open embedded manifold. -/
theorem exists_chart_of_isLinkLocus {ι : A → B} (hι : IsOpenEmbedding ι)
    (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι) {K C : Set A} {K' C' : Set B}
    (h : InstantonFloer.IsLinkLocus K C) (hK : ∀ q, ι q ∈ K' ↔ q ∈ K)
    (hC : ∀ q, ι q ∈ C' ↔ q ∈ C) (q : A) :
    (ι q ∈ C' \ K' → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ B, ι q ∈ φ.source ∧
      ∀ y ∈ φ.source, y ∈ C' ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
    (ι q ∈ C' ∩ K' → ∃ φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ B, ι q ∈ φ.source ∧
      ∀ y ∈ φ.source, (y ∈ K' ↔ φ y 1 = 0 ∧ φ y 2 = 0) ∧
        (y ∈ C' ↔ φ y 0 = 0 ∧ φ y 2 = 0 ∧ 0 ≤ φ y 1)) := by
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨φ, hφ, hq, h3⟩ := h.2.1 q ⟨(hC q).1 h1, fun h4 => h2 ((hK q).2 h4)⟩
    obtain ⟨ψ, hψ, hq', h4⟩ := exists_chart_image hι hld hφ hq
    refine ⟨ψ, hψ, hq', fun y hy => ?_⟩
    obtain ⟨x, hx, rfl, e⟩ := h4 y hy
    rw [e, hC]
    exact h3 x hx
  · rintro ⟨h1, h2⟩
    obtain ⟨φ, hφ, hq, h3⟩ := h.2.2 q ⟨(hC q).1 h1, (hK q).1 h2⟩
    obtain ⟨ψ, hψ, hq', h4⟩ := exists_chart_image hι hld hφ hq
    refine ⟨ψ, hψ, hq', fun y hy => ?_⟩
    obtain ⟨x, hx, rfl, e⟩ := h4 y hy
    rw [e, hC, hK]
    exact h3 x hx

omit [IsManifold (𝓡 3) ∞ B] in
/-- An embedded circle stays one under an injective local diffeomorphism. -/
theorem isSmoothEmbedding_comp [IsManifold (𝓡 3) ∞ A] [IsManifold (𝓡 3) ∞ B] [T2Space B]
    {ι : A → B} (hι : Function.Injective ι) (hld : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ ι)
    {e : Circle → A} (he : Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ e) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ fun z => ι (e z) := by
  refine Manifold.isSmoothEmbedding_of_injective_mfderiv (by simp)
    (hld.contMDiff.comp he.contMDiff) (hι.comp he.isEmbedding.injective) fun z => ?_
  have h1 : mfderiv (𝓡 1) (𝓡 3) (ι ∘ e) z =
      (mfderiv (𝓡 3) (𝓡 3) ι (e z)).comp (mfderiv (𝓡 1) (𝓡 3) e z) :=
    mfderiv_comp z ((hld _).mdifferentiableAt (by simp))
      ((he.contMDiff z).mdifferentiableAt (by simp))
  show Function.Injective (mfderiv (𝓡 1) (𝓡 3) (ι ∘ e) z)
  rw [h1]
  exact ((hld (e z)).mfderivToContinuousLinearEquiv (by simp)).injective.comp
    ((he.isImmersion.isImmersionAt z).injective_mfderiv (by simp))

/-- A closed oriented 3-manifold with a closed curve and no link. -/
def ofCurve {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    (o : Manifold.Orientation (𝓡 3) Y) {w : Set Y} (hw : InstantonFloer.IsLinkLocus ∅ w) :
    TwistedLink where
  Y := Y
  orientation := o
  link := ∅
  curve := w
  isSmoothLink := ⟨0, Fin.elim0, fun i => i.elim0, fun i => i.elim0, iUnion_of_empty _⟩
  isLinkLocus := hw

/-- The disjoint union of two twisted links. -/
def sum (X X' : TwistedLink) : TwistedLink where
  Y := X.Y ⊕ X'.Y
  isManifold := IsManifold.disjointUnion
  orientation := X.orientation.sum X'.orientation
  link := Sum.inl '' X.link ∪ Sum.inr '' X'.link
  curve := Sum.inl '' X.curve ∪ Sum.inr '' X'.curve
  isSmoothLink := by
    have := IsManifold.disjointUnion (I := 𝓡 3) (n := ∞) (M := X.Y) (M' := X'.Y)
    obtain ⟨n, e, he, hd, hU⟩ := X.isSmoothLink
    obtain ⟨m, e', he', hd', hU'⟩ := X'.isSmoothLink
    let f : Fin n ⊕ Fin m → Circle → X.Y ⊕ X'.Y :=
      Sum.elim (fun i z => Sum.inl (e i z)) fun j z => Sum.inr (e' j z)
    have h1 : ∀ k, Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 3) ∞ (f k) := by
      rintro (i | j)
      · exact isSmoothEmbedding_comp (B := X.Y ⊕ X'.Y) Sum.inl_injective
          (fun x => isLocalDiffeomorphAt_inl x) (he i)
      · exact isSmoothEmbedding_comp (B := X.Y ⊕ X'.Y) Sum.inr_injective
          (fun x => isLocalDiffeomorphAt_inr x) (he' j)
    have h2 : Pairwise fun k l => Disjoint (range (f k)) (range (f l)) := by
      rintro (i | j) (i' | j') hkl <;> refine disjoint_left.2 ?_ <;> rintro _ ⟨z, rfl⟩ ⟨z', h⟩
      · exact disjoint_left.1 (hd fun h => hkl (congrArg _ h)) ⟨z, rfl⟩ ⟨z', Sum.inl_injective h⟩
      · exact Sum.inr_ne_inl h
      · exact Sum.inl_ne_inr h
      · exact disjoint_left.1 (hd' fun h => hkl (congrArg _ h)) ⟨z, rfl⟩ ⟨z', Sum.inr_injective h⟩
    refine ⟨n + m, fun k => f (finSumFinEquiv.symm k), fun k => h1 _,
      h2.comp_of_injective finSumFinEquiv.symm.injective, ?_⟩
    rw [finSumFinEquiv.symm.surjective.iUnion_comp fun k => range (f k), iUnion_sum, ← hU, ← hU',
      image_iUnion, image_iUnion]
    simp only [← range_comp]
    rfl
  isLinkLocus := by
    have := IsManifold.disjointUnion (I := 𝓡 3) (n := ∞) (M := X.Y) (M' := X'.Y)
    refine ⟨(isClosedMap_inl _ X.isLinkLocus.1).union (isClosedMap_inr _ X'.isLinkLocus.1), ?_, ?_⟩
    · rintro (q | q) hq
      · exact (exists_chart_of_isLinkLocus IsOpenEmbedding.inl (fun x => isLocalDiffeomorphAt_inl x)
          X.isLinkLocus (by simp) (by simp) q).1 hq
      · exact (exists_chart_of_isLinkLocus IsOpenEmbedding.inr (fun x => isLocalDiffeomorphAt_inr x)
          X'.isLinkLocus (by simp) (by simp) q).1 hq
    · rintro (q | q) hq
      · exact (exists_chart_of_isLinkLocus IsOpenEmbedding.inl (fun x => isLocalDiffeomorphAt_inl x)
          X.isLinkLocus (by simp) (by simp) q).2 hq
      · exact (exists_chart_of_isLinkLocus IsOpenEmbedding.inr (fun x => isLocalDiffeomorphAt_inr x)
          X'.isLinkLocus (by simp) (by simp) q).2 hq

end TwistedLink

end FarTopology.Excision
