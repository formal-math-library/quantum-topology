/-
Families of circles carried to a stabilised surface.
-/
import Canon.Lemmas.FloerAnalysis.INV.Families
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.BendIdentification
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.MOV.Proofs.StabilisedComponents

/-!
# Families on a stabilised surface

An orientation preserving identification of a surface without a point with another one without
two circles carries a pointed family off that point to one which, with the first circle added, is
pointed for the carried points.  It carries crossing families to crossing families, and they stay
crossing when the two circles are added.

## Main results

* `FloerAnalysis.MOV.isPointedFamily_stabilised`: the carried family with a new circle.
* `FloerAnalysis.MOV.crosses_stabilised`: crossing families stay crossing.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace FurtherProofs.RationalSurgery.FloerAnalysis.MOV

open _root_.FloerAnalysis _root_.FloerAnalysis.MOV
open Canon

variable {X Y : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y]
  [ChartedSpace ℂ Y] {φ : OpenPartialHomeomorph X Y}

/-- The velocity of the image of a curve under a map differentiable at its point is the image of
its velocity. -/
theorem velocity_comp_at {c : Circle → X}
    (hc : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) {φ : X → Y} {s : Circle}
    (hφ : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s)) :
    HeegaardFloer.velocity (φ ∘ c) s =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c s) (HeegaardFloer.velocity c s) := by
  have h0 : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (c (s * Circle.exp 0)) := by
    rwa [Circle.exp_zero, mul_one]
  rw [velocity_eq_mfderiv (MDifferentiableAt.comp (f := fun θ => c (s * Circle.exp θ)) (g := φ) 0 h0
      (mdifferentiableAt_angle hc s 0)),
    velocity_eq_mfderiv (mdifferentiableAt_angle hc s 0)]
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun θ => c (s * Circle.exp θ)) (g := φ) 0 h0
    (mdifferentiableAt_angle hc s 0)
  rw [Circle.exp_zero, mul_one] at h
  exact congrArg (fun L => L (1 : ℝ)) h

variable {n : ℕ} {γ δ : Fin n → Circle → X} {a b : Circle → Y}

/-- An embedded circle in the source of an orientation preserving identification goes to an
embedded circle. -/
theorem isSmoothEmbedding_comp_of_source [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    [IsManifold 𝓘(ℝ, ℂ) ∞ Y]
    [T2Space Y] (hφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source)
    (hor : IsOrientationPreservingOn φ φ.source) {c : Circle → X}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) (hcs : ∀ u, c u ∈ φ.source) :
    Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (φ ∘ c) := by
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  have hat : ∀ u, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ (c u) := fun u =>
    hφ.contMDiffAt (φ.open_source.mem_nhds (hcs u))
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2
    ⟨fun u => (hat u).comp u (h1 u), fun u v huv => h2 (φ.injOn (hcs u) (hcs v) huv), fun u => ?_⟩
  rw [mfderiv_comp u ((hat u).mdifferentiableAt (by simp)) (h1.mdifferentiable (by simp) u)]
  exact ((fun (L : ℂ →L[ℝ] ℂ) (hL : L.det ≠ 0) =>
    (L.toContinuousLinearEquivOfDetNeZero hL).injective) _ (hor _ (hcs u)).ne').comp (h3 u)

omit [TopologicalSpace X] [ChartedSpace ℂ X] [TopologicalSpace Y] [ChartedSpace ℂ Y] in
/-- The carried circles, with one circle added, fill the image of the circles and the added
one. -/
theorem iUnion_range_cons_comp (φ : X → Y) (a : Circle → Y) (γ : Fin n → Circle → X) :
    (⋃ i, range ((Fin.cons a fun i => φ ∘ γ i : Fin (n + 1) → Circle → Y) i)) =
      φ '' (⋃ i, range (γ i)) ∪ range a := by
  ext y
  simp [Fin.exists_fin_succ, image_iUnion, or_comm]

/-- **The carried family.**  A pointed family off the omitted point goes, with one of the two new
circles added, to a pointed family of the carried points. -/
theorem isPointedFamily_stabilised [CompactSpace X] [T2Space X] [IsManifold 𝓘(ℝ, ℂ) ∞ X]
    [T2Space Y] [IsManifold 𝓘(ℝ, ℂ) ∞ Y]
    (hφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source)
    (hor : IsOrientationPreservingOn φ φ.source) {q : X} (hsrc : φ.source = {q}ᶜ) {B : Set Y}
    (htgt : φ.target = (range a ∪ B)ᶜ) (ha : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a)
    (hB : B \ range a ⊆ closure φ.target) {k : ℕ} {w : Fin k → X}
    (hγ : INV.IsPointedFamily w γ) (hqγ : q ∉ ⋃ i, range (γ i)) (hwq : ∀ m, w m ≠ q) :
    INV.IsPointedFamily (φ ∘ w) (Fin.cons a fun i => φ ∘ γ i : Fin (n + 1) → Circle → Y) := by
  have hgs : ∀ i u, γ i u ∈ φ.source := fun i u => hsrc ▸ fun e =>
    hqγ (mem_iUnion.2 ⟨i, u, e⟩)
  have hws : ∀ m, w m ∈ φ.source := fun m => hsrc ▸ hwq m
  have hoff : ∀ i, Disjoint (range a) (range (φ ∘ γ i)) := fun i => disjoint_right.2 <| by
    rintro y ⟨u, rfl⟩ hy
    exact ((htgt ▸ φ.map_source (hgs i u) : φ (γ i u) ∈ (range a ∪ B)ᶜ)) (.inl hy)
  refine ⟨Fin.cases ha fun i =>
      isSmoothEmbedding_comp_of_source hφ hor (hγ.isSmoothEmbedding i) (hgs i),
    fun i j hij => ?_, fun m => ?_, fun p hp => ?_⟩
  · induction i using Fin.cases with
    | zero =>
      induction j using Fin.cases with
      | zero => exact absurd rfl hij
      | succ j => exact hoff j
    | succ i =>
      induction j using Fin.cases with
      | zero => exact (hoff i).symm
      | succ j =>
        refine disjoint_left.2 ?_
        rintro y ⟨u, rfl⟩ ⟨v, hv⟩
        exact disjoint_left.1 (hγ.disjoint fun e => hij (congrArg Fin.succ e)) (mem_range_self u)
          ⟨v, φ.injOn (hgs j v) (hgs i u) hv⟩
  · rw [iUnion_range_cons_comp]
    rintro (⟨x, hx, e⟩ | h)
    · obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hx
      exact hγ.notMem m (φ.injOn (hgs i u) (hws m) e ▸ hx)
    · exact (htgt ▸ φ.map_source (hws m) : φ (w m) ∈ (range a ∪ B)ᶜ) (.inl h)
  · have : LocallyConnectedSpace X := ChartedSpace.locallyConnectedSpace ℂ X
    rw [iUnion_range_cons_comp] at hp ⊢
    exact existsUnique_component_stabilised φ hsrc
      (isClosed_iUnion_of_finite fun i =>
        (isCompact_range (hγ.isSmoothEmbedding i).contMDiff.continuous).isClosed)
      hqγ htgt (isCompact_range ha.contMDiff.continuous).isClosed hB
      (fun C hC hCc => isPreconnected_sdiff_singleton hC hCc q) hwq hγ.component p hp

/-- **Carried crossings.**  Crossing families off the omitted point go, with the two new circles
added, to crossing families. -/
theorem crosses_stabilised (hφ : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ φ φ.source)
    (hor : IsOrientationPreservingOn φ φ.source) (htgt : φ.target = (range a ∪ range b)ᶜ)
    (hab : ∀ s t, a s = b t → ((starRingEnd ℂ) (HeegaardFloer.velocity a s) *
      HeegaardFloer.velocity b t).im ≠ 0)
    (hγ : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (γ i)) (hδ : ∀ i, ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ (δ i))
    (hγs : ∀ i u, γ i u ∈ φ.source) (hδs : ∀ i u, δ i u ∈ φ.source)
    (hx : HeegaardFloer.CurveFamily.Crosses γ δ) :
    HeegaardFloer.CurveFamily.Crosses (Fin.cons a fun i => φ ∘ γ i : Fin (n + 1) → Circle → Y)
      (Fin.cons b fun i => φ ∘ δ i) := by
  intro i j s t hst
  have hout : ∀ x ∈ φ.source, φ x ∉ range a ∧ φ x ∉ range b := fun x hx => by
    have h := (htgt ▸ φ.map_source hx : φ x ∈ (range a ∪ range b)ᶜ)
    exact ⟨fun e => h (.inl e), fun e => h (.inr e)⟩
  induction i using Fin.cases with
  | zero =>
    induction j using Fin.cases with
    | zero => exact hab s t hst
    | succ j => exact absurd ⟨s, hst⟩ (hout _ (hδs j t)).1
  | succ i =>
    induction j using Fin.cases with
    | zero => exact absurd ⟨t, hst.symm⟩ (hout _ (hγs i s)).2
    | succ j =>
      have hst' : γ i s = δ j t := φ.injOn (hγs i s) (hδs j t) hst
      have hd : ∀ x ∈ φ.source, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ x := fun x hx =>
        (hφ.contMDiffAt (φ.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
      show ((starRingEnd ℂ) (HeegaardFloer.velocity (φ ∘ γ i) s) *
        HeegaardFloer.velocity (φ ∘ δ j) t).im ≠ 0
      rw [velocity_comp_at (hγ i) (hd _ (hγs i s)), velocity_comp_at (hδ j) (hd _ (hδs j t)), hst']
      exact (im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) φ (δ j t) : ℂ →L[ℝ] ℂ)
        (HeegaardFloer.velocity (γ i) s) (HeegaardFloer.velocity (δ j) t)).trans_ne
        (mul_ne_zero (hor _ (hδs j t)).ne' (hx i j s t hst'))

end FurtherProofs.RationalSurgery.FloerAnalysis.MOV

end
