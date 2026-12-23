/-
The charts and the rotation of a framed Heegaard diagram under the inclusion of a piece.
-/
import Canon.Kuperberg.FramedDiagram
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Framed diagrams under inclusions of pieces

The rotation of a framing along a circle and the charts at the zeros of its combing are carried
along by every injective local diffeomorphism of a neighbourhood of them.

## Main results

* `FurtherProofs.KuperbergHennings.frameGradient_comp`, `isCombingZero_comp_iff`.
* `FurtherProofs.KuperbergHennings.isCircleRotation_comp`.
* `FurtherProofs.KuperbergHennings.isZeroChart_comp`, `isIndexTwoChart_comp`.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Kuperberg

namespace FurtherProofs.KuperbergHennings

variable {B B' : Type*} [TopologicalSpace B] [TopologicalSpace B']
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B}
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) B'}
  {M M' : Type*} [TopologicalSpace M] [ChartedSpace B M]
  [TopologicalSpace M'] [ChartedSpace B' M'] {j : M → M'} {U : Set M}
  {F : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I p}
  {G : (q : M') → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace I' q} {h : M → ℝ} {k : M' → ℝ}

/-- The differential of a function in the carried frame. -/
theorem frameGradient_comp (hU : IsOpen U) (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) (hk : ContMDiff I' 𝓘(ℝ, ℝ) ∞ k)
    (hkj : ∀ p ∈ U, k (j p) = h p) {p : M} (hp : p ∈ U) (i : Fin 3) :
    frameGradient G k (j p) i = frameGradient F h p i := by
  have h1 : k ∘ j =ᶠ[𝓝 p] h := eventually_of_mem (hU.mem_nhds hp) hkj
  have h2 := mfderiv_comp p (hk.mdifferentiableAt (x := j p) (by simp))
    ((hj p hp).mdifferentiableAt (by simp))
  rw [frameGradient, frameGradient, hG p hp, ← h1.mfderiv_eq, h2]
  rfl

/-- The zeros of the combing are carried along. -/
theorem isCombingZero_comp_iff (hU : IsOpen U) (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) (hk : ContMDiff I' 𝓘(ℝ, ℝ) ∞ k)
    (hkj : ∀ p ∈ U, k (j p) = h p) {p : M} (hp : p ∈ U) :
    IsCombingZero G k (j p) ↔ IsCombingZero F h p := by
  rw [IsCombingZero, IsCombingZero, frameGradient_comp hU hj hG hk hkj hp,
    frameGradient_comp hU hj hG hk hkj hp]

/-- The coordinates of the differential of a map in the carried frame. -/
theorem frame_symm_mfderiv_comp (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) {E₀ H₀ N : Type*}
    [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [TopologicalSpace H₀] {J : ModelWithCorners ℝ E₀ H₀}
    [TopologicalSpace N] [ChartedSpace H₀ N] {f : N → M} {x : N} (hf : MDifferentiableAt J I f x)
    (hx : f x ∈ U) (w : TangentSpace J x) :
    (G (j (f x))).symm (mfderiv J I' (fun y => j (f y)) x w) =
      (F (f x)).symm (mfderiv J I f x w) := by
  have h1 := mfderiv_comp x ((hj _ hx).mdifferentiableAt (by simp)) hf
  rw [LinearEquiv.symm_apply_eq, hG _ hx, LinearEquiv.apply_symm_apply]
  exact congrArg (fun A : TangentSpace J x →L[ℝ] TangentSpace I' (j (f x)) => A w) h1

/-- The velocity of a closed curve in the carried frame. -/
theorem frameVelocity_comp (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) {c : Circle → M}
    (hc : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun s : ℝ => c (Circle.exp s)) {τ : ℝ} (hτ : c (Circle.exp τ) ∈ U) :
    frameVelocity G (fun z => j (c z)) τ = frameVelocity F c τ :=
  frame_symm_mfderiv_comp (J := 𝓘(ℝ, ℝ)) hj hG (hc.mdifferentiableAt (by simp)) hτ (1 : ℝ)

/-- The rotation and the twist of a framing along a circle are carried along. -/
theorem isCircleRotation_comp (hU : IsOpen U) (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) (hk : ContMDiff I' 𝓘(ℝ, ℝ) ∞ k)
    (hkj : ∀ p ∈ U, k (j p) = h p) {c : Circle → M} (hcU : ∀ z, c z ∈ U) {σ : ℝ} {ϑ ψ : ℝ → ℝ}
    {θ ψ₀ : ℝ} (hc : IsCircleRotation F h c σ ϑ ψ θ ψ₀) :
    IsCircleRotation G k (fun z => j (c z)) σ ϑ ψ θ ψ₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ := hc
  have hgr := fun z => frameGradient_comp hU hj hG hk hkj (hcU z)
  refine ⟨fun s => (hj _ (hcU _)).contMDiffAt.comp s (h1 s), h2, h3, fun τ hτ => ?_, h5, h6, h7, h8,
    h9, (hgr 1 1).trans h10, (hgr 1 2).trans h11, by rwa [hgr]⟩
  simp only [frameVelocity_comp hj hG h1 (hcU _), hgr]
  exact h4 τ hτ

/-- The winding of the combing around a circle of a chart is carried along. -/
theorem hasCombingIndex_comp (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) {χ : EuclideanSpace ℝ (Fin 3) → M}
    (hχ : ContMDiff (𝓡 3) I ∞ χ) (hχU : ∀ v, χ v ∈ U) {w : ℤ} (hw : HasCombingIndex F χ w) :
    HasCombingIndex G (fun v => j (χ v)) w := by
  obtain ⟨a, ha, hper, hang⟩ := hw
  refine ⟨a, ha, hper, fun s => ?_⟩
  have he := fun i : Fin 3 => frame_symm_mfderiv_comp (J := 𝓡 3) hj hG
    (hχ.mdifferentiableAt (x := !₂[Real.cos s, Real.sin s, 0]) (by simp)) (hχU _)
    (EuclideanSpace.single i (1 : ℝ))
  rw [he 0, he 1]
  exact hang s

variable [IsManifold I ∞ M] [IsManifold I' ∞ M'] {o : Manifold.Orientation I M}
  {o' : Manifold.Orientation I' M'}

/-- A chart which straightens a level surface is carried along. -/
theorem isSurfaceChart_comp (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p) (hinj : InjOn j U)
    (ho : ∀ p ∈ U, o.PreservesAt o' j p) (hkj : ∀ p ∈ U, k (j p) = h p)
    {χ : EuclideanSpace ℝ (Fin 3) → M} (hχU : ∀ v, χ v ∈ U) (hχ : IsSurfaceChart o h χ) :
    IsSurfaceChart o' k (fun v => j (χ v)) :=
  ⟨fun v => (hj _ (hχU v)).contMDiffAt.comp v (hχ.1 v),
    fun v w hvw => hχ.2.1 (hinj (hχU v) (hχU w) hvw),
    fun v => (ho _ (hχU v)).comp (hχ.2.2.1 v) ((hj _ (hχU v)).mdifferentiableAt (by simp))
      (hχ.1.mdifferentiableAt (by simp)),
    fun v => (congrArg SignType.sign (hkj _ (hχU v))).trans (hχ.2.2.2 v)⟩

/-- A chart at a zero of the combing is carried along. -/
theorem isZeroChart_comp (hU : IsOpen U) (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hinj : InjOn j U) (ho : ∀ p ∈ U, o.PreservesAt o' j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) (hk : ContMDiff I' 𝓘(ℝ, ℝ) ∞ k)
    (hkj : ∀ p ∈ U, k (j p) = h p) {χ : EuclideanSpace ℝ (Fin 3) → M} (hχU : ∀ v, χ v ∈ U) {w : ℤ}
    (hχ : IsZeroChart o F h χ w) : IsZeroChart o' G k (fun v => j (χ v)) w :=
  ⟨isSurfaceChart_comp hj hinj ho hkj hχU hχ.1,
    fun v hv hz => hχ.2.1 v hv ((isCombingZero_comp_iff hU hj hG hk hkj (hχU v)).1 hz),
    hasCombingIndex_comp hj hG hχ.1.1 hχU hχ.2.2⟩

/-- The chart at the singularity of index two is carried along, if the charts at the two zeros into
which it splits are in the piece. -/
theorem isIndexTwoChart_comp (hU : IsOpen U) (hj : ∀ p ∈ U, IsLocalDiffeomorphAt I I' ∞ j p)
    (hinj : InjOn j U) (ho : ∀ p ∈ U, o.PreservesAt o' j p)
    (hG : ∀ p ∈ U, ∀ v, G (j p) v = mfderiv I I' j p (F p v)) (hk : ContMDiff I' 𝓘(ℝ, ℝ) ∞ k)
    (hkj : ∀ p ∈ U, k (j p) = h p) {χ : EuclideanSpace ℝ (Fin 3) → M} (hχU : ∀ v, χ v ∈ U)
    (hχ : IsIndexTwoChart o F h χ)
    (hp : ∃ χu χl : EuclideanSpace ℝ (Fin 3) → M,
      IsZeroChart o F h χu 1 ∧ IsZeroChart o F h χl 1 ∧
      0 < frameGradient F h (χu 0) 0 ∧ frameGradient F h (χl 0) 0 < 0 ∧
      χ '' unitDisc ∩ {p | IsCombingZero F h p} = {χu 0, χl 0} ∧ ∀ v, χu v ∈ U ∧ χl v ∈ U) :
    IsIndexTwoChart o' G k (fun v => j (χ v)) := by
  obtain ⟨h1, ⟨combing, hc1, hc2, hc3⟩, h3, -⟩ := hχ
  obtain ⟨χu, χl, hu, hl, hup, hdown, heq, hpU⟩ := hp
  refine ⟨isSurfaceChart_comp hj hinj ho hkj hχU h1, ⟨combing, hc1, hc2, fun s => ?_⟩,
    hasCombingIndex_comp hj hG h1.1 hχU h3, fun v => j (χu v), fun v => j (χl v),
    isZeroChart_comp hU hj hinj ho hG hk hkj (fun v => (hpU v).1) hu,
    isZeroChart_comp hU hj hinj ho hG hk hkj (fun v => (hpU v).2) hl, ?_, ?_, ?_⟩
  · have he := fun i : Fin 3 => frame_symm_mfderiv_comp (J := 𝓡 3) hj hG
      (h1.1.mdifferentiableAt (x := !₂[Real.cos s, Real.sin s, 0]) (by simp)) (hχU _)
      (EuclideanSpace.single i (1 : ℝ))
    rw [he 0, he 1]
    exact hc3 s
  · rwa [frameGradient_comp hU hj hG hk hkj (hpU 0).1]
  · rwa [frameGradient_comp hU hj hG hk hkj (hpU 0).2]
  · have hz := fun v => isCombingZero_comp_iff hU hj hG hk hkj (hχU v)
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨v, hv, rfl⟩, hq⟩
      have : χ v ∈ ({χu 0, χl 0} : Set M) := heq ▸ ⟨⟨v, hv, rfl⟩, (hz v).1 hq⟩
      exact this.imp (congrArg j) (congrArg j)
    · have h5 : ∀ p ∈ ({χu 0, χl 0} : Set M),
          j p ∈ (fun v => j (χ v)) '' unitDisc ∩ {q | IsCombingZero G k q} := fun p hp => by
        obtain ⟨⟨v, hv, rfl⟩, hq⟩ := heq.symm ▸ hp
        exact ⟨⟨v, hv, rfl⟩, (hz v).2 hq⟩
      rintro _ (rfl | rfl)
      exacts [h5 _ (.inl rfl), h5 _ (.inr rfl)]

end FurtherProofs.KuperbergHennings
