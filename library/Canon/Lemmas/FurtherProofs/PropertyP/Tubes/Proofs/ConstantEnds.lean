/-
Connections which are constant at both ends of a tube.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Tubes.Proofs.TubeLevel

/-!
# Connections which are constant at both ends of a tube

A tube over a neck leads from one end to the other, and both ends together are the neck of its half.
So a connection which is constant at both ends is constant on the neck, and its limit there is
the limit at the ends with their signs.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.exists_isConstantAt`: such connections are constant
  on the neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open InstantonFloer.Closed (Form OrientedFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsTube

variable {N M : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [MulAction (Fin 2 → ℤˣ) N]
  [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [MulAction (Fin 2 → ℤˣ) M] {o : Manifold.Orientation (𝓡 3) M} {f : OrientedFrame o}
  {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]} {o' : Manifold.Orientation (𝓡 3) N}
  {g : OrientedFrame o'} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g.toFun B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} {X : Fin 4 → R.toPiece → ℍ[ℝ]} {y x : ℤˣ → Form M}
  {Y : Form N}

/-- **Connections which are constant at both ends of a tube** are constant on the neck. -/
theorem exists_isConstantAt (h : R.IsTube f.toFun A c φ τ j)
    (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
    (hφ : ∀ s : ℤˣ, IsFrameEmbedding (𝓡 3) (𝓡 3) (Fin 2 → ℤˣ)
      (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) g.toFun (φ s))
    (hX : ∀ s : ℤˣ, ∀ᶠ t in atTop, IsConstantAt A j X (y s) (-((s : ℤ) : ℝ) * t))
    (hyx : ∀ s, IsGaugeEquivalent f.toFun pairTwist (y s) (x s))
    (hY : ∀ (s : ℤˣ) i z, Y i (φ s z) = -((s : ℤ) : ℝ) • x s i z) :
    ∃ β, IsGaugeEquivalent g.toFun pairTwist β Y ∧
      ∀ᶠ t in atTop, IsConstantAt B R.neck X β t := by
  choose u hu hux using fun s => (hyx s).symm
  obtain ⟨v, hv⟩ := exists_eq_of_parts h.bijective_slices u
  have hsurj : ∀ z, ∃ s y, φ s y = z := fun z => by
    obtain ⟨⟨s, y⟩, hz⟩ := h.bijective_slices.2 z
    exact ⟨s, y, hz⟩
  have hvg : v ∈ gaugeGroup (𝓡 3) pairTwist := by
    refine ⟨fun z => ?_, fun z => ?_, fun k z => ?_⟩ <;> obtain ⟨s, y, rfl⟩ := hsurj z
    · refine contMDiffAt_of_comp_isLocalDiffeomorphAt ((hφ s).isLocalDiffeomorph y) ?_
      exact ((hu s).1 y).congr_of_eventuallyEq (.of_forall fun y => hv s y)
    · rw [hv]
      exact (hu s).2.1 y
    · rw [← (hφ s).map_smul, hv, hv]
      exact (hu s).2.2 k y
  refine ⟨_, .symm ⟨v, hvg, rfl⟩, ?_⟩
  have h1 : ∀ (s : ℤˣ) i z, gaugeTransform g.toFun v Y i (φ s z) = -((s : ℤ) : ℝ) • y s i z :=
    fun s i z => by
      have h2 := (hφ s).gaugeTransform_apply hvg Y i z
      simp only [hv, hY] at h2
      rw [← h2, ← hux]
      have h4 : frameDeriv (fun i y => -((s : ℤ) : ℝ) • f.toFun i y) i (u s) z =
        -((s : ℤ) : ℝ) • frameDeriv f.toFun i (u s) z := map_smul _ _ _
      simp only [gaugeTransform, h4, mul_smul_comm, smul_mul_assoc, smul_add]
  filter_upwards [eventually_gt_atTop 0, eventually_all.2 fun s =>
    (tendsto_atTop_add_const_right atTop 2 tendsto_id).eventually (hX s)] with t ht h2 z
  obtain ⟨s, z, rfl⟩ := hsurj z
  simp only [h.productForm_neck hB X ht, h1]
  exact ⟨(congrArg (-((s : ℤ) : ℝ) • ·) (h2 s z).1).trans (smul_zero _), fun i =>
    congrArg (-((s : ℤ) : ℝ) • ·) ((h2 s z).2 i)⟩

end FurtherProofs.PropertyP.TwistedHalf.IsTube
