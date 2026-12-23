/-
Connections on tubes and their limits at the ends.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.NearSlice
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.SteepUnion
import Canon.Lemmas.FurtherProofs.PropertyP.LongNeck.Tubes

/-!
# The ends of a tube

A tube is the product of the line with a three-manifold.  Both ends of the line belong to its neck.
So the limits of a connection on the neck are its limits at both ends of the line.

## Main results

* `FurtherProofs.PropertyP.TwistedHalf.IsTube.isNearSlice`: the limits at both ends.
* `FurtherProofs.PropertyP.TwistedHalf.IsTube.isAsymptotic`: constant paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter
open InstantonFloer (isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP.TwistedHalf.IsTube

variable {N M E' H' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
  [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ N] [IsManifold J ∞ M]
  [MulAction (Fin 2 → ℤˣ) N] [MulAction (Fin 2 → ℤˣ) M]
  {f : Fin 3 → (y : M) → TangentSpace J y} {A : M → Matrix (Fin 4) (Fin 4) ℝ} {c : M → ℍ[ℝ]}
  {g : Fin 3 → (y : N) → TangentSpace J y} {B : N → Matrix (Fin 4) (Fin 4) ℝ} {b : N → ℍ[ℝ]}
  {φ : ℤˣ → M → N} {R : TwistedHalf g B b} {τ : R.toPiece → ℝ}
  {j : OpenPartialHomeomorph (ℝ × M) R.toPiece} (h : R.IsTube f A c φ τ j)
  (hB : ∀ (s : ℤˣ) y, B (φ s y) = -((s : ℤ) : ℝ) • A y)
include h hB

omit [FiniteDimensional ℝ E'] [IsManifold J ∞ N] [IsManifold J ∞ M] in
/-- The forms on the neck. -/
theorem productForm_neck (D : Fin 4 → R.toPiece → ℍ[ℝ]) {t : ℝ} (ht : 0 < t) (s : ℤˣ) (i : Fin 4)
    (y : M) : productForm B R.neck D i (t, φ s y) =
      -((s : ℤ) : ℝ) • productForm A j D i (-((s : ℤ) : ℝ) * (t + 2), y) := by
  simp only [productForm, hB, h.neck_eq s t y ht, Finset.smul_sum, smul_smul, Matrix.smul_apply,
    smul_eq_mul]

/-- **The limits** of a connection at both ends of the line. -/
theorem isNearSlice {hf : IsLocalFrameOn J E' ∞ f univ} {hg : IsLocalFrameOn J E' ∞ g univ}
    (s : ℤˣ) (hφ : IsFrameEmbedding J J (Fin 2 → ℤˣ) (fun i y => -((s : ℤ) : ℝ) • f i y) g (φ s))
    {D : Fin 4 → R.toPiece → ℍ[ℝ]} (hD : IsConnection (𝓡 4) pairTwist D)
    {Y : Fin 3 → N → ℍ[ℝ]} {x : Fin 3 → M → ℍ[ℝ]} (hY : ∀ i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x i y)
    {t ε : ℝ} (ht : 0 < t) (hn : IsNearSlice pairTwist hg (productForm B R.neck D) Y t ε) :
    IsNearSlice pairTwist hf (productForm A j D) x (-((s : ℤ) : ℝ) * (t + 2)) ε where
  exists_gauge := by
    obtain ⟨w, hw, hwx⟩ := hn.exists_gauge
    refine ⟨_, hφ.comp_mem_gaugeGroup hw, fun i y => ?_⟩
    have h1 := hφ.gaugeTransform_apply hw (fun i y => productForm B R.neck D i.succ (t, y)) i y
    have h2 := hwx i (φ s y)
    rw [← h1, hY] at h2
    simp only [h.productForm_neck hB D ht] at h2
    have h3 : ∀ (r : ℝ) (u : M → ℍ[ℝ]) (C : Fin 3 → M → ℍ[ℝ]),
        gaugeTransform (fun i y => r • f i y) u (fun i y => r • C i y) i y =
          r • gaugeTransform f u C i y := fun r u C => by
      have h4 : frameDeriv (fun i y => r • f i y) i u y = r • frameDeriv f i u y := map_smul _ r _
      simp only [gaugeTransform, h4, mul_smul_comm, smul_mul_assoc, smul_add]
    have hs : ‖-((s : ℤ) : ℝ)‖ = 1 := by
      rcases Int.units_eq_one_or s with rfl | rfl <;> simp
    rwa [h3 _ _ fun i y => productForm A j D i.succ (-((s : ℤ) : ℝ) * (t + 2), y), ← smul_sub,
      norm_smul, hs, one_mul] at h2
  energyDensity_le y := by
    have h1 := hn.energyDensity_le (φ s y)
    have hd : ∀ x k, MDifferentiableAt (𝓡 4) 𝓘(ℝ, ℍ[ℝ]) (D k) x := fun x k =>
      (hD k).1.mdifferentiable (by simp) x
    rw [R.isProductEnd.energyDensity_productForm hg R.toPiece.isLocalFrameOn ht fun k => hd _ k,
      h.neck_eq s t y ht] at h1
    rwa [h.isProductPart.energyDensity_productForm hf R.toPiece.isLocalFrameOn (mem_univ _)
      fun k => hd _ k]

omit [IsManifold J ∞ M] in
/-- **Constant paths** of flat connections have the same limit at both ends. -/
theorem isAsymptotic {hg : IsLocalFrameOn J E' ∞ g univ} (hφ : ∀ z, ∃ s y, φ s y = z)
    {X : Fin 4 → R.toPiece → ℍ[ℝ]} (hX : IsConnection (𝓡 4) pairTwist X) {x : Fin 3 → M → ℍ[ℝ]}
    (hXx : ∀ t, IsConstantAt A j X x t) (hE : energyDensity R.toPiece.isLocalFrameOn X = 0)
    {Y : Fin 3 → N → ℍ[ℝ]} (hY : ∀ (s : ℤˣ) i y, Y i (φ s y) = -((s : ℤ) : ℝ) • x i y) :
    IsAsymptotic pairTwist hg B R.neck X Y := by
  refine fun ε hε => ⟨1, one_pos, fun t ht => ⟨⟨1, one_mem _, fun i z => ?_⟩, fun z => ?_⟩⟩
  · obtain ⟨s, y, rfl⟩ := hφ z
    rw [gaugeTransform_one, h.productForm_neck hB X (one_pos.trans_le ht), (hXx _ y).2, hY,
      sub_self, norm_zero]
    exact hε.le
  · rw [R.isProductEnd.energyDensity_productForm hg R.toPiece.isLocalFrameOn (one_pos.trans_le ht)
      fun k => (hX k).1.mdifferentiable (by simp) _, hE, Pi.zero_apply, Real.sqrt_zero]
    exact hε.le

end FurtherProofs.PropertyP.TwistedHalf.IsTube
