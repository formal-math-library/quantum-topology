/-
Regular critical points on the slices of the product of the plane without two points and a double
torus.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.LayerFrame
import Canon.Lemmas.FurtherProofs.PropertyP.Flat.Solution
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.Function
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Connected
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Regular
import Canon.Lemmas.FurtherProofs.PropertyP.Pants.EndSlab
import Canon.Lemmas.FurtherProofs.PropertyP.Trajectory.QuietParts

/-!
# Regular critical points on a disjoint union

Let a framed three-manifold be the disjoint union of open parts, and let a term on it restrict to
terms on the parts.  A connection is regular if it is on each part.  The slices of the ends of the
product of the plane without two points and a double torus are three necks of genus two, on which
all critical points are regular.

## Main results

* `FurtherProofs.PropertyP.SliceTerm.isRegular_union`: regular connections on a disjoint union.
* `FurtherProofs.PropertyP.isRegular_pantsTerm`: the critical points on the slices of the ends.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold Function

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [MeasurableSpace N]
  [BorelSpace N] {G : Type*} [Group G] [MulAction G N] {q : G → ℍ[ℝ]}
  {f : Fin 3 → (y : N) → TangentSpace J y} {hf : IsLocalFrameOn J E ∞ f univ}

/-- Critical points restrict to parts. -/
theorem SliceTerm.IsCritical.comp {K : Type*} [TopologicalSpace K] [ChartedSpace H K]
    [IsManifold J ∞ K] [MulAction G K] [MeasurableSpace K] [BorelSpace K]
    {e : Fin 3 → (y : K) → TangentSpace J y} {he : IsLocalFrameOn J E ∞ e univ} {φ : K → N}
    {S : SliceTerm hf q} {P : SliceTerm he q} {A : Fin 3 → N → ℍ[ℝ]} (hA : S.IsCritical A)
    (h : IsFrameEmbedding J J G e f φ)
    (hS : ∀ i y, S.toFun A i (φ y) = P.toFun (fun i y => A i (φ y)) i y) :
    P.IsCritical fun i y => A i (φ y) := by
  have := FiniteDimensional.complete ℝ E
  refine ⟨fun i => ⟨(hA.1 i).1.comp h.isLocalDiffeomorph.contMDiff, fun y => (hA.1 i).2.1 _,
    fun g y => ?_⟩, fun i y => ?_⟩
  · show A i (φ (g • y)) = _
    rw [h.map_smul, (hA.1 i).2.2]
  · rw [curvature_eq_of_mfderiv hf _ h.isLocalDiffeomorph.contMDiff (fun y i => h.mfderiv_eq i y)
      (fun i => (hA.1 i).1.mdifferentiableAt (by simp)), ← hS]
    exact hA.2 i (φ y)

/-- **Regularity on a disjoint union.** -/
theorem SliceTerm.isRegular_union {ι : Type*} {K : ι → Type*} [∀ l, TopologicalSpace (K l)]
    [∀ l, ChartedSpace H (K l)] [∀ l, IsManifold J ∞ (K l)] [∀ l, MulAction G (K l)]
    [∀ l, MeasurableSpace (K l)] [∀ l, BorelSpace (K l)]
    {e : ∀ l, Fin 3 → (y : K l) → TangentSpace J y} {he : ∀ l, IsLocalFrameOn J E ∞ (e l) univ}
    {φ : ∀ l, K l → N} (h : ∀ l, IsFrameEmbedding J J G (e l) f (φ l))
    (hφ : ∀ z, ∃ l y, φ l y = z) {S : SliceTerm hf q} {P : ∀ l, SliceTerm (he l) q}
    {A : Fin 3 → N → ℍ[ℝ]}
    (hS : ∀ l a i y, S.deriv A a i (φ l y) =
      (P l).deriv (fun i y => A i (φ l y)) (fun i y => a i (φ l y)) i y)
    (hP : ∀ l, (P l).IsRegular fun i y => A i (φ l y)) : S.IsRegular A := by
  intro v a hv hre hvt ha hdiv heq
  have := FiniteDimensional.complete ℝ E
  have key : ∀ l, (fun y => v (φ l y)) = 0 ∧ (fun i y => a i (φ l y)) = 0 := fun l => by
    have hd {u : N → ℍ[ℝ]} (hu : ContMDiff J 𝓘(ℝ, ℍ[ℝ]) ∞ u) (i : Fin 3) (y : K l) :
        frameDeriv (e l) i (fun y => u (φ l y)) y = frameDeriv f i u (φ l y) :=
      frameDeriv_eq_of_mfderiv (((h l).isLocalDiffeomorph y).mdifferentiableAt (by simp))
        ((h l).mfderiv_eq i y) (hu.mdifferentiableAt (by simp))
    obtain hc := fun y => exists_isFrameIdentification (h l).isLocalDiffeomorph
      (fun y i => (h l).mfderiv_eq i y) y
    refine hP l _ _ (hv.comp (h l).isLocalDiffeomorph.contMDiff) (fun y => hre _) (fun g y => ?_)
      (fun i => ⟨(ha i).1.comp (h l).isLocalDiffeomorph.contMDiff, fun y => (ha i).2.1 _,
        fun g y => ?_⟩) (fun y => ?_) fun i y => ?_
    · show v (φ l (g • y)) = _
      rw [(h l).map_smul, hvt]
    · show a i (φ l (g • y)) = _
      rw [(h l).map_smul, (ha i).2.2]
    · obtain ⟨j, hj, hx, hφj⟩ := hc y
      rw [← hdiv (φ l y)]
      simp only [covDivergence, hd (ha _).1, hj.frameDivergence_eq (he := hf) hx, hφj hx]
    · obtain ⟨j, hj, hx, hφj⟩ := hc y
      have h1 := heq i (φ l y)
      rw [hS] at h1
      simp only [covExtDeriv, extDeriv, covDeriv, hd (ha _).1, hd hv,
        hj.structureFunction_eq (he := hf) hx, hφj hx] at h1 ⊢
      exact h1
  refine ⟨funext fun z => ?_, funext fun i => funext fun z => ?_⟩ <;> obtain ⟨l, y, rfl⟩ := hφ z
  · exact congrFun (key l).1 y
  · exact congrFun (congrFun (key l).2 i) y

/-- The critical points on a neck of genus two are regular, for any frame. -/
theorem IsFramedNeck.isRegular_of_isCritical {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [MeasurableSpace N]
    [BorelSpace N] [T2Space N] [CompactSpace N] [MulAction (Fin 2 → ℤˣ) N]
    {e : Fin 3 → (y : N) → TangentSpace (𝓡 3) y}
    {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {d d' : Fin 3 → Fin 2 → ℤˣ}
    {up low : ℝ × ℂ → N} {κ : Fin 2 → ℝ → ℝ → ℝ} {hκ : IsLoopProfile κ} {A : Fin 3 → N → ℍ[ℝ]}
    (hN : IsFramedNeck (𝓡 3) e pairTwist d d' up low) (hκ' : IsSmallProfile κ)
    (hA : (hN.term he hκ).IsCritical A) : (hN.term he hκ).IsRegular A := by
  obtain ⟨o, e, rfl⟩ := exists_orientedFrame he
  have := hN.preconnectedSpace
  have : ConnectedSpace N := { toNonempty := ⟨up 0⟩ }
  exact hN.isRegular (fun _ _ => mul_comm _ _) hκ' hA

section Pants

variable {R : Type} [TopologicalSpace R] [ChartedSpace ℂ R] [IsManifold 𝓘(ℝ, ℂ) ∞ R] [T2Space R]
  [CompactSpace R] {α : Fin 2 → C(R, Circle)} {n : Fin 3 → R → ℝ}
  {u : Fin 3 → (r : R) → TangentSpace 𝓘(ℝ, ℂ) r} {d d' : Fin 3 → Fin 3 → Fin 2 → ℤˣ}
  {p q : (l : Fin 3) → ℝ × ℂ → (circleProductRoots α l).Cover} {κ : Fin 2 → ℝ → ℝ → ℝ}
  [MeasurableSpace (endRoots α).Cover] [BorelSpace (endRoots α).Cover]
  {hN : ∀ l, IsFramedNeck (𝓡 3) ((circleProductRoots α l).liftFrame (circleProductFrame n u))
    pairTwist (d l) (d' l) (p l) (q l)}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
    ((endRoots α).liftFrame (endSlicesFrame n u)) univ} {hκ : IsLoopProfile κ}

/-- The trivial connection is critical for the slice term. -/
theorem isCritical_pantsTerm_zero : (pantsTerm hN he hκ).IsCritical 0 := by
  refine ⟨isConnection_zero _, fun i x => ?_⟩
  rw [curvature_zero, zero_add, pantsTerm, SliceTerm.sum_toFun, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  show (pantsLayer hN he hκ z.1 z.2).term 0 i x = 0
  simp [LoopLayer.term, LoopLayer.holonomy_zero]

/-- **The critical points of the slice term are regular.** -/
theorem isRegular_pantsTerm (hn : IsStableFrame 𝓘(ℝ, ℂ) n u) (hκ' : IsSmallProfile κ)
    {A : Fin 3 → (endRoots α).Cover → ℍ[ℝ]} (hA : (pantsTerm hN he hκ).IsCritical A) :
    (pantsTerm hN he hκ).IsRegular A := by
  let (l : Fin 3) : MeasurableSpace (circleProductRoots α l).Cover := borel _
  have (l : Fin 3) : BorelSpace (circleProductRoots α l).Cover := ⟨rfl⟩
  have hf := fun l => RootData.isLocalFrameOn_liftFrame (a := circleProductRoots α l)
    (isLocalFrameOn_circleProductFrame hn)
  refine SliceTerm.isRegular_union (isFrameEmbedding_endInclusion α) (fun z => ?_)
    (P := fun l => (hN l).term (hf l) hκ)
    (fun l a i y => pantsTerm_deriv_endInclusion (hf l) A a i y) fun l =>
      (hN l).isRegular_of_isCritical hκ' (hA.comp (isFrameEmbedding_endInclusion α l)
        fun i y => pantsTerm_toFun_endInclusion (hf l) A i y)
  obtain ⟨y, hy⟩ := mem_range_endInclusion.2 (rfl : ((endRoots α).proj z).index = _)
  exact ⟨_, y, hy⟩

end Pants

end FurtherProofs.PropertyP
