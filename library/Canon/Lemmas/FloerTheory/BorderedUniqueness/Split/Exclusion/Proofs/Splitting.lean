/-
The splitting of a triangle of a split triple that avoids points outside both parts.
-/
import Canon.Lemmas.FloerTheory.BorderedUniqueness.Split.Proofs.TriangleBijection

/-!
# General splittings

A triangle of a split triple in a class avoiding confining test points keeps its points in the
block, so it splits into a triangle of the piece and one of the further circles, from any
vertices.  The further one is holomorphic; where the structures at the further tuples are products
with a family of structures of the piece, the first solves the equation of these.

## Main results

* `FloerTheory.BorderedUniqueness.IsSplitTriple.exists_split`: the splitting.
* `FloerTheory.BorderedUniqueness.IsSplitTriple.mfderiv_first`: the equation of the first part.
-/

open Set Metric Filter SymmetricProductSpace HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.BorderedUniqueness

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {S' : Type*} [TopologicalSpace S'] [ChartedSpace ℂ S'] [RiemannSurface S'] [Nonempty S']
  {d m : ℕ} {e : OpenPartialHomeomorph S S'} {U : Set S'}
  {a b c : Fin d → Circle → S} {A B C : Fin (d + m) → Circle → S'}
  {α β γ : Fin m → Circle → S'}
  {J : ℂ → ∀ x : SymmetricProductSpace S' (d + m),
      TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin (d + m) → ℂ) x}
  (h : IsSplitTriple e U a b c A B C α β γ J)
include h

/-- **Splitting.**  A holomorphic triangle of the split triple in a class avoiding confining test
points, from vertices in the block on the tori of the parts, is a pair of triangles, the further
one holomorphic, and avoids these points. -/
theorem IsSplitTriple.exists_split {k₀ : ℕ} {wN : Fin k₀ → S'}
    (hconf : IsConfining (range ∘ A) (range ∘ B) (range ∘ C) wN (e.target ∪ U) J)
    {xR yR : SymmetricProductSpace S d} {x' y' : SymmetricProductSpace S' m}
    (hx : ∀ r ∈ points xR, r ∈ e.source) (hy : ∀ r ∈ points yR, r ∈ e.source)
    (hx' : ∀ r ∈ points x', r ∈ U) (hy' : ∀ r ∈ points y', r ∈ U)
    (hxa : x' ∈ torus (range ∘ α)) (hxb : x' ∈ torus (range ∘ β))
    (hyc : y' ∈ torus (range ∘ γ)) {v : SymmetricProductSpace S' (d + m)}
    {ψ : TriangleClass (torus (range ∘ A)) (torus (range ∘ B)) (torus (range ∘ C))
      (gluePair e (xR, x')) (gluePair e (yR, y')) v}
    (hψ : IsWFreeTriangle wN ψ)
    {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m))}
    (hu : u ∈ triangleModuli 𝓘(ℝ, Fin (d + m) → ℂ) J ψ) :
    ∃ (vR : SymmetricProductSpace S d) (v' : SymmetricProductSpace S' m)
      (u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d))
      (u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m)),
      v = gluePair e (vR, v') ∧ (∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) ∧
        (∀ z, gluePair e (u₁ z, u₂ z) = u z) ∧
        IsWhitneyTriangle (torus (range ∘ a)) (torus (range ∘ b)) (torus (range ∘ c))
          xR yR vR u₁ ∧
        IsWhitneyTriangle (torus (range ∘ α)) (torus (range ∘ β)) (torus (range ∘ γ))
          x' y' v' u₂ ∧
        IsHolomorphicDisk 𝓘(ℝ, Fin m → ℂ) StandardDisk.smulI u₂ ∧
        ∀ o z, wN o ∉ points (u z) := by
  obtain ⟨hW, rfl, hsm, hhol⟩ := hu
  obtain ⟨hA, hB, hC, -⟩ := h.families
  have : PreconnectedSpace (closedBall (0 : ℂ) 1) :=
    Subtype.preconnectedSpace (convex_closedBall (0 : ℂ) 1).isPreconnected
  have hin := hconf.mem_of_triangle
    (fun j => ⟨(isCompact_range (hA.continuous j)).isClosed,
      (isCompact_range (hB.continuous j)).isClosed, (isCompact_range (hC.continuous j)).isClosed⟩)
    (dense_compl_iUnion_curves hA hB hC) hW hsm hhol hψ
  set zm : closedBall (0 : ℂ) 1 := ⟨-Complex.I, by simp⟩ with hzm
  set z₁ : closedBall (0 : ℂ) 1 := ⟨-1, by simp⟩ with hz₁
  set zp : closedBall (0 : ℂ) 1 := ⟨Complex.I, by simp⟩ with hzp
  have hqx : (xR, x') ∈ blockPairs e U := ⟨hx, hx'⟩
  have hqy : (yR, y') ∈ blockPairs e U := ⟨hy, hy'⟩
  obtain ⟨u₁, u₂, hsplit⟩ :=
    exists_pairSplit h.isOpen h.disjointU u hin hqx (hW.1 zm rfl)
  have hm : ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U := fun z => (hsplit z).1
  have hval : ∀ z, gluePair e (u₁ z, u₂ z) = u z := fun z => (hsplit z).2
  have hxv : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -Complex.I → u₁ z = xR ∧ u₂ z = x' :=
    fun z hz => Prod.mk.injEq .. ▸
      injOn_gluePair h.disjointU (hm z) hqx ((hval z).trans (hW.1 z hz))
  have hyv : ∀ z : closedBall (0 : ℂ) 1, (z : ℂ) = -1 → u₁ z = yR ∧ u₂ z = y' := fun z hz =>
    Prod.mk.injEq .. ▸ injOn_gluePair h.disjointU (hm z) hqy ((hval z).trans (hW.2.1 z hz))
  -- the arcs
  obtain ⟨Za, hZa⟩ := h.exists_lower
  obtain ⟨Zb, hZb⟩ := h.exists_middle
  obtain ⟨Zc, hZc⟩ := h.exists_upper
  obtain ⟨hα, hβ, hγ, -⟩ := h.familiesL
  have harc : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 →
      (0 ≤ (z : ℂ).re → u₁ z ∈ torus (range ∘ a) ∧ u₂ z ∈ torus (range ∘ α)) ∧
      ((z : ℂ).re ≤ 0 → (z : ℂ).im ≤ 0 → u₁ z ∈ torus (range ∘ b) ∧ u₂ z ∈ torus (range ∘ β)) ∧
      ((z : ℂ).re ≤ 0 → 0 ≤ (z : ℂ).im →
        u₁ z ∈ torus (range ∘ c) ∧ u₂ z ∈ torus (range ∘ γ)) := by
    intro z hz
    have him := abs_le.1 ((Complex.abs_im_le_norm (z : ℂ)).trans hz.le)
    refine ⟨fun hre => ?_, fun hre hi => ?_, fun hre hi => ?_⟩
    · exact hZa.mem_of_isPreconnected (isClosed_torus_of_isCompact fun i =>
          isCompact_range (hα.continuous i))
        (isPreconnected_circleGraph (Or.inl rfl) le_rfl le_rfl) u₂.continuous hm
        (fun t ht => (hval t).symm ▸ hW.2.2.2.1 t ht.1 (by simpa using ht.2.1))
        (z₀ := zm) ⟨by simp [zm], by simp [zm], by simp [zm]⟩
        ((hxv zm rfl).2.symm ▸ hxa) ⟨hz, by simpa using hre, him⟩
    · exact hZb.mem_of_isPreconnected (isClosed_torus_of_isCompact fun i =>
          isCompact_range (hβ.continuous i))
        (isPreconnected_circleGraph (l := -1) (r := 0) (Or.inr rfl) le_rfl zero_le_one)
        u₂.continuous hm
        (fun t ht => (hval t).symm ▸ hW.2.2.2.2.1 t ht.1 (by simpa using ht.2.1) ht.2.2.2)
        (z₀ := zm) ⟨by simp [zm], by simp [zm], by simp [zm]⟩
        ((hxv zm rfl).2.symm ▸ hxb) ⟨hz, by simpa using hre, him.1, hi⟩
    · exact hZc.mem_of_isPreconnected (isClosed_torus_of_isCompact fun i =>
          isCompact_range (hγ.continuous i))
        (isPreconnected_circleGraph (l := 0) (r := 1) (Or.inr rfl) (by norm_num) le_rfl)
        u₂.continuous hm
        (fun t ht => (hval t).symm ▸ hW.2.2.2.2.2 t ht.1 (by simpa using ht.2.1) ht.2.2.1)
        (z₀ := z₁) ⟨by simp [z₁], by simp [z₁], by simp [z₁]⟩
        ((hyv z₁ rfl).2.symm ▸ hyc) ⟨hz, by simpa using hre, hi, him.2⟩
  refine ⟨u₁ zp, u₂ zp, u₁, u₂, ?_, hm, hval, ?_, ?_,
    h.isHolomorphic_right hm hval hsm hhol, fun o z => ?_⟩
  · rw [hval, hW.2.2.1 zp rfl]
  · exact ⟨fun z hz => (hxv z hz).1, fun z hz => (hyv z hz).1,
      fun z hz => congrArg u₁ (Subtype.ext hz), fun z hz hre => ((harc z hz).1 hre).1,
      fun z hz hre hi => ((harc z hz).2.1 hre hi).1,
      fun z hz hre hi => ((harc z hz).2.2 hre hi).1⟩
  · exact ⟨fun z hz => (hxv z hz).2, fun z hz => (hyv z hz).2,
      fun z hz => congrArg u₂ (Subtype.ext hz), fun z hz hre => ((harc z hz).1 hre).2,
      fun z hz hre hi => ((harc z hz).2.1 hre hi).2,
      fun z hz hre hi => ((harc z hz).2.2 hre hi).2⟩
  · exact Stab.notMem_points_of_triangle (Stab.mem_connectedComponentIn_self (hconf.w_off o))
      (hconf.standard_w o) hW hsm hhol ((hψ o 0).2 rfl) z

variable {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' (d + m))}
  {u₁ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {u₂ : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S' m)}
  (hm : ∀ z, (u₁ z, u₂ z) ∈ blockPairs e U) (hu : ∀ z, gluePair e (u₁ z, u₂ z) = u z)
  (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) ∞ (diskExtension u) (ball 0 1))
  (hhol : ∀ z ∈ ball (0 : ℂ) 1,
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension u) z Complex.I =
      J z (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin (d + m) → ℂ) (diskExtension u) z (1 : ℂ)))
include hm hu hsm hhol

/-- **The equation of the first part**, for products at the further tuple. -/
theorem IsSplitTriple.mfderiv_first {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1)
    {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
    (hprod : IsProductOn e {diskExtension u₂ z} K fun _ => J z) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z Complex.I =
      K 0 (diskExtension u₁ z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u₁) z (1 : ℂ)) := by
  set f : ℂ → SymmetricProductSpace S d × SymmetricProductSpace S' m :=
    fun y => (diskExtension u₁ y, diskExtension u₂ y)
  have hz' := ball_subset_closedBall hz
  have hfz : f z ∈ blockPairs e U := by
    simpa only [f, diskExtension, dif_pos hz'] using hm ⟨z, hz'⟩
  have hmd := (h.contMDiffAt_factors hm hu hsm hz).mdifferentiableAt (by simp)
  have heq := hhol z hz
  rw [diskExtension_gluePair hu,
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd hfz,
    mfderiv_gluePair_comp h.contMDiffOn h.contMDiffOn_symm h.isOpen h.disjointU hmd hfz] at heq
  exact congrArg Prod.fst ((hasMFDerivAt_gluePair h.contMDiffOn h.contMDiffOn_symm h.isOpen
    h.disjointU hfz.1 hfz.2).2.1
      (heq.trans (hprod 0 ⟨le_rfl, zero_le_one⟩ (f z) hfz.1 rfl _ _)))

end FloerTheory.BorderedUniqueness

end
