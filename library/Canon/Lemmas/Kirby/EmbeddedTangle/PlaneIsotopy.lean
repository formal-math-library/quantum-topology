/-
Isotopies of the plane of the diagram move the flat parts of Kirby tangles.
-/
import Canon.Lemmas.Kirby.EmbeddedTangle.PushedArc
import Canon.Lemmas.Manifold.SupportedFamilyFibre

/-!
# Isotopies of the flat parts of a Kirby tangle

A part of a Kirby tangle that lies in the plane of the diagram is moved by any isotopy of this
plane.

## Main results

* `Kirby.CubeTangle.exists_isIsotopic_plane`: the moved Kirby tangle.
-/

open Set Function Manifold Filter TangleB
open scoped ContDiff Topology

noncomputable section

namespace Kirby.CubeTangle

variable {X Y : Finset ℝ}

/-- **Isotopies of the plane.**  In the slab `B` over the part `P` of the plane of the diagram the
Kirby tangle `K` is the set `S` of this plane.  Then an isotopy of the plane with support in `P`
carries it to a Kirby tangle. -/
theorem exists_isIsotopic_plane (K : CubeTangle X Y) {θ : ℝ → ℝ × ℝ → ℝ × ℝ} {P S : Set (ℝ × ℝ)}
    {s : ℝ} (hs : 0 < s) (hθ : IsSupportedFamily P θ) {B : Set (ℝ × ℝ × ℝ)}
    (hB : B = {q | (q.1, q.2.2) ∈ P ∧ |q.2.1| < s}) (hBo : B ⊆ openBox 1 1)
    (hBd : ∀ Δ ∈ K.disks, Disjoint Δ B)
    (hKB : K.undotted ∩ B = {q ∈ B | q.2.1 = 0 ∧ (q.1, q.2.2) ∈ S}) :
    ∃ K' : CubeTangle X Y, K.IsIsotopic K' ∧ K'.disks = K.disks ∧
      K'.undotted = K.undotted \ B ∪ {q ∈ B | q.2.1 = 0 ∧ (q.1, q.2.2) ∈ θ 1 '' S} := by
  obtain ⟨β, hβ, -, hβ1, C, hC, hCV, hβ0⟩ := exists_contDiff_eq_one_near
    (isCompact_singleton (x := (0 : ℝ))) (isOpen_Ioo (a := -s) (b := s))
    (singleton_subset_iff.2 ⟨neg_lt_zero.2 hs, hs⟩)
  let e : (ℝ × ℝ × ℝ) ≃L[ℝ] ℝ × ℝ × ℝ := (ContinuousLinearEquiv.prodAssoc ℝ ℝ ℝ ℝ).symm.trans
    (((ContinuousLinearEquiv.prodComm ℝ ℝ ℝ).prodCongr (.refl ℝ ℝ)).trans (.prodAssoc ℝ ℝ ℝ ℝ))
  have hΘ := isSupportedFamily_conj e (hθ.fibre_snd hβ hC hCV hβ0)
  have hBe : e '' (Ioo (-s) s ×ˢ P) = B := by
    rw [hB]
    ext q
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv.2, abs_lt.2 hv.1⟩
    · rintro ⟨h1, h2⟩
      exact ⟨(q.2.1, q.1, q.2.2), ⟨abs_lt.1 h2, h1⟩, rfl⟩
  rw [hBe] at hΘ
  set Θ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun t x =>
    e ((e.symm x).1, θ (t * β (e.symm x).1) (e.symm x).2) with hΘe
  have hΘ0 : ∀ q : ℝ × ℝ × ℝ, Θ 1 q =
      ((θ (β q.2.1) (q.1, q.2.2)).1, q.2.1, (θ (β q.2.1) (q.1, q.2.2)).2) := fun q => by
    simp only [hΘe, one_mul]
    rfl
  have hβ1' : ∀ᶠ y in 𝓝 (0 : ℝ), β y = 1 := by rwa [nhdsSet_singleton] at hβ1
  have hΘ1 : ∀ q : ℝ × ℝ × ℝ, q.2.1 = 0 →
      Θ 1 q = ((θ 1 (q.1, q.2.2)).1, 0, (θ 1 (q.1, q.2.2)).2) := fun q hq => by
    rw [hΘ0, hq, hβ1'.self_of_nhds]
  obtain ⟨K', hK, hu, hd⟩ := K.exists_isIsotopic_image (hΘ.mono hBo) fun q hq => by
    suffices h : fderiv ℝ (Θ 1) q (0, 1, 0) = (0, 1, 0) by
      refine ⟨_, mem_halfPlanes_of_isBlackboard K.toKirbyTangle.isBlackboard hq, Prod.ext rfl ?_⟩
      change fderiv ℝ (Θ 1) q _ = _
      rw [show ((0 : ℝ), (-1 : ℝ), (0 : ℝ)) = -(0, 1, 0) by simp, map_neg, h]
    by_cases hqB : q ∈ B
    · have hq0 : q.2.1 = 0 := (hKB.subset ⟨hq, hqB⟩).2.1
      have h1 : ∀ u v : ℝ, HasDerivAt (fun y : ℝ => (u, y, v)) ((0, 1, 0) : ℝ × ℝ × ℝ) 0 :=
        fun u v => (hasDerivAt_const (0 : ℝ) u).prodMk
          ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) v))
      have h2 : HasFDerivAt (Θ 1) (fderiv ℝ (Θ 1) q) (q.1, 0, q.2.2) := by
        rw [← hq0]
        exact ((hΘ.contDiff 1).differentiable (by simp) q).hasFDerivAt
      refine (h2.comp_hasDerivAt 0 (h1 q.1 q.2.2)).unique
        ((h1 (θ 1 (q.1, q.2.2)).1 (θ 1 (q.1, q.2.2)).2).congr_of_eventuallyEq ?_)
      filter_upwards [hβ1'] with y hy
      rw [comp_apply, hΘ0, hy]
    · have h : Θ 1 =ᶠ[𝓝 q] id := hΘ.eventually_eq 1 hqB
      rw [h.fderiv_eq, fderiv_id]
      rfl
  refine ⟨K', hK, ?_, ?_⟩
  · rw [hd]
    refine (image_congr fun Δ hΔ => ?_).trans (image_id' _)
    exact (image_congr fun q hq => hΘ.eq_of_notMem 1 (disjoint_left.1 (hBd Δ hΔ) hq)).trans
      (image_id' _)
  · rw [hu, ← sdiff_union_inter K.undotted B, image_union, sdiff_union_inter, hKB]
    refine congrArg₂ _ ((image_congr fun q hq => hΘ.eq_of_notMem 1 hq.2).trans (image_id' _)) ?_
    ext q
    constructor
    · rintro ⟨v, ⟨hv, h0, hS⟩, rfl⟩
      refine ⟨(hΘ.mem_iff 1 v).2 hv, ?_⟩
      rw [hΘ1 v h0]
      exact ⟨rfl, _, hS, rfl⟩
    · rintro ⟨hq, h0, v, hv, hvq⟩
      have h1 : Θ 1 (v.1, 0, v.2) = q := by
        rw [hΘ1 _ rfl, Prod.mk.eta, hvq, ← h0]
      exact ⟨(v.1, 0, v.2), ⟨(hΘ.mem_iff 1 _).1 (h1 ▸ hq), rfl, hv⟩, h1⟩

end Kirby.CubeTangle

end
