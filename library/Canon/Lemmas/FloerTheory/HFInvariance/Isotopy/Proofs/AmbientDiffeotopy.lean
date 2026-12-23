/-
Lemmas only: diffeotopies of the surface of a stage extended to the manifold.
-/
import Canon.Lemmas.FloerAnalysis.LINK.Moves.Proofs.SurfaceFlow
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.Stages
import Canon.Lemmas.Manifold.ImplantOn

/-!
# Diffeotopies of the surface extended to the manifold

A diffeotopy of the surface of a stage at a side from the identity extends to one of the manifold
that keeps the side: in a collar over the surface it is slowed down to the identity with the
height.

## Main results

* `FloerTheory.exists_ambientDiffeotopy`: the extension.
-/

open Set Function Filter Topology FloerAnalysis FloerAnalysis.MOV
open scoped Manifold ContDiff

noncomputable section

namespace FloerTheory

variable {M : Canon.ClosedOrientedManifold 3} {A : Stage M}

/-- **The extension of a diffeotopy of the surface** to the manifold. -/
theorem exists_ambientDiffeotopy (hside : IsSide A.side)
    {Φ : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
      fun p : ℝ × A.diagram.Surface => (Φ p.1).symm p.2)
    (h0 : ∀ x, Φ 0 x = x) :
    ∃ F : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ (fun p : ℝ × M.carrier => F p.1 p.2) ∧
      (∀ q, F 0 q = q) ∧ (∀ t, F t '' A.side = A.side) ∧
      ∀ t x, F t (A.map x) = A.map (Φ t x) := by
  rcases isEmpty_or_nonempty A.diagram.Surface with hS | hS
  · exact ⟨fun _ => Diffeomorph.refl (𝓡 3) M.carrier ∞, contMDiff_snd, fun _ => rfl,
      fun _ => image_id _, fun _ x => hS.elim x⟩
  obtain ⟨C, hC, hCi, hC0, hCU⟩ := Link.exists_collar_of_embedding hside A.placed.isEmbedding
    A.placed.contMDiff A.placed.injective_mfderiv A.placed.range_eq
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  -- the slowed family in the collar and its implant
  let G : (ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface) → ℝ →
      A.diagram.Surface × ℝ → A.diagram.Surface × ℝ :=
    fun T t z => (T (t * χ z.2) z.1, z.2)
  let H : (ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface) → ℝ →
      M.carrier → M.carrier :=
    fun T t => Manifold.implantOn C univ (G T t)
  have happ : ∀ T t z, H T t (C z) = C (G T t z) := fun T t z =>
    Manifold.implantOn_apply hCi.injOn _ (mem_univ z)
  have hoff : ∀ T t {y}, y ∉ range C → H T t y = y := fun T t y hy =>
    Manifold.implantOn_of_notMem _ (by rwa [image_univ])
  have hsm : ∀ {T : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface},
      ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ) ∞
        (fun p : ℝ × A.diagram.Surface => T p.1 p.2) → (∀ x, T 0 x = x) →
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M.carrier => H T p.1 p.2 := by
    intro T hT hT0
    have : CompactSpace A.diagram.Surface :=
      (⟨A.placed.isEmbedding, A.placed.range_eq ▸ isClosed_frontier⟩ :
        IsClosedEmbedding A.map).compactSpace
    have hcl : IsClosed (C '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
      ((isCompact_univ.prod isCompact_Icc).image hC.contMDiff.continuous).isClosed
    rintro ⟨t, y⟩
    by_cases hy : y ∈ range C
    · obtain ⟨z, rfl⟩ := hy
      have hi : ContMDiffAt (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞ (invFunOn C univ) (C z) :=
        (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hCi.injOn (mem_univ z)
          (hC z)).contMDiffAt
      have hG : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ)) ∞
          fun q : ℝ × (A.diagram.Surface × ℝ) => G T q.1 q.2 :=
        (hT.comp ((((contDiff_fst.mul (χ.contDiff.comp contDiff_snd)).contMDiff :
            ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun r : ℝ × ℝ => r.1 * χ r.2).comp
          (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).prodMk
            (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
      refine ((hC.contMDiff.comp hG).contMDiffAt.comp (t, C z)
        (contMDiffAt_fst.prodMk (hi.comp (t, C z) contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [(hC.isOpenMap.isOpen_range.preimage continuous_snd).mem_nhds
        (show ((t, C z) : ℝ × M.carrier).2 ∈ range C from mem_range_self z)] with p hp
      obtain ⟨z', hz'⟩ : p.2 ∈ range C := hp
      show H T p.1 p.2 = C (G T p.1 (invFunOn C univ p.2))
      rw [← hz', happ, hCi.injOn.leftInvOn_invFunOn (mem_univ z')]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        (show ((t, y) : ℝ × M.carrier).2 ∈ (C '' (univ ×ˢ Icc (-2 : ℝ) 2))ᶜ from
          fun h => hy (image_subset_range _ _ h))] with p hp
      by_cases hpr : p.2 ∈ range C
      · obtain ⟨z, hz⟩ := hpr
        have h2 : χ z.2 = 0 := χ.zero_of_le_dist <| le_of_not_ge fun h => hp
          ⟨z, ⟨mem_univ _, abs_le.1 (by simpa [Real.dist_eq] using h)⟩, hz⟩
        show H T p.1 p.2 = p.2
        rw [← hz, happ]
        simp [G, h2, hT0]
      · exact hoff T _ hpr
  have h0' : ∀ x, (Φ 0).symm x = x := fun x =>
    (Φ 0).toEquiv.symm_apply_eq.2 (h0 x).symm
  have hback : ∀ (T T' : ℝ → A.diagram.Surface ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ A.diagram.Surface),
      (∀ t x, T' t (T t x) = x) → ∀ t y, H T' t (H T t y) = y := fun T T' hi t y => by
    by_cases hy : y ∈ range C
    · obtain ⟨z, rfl⟩ := hy
      rw [happ, happ]
      simp [G, hi]
    · rw [hoff T t hy, hoff T' t hy]
  let F : ℝ → M.carrier ≃ₘ⟮𝓡 3, 𝓡 3⟯ M.carrier := fun t =>
    { toFun := H Φ t
      invFun := H (fun t => (Φ t).symm) t
      left_inv := hback Φ (fun t => (Φ t).symm) (fun t x => (Φ t).symm_apply_apply x) t
      right_inv := hback (fun t => (Φ t).symm) Φ (fun t x => (Φ t).apply_symm_apply x) t
      contMDiff_toFun := (hsm hΦ h0).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun :=
        (hsm (T := fun t => (Φ t).symm) hΦ' h0').comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨F, hsm hΦ h0, fun q => ?_, fun t => ?_, fun t x => ?_⟩
  · show H Φ 0 q = q
    by_cases hq : q ∈ range C
    · obtain ⟨z, rfl⟩ := hq
      rw [happ]
      simp [G, h0]
    · exact hoff Φ 0 hq
  · have hiff : ∀ y, F t y ∈ A.side ↔ y ∈ A.side := fun y => by
      show H Φ t y ∈ A.side ↔ _
      by_cases hy : y ∈ range C
      · obtain ⟨z, rfl⟩ := hy
        rw [happ]
        exact (hCU _ _).trans (hCU _ _).symm
      · rw [hoff Φ t hy]
    refine Subset.antisymm (image_subset_iff.2 fun y hy => (hiff y).2 hy) fun y hy => ?_
    obtain ⟨y', rfl⟩ := (F t).surjective y
    exact mem_image_of_mem _ ((hiff y').1 hy)
  · show H Φ t (A.map x) = A.map (Φ t x)
    have h1 : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
    rw [← hC0 x, happ, ← hC0 (Φ t x)]
    simp [G, h1]

end FloerTheory

end
