/-
Diffeotopies of a surface extended over a collar.
-/
import Canon.Lemmas.Manifold.ImplantOn
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Geometry.Manifold.ContMDiff.Constructions

/-!
# Diffeotopies extended over a collar

A diffeotopy of a compact manifold which starts at the identity extends to a manifold in which it
has a collar: with growing height it is slowed down to the identity. The extension moves a point of
the collar only if the diffeotopy moves the point below it.

## Main results

* `exists_collarDiffeotopy`: the extension.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

namespace FurtherProofs.KuperbergFramed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [CompactSpace S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [T2Space M]

/-- **The extension of a diffeotopy over a collar.** -/
theorem exists_collarDiffeotopy {C : S × ℝ → M}
    (hC : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J ∞ C) (hCi : Injective C)
    {Φ : ℝ → S ≃ₘ^∞⟮I, I⟯ S}
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => Φ p.1 p.2)
    (hΦ' : ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ fun p : ℝ × S => (Φ p.1).symm p.2)
    (h0 : ∀ x, Φ 0 x = x) :
    ∃ F : ℝ → M ≃ₘ^∞⟮J, J⟯ M,
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ (fun p : ℝ × M => F p.1 p.2) ∧ (∀ q, F 0 q = q) ∧
      (∀ t x, F t (C (x, 0)) = C (Φ t x, 0)) ∧
      (∀ t x s, ∃ t', F t (C (x, s)) = C (Φ t' x, s)) ∧ ∀ t, ∀ q ∉ range C, F t q = q := by
  rcases isEmpty_or_nonempty S with hS | hS
  · exact ⟨fun _ => Diffeomorph.refl J M ∞, contMDiff_snd, fun _ => rfl, fun _ x => hS.elim x,
      fun _ x => hS.elim x, fun _ _ _ => rfl⟩
  set χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have h1 : χ (0 : ℝ) = 1 := χ.one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  -- the slowed family in the collar and its implant
  let G : (ℝ → S ≃ₘ^∞⟮I, I⟯ S) → ℝ → S × ℝ → S × ℝ := fun T t z => (T (t * χ z.2) z.1, z.2)
  let K : (ℝ → S ≃ₘ^∞⟮I, I⟯ S) → ℝ → M → M := fun T t => Manifold.implantOn C univ (G T t)
  have happ : ∀ T t z, K T t (C z) = C (G T t z) := fun T t z =>
    Manifold.implantOn_apply hCi.injOn _ (mem_univ z)
  have hoff : ∀ T t {y}, y ∉ range C → K T t y = y := fun T t y hy =>
    Manifold.implantOn_of_notMem _ (by rwa [image_univ])
  have hsm : ∀ {T : ℝ → S ≃ₘ^∞⟮I, I⟯ S},
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => T p.1 p.2) → (∀ x, T 0 x = x) →
      ContMDiff (𝓘(ℝ, ℝ).prod J) J ∞ fun p : ℝ × M => K T p.1 p.2 := by
    intro T hT hT0
    have hcl : IsClosed (C '' (univ ×ˢ Icc (-2 : ℝ) 2)) :=
      ((isCompact_univ.prod isCompact_Icc).image hC.contMDiff.continuous).isClosed
    rintro ⟨t, y⟩
    by_cases hy : y ∈ range C
    · obtain ⟨z, rfl⟩ := hy
      have hi : ContMDiffAt J (I.prod 𝓘(ℝ, ℝ)) ∞ (invFunOn C univ) (C z) :=
        (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hCi.injOn (mem_univ z)
          (hC z)).contMDiffAt
      have hG : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          fun q : ℝ × (S × ℝ) => G T q.1 q.2 :=
        (hT.comp ((((contDiff_fst.mul (χ.contDiff.comp contDiff_snd)).contMDiff :
            ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ fun r : ℝ × ℝ => r.1 * χ r.2).comp
          (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).prodMk
            (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
      refine ((hC.contMDiff.comp hG).contMDiffAt.comp (t, C z)
        (contMDiffAt_fst.prodMk (hi.comp (t, C z) contMDiffAt_snd))).congr_of_eventuallyEq ?_
      filter_upwards [(hC.isOpenMap.isOpen_range.preimage continuous_snd).mem_nhds
        (show ((t, C z) : ℝ × M).2 ∈ range C from mem_range_self z)] with p hp
      obtain ⟨z', hz'⟩ : p.2 ∈ range C := hp
      show K T p.1 p.2 = C (G T p.1 (invFunOn C univ p.2))
      rw [← hz', happ, hCi.injOn.leftInvOn_invFunOn (mem_univ z')]
    · refine contMDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds
        (show ((t, y) : ℝ × M).2 ∈ (C '' (univ ×ˢ Icc (-2 : ℝ) 2))ᶜ from
          fun h => hy (image_subset_range _ _ h))] with p hp
      by_cases hpr : p.2 ∈ range C
      · obtain ⟨z, hz⟩ := hpr
        have h2 : χ z.2 = 0 := χ.zero_of_le_dist <| le_of_not_ge fun h => hp
          ⟨z, ⟨mem_univ _, abs_le.1 (by simpa [Real.dist_eq] using h)⟩, hz⟩
        show K T p.1 p.2 = p.2
        rw [← hz, happ]
        simp [G, h2, hT0]
      · exact hoff T _ hpr
  have h0' : ∀ x, (Φ 0).symm x = x := fun x => (Φ 0).toEquiv.symm_apply_eq.2 (h0 x).symm
  have hback : ∀ T T' : ℝ → S ≃ₘ^∞⟮I, I⟯ S, (∀ t x, T' t (T t x) = x) →
      ∀ t y, K T' t (K T t y) = y := fun T T' hi t y => by
    by_cases hy : y ∈ range C
    · obtain ⟨z, rfl⟩ := hy
      rw [happ, happ]
      simp [G, hi]
    · rw [hoff T t hy, hoff T' t hy]
  let F : ℝ → M ≃ₘ^∞⟮J, J⟯ M := fun t =>
    { toFun := K Φ t
      invFun := K (fun t => (Φ t).symm) t
      left_inv := hback Φ (fun t => (Φ t).symm) (fun t x => (Φ t).symm_apply_apply x) t
      right_inv := hback (fun t => (Φ t).symm) Φ (fun t x => (Φ t).apply_symm_apply x) t
      contMDiff_toFun := (hsm hΦ h0).comp (contMDiff_const.prodMk contMDiff_id)
      contMDiff_invFun :=
        (hsm (T := fun t => (Φ t).symm) hΦ' h0').comp (contMDiff_const.prodMk contMDiff_id) }
  refine ⟨F, hsm hΦ h0, fun q => ?_, fun t x => ?_, fun t x s => ⟨_, happ Φ t (x, s)⟩,
    fun t q hq => hoff Φ t hq⟩
  · show K Φ 0 q = q
    by_cases hq : q ∈ range C
    · obtain ⟨z, rfl⟩ := hq
      rw [happ]
      simp [G, h0]
    · exact hoff Φ 0 hq
  · refine (happ Φ t (x, 0)).trans ?_
    simp [G, h1]

end FurtherProofs.KuperbergFramed
