/-
Two product maps of the two sides of a cut make a diffeomorphism.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Kirby.Rigidity.Defs

/-!
# Gluing product maps

A product map of the lower sides of two cuts and one of the upper sides, which are the lower sides
for the reversed flows, fit together to a diffeomorphism when they agree on the level: near the
level both commute with the flows.

## Main results

* `HandleCalculus.exists_diffeomorph_of_products`: the diffeomorphism.
-/

noncomputable section

open Set Filter Function Canon HandleCalculus.Cerf
open scoped Manifold ContDiff Topology

namespace HandleCalculus

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M'] [IsManifold (𝓡 4) ∞ M']
  {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {b : M → ℝ}
  {φ' : ℝ → M' → M'} {b' : M' → ℝ}
  {F H : M → M'}

omit [IsManifold (𝓡 4) ∞ M'] in
/-- Two product maps of the two sides which agree on the level agree near it, where both commute
with the flows. -/
theorem IsProductMap.eventuallyEq_of_eq (hφ : IsFlowOf φ X) (hb : IsFlowCut X b)
    (hF : IsProductMap φ b φ' b' F)
    (hH : IsProductMap (fun t => φ (-t)) (fun x => -b x) (fun t => φ' (-t)) (fun x => -b' x) H)
    (heq : ∀ x, b x = 0 → H x = F x) {x : M} (hx : b x = 0) : H =ᶠ[𝓝 x] F := by
  obtain ⟨ε, hε, hflow⟩ := hF.exists_flow
  obtain ⟨η, hη, hflow'⟩ := hH.exists_flow
  have hx0 : φ 0 x = x := hφ.map_zero x
  have hct : IsFlowCut.crossTime φ b x = 0 :=
    hb.crossTime_eq hφ (t := 0) (by rw [neg_zero, hx0, hx])
  obtain ⟨hmem, hsm⟩ := hb.contMDiffAt_crossTime hφ (x := x) ⟨0, by rw [hx0, hx]⟩
  filter_upwards [hmem, hsm.continuousAt.tendsto.eventually
    (eventually_abs_sub_lt _ (lt_min hε hη))] with y hy hsmall
  rw [hct, sub_zero, lt_min_iff] at hsmall
  set t := IsFlowCut.crossTime φ b y
  have hz : b (crossPoint φ b y) = 0 := apply_crossPoint hy
  have hyz : φ t (crossPoint φ b y) = y := hφ.apply_neg t y
  have e₁ := hflow _ t hz hsmall.1
  have e₂ := hflow' _ (-t) (show -b (crossPoint φ b y) = 0 by rw [hz, neg_zero])
    (by rw [abs_neg]; exact hsmall.2)
  simp only [neg_neg, hyz] at e₁ e₂
  rw [e₂, e₁, heq _ hz]

omit [IsManifold (𝓡 4) ∞ M'] in
/-- **Two product maps of the two sides of a cut make a diffeomorphism.** -/
theorem exists_diffeomorph_of_products (hφ : IsFlowOf φ X) (hb : IsFlowCut X b)
    (hF : IsProductMap φ b φ' b' F)
    (hH : IsProductMap (fun t => φ (-t)) (fun x => -b x) (fun t => φ' (-t)) (fun x => -b' x) H)
    (heq : ∀ x, b x = 0 → H x = F x) :
    ∃ G : M ≃ₘ⟮𝓡 4, 𝓡 4⟯ M', ∀ x, b x ≤ 0 → G x = F x := by
  classical
  set G : M → M' := fun x => if b x ≤ 0 then F x else H x
  have hlow : ∀ x, b x ≤ 0 → G x = F x := fun x hx => if_pos hx
  have hhigh : ∀ x, 0 ≤ b x → G x = H x := fun x hx => by
    by_cases h : b x ≤ 0
    · exact (if_pos h).trans (heq x (le_antisymm h hx)).symm
    · exact if_neg h
  have hcont : Continuous b := hb.contMDiff.continuous
  have hG : IsLocalDiffeomorph (𝓡 4) (𝓡 4) ∞ G := fun x => by
    rcases lt_trichotomy (b x) 0 with h | h | h
    · refine (hF.isLocalDiffeomorphAt x h.le).congr_of_eventuallyEq ?_
      filter_upwards [(hcont.tendsto x).eventually (eventually_le_nhds h)] with y hy
        using hlow y hy
    · refine (hF.isLocalDiffeomorphAt x h.le).congr_of_eventuallyEq ?_
      filter_upwards [hF.eventuallyEq_of_eq hφ hb hH heq h] with y hy
      by_cases hy0 : b y ≤ 0
      · exact hlow y hy0
      · exact (hhigh y (le_of_not_ge hy0)).trans hy
    · refine (hH.isLocalDiffeomorphAt x (neg_nonpos.2 h.le)).congr_of_eventuallyEq ?_
      filter_upwards [(hcont.tendsto x).eventually (eventually_ge_nhds h)] with y hy
        using hhigh y hy
  have hsign : ∀ x, (b x ≤ 0 → b' (G x) ≤ 0) ∧ (0 ≤ b x → 0 ≤ b' (G x)) := fun x =>
    ⟨fun h => by rw [hlow x h]; exact hF.image_lower.subset (mem_image_of_mem F h),
      fun h => by
        rw [hhigh x h]
        exact neg_nonpos.1 (hH.image_lower.subset
          (mem_image_of_mem H (show -b x ≤ 0 from neg_nonpos.2 h)))⟩
  have hcross : ∀ x y, b x ≤ 0 → 0 ≤ b y → G x = G y → x = y := fun x y hx hy e => by
    have h0 : b' (G x) = 0 := le_antisymm ((hsign x).1 hx) (e ▸ (hsign y).2 hy)
    obtain ⟨z, hz, hzG⟩ := hF.image_level.symm.subset h0
    have hxz : z = x := hF.injOn hz.le hx (hzG.trans (hlow x hx))
    refine hH.injOn (show -b x ≤ 0 from ?_) (show -b y ≤ 0 from neg_nonpos.2 hy) ?_
    · rw [← hxz, show b z = 0 from hz, neg_zero]
    · rw [← hhigh x (hxz ▸ hz.ge), ← hhigh y hy, e]
  have hbij : Bijective G := by
    refine ⟨fun x y e => ?_, fun z => ?_⟩
    · rcases le_total (b x) 0 with hx | hx <;> rcases le_total (b y) 0 with hy | hy
      · exact hF.injOn hx hy (by rw [← hlow x hx, ← hlow y hy, e])
      · exact hcross x y hx hy e
      · exact (hcross y x hy hx e.symm).symm
      · exact hH.injOn (show -b x ≤ 0 from neg_nonpos.2 hx) (show -b y ≤ 0 from neg_nonpos.2 hy)
          (by rw [← hhigh x hx, ← hhigh y hy, e])
    · rcases le_total (b' z) 0 with hz | hz
      · obtain ⟨x, hx, hxz⟩ := hF.image_lower.symm.subset hz
        exact ⟨x, (hlow x hx).trans hxz⟩
      · obtain ⟨x, hx, hxz⟩ := hH.image_lower.symm.subset (show -b' z ≤ 0 from neg_nonpos.2 hz)
        exact ⟨x, (hhigh x (neg_nonpos.1 hx)).trans hxz⟩
  exact ⟨hG.diffeomorphOfBijective hbij, fun x hx => hlow x hx⟩

end HandleCalculus

end
