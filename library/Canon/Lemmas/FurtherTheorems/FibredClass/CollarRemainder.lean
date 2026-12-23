/-
Homeomorphisms with support in the boundary collars of a compact surface.
-/
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Surface.CircleBlowUp
import Canon.Lemmas.Surface.EndIsotopy

/-!
# Homeomorphisms with support in boundary collars

A closed surface less finitely many points is completed by circles at the points.  A diffeomorphism
of the open surface which is the identity near the points and off discs about them extends to the
completion, and there it is isotopic to the identity: read in each disc it has support in a
punctured disc, and the circles may turn.

## Main results

* `Surface.exists_planeMap`: the diffeomorphism read in the discs.
* `Surface.IsCircleCompletion.isotopicThrough_one_of_support`: the isotopy.
-/

noncomputable section

open Set Filter Function Metric Topology TopologicalSpace Jordan
open scoped Manifold ContDiff NNReal

namespace Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {κ : Type*} [TopologicalSpace κ] [DiscreteTopology κ] {Λ : κ × ℂ → M} {U : Opens M}

/-- A map of a surface less the centres of disjoint planes, which is the identity near the centres
and far off, read in the planes. -/
theorem exists_planeMap (hΛ : IsOpenEmbedding Λ)
    (hΛs : ∀ k z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => Λ (k, z)) z)
    (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x) {r : U ≃ₜ U} (hr : ContMDiff (𝓡 2) (𝓡 2) ∞ r)
    {δ R : ℝ} (hδ : 0 < δ) (hrδ : ∀ (w : U) k z, ‖z‖ ≤ δ → Λ (k, z) = w → r w = w)
    (hrR : ∀ w : U, (∀ k z, ‖z‖ < R → Λ (k, z) ≠ w) → r w = w) :
    ∃ ρ : κ → ℂ → ℂ, (∀ k, ContDiff ℝ ∞ (ρ k)) ∧ (∀ k z, ‖z‖ ≤ δ → ρ k z = z) ∧
      (∀ k z, R ≤ ‖z‖ → ρ k z = z) ∧ ∀ k z (w : U), Λ (k, z) = w → Λ (k, ρ k z) = r w := by
  classical
  let w : κ × {z : ℂ // z ≠ 0} → U := fun p => ⟨Λ (p.1, p.2), (hU _).2 fun k h =>
    p.2.2 (Prod.ext_iff.1 (hΛ.injective h)).2.symm⟩
  have hwc : Continuous w := (hΛ.continuous.comp (by fun_prop)).subtype_mk _
  have hex : ∀ p, ∃ q, Λ q = r (w p) := fun p => by
    by_contra! h
    have h1 : r (w p) = w p := r.injective (hrR (r (w p)) fun k z _ => h (k, z))
    exact h (p.1, p.2) (congrArg Subtype.val h1).symm
  choose g hg using hex
  have hgc : Continuous g := hΛ.isInducing.continuous_iff.2
    ((continuous_subtype_val.comp (r.continuous.comp hwc)).congr fun p => (hg p).symm)
  have hfix : ∀ p, r (w p) = w p → g p = (p.1, (p.2 : ℂ)) := fun p h =>
    hΛ.injective ((hg p).trans (congrArg Subtype.val h))
  have : ConnectedSpace {z : ℂ // z ≠ 0} := isConnected_iff_connectedSpace.1
    (isConnected_compl_singleton_of_one_lt_rank (by simp) 0)
  have hg1 : ∀ k z, (g (k, z)).1 = k := fun k z => by
    let z₀ : {z : ℂ // z ≠ 0} := ⟨(δ / 2 : ℝ), Complex.ofReal_ne_zero.2 (by positivity)⟩
    have h0 : g (k, z₀) = (k, (z₀ : ℂ)) := hfix (k, z₀) (hrδ _ k z₀ (by
      show ‖((δ / 2 : ℝ) : ℂ)‖ ≤ δ
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      linarith) rfl)
    refine (PreconnectedSpace.constant inferInstance (f := fun z => (g (k, z)).1)
      (continuous_fst.comp (hgc.comp (by fun_prop))) (x := z) (y := z₀)).trans ?_
    rw [h0]
  let ρ : κ → ℂ → ℂ := fun k z => if h : z ≠ 0 then (g (k, ⟨z, h⟩)).2 else 0
  have hρ : ∀ k z (h : z ≠ 0), ρ k z = (g (k, ⟨z, h⟩)).2 := fun k z h => dif_pos h
  have hρr : ∀ k z (v : U), Λ (k, z) = v → Λ (k, ρ k z) = r v := fun k z v h => by
    have hz : z ≠ 0 := fun h0 => (hU v).1 v.2 k (by rw [← h0, h])
    have h1 : w (k, ⟨z, hz⟩) = v := Subtype.ext h
    rw [hρ k z hz, ← h1, ← hg]
    exact congrArg Λ (Prod.ext (hg1 _ _).symm rfl)
  have hρδ : ∀ k z, ‖z‖ ≤ δ → ρ k z = z := fun k z hz => by
    by_cases h : z = 0
    · exact (dif_neg (not_not.2 h)).trans h.symm
    · rw [hρ k z h, hfix _ (hrδ _ k z hz rfl)]
  refine ⟨ρ, fun k => contDiff_iff_contDiffAt.2 fun z => ?_, hρδ, fun k z hz => ?_, hρr⟩
  · by_cases hz : z = 0
    · refine contDiffAt_id.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_ball.mem_nhds (show z ∈ ball (0 : ℂ) δ by simpa [hz] using hδ)]
        with y hy
      exact hρδ k y (mem_ball_zero_iff.1 hy).le
    · let z' : {z : ℂ // z ≠ 0} := ⟨z, hz⟩
      have hρc : ContinuousAt (ρ k) z := by
        refine (IsOpenEmbedding.continuousAt_iff
          (isOpen_ne (x := (0 : ℂ))).isOpenEmbedding_subtypeVal (x := z')).1 ?_
        refine (continuous_snd.comp (hgc.comp (by fun_prop : Continuous fun y => (k, y)))
          |>.congr fun y => (hρ k y y.2).symm).continuousAt
      refine contMDiffAt_iff_contDiffAt.1
        (((hΛs k (ρ k z)).contMDiffAt_comp_iff_left (I := 𝓘(ℝ, ℂ)) hρc).1 ?_)
      have hv := Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 2) (n := ∞) U (w (k, z'))
      have h1 : ContMDiffAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun y => hv.localInverse (Λ (k, y))) z :=
        ContMDiffAt.comp z (g := hv.localInverse) hv.localInverse_contMDiffAt
          (hΛs k z).contMDiffAt
      refine (contMDiff_subtype_val.contMDiffAt.comp z (hr.contMDiffAt.comp z h1)
        ).congr_of_eventuallyEq ?_
      filter_upwards [(hΛs k z).contMDiffAt.continuousAt.eventually
        hv.localInverse_eventuallyEq_right] with y hy
      exact hρr k y _ hy.symm
  · by_cases h : z = 0
    · exact (dif_neg (not_not.2 h)).trans h.symm
    · rw [hρ k z h, hfix _ (hrR _ fun k' z' hz' h' => ?_)]
      have h1 : z' = z := (Prod.ext_iff.1 (hΛ.injective h')).2
      exact absurd hz (not_le.2 (h1 ▸ hz'))

/-- **Homeomorphisms with support in boundary collars.**  Let `U` be a surface `M` less the centres
of disjoint planes, completed by circles at the centres.  A homeomorphism of the completion which on
`U` is a diffeomorphism with support between small and large discs about the centres, and is the
identity on the circles, is isotopic to the identity. -/
theorem IsCircleCompletion.isotopicThrough_one_of_support [Finite κ] {F : Type*}
    [TopologicalSpace F] [CompactSpace F] [T2Space F] {j : U → F} {c : κ × Circle × ℝ≥0 → F}
    (hF : IsCircleCompletion j c) (hΛ : IsOpenEmbedding Λ)
    (hΛs : ∀ k z, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ (fun z => Λ (k, z)) z)
    (hU : ∀ x, x ∈ U ↔ ∀ k, Λ (k, 0) ≠ x)
    (hc : ∀ (w : U) k u y, Λ (k, rimPoint (u, y)) = w → c (k, u, y) = j w) {r : U ≃ₜ U}
    (hr : ContMDiff (𝓡 2) (𝓡 2) ∞ r) (hr' : ContMDiff (𝓡 2) (𝓡 2) ∞ r.symm) {δ R : ℝ} (hδ : 0 < δ)
    (hrδ : ∀ (w : U) k z, ‖z‖ ≤ δ → Λ (k, z) = w → r w = w)
    (hrR : ∀ w : U, (∀ k z, ‖z‖ < R → Λ (k, z) ≠ w) → r w = w) {a : F ≃ₜ F}
    (ha : ∀ w, a (j w) = j (r w)) (ha' : ∀ x ∉ range j, a x = x) :
    Homeomorph.IsotopicThrough ⊤ a 1 := by
  have hR : 0 < max R 1 := lt_max_of_lt_right one_pos
  have hrR' : ∀ w : U, (∀ k z, ‖z‖ < max R 1 → Λ (k, z) ≠ w) → r w = w := fun w h =>
    hrR w fun k z hz => h k z (lt_max_of_lt_left hz)
  obtain ⟨ρ, hρ, hρδ, hρR, hρr⟩ := exists_planeMap hΛ hΛs hU hr hδ hrδ hrR'
  obtain ⟨ρ', hρ', hρδ', -, hρr'⟩ := exists_planeMap hΛ hΛs hU hr' hδ
    (fun w k z hz h => by rw [r.symm_apply_eq, hrδ w k z hz h])
    fun w h => by rw [r.symm_apply_eq, hrR' w h]
  have hUz : ∀ k z, z ≠ 0 → Λ (k, z) ∈ U := fun k z hz => (hU _).2 fun k' h =>
    hz (Prod.ext_iff.1 (hΛ.injective h)).2.symm
  -- the two maps are inverse to each other
  have hinv : ∀ (f : U ≃ₜ U) (σ σ' : κ → ℂ → ℂ), (∀ k, σ k 0 = 0) → (∀ k, σ' k 0 = 0) →
      (∀ k z (w : U), Λ (k, z) = w → Λ (k, σ k z) = f w) →
      (∀ k z (w : U), Λ (k, z) = w → Λ (k, σ' k z) = f.symm w) → ∀ k z, σ' k (σ k z) = z := by
    intro f σ σ' h0 h0' h h' k z
    rcases eq_or_ne z 0 with rfl | hz
    · rw [h0, h0']
    · have h1 := h' k _ _ (h k z ⟨_, hUz k z hz⟩ rfl)
      rw [f.symm_apply_apply] at h1
      exact (Prod.ext_iff.1 (hΛ.injective h1)).2
  have hz0 : ‖(0 : ℂ)‖ ≤ δ := by simpa using hδ.le
  have hl := hinv r ρ ρ' (fun k => hρδ k 0 hz0) (fun k => hρδ' k 0 hz0) hρr hρr'
  have hl' := hinv r.symm ρ' ρ (fun k => hρδ' k 0 hz0) (fun k => hρδ k 0 hz0) hρr' hρr
  have hi : ∀ k z, Injective (fderiv ℝ (ρ k) z) := fun k z => by
    have h1 := (((hρ' k).differentiable (by simp)) (ρ k z)).hasFDerivAt.comp z
      (((hρ k).differentiable (by simp)) z).hasFDerivAt
    have h2 : ρ' k ∘ ρ k = id := funext (hl k)
    rw [h2] at h1
    refine LeftInverse.injective (g := fderiv ℝ (ρ' k) (ρ k z)) fun v => ?_
    exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id z)) v
  choose B hBc hBb hBs hB0 hB0' hB1 using fun k => exists_annulus_isotopy (hρ k)
    (bijective_iff_has_inverse.2 ⟨ρ' k, hl k, hl' k⟩) (hi k)
    (eventually_of_mem (closedBall_mem_nhds 0 hδ) fun z hz =>
      hρδ k z (mem_closedBall_zero_iff.1 hz)) hR (hρR k)
  -- the isotopy of the completion
  let g : unitInterval → κ × Circle × ℝ≥0 → κ × Circle × ℝ≥0 := fun t p => (p.1, B p.1 t p.2)
  let S : Set (κ × Circle × ℝ≥0) := univ ×ˢ univ ×ˢ Icc 0 (3 * max R 1).toNNReal
  have hG : Continuous fun p : unitInterval × F => extendThrough c (g p.1) p.2 := by
    refine continuous_extendThrough hF.collar ?_
      (isCompact_univ.prod (isCompact_univ.prod isCompact_Icc) : IsCompact S) fun t p hp => ?_
    · have h1 : Continuous fun p : κ × unitInterval × Circle × ℝ≥0 => B p.1 p.2.1 p.2.2 :=
        continuous_prod_of_discrete_left.2 fun k => hBc k
      exact (by fun_prop : Continuous fun p : unitInterval × κ × Circle × ℝ≥0 => p.2.1).prodMk
        (h1.comp (f := fun p : unitInterval × κ × Circle × ℝ≥0 => (p.2.1, p.1, p.2.2))
          (by fun_prop))
    · refine Prod.ext rfl (hBs _ _ _ (not_lt.1 fun h => hp ⟨trivial, trivial, bot_le, ?_⟩))
      exact NNReal.le_toNNReal_of_coe_le h.le
  have hGb : ∀ t, Bijective (extendThrough c (g t)) := fun t => by
    let e : ∀ k, Circle × ℝ≥0 ≃ Circle × ℝ≥0 := fun k => .ofBijective _ (hBb k t)
    have hcancel : ∀ f f' : κ × Circle × ℝ≥0 → κ × Circle × ℝ≥0, (∀ p, f' (f p) = p) →
        LeftInverse (extendThrough c f') (extendThrough c f) := fun f f' h x => by
      by_cases hx : x ∈ range c
      · obtain ⟨p, rfl⟩ := hx
        rw [extendThrough_apply hF.collar.injective, extendThrough_apply hF.collar.injective, h]
      · rw [extendThrough_of_notMem f hx, extendThrough_of_notMem f' hx]
    exact bijective_iff_has_inverse.2 ⟨extendThrough c fun p => (p.1, (e p.1).symm p.2),
      hcancel _ _ fun p => Prod.ext rfl ((e p.1).symm_apply_apply p.2),
      hcancel _ _ fun p => Prod.ext rfl ((e p.1).apply_symm_apply p.2)⟩
  have h1 : ∀ x, extendThrough c (g 1) x = x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨p, rfl⟩ := hx
      rw [extendThrough_apply hF.collar.injective]
      exact congrArg c (Prod.ext rfl (hB1 _ _))
    · exact extendThrough_of_notMem _ hx
  have h0 : ∀ x, extendThrough c (g 0) x = a x := fun x => by
    by_cases hx : x ∈ range c
    · obtain ⟨⟨k, u, y⟩, rfl⟩ := hx
      rw [extendThrough_apply hF.collar.injective]
      rcases eq_or_ne y 0 with rfl | hy
      · rw [ha' _ fun h => hF.apply_mem_range_iff.1 h rfl]
        exact congrArg c (Prod.ext rfl (hB0' k u))
      · have hz : rimPoint (u, y) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_rimPoint]
          exact NNReal.coe_ne_zero.2 hy
        let w : U := ⟨_, hUz k _ hz⟩
        rw [hc w k u y rfl, ha]
        refine hc (r w) k _ _ ?_
        show Λ (k, rimPoint (B k 0 (u, y))) = _
        rw [hB0, hρr k _ w rfl]
    · rw [extendThrough_of_notMem _ hx]
      obtain ⟨w, rfl⟩ := (hF.mem_range_iff x).2 fun k u h => hx ⟨_, h⟩
      rw [ha, hrR w fun k z _ h => hx ?_]
      have hz : z ≠ 0 := fun hz => (hU w).1 w.2 k (by rw [← h, hz])
      exact ⟨_, hc w k (dir z) ‖z‖₊ (by rw [rimPoint_dir hz, h])⟩
  refine Homeomorph.isotopicThrough_iff.2 ⟨⟨_, hG⟩, h0, h1, fun t => ?_⟩
  have ht : Continuous (extendThrough c (g t)) := hG.comp (by fun_prop : Continuous fun x => (t, x))
  exact ⟨ht.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ (hGb t)), Subgroup.mem_top _,
    fun x => rfl⟩

end Surface
