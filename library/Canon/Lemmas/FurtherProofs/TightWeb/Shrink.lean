/-
The part of a web in a ball does not change the spheres that cross the rest.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.ImplantDiffeotopy
import Canon.Lemmas.FurtherProofs.TightWeb.Transport

/-!
# Shrinking a part of a web

If no smooth sphere crosses a web once, then none crosses the part outside a ball once: the part in
the ball can be shrunk and moved away from a given sphere.

## Main definitions

* `FurtherProofs.TightWeb.IsUncrossed`: no smooth sphere crosses the set once.

## Main results

* `FurtherProofs.TightWeb.exists_isSupportedFamily_mapsTo`: moving a compact subset of a ball.
* `FurtherProofs.TightWeb.IsUncrossed.sdiff_ball`: the part outside a ball.
-/

noncomputable section

open Set Metric Topology Function
open scoped Manifold ContDiff

namespace FurtherProofs.TightWeb

variable {N : Type*} [TopologicalSpace N] [ChartedSpace Space N]

/-- No smooth sphere crosses `K` in a single point off `V`. -/
def IsUncrossed (K V : Set N) : Prop :=
  ∀ Z, Port.IsLevelSphere Z → ∀ x ∉ V, Z ∩ K = {x} → ¬ CrossesAt K Z x

/-- A compact subset of the unit ball is moved into an open set by a diffeomorphism that is the
identity outside the ball. -/
theorem exists_isSupportedFamily_mapsTo {P O : Set Space} (hP : IsCompact P) (hPB : P ⊆ ball 0 1)
    (hO : IsOpen O) {q : Space} (hq : q ∈ ball 0 1) (hqO : q ∈ O) :
    ∃ Θ, Manifold.IsSupportedFamily (ball (0 : Space) 1) Θ ∧ MapsTo (Θ 1) P O := by
  obtain ⟨δ, hδ, hδO⟩ := nhds_basis_closedBall.mem_iff.1
    ((hO.inter isOpen_ball).mem_nhds ⟨hqO, hq⟩)
  set c := min δ 1
  have hc : 0 < c := lt_min hδ one_pos
  have hmem {y : Space} (hy : y ∈ P) : c • y + q ∈ O ∩ ball 0 1 := hδO <| by
    rw [mem_closedBall, dist_eq_norm, add_sub_cancel_right, norm_smul, Real.norm_of_nonneg hc.le]
    exact (mul_le_of_le_one_right hc.le (mem_ball_zero_iff.1 (hPB hy)).le).trans (min_le_left _ _)
  have hs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 - s * (1 - c) := by
    nlinarith [hs.1, hs.2, min_le_right δ 1]
  have hb (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) (y : Space) (_ : y ∈ P) :
      Bijective (fderiv ℝ (fun y => (1 - s * (1 - c)) • y + s • q) y) := by
    have h1 : HasFDerivAt (fun y => (1 - s * (1 - c)) • y + s • q)
        ((1 - s * (1 - c)) • ContinuousLinearMap.id ℝ Space) y :=
      ((hasFDerivAt_id y).fun_const_smul _).add_const _
    rw [h1.fderiv]
    exact (Homeomorph.smulOfNeZero _ (hs h).ne').bijective
  have hm (s : ℝ) (h : s ∈ Icc (0 : ℝ) 1) (y : Space) (hy : y ∈ P) :
      (1 - s * (1 - c)) • y + s • q ∈ ball 0 1 := by
    have h1 := (convex_ball (0 : Space) 1) (hPB hy) (hmem hy).2 (sub_nonneg.2 h.2) h.1
      (sub_add_cancel _ _)
    rwa [smul_add, smul_smul, ← add_assoc, ← add_smul, show 1 - s + s * c = 1 - s * (1 - c) by ring]
      at h1
  obtain ⟨Θ, τ, hΘ, -, -, -, hτ, -, h⟩ := Manifold.exists_supportedFamily_extending hP isOpen_univ
    (subset_univ _) (f := fun s y => (1 - s * (1 - c)) • y + s • q) (by fun_prop)
    (fun y _ => by simp) isOpen_ball isOpen_empty (fun _ _ hy => hy.1.elim)
    (fun s h _ _ _ _ e => smul_right_injective _ (hs h).ne' (add_right_cancel e)) hb
    fun s h y hy => Or.inl (hm s h y hy)
  refine ⟨Θ, hΘ, fun y hy => ?_⟩
  rw [h.self_of_nhdsSet y hy 1, hτ, one_mul, sub_sub_cancel, one_smul]
  exact (hmem hy).1

/-- A smooth sphere has no interior points. -/
theorem exists_notMem_of_isLevelSphere {Z O : Set N} (hZ : Port.IsLevelSphere Z) (hO : IsOpen O)
    (hne : O.Nonempty) : ∃ x ∈ O, x ∉ Z := by
  obtain ⟨U, f, -, -, hf, rfl⟩ := hZ.exists_levelFunction
  by_contra! h
  obtain ⟨x, hx⟩ := hne
  have h0 : f =ᶠ[𝓝 x] fun _ => 0 := (hO.eventually_mem hx).mono fun y hy => (h y hy).2
  exact hf x (h x hx).1 (h x hx).2 (h0.mfderiv_eq.trans mfderiv_const)

variable [T2Space N]

/-- The part of an uncrossed web outside a ball whose boundary is off the web is uncrossed. -/
theorem IsUncrossed.sdiff_ball {K V : Set N} (h : IsUncrossed K V) (hK : IsClosed K)
    {Φ : OpenPartialHomeomorph N Space}
    (hΦ : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ Φ.source) (hΦ' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target)
    (ht : Φ.target = univ) (hd : Disjoint (Φ.symm '' sphere 0 1) K) :
    IsUncrossed (K \ Φ.symm '' closedBall 0 1) (V \ Φ.symm '' closedBall 0 1) := by
  have hc : Continuous Φ.symm := continuousOn_univ.1 (ht ▸ Φ.continuousOn_symm)
  have hB : IsClosed (Φ.symm '' closedBall 0 1) := ((isCompact_closedBall 0 1).image hc).isClosed
  intro Z hZ x hxV hxZ hx
  obtain ⟨hxZ', hxK, hxB⟩ := hxZ.superset rfl
  obtain ⟨_, ⟨q, hq, rfl⟩, hqZ⟩ := exists_notMem_of_isLevelSphere hZ
    (Φ.symm.isOpen_image_of_subset_source isOpen_ball ((subset_univ _).trans ht.superset))
    ((nonempty_ball.2 one_pos).image _)
  -- the part of the web in the ball
  have hP : (closedBall 0 1 ∩ Φ.symm ⁻¹' K) ⊆ ball 0 1 := fun y hy => by
    by_contra h1
    exact disjoint_left.1 hd ⟨y, (mem_closedBall.1 hy.1).antisymm (not_lt.1 h1), rfl⟩ hy.2
  obtain ⟨Θ, ⟨h1, h2, ⟨Θ', h3, h4⟩, C, hC, hCB, h5⟩, hΘ⟩ := exists_isSupportedFamily_mapsTo
    ((isCompact_closedBall 0 1).inter_right (hK.preimage hc)) hP
    (hZ.isCompact.isClosed.preimage hc).isOpen_compl hq hqZ
  have hloc : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ Φ.symm := fun z => ⟨{ Φ.symm with
    contMDiffOn_toFun := hΦ'
    contMDiffOn_invFun := hΦ }, ht.superset (mem_univ z), fun _ _ => rfl⟩
  have h1' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => Θ p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h1.contMDiff
  have h3' : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × Space => Θ' p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact h3.contMDiff
  obtain ⟨Ξ, -, -, h6, h7⟩ := Manifold.exists_diffeomorph_family_implant (M := N) (I := 𝓡 3)
    (J := 𝓡 3) (q := Φ.symm) (injOn_univ.1 (ht ▸ Φ.symm.injOn)) hloc hC (k := Θ) (l := Θ') h1'
    h3' (fun s z => (h4 s z).2) (fun s z => (h4 s z).1) h2 h5
  have hfix (y : N) (hy : y ∉ Φ.symm '' closedBall 0 1) : Ξ 1 y = y :=
    h7 1 y fun hy' => hy (image_mono (hCB.trans ball_subset_closedBall) hy')
  refine h (Ξ 1 ⁻¹' Z) ((Ξ 1).symm_image_eq_preimage Z ▸ hZ.image (Ξ 1).symm) x
    (fun hV => hxV ⟨hV, hxB⟩) (Subset.antisymm (fun y hy => ?_) ?_) ?_
  · by_cases hyB : y ∈ Φ.symm '' closedBall 0 1
    · obtain ⟨z, hz, rfl⟩ := hyB
      exact absurd ((congrArg (· ∈ Z) (h6 1 z)).mp hy.1) (hΘ ⟨hz, hy.2⟩)
    · exact hxZ.subset ⟨hfix y hyB ▸ hy.1, hy.2, hyB⟩
  · rintro _ rfl
    exact ⟨mem_preimage.2 ((hfix _ hxB).symm ▸ hxZ'), hxK⟩
  · exact hx.image (e := .ofSet _ hB.isOpen_compl) contMDiffOn_id contMDiffOn_id hxB
      (fun y hy => ⟨fun h => ⟨h, hy⟩, And.left⟩) fun y hy => by
        change Ξ 1 y ∈ Z ↔ _
        rw [hfix y hy]

end FurtherProofs.TightWeb
