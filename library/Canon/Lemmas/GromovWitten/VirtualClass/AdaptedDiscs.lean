/-
Model families of a stable curve whose discs avoid given points.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Orders
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Normalisation

/-!
# Model families with given points off the discs

The curves near a stable curve `C` are glued from `C` without discs at some critical points, at the
branches and at the marks.  The discs can be made as small as we like, and the critical points are
those of a function that may be chosen regular at given points.  So finitely many given points,
other than the branches and marks, lie off all discs.

## Main results

* `StableMappingClass.Moduli.CoverDiscs.Normalises.exists_smaller`: smaller discs.
* `StableMappingClass.Moduli.exists_coverDiscs_off`: discs that avoid given points.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ} {C : StableNodalCurve g n}

/-- **Smaller discs** normalise the same function and avoid given points which are no centres. -/
theorem CoverDiscs.Normalises.exists_smaller {F : CoverDiscs C} {f : C.carrier → ℂ}
    {P : Finset C.carrier} {r : ℂ} (hF : F.Normalises f P r) {X : Set C.carrier} (hX : X.Finite)
    (hd : ∀ x ∈ X, ∀ s, F.center s ≠ x) :
    ∃ (F' : CoverDiscs C) (r' : ℂ), F'.Normalises f P r' ∧
      ∀ x ∈ X, ∀ s, x ∉ (F'.coord s).symm '' closedBall 0 2 := by
  -- the factor
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 ∧ ∀ x ∈ X, ∀ s,
      x ∉ (F.coord s).symm '' closedBall 0 (t * 2) := by
    refine (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds one_pos)).and
      ((eventually_all_finite hX).2 fun x hx => eventually_all.2 fun s => ?_)
    by_cases hxs : x ∈ (F.coord s).symm '' closedBall 0 2
    · obtain ⟨z, hz, rfl⟩ := hxs
      have hz0 : 0 < ‖z‖ := norm_pos_iff.2 fun h => hd _ hx s (by rw [h]; rfl)
      have h1 : ∀ᶠ t : ℝ in 𝓝 0, t * 2 < ‖z‖ ⊓ 2 :=
        (continuous_mul_const (2 : ℝ)).continuousAt.eventually_lt continuousAt_const
          (by rw [zero_mul]; exact lt_min hz0 two_pos)
      refine eventually_nhdsWithin_of_eventually_nhds (h1.mono fun t ht => ?_)
      rintro ⟨z', hz', h⟩
      have hz'2 := mem_closedBall_zero_iff.1 hz'
      obtain ⟨-, rfl⟩ := F.eq_of_symm_eq (hz'2.trans (ht.le.trans (min_le_right _ _)))
        (mem_closedBall_zero_iff.1 hz) h
      exact (hz'2.trans_lt (ht.trans_le (min_le_left _ _))).false
    · refine eventually_nhdsWithin_of_eventually_nhds ((gt_mem_nhds one_pos).mono fun t ht h =>
        hxs (image_mono (closedBall_subset_closedBall ?_) h))
      linarith
  obtain ⟨t, ⟨ht1, htX⟩, ht0⟩ := (hev.and self_mem_nhdsWithin).exists
  have ht0 : 0 < t := ht0
  have htc : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht0.ne'
  -- the coordinates
  set coord : Cut F.crit C.nodes ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ := fun s =>
    (F.coord s).transHomeomorph (affineHomeomorph 0 (inv_ne_zero htc))
  have haff : ∀ z, (affineHomeomorph 0 (inv_ne_zero htc)).symm z = t * z := fun z => by
    rw [Homeomorph.symm_apply_eq]
    change z = 0 + (t : ℂ)⁻¹ * (t * z)
    rw [zero_add, inv_mul_cancel_left₀ htc]
  have hsymm : ∀ s z, (coord s).symm z = (F.coord s).symm (t * z) := fun s z => by
    simp [coord, haff]
  have hnorm : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖t * z‖ ≤ t * 2 := fun z hz => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0.le]
    gcongr
  have hnorm' : ∀ z : ℂ, ‖z‖ ≤ 2 → ‖t * z‖ ≤ 2 := fun z hz => (hnorm z hz).trans (by linarith)
  have hsub : ∀ s, (coord s).symm '' closedBall 0 2 ⊆ (F.coord s).symm '' closedBall 0 (t * 2) := by
    rintro s _ ⟨z, hz, rfl⟩
    exact ⟨t * z, mem_closedBall_zero_iff.2 (hnorm z (mem_closedBall_zero_iff.1 hz)),
      (hsymm s z).symm⟩
  have hsub' : ∀ s, (coord s).symm '' closedBall 0 2 ⊆ (F.coord s).symm '' closedBall 0 2 :=
    fun s => (hsub s).trans (image_mono (closedBall_subset_closedBall (by linarith)))
  have h0 : ∀ s, (coord s).symm 0 = F.center s := fun s => by rw [hsymm, mul_zero]; rfl
  refine ⟨
    { crit := F.crit
      crit_pos := F.crit_pos
      coord := coord
      coord_mem := fun s => transHomeomorph_affine_mem_maximalAtlas (F.coord_mem s) 0
        (inv_ne_zero htc)
      closedBall_subset := fun s z hz => by
        change z ∈ ((F.coord s).transHomeomorph _).target
        simpa [haff] using F.closedBall_subset s
          (mem_closedBall_zero_iff.2 (hnorm' z (mem_closedBall_zero_iff.1 hz)))
      coord_branch := fun k b => (h0 _).trans (F.coord_branch k b)
      coord_mark := fun i => (h0 _).trans (F.coord_mark i)
      pairwise_disjoint := fun s s' h => (F.pairwise_disjoint h).mono (hsub' s) (hsub' s') },
    r * t, ⟨mul_ne_zero hF.scale_ne_zero htc, hF.mdifferentiableAt, hF.order_pole, hF.node_eq,
    fun p hp s h => hF.pole_notMem p hp s (hsub' s h), fun j z hz => ?_, fun p z hz => ?_,
    fun i z hz => ?_, fun x hx hj => hF.regular x hx fun j h => hj j (h.trans (h0 _).symm)⟩,
    fun x hx s h => htX x hx s (hsub s h)⟩
  · change f ((coord _).symm z) = f ((coord _).symm 0) + _
    rw [h0, hsymm, hF.crit_eq j _ (hnorm' z hz)]
    ring
  · change f ((coord _).symm z) = f ((coord _).symm 0) + _
    rw [h0, hsymm, hF.branch_eq p _ (hnorm' z hz)]
    ring
  · change f ((coord _).symm z) = f ((coord _).symm 0) + _
    rw [h0, hsymm, hF.mark_eq i _ (hnorm' z hz)]
    ring

/-- **Discs that avoid given points.**  Every stable curve has a normalised cover with many poles
on each component, whose discs avoid given points other than the branches and marks. -/
theorem exists_coverDiscs_off (C : StableNodalCurve g n) (k : ℕ) {X : Set C.carrier}
    (hX : X.Finite) (hd : Disjoint X (C.branchSet ∪ range C.mark)) :
    ∃ (F : CoverDiscs C) (f : C.carrier → ℂ) (P : Finset C.carrier) (r : ℂ),
      F.Normalises f P r ∧ (∀ p ∈ P, f p = 0) ∧
        (∀ x, k ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard) ∧
          ∀ x ∈ X, ∀ s, x ∉ (F.coord s).symm '' closedBall 0 2 := by
  classical
  have := C.compactSpace
  have hfin : ((toNodalCurve C).specialSet ∪ X).Finite :=
    ((finite_range _).union (finite_range _)).union hX
  set A : Finset C.carrier := hfin.toFinset
  set N := 2 * Module.finrank ℂ (RiemannSurface.holomorphicOneForms (toNodalCurve C).carrier) + 1
    + A.card + 2 + k with hN
  obtain ⟨P, hPA, hP⟩ := exists_finset_ncard_component A N
  have hP' : ∀ x, N ≤ ((P : Set C.carrier) ∩ connectedComponent x).ncard := hP
  obtain ⟨f, hf, hA⟩ := exists_isGenericCover_of_hasSharpSeries (toNodalCurve C) hasSharpSeries P A
    hPA (by simp [A]) fun x => by
      have := hP' x
      omega
  obtain ⟨x₀⟩ := nonempty_carrier C
  obtain ⟨F, r, hF⟩ := hf.exists_normalises
    (hf.exists_order_eq_two (x₀ := x₀) (by have := hP' x₀; omega))
  obtain ⟨F', r', hF', hX'⟩ := hF.exists_smaller hX fun x hx s hs => by
    obtain (j | ⟨l, b⟩) | i := s
    · have h1 := hA x (hfin.mem_toFinset.2 (Or.inr hx))
      rw [← hs, (hF.ramification_center j).1] at h1
      exact absurd h1 (by decide)
    · refine disjoint_left.1 hd hx (Or.inl ?_)
      rw [← hs, CoverDiscs.center, F.coord_branch]
      cases b
      exacts [Or.inl ⟨l, rfl⟩, Or.inr ⟨l, rfl⟩]
    · exact disjoint_left.1 hd hx (Or.inr ⟨i, (F.coord_mark i).symm.trans hs⟩)
  exact ⟨F', f, P, r', hF', hf.apply_pole, fun x => le_of_add_le_right (hP' x), hX'⟩

end StableMappingClass.Moduli
