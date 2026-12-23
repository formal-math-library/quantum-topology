import Canon.Lemmas.FloerAnalysis.REG.EndBounds
import Canon.Published2.HolomorphicStrip

/-!
# Holomorphic strips at an end

Near an intersection point the proofs read a holomorphic strip in a vector space: a map `u` of a
half strip solves `∂u/∂s + A (s, u) ∂u/∂t = 0`, takes values in the kernel of `P` on the edge
`s = 0` and tends to `0`.  These are the official holomorphic strips on a half strip, for the path
of almost complex structures `A`.

## Main results

* `isEndSolution_iff`: the end solutions are the continuous maps of the half strip that are official
  holomorphic strips on its interior and satisfy the condition on the edge `s = 0`.
* `exists_isEndSolution_iff`: far along the half strip, the end solutions with linear conditions on
  both edges are the official holomorphic strips on the closed half strip.
-/

open Set Filter FloerAnalysis Published2.HolomorphicStrip
open scoped Manifold ContDiff Topology

namespace Published2.Links.HolomorphicStrip

/-- On a set that lies above the height `R` nothing is said about the limit for `t → -∞`. -/
theorem comap_snd_atBot_inf_principal {U : Set (ℝ × ℝ)} {R : ℝ} (hU : ∀ p ∈ U, R ≤ p.2) :
    comap Prod.snd atBot ⊓ 𝓟 U = ⊥ := by
  rw [← empty_mem_iff_bot, mem_inf_principal]
  refine mem_comap.2 ⟨Iio R, Iio_mem_atBot R, fun p hp hpU => ?_⟩
  exact absurd (hU p hpU) (not_le.2 hp)

/-- A map of a part of the strip tends to `0` for `t → +∞` exactly when it is small above some
height. -/
theorem tendsto_comap_snd_atTop_iff {E : Type*} [NormedAddCommGroup E] {u : ℝ × ℝ → E}
    {U : Set (ℝ × ℝ)} :
    Tendsto u (comap Prod.snd atTop ⊓ 𝓟 U) (𝓝 0) ↔
      ∀ ε > 0, ∃ T : ℝ, ∀ p ∈ U, T ≤ p.2 → ‖u p‖ ≤ ε := by
  rw [(atTop_basis.comap Prod.snd).inf_principal U |>.tendsto_iff
    (Metric.nhds_basis_closedBall (x := (0 : E)))]
  simp only [true_and, mem_closedBall_zero_iff, mem_inter_iff, mem_preimage, mem_Ici, and_imp]
  exact forall₂_congr fun ε _ => exists_congr fun T => forall_congr' fun p =>
    ⟨fun h h1 h2 => h h2 h1, fun h h1 h2 => h h2 h1⟩

variable {E W W' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [NormedAddCommGroup W'] [NormedSpace ℝ W'] {P : E →L[ℝ] W} {Q : E →L[ℝ] W'}
  {O : Set E} {A : ℝ × E → E →L[ℝ] E} {u : ℝ × ℝ → E}

/-- Let `A` be a smooth path of almost complex structures on an open set `O` about the origin of a
vector space, for which the kernel of `P` is totally real at the origin.  The end solutions of the
proofs are the continuous maps of the half strip `[0, 1] × [R, ∞)` that take values in the kernel of
`P` on the edge `s = 0` and are official holomorphic strips on the open half strip with the limit
`0`. -/
theorem isEndSolution_iff (hO : IsOpen O) (h0 : (0 : E) ∈ O)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1 ×ˢ O)) (hA2 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ O, ∀ v, A x (A x v) = -v)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, P v = 0 → P (A (s, 0) v) = 0 → v = 0) (R : ℝ) (x : E) :
    IsEndSolution P O A R u ↔ ContinuousOn u (halfStrip R) ∧ (∀ t, R ≤ t → P (u (0, t)) = 0) ∧
      IsStripBetween 𝓘(ℝ, E) (fun s p => A (s, p)) univ univ x 0 (Ioo 0 1 ×ˢ Ioi R) u := by
  have ho : IsOpen (Ioo (0 : ℝ) 1 ×ˢ Ioi R) := isOpen_Ioo.prod isOpen_Ioi
  constructor
  · intro h
    refine ⟨h.continuousOn, h.boundary, ⟨ho.uniqueDiffOn, h.contDiffOn.contMDiffOn,
      fun p hp => ⟨?_, fun _ => mem_univ _, fun _ => mem_univ _⟩⟩, ?_,
      tendsto_comap_snd_atTop_iff.2 fun ε hε => (h.tendsto ε hε).imp fun T hT p hp hpT =>
        hT p ⟨Ioo_subset_Icc_self hp.1, hpT⟩⟩
    · rw [mfderivWithin_of_isOpen ho hp, mfderiv_eq_fderiv]
      exact h.equation p hp
    · rw [comap_snd_atBot_inf_principal fun p hp => hp.2.le]
      exact tendsto_bot
  · rintro ⟨hc, hb, ⟨-, hs, he⟩, -, ht⟩
    refine ⟨hO, h0, hA, hA2, hP, hc, hs.contDiffOn, fun p hp => ?_, hb, fun ε hε => ?_⟩
    · have h := (he p hp).1
      rw [mfderivWithin_of_isOpen ho hp, mfderiv_eq_fderiv] at h
      exact h
    · obtain ⟨T, hT⟩ := tendsto_comap_snd_atTop_iff.1 ht ε hε
      refine ⟨max T R, fun p hp => ?_⟩
      have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ Ioi (max T R)) = halfStrip (max T R) := by
        rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioi, halfStrip]
      have hc' : ContinuousOn u (closure (Ioo (0 : ℝ) 1 ×ˢ Ioi (max T R))) :=
        hc.mono (hcl.trans_subset fun q hq => ⟨hq.1, (le_max_right T R).trans hq.2⟩)
      exact le_on_closure (fun q hq => hT q ⟨hq.1, (le_max_right T R).trans_lt hq.2⟩
        ((le_max_left T R).trans hq.2.le)) hc'.norm continuousOn_const (hcl ▸ hp)

/-- Let `A` be a smooth path of almost complex structures on an open set `O` about the origin of a
vector space of finite dimension, for which the kernels of `P` and `Q` are totally real at the
origin.  Far along the half strip, the end solutions of the proofs whose values on the edge `s = 1`
lie in the kernel of `Q` are the official holomorphic strips on a closed half strip with the limit
`0` and the boundary conditions `ker Q` for `s = 1` and `ker P` for `s = 0`. -/
theorem exists_isEndSolution_iff [FiniteDimensional ℝ E] [FiniteDimensional ℝ W]
    [FiniteDimensional ℝ W'] (hO : IsOpen O) (h0 : (0 : E) ∈ O)
    (hA : ContDiffOn ℝ ∞ A (Icc 0 1 ×ˢ O)) (hA2 : ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ O, ∀ v, A x (A x v) = -v)
    (hP : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, P v = 0 → P (A (s, 0) v) = 0 → v = 0)
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, Q v = 0 → Q (A (s, 0) v) = 0 → v = 0) (x : E) :
    (∃ R, IsEndSolution P O A R u ∧ ∀ t, R ≤ t → Q (u (1, t)) = 0) ↔
      ∃ R, IsStripBetween 𝓘(ℝ, E) (fun s p => A (s, p)) {v | Q v = 0} {v | P v = 0} x 0
        (halfStrip R) u := by
  have hi (R : ℝ) : interior (halfStrip R) = Ioo (0 : ℝ) 1 ×ˢ Ioi R := by
    rw [halfStrip, interior_prod_eq, interior_Icc, interior_Ici]
  constructor
  · rintro ⟨R, h, hb⟩
    obtain ⟨R', hR', hs, -⟩ := h.exists_hasBoundedDerivs hQ hb
    obtain ⟨δ, hδ, hδO⟩ := Metric.isOpen_iff.1 hO 0 h0
    obtain ⟨T, hT⟩ := h.tendsto (δ / 2) (by positivity)
    have hR : R ≤ max R' T := hR'.trans (le_max_left _ _)
    have hud := uniqueDiffOn_halfStrip (max R' T)
    have hs' : ContDiffOn ℝ ∞ u (halfStrip (max R' T)) :=
      hs.mono fun p hp => ⟨hp.1, (le_max_left R' T).trans hp.2⟩
    have hm : MapsTo (fun p => (p.1, u p)) (halfStrip (max R' T)) (Icc 0 1 ×ˢ O) := fun p hp =>
      ⟨hp.1, hδO (mem_ball_zero_iff.2 ((hT p ⟨hp.1, (le_max_right R' T).trans hp.2⟩).trans_lt
        (half_lt_self hδ)))⟩
    have hd := hs'.continuousOn_fderivWithin hud (by simp)
    have hcl : closure (Ioo (0 : ℝ) 1 ×ˢ Ioi (max R' T)) = halfStrip (max R' T) := by
      rw [closure_prod_eq, closure_Ioo zero_ne_one, closure_Ioi, halfStrip]
    have he : EqOn (fun p => fderivWithin ℝ u (halfStrip (max R' T)) p (1, 0) +
        A (p.1, u p) (fderivWithin ℝ u (halfStrip (max R' T)) p (0, 1))) 0
        (halfStrip (max R' T)) := by
      refine EqOn.of_subset_closure (s := Ioo (0 : ℝ) 1 ×ˢ Ioi (max R' T)) (fun p hp => ?_)
        ((hd.clm_apply continuousOn_const).add (((hA.continuousOn.comp
          (continuousOn_fst.prodMk hs'.continuousOn) hm)).clm_apply
            (hd.clm_apply continuousOn_const))) continuousOn_const
        (hcl ▸ subset_closure) hcl.symm.subset
      simp only [fderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ((hi _).symm ▸ hp))]
      exact h.equation p ⟨hp.1, hR.trans_lt hp.2⟩
    refine ⟨max R' T, ⟨hud, hs'.contMDiffOn, fun p hp => ⟨?_, fun h1 => ?_, fun h1 => ?_⟩⟩, ?_,
      tendsto_comap_snd_atTop_iff.2 fun ε hε => (h.tendsto ε hε).imp fun T' hT' p hp hpT =>
        hT' p ⟨hp.1, hpT⟩⟩
    · rw [mfderivWithin_eq_fderivWithin]
      exact he hp
    · rw [← Prod.eta p, h1]
      exact hb _ (hR.trans hp.2)
    · rw [← Prod.eta p, h1]
      exact h.boundary _ (hR.trans hp.2)
    · rw [comap_snd_atBot_inf_principal fun p hp => hp.2]
      exact tendsto_bot
  · rintro ⟨R, ⟨-, hs, he⟩, -, ht⟩
    refine ⟨R, ⟨hO, h0, hA, hA2, hP, hs.contDiffOn.continuousOn,
      hs.contDiffOn.mono ((hi R).symm.trans_subset interior_subset), fun p hp => ?_,
      fun t ht => (he (0, t) ⟨by simp, ht⟩).2.2 rfl, fun ε hε => ?_⟩,
      fun t ht => (he (1, t) ⟨by simp, ht⟩).2.1 rfl⟩
    · have h := (he p (interior_subset ((hi R).symm ▸ hp))).1
      rw [mfderivWithin_eq_fderivWithin, fderivWithin_of_mem_nhds
        (mem_interior_iff_mem_nhds.1 ((hi R).symm ▸ hp))] at h
      exact h
    · obtain ⟨T, hT⟩ := tendsto_comap_snd_atTop_iff.1 ht ε hε
      exact ⟨max T R, fun p hp => hT p ⟨hp.1, (le_max_right T R).trans hp.2⟩
        ((le_max_left T R).trans hp.2)⟩

end Published2.Links.HolomorphicStrip
