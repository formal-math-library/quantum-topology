/-
The hyperelliptic curve is compact and connected.
-/
import Canon.Published2.Hyperelliptic.Curve
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The topology of a hyperelliptic curve

The function `x` makes the affine curve `y ^ 2 = p(x)` a branched covering of the plane: it is open
and proper.  As it is injective over a root of `p`, the curve is connected.

## Main results

* `Published2.Hyperelliptic.isOpenMap_fst`, `Published2.Hyperelliptic.isProperMap_fst`.
* `Published2.Hyperelliptic.compactSpace_curve`, `Published2.Hyperelliptic.connectedSpace_curve`.
-/

open Polynomial Set Filter Topology

namespace Published2.Hyperelliptic

variable {p : ℂ[X]} {g : ℕ}

/-- The coordinate `x` of the affine curve is an open map to the plane. -/
theorem isOpenMap_fst (p : ℂ[X]) : IsOpenMap fun z : affineCurve p => z.1.1 :=
  isOpenMap_of_fibre (b := fun z : affineCurve p => z.1.2) (f := fun t => p.eval t)
    (g := fun t : ℂ => t ^ 2) .subtypeVal (fun s t h => ⟨⟨(s, t), h.symm⟩, rfl, rfl⟩)
    (fun z => z.2.symm) (by fun_prop) (Complex.isOpenQuotientMap_pow 2).isOpenMap

/-- The part of the affine curve over a compact set is compact. -/
theorem isCompact_preimage_fst (p : ℂ[X]) {K : Set ℂ} (hK : IsCompact K) :
    IsCompact ((fun z : affineCurve p => z.1.1) ⁻¹' K) := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (f := fun t => p.eval t)
    (p.continuous.continuousOn)
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have h : Subtype.val '' ((fun z : affineCurve p => z.1.1) ⁻¹' K) =
      K ×ˢ Metric.closedBall 0 (C + 1) ∩ affineCurve p := by
    ext z
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨hz, ?_⟩, z.2⟩
      have h₁ : ‖z.1.2‖ ^ 2 ≤ C := by
        rw [← norm_pow, show z.1.2 ^ 2 = p.eval z.1.1 from z.2]
        exact hC _ hz
      rw [mem_closedBall_zero_iff]
      nlinarith [sq_nonneg (‖z.1.2‖ - 1), norm_nonneg z.1.2]
    · rintro ⟨⟨h₁, -⟩, h₂⟩
      exact ⟨⟨z, h₂⟩, h₁, rfl⟩
  rw [h]
  exact (hK.prod (isCompact_closedBall 0 _)).inter_right
    (isClosed_eq (by fun_prop) (by fun_prop))

/-- The coordinate `x` of the affine curve is a proper map to the plane. -/
theorem isProperMap_fst (p : ℂ[X]) : IsProperMap fun z : affineCurve p => z.1.1 :=
  isProperMap_iff_isCompact_preimage.2 ⟨by fun_prop, fun _ => isCompact_preimage_fst p⟩

/-- If `p` is not constant, the affine curve is connected. -/
theorem preconnectedSpace_affineCurve (hp : p.natDegree ≠ 0) :
    PreconnectedSpace (affineCurve p) := by
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root p (fun h => hp (natDegree_eq_of_degree_eq_some h))
  have h₀ (s : Set (affineCurve p)) (hs : IsClopen s) (hs' : s.Nonempty) :
      ∃ z ∈ s, z.1 = (a, 0) := by
    have h : (fun z : affineCurve p => z.1.1) '' s = univ :=
      IsClopen.eq_univ ⟨(isProperMap_fst p).isClosedMap _ hs.1, isOpenMap_fst p _ hs.2⟩
        (hs'.image _)
    obtain ⟨z, hz, hza⟩ := h.ge (mem_univ a)
    refine ⟨z, hz, Prod.ext hza ?_⟩
    have h₁ : z.1.2 ^ 2 = p.eval z.1.1 := z.2
    rw [show z.1.1 = a from hza, ha] at h₁
    exact pow_eq_zero_iff two_ne_zero |>.1 h₁
  rw [preconnectedSpace_iff_clopen]
  intro s hs
  by_contra! h
  obtain ⟨z, hz, hza⟩ := h₀ s hs h.1
  obtain ⟨w, hw, hwa⟩ := h₀ sᶜ hs.compl (nonempty_compl.2 h.2)
  exact hw (Subtype.ext (hza.trans hwa.symm) ▸ hz)

variable (E : Equation g)

/-- The hyperelliptic curve is compact. -/
theorem compactSpace_curve : CompactSpace (Curve E) := by
  have hK (q : ℂ[X]) : IsCompact {z : affineCurve q | ‖z.1.1‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_eq_norm] using
      isCompact_preimage_fst q (isCompact_closedBall (0 : ℂ) 1)
  refine ⟨(((hK E.1).image (Curve.isOpenEmbedding_ofAffine E).continuous).union
    ((hK E.atInfinity.1).image (Curve.isOpenEmbedding_ofInfinity E).continuous)).of_isClosed_subset
      isClosed_univ fun c _ => ?_⟩
  have h₁ {z : ℂ × ℂ} (hz : ¬ ‖z.1‖ ≤ 1) : z.1 ≠ 0 ∧ ‖(change g z).1‖ ≤ 1 :=
    ⟨fun h => hz (by simp [h]), by
      change ‖z.1⁻¹‖ ≤ 1
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (not_le.1 hz).le⟩
  rcases Curve.ofAffine_or_ofInfinity E c with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · by_cases hz : ‖z.1.1‖ ≤ 1
    · exact .inl ⟨z, hz, rfl⟩
    · exact .inr ⟨⟨_, change_mem E z.2 (h₁ hz).1⟩, (h₁ hz).2,
        ((Curve.ofAffine_eq_ofInfinity_iff E z _).2 ⟨(h₁ hz).1, rfl⟩).symm⟩
  · by_cases hw : ‖w.1.1‖ ≤ 1
    · exact .inr ⟨w, hw, rfl⟩
    · exact .inl ⟨⟨_, change_mem' E w.2 (h₁ hw).1⟩, (h₁ hw).2,
        ((Curve.ofInfinity_eq_ofAffine_iff E w _).2 ⟨(h₁ hw).1, rfl⟩).symm⟩

/-- The affine part of the hyperelliptic curve is dense. -/
theorem denseRange_ofAffine : DenseRange (Curve.ofAffine E) := by
  intro c
  rcases Curve.ofAffine_or_ofInfinity E c with ⟨z, rfl⟩ | ⟨w, rfl⟩
  · exact subset_closure (mem_range_self z)
  rw [mem_closure_iff]
  intro N hN hw
  have h₁ := isOpenMap_fst E.atInfinity.1 _
    (hN.preimage (Curve.isOpenEmbedding_ofInfinity E).continuous)
  obtain ⟨_, ⟨w', hw', rfl⟩, hu⟩ := (dense_compl_singleton (0 : ℂ)).inter_open_nonempty _ h₁
    ⟨_, w, hw, rfl⟩
  exact ⟨_, hw', _, ((Curve.ofInfinity_eq_ofAffine_iff E w' ⟨_, change_mem' E w'.2 hu⟩).2
    ⟨hu, rfl⟩).symm⟩

/-- The hyperelliptic curve is connected. -/
theorem connectedSpace_curve : ConnectedSpace (Curve E) := by
  have hd : E.1.natDegree ≠ 0 := by
    have := E.2.2
    omega
  have := preconnectedSpace_affineCurve hd
  have := (denseRange_ofAffine E).preconnectedSpace (Curve.isOpenEmbedding_ofAffine E).continuous
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_root E.1 (fun h => hd (natDegree_eq_of_degree_eq_some h))
  exact { toNonempty := ⟨Curve.ofAffine E ⟨(a, 0), (zero_pow two_ne_zero).trans ha.symm⟩⟩ }

end Published2.Hyperelliptic
