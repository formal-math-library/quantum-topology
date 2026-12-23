/-
The surface of a marked manifold does not separate the part that closes up a knot.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Closures.DualCollar
import Canon.Lemmas.FurtherProofs.InstantonKnot.Crossings.BandRemoval
import Canon.Lemmas.FurtherProofs.InstantonKnot.Visible.CrossingParity
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.FibreComplement

/-!
# The part that closes up a knot

The surface of a marked manifold is crossed an odd number of times by a closed curve.  If it is
connected, it does not separate the manifold.  Let the exterior of a knot be a part of the manifold
that does not meet the surface.  Then the surface does not separate the rest either, since the
exterior is cut off along the collar of one torus.

## Main results

* `FurtherProofs.InstantonKnot.Marked.isPreconnected_surface_ne_one`: the whole manifold.
* `FurtherProofs.InstantonKnot.Marked.isConnected_diff_of_knot`: the part that closes up a knot.
-/

open scoped Manifold ContDiff
open Set Knot

namespace FurtherProofs.InstantonKnot

/-- A connected surface of a marked manifold does not separate the manifold. -/
theorem Marked.isPreconnected_surface_ne_one {A : Marked} (hR : IsConnected {y | A.surface y = 1}) :
    IsPreconnected {y | A.surface y ≠ 1} := by
  refine (PropertyP.isPreconnected_ne_one_or_exists_exp A.contMDiff_surface A.norm_surface
    (fun y hy => mfderiv_ne_zero hy (A.regular_surface y hy)) hR).resolve_right fun ⟨β, hβ, h⟩ => ?_
  obtain ⟨n, c, he, hd, hw, ht⟩ := A.isTransverseCurve
  have h1 := (IsCircles.odd_ncard_iff ⟨he, hd, hw, fun k t => (ht k t).1⟩
    ⟨A.contMDiff_surface, A.norm_surface⟩ A.isTransverseCurve (m := 0) fun k =>
      ⟨fun t => β (c k (Circle.exp (2 * Real.pi * t))),
        hβ.comp ((c k).contMDiff.continuous.comp (by fun_prop)), fun t => by simp [mul_add],
        fun t => h _⟩).1 A.odd_ncard
  simp at h1

/-- **The part that closes up a knot.**  A connected surface off the exterior of a knot does not
separate the rest of the manifold. -/
theorem Marked.isConnected_diff_of_knot {M : Type*} [TopologicalSpace M] [T2Space M]
    [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {K : Link (𝓡 3) M 1} (T : Tube K) {A : Marked} {incl : M → A.Y} (hinj : InjOn incl K.carrierᶜ)
    (hloc : ∀ x ∉ K.carrier, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ incl x)
    (hs : ∀ x ∈ T.exterior, A.surface (incl x) = -1) (hR : IsConnected {y | A.surface y = 1}) :
    IsConnected ((incl '' T.exterior)ᶜ \ {y | A.surface y = 1}) := by
  have hK : ∀ {t w}, w ≠ 0 → T 0 (t, w) ∉ K.carrier := fun {t w} hw h => by
    obtain ⟨j, s, h⟩ := mem_iUnion.1 h
    rw [← T.core] at h
    exact hw (T.injective h).2.1.symm
  have hext : T.exterior ⊆ K.carrierᶜ := fun x hx hxK => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxK
    rw [← T.core, T.apply_mem_exterior_iff, norm_zero] at hx
    exact absurd hx (by norm_num)
  have hc : ∀ x ∉ K.carrier, ContinuousAt incl x := fun x hx => (hloc x hx).contMDiffAt.continuousAt
  -- the surface does not meet a collar of the exterior
  let X : ℝ → Set M := fun r => T 0 '' {p | ‖p.2‖ < r}
  have hX : ∀ r, IsOpen (X r) := fun r =>
    T.isOpenMap 0 _ (isOpen_lt (by fun_prop) continuous_const)
  have hmem : ∀ {r t w}, T 0 (t, w) ∈ X r ↔ ‖w‖ < r :=
    ⟨fun ⟨p, hp, e⟩ => (T.injective e).2.1 ▸ hp, fun h => ⟨_, h, rfl⟩⟩
  have h2 : (X (1 / 2))ᶜ ⊆ K.carrierᶜ := fun x hx hxK => by
    obtain ⟨j, t, rfl⟩ := mem_iUnion.1 hxK
    rw [← T.core, Subsingleton.elim j 0, mem_compl_iff, hmem] at hx
    norm_num at hx
  have := nonempty_Ioo_subtype (one_half_lt_one (α := ℝ))
  have hs1 : IsClosed ((X (1 / 2))ᶜ ∩ {x | A.surface (incl x) = 1}) :=
    ContinuousOn.preimage_isClosed_of_isClosed (f := fun x => A.surface (incl x)) (t := {1})
      (fun x hx => (A.contMDiff_surface.continuous.continuousAt.comp
        (hc x (h2 hx))).continuousWithinAt) (hX _).isClosed_compl isClosed_singleton
  obtain ⟨⟨r, hr2, hr1⟩, hr⟩ := hs1.isCompact.elim_directed_cover
    (fun r : Ioo (1 / 2 : ℝ) 1 => X r) (fun r => hX r) (fun x hx => by
      obtain ⟨j, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 <| not_not.1 fun h : x ∉ T.openTube => by
        have h1 := (hs x h).symm.trans hx.2
        norm_num at h1
      obtain rfl := Subsingleton.elim j 0
      obtain ⟨r, h3, h4⟩ := exists_between (mem_ball_zero_iff.1 hw)
      exact mem_iUnion.2 ⟨⟨r, (not_lt.1 fun h => hx.1 (hmem.2 h)).trans_lt h3, h4⟩, hmem.2 h3⟩)
    (Monotone.directed_le fun r r' h => image_mono fun p hp => lt_of_lt_of_le (mem_ofPred.1 hp) h)
  have hP : ∀ {t w}, r < ‖w‖ → ‖w‖ < 1 →
      incl (T 0 (t, w)) ∈ (incl '' T.exterior)ᶜ \ {y | A.surface y = 1} := fun {t w} h h1 => by
    have hw : w ≠ 0 := norm_pos_iff.1 (by linarith)
    refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h3 => h.not_gt (hmem.1 (hr ⟨fun h4 => ?_, h3⟩))⟩
    · rw [hinj (hext hx) (hK hw) e] at hx
      exact h1.not_ge (T.apply_mem_exterior_iff.1 hx)
    · exact (hmem.1 h4).not_gt (hr2.trans h)
  have hout : T.closedTubeᶜ ⊆ T.exterior := compl_subset_iff_union.2 <|
    (union_comm _ _).trans T.exterior_union_closedTube
  have hnorm : ∀ {s : ℝ}, r < s → ∀ θ : ℝ, ‖(s : ℂ) * Complex.exp (θ * Complex.I)‖ = s :=
    fun {s} h θ => by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg (by linarith)]
  refine ⟨?_, isPreconnected_of_collars (ι := Unit)
    (E := fun _ => incl '' (T.closedTubeᶜ ∪ T 0 '' {p | r < ‖p.2‖})) ?_ (fun y hy => hy.2)
    (isPreconnected_surface_ne_one hR) (fun _ => isOpen_iff_mem_nhds.2 ?_) (fun y hy => ?_)
    Subsingleton.pairwise fun _ => ?_⟩
  · obtain ⟨s, h3, h4⟩ := exists_between hr1
    exact ⟨_, hP (t := 0) ((hnorm h3 0).symm ▸ h3) ((hnorm h3 0).symm ▸ h4)⟩
  · exact (T.isClosed_exterior.isCompact.image_of_continuousOn fun x hx =>
      (hc x (hext hx)).continuousWithinAt).isClosed.isOpen_compl.sdiff
        (isClosed_eq A.contMDiff_surface.continuous continuous_const)
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (hloc x (hx.elim (fun h => hext (hout h)) ?_)).map_nhds_eq']
    · exact Filter.image_mem_map ((T.isCompact_closedTube.isClosed.isOpen_compl.union
        (T.isOpenMap 0 _ (isOpen_lt continuous_const (by fun_prop)))).mem_nhds hx)
    · rintro ⟨p, hp, rfl⟩
      exact hK (norm_pos_iff.1 ((one_half_pos.trans hr2).trans hp))
  · refine or_iff_not_imp_left.2 fun h => mem_iUnion.2 ⟨(), ?_⟩
    obtain ⟨x, hx, rfl⟩ := not_not.1 fun h' => h ⟨h', hy⟩
    refine ⟨x, or_iff_not_imp_left.2 fun h' => ?_, rfl⟩
    obtain ⟨j, p, -, rfl⟩ := mem_iUnion.1 (not_not.1 h')
    obtain rfl := Subsingleton.elim j 0
    exact ⟨p, hr1.trans_le (T.apply_mem_exterior_iff.1 hx), rfl⟩
  · convert (isPreconnected_univ.prod (isPreconnected_Ioo.prod isPreconnected_univ)).image
      (fun q : ℝ × ℝ × ℝ => incl (T 0 (q.1, q.2.1 * Complex.exp (q.2.2 * Complex.I))))
      (s := univ ×ˢ Ioo r 1 ×ˢ univ) fun q hq => ?_ using 1
    · ext y
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, h, -⟩
        obtain ⟨⟨t, w⟩, hw, rfl⟩ := hx.resolve_left fun h' => h ⟨x, hout h', rfl⟩
        exact ⟨(t, ‖w‖, Complex.arg w), ⟨trivial, ⟨hw, not_le.1 fun h' =>
          h ⟨_, T.apply_mem_exterior_iff.2 h', rfl⟩⟩, trivial⟩,
          by simp only [Complex.norm_mul_exp_arg_mul_I]⟩
      · rintro ⟨⟨t, s, θ⟩, ⟨-, ⟨h, h1⟩, -⟩, rfl⟩
        exact ⟨⟨_, Or.inr ⟨_, h.trans_eq (hnorm h θ).symm, rfl⟩, rfl⟩,
          hP ((hnorm h θ).symm ▸ h) ((hnorm h θ).symm ▸ h1)⟩
    · refine ((hc _ (hK ?_)).comp (f := fun q : ℝ × ℝ × ℝ =>
        T 0 (q.1, q.2.1 * Complex.exp (q.2.2 * Complex.I)))
        ((T.continuous 0).comp (by fun_prop)).continuousAt).continuousWithinAt
      exact norm_pos_iff.1 ((hnorm hq.2.1.1 _).symm ▸ (one_half_pos.trans hr2).trans hq.2.1.1)

end FurtherProofs.InstantonKnot
