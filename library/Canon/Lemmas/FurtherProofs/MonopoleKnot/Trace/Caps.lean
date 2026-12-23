/-
The cylinder over a three-manifold without two tubes is closed by the tubes.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Bordism.Embedded
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Division
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trace.Joined

/-!
# Tubes as caps

The cylinder over a three-manifold is cut along the boundaries of two tubes.  The tubes are a
bordism between the two boundaries, and with them the rest becomes the cylinder again.

## Main result

* `FurtherProofs.MonopoleKnot.TubeCut.exists_isClosure_inner`: the theorem.
-/

open scoped ContDiff
open Set Manifold Function

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot.Join

variable {S Y Y' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [CompactSpace S]
  [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [CompactSpace Y] [T2Space Y]
  [TopologicalSpace Y'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y'] [IsManifold (𝓡 3) ∞ Y']
  {oS : Manifold.Orientation (𝓡 2) S} {o : Manifold.Orientation (𝓡 3) Y}
  {o' : Manifold.Orientation (𝓡 3) Y'} {u : (S ⊕ S) × ℝ → Y} {v : (S ⊕ S) × ℝ → Y'} {Ψ : Y ≃ Y'}
  (hΨ : IsCrossing oS o o' u v Ψ)
  {K : FramedSlice} {e : K.Slice ≃ₜ S × Circle} {m : ℕ} {N : Fin m → FramedSlice}
  {a : ∀ i, (N i).Slice → Y} (ha : IsDivision o a) (t : TubeCut o u K e)

include hΨ in
/-- **The tubes are a bordism.** -/
theorem TubeCut.exists_isInner : ∃ (R : Bordism (fun _ : Fin 1 => K) fun _ : Fin 1 => K) (b : _),
    R.IsEmbedded t.frame t.inner (fun _ => halfEarly t.entry) (fun _ => halfLate t.exit) b := by
  have hu : Injective u := hΨ.isReglued.isOpenEmbedding_source.injective
  have hs := t.isCut.source_eq ()
  have hs' := t.isCut.source_eq' ()
  have hd : Disjoint t.entry.target t.exit.target := disjoint_left.2 fun x hx hx' => by
    obtain ⟨p, hp, rfl⟩ := t.entry.image_source_eq_target.symm ▸ hx
    obtain ⟨q, hq, hpq⟩ := t.exit.image_source_eq_target.symm ▸ hx'
    rw [t.entry_apply p hp, t.exit_apply q hq] at hpq
    exact Sum.inl_ne_inr (Prod.ext_iff.1 (hu (Prod.ext_iff.1 hpq).2)).1
  obtain ⟨D, hD, hDi⟩ : ∃ D, IsCompact D ∧ t.inner ⊆ D := by
    have h1 : Continuous (collarTube u) := by
      have := hΨ.isReglued.isOpenEmbedding_source.continuous
      unfold collarTube
      fun_prop
    refine ⟨collarTube u '' (univ ×ˢ Metric.closedBall 0 (Real.exp (4 * Real.pi))),
      (isCompact_univ.prod (isCompact_closedBall _ _)).image h1, fun x hx => ?_⟩
    have h2 : 1 ≤ Real.exp (4 * Real.pi) := Real.one_le_exp (by positivity)
    obtain ⟨p, hp, rfl⟩ | ⟨b, s, w, hw, hw', rfl⟩ := (t.mem_inner_iff x).1 hx
    · refine mem_image_of_mem _ ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩
      have h3 : p.2.re = 0 ∧ |p.2.im| ≤ 1 := hp
      have h4 := Complex.norm_le_abs_re_add_abs_im p.2
      rw [h3.1, abs_zero, zero_add] at h4
      exact h4.trans (h3.2.trans h2)
    · refine mem_image_of_mem _ ⟨trivial, mem_closedBall_zero_iff.2 ?_⟩
      have h3 : ‖w⁻¹‖ ≤ 1 := by
        rw [norm_inv]
        exact inv_le_one_of_one_le₀ hw.le
      calc ‖fold w‖ = ‖w - w⁻¹‖ / 2 := by simp [fold]
        _ ≤ (‖w‖ + ‖w⁻¹‖) / 2 := by gcongr; exact norm_sub_le _ _
        _ ≤ Real.exp (4 * Real.pi) := by linarith
  have h : HasEnds (Y := fun _ : Fin 1 => K) (Y' := fun _ : Fin 1 => K) t.frame t.inner
      (fun _ => halfEarly t.entry) fun _ => halfLate t.exit :=
    { isOpen := t.isCut.isOpen_left
      source_incoming := fun _ => source_halfEarly hs'
      source_outgoing := fun _ => source_halfLate hs
      isPositive_incoming := fun _ => isPositive_halfEarly t.isPositive_entry
      isPositive_outgoing := fun _ => isPositive_halfLate t.isPositive_exit
      target_incoming := fun _ x hx => by
        obtain ⟨s, y, h0, h1, rfl⟩ := (mem_target_halfEarly hs').1 hx
        exact t.isCut.mem_left' () s y h0 h1
      target_outgoing := fun _ x hx => by
        obtain ⟨s, y, h0, h1, rfl⟩ := (mem_target_halfLate hs).1 hx
        exact t.isCut.mem_left () s y h0 h1
      isClosed_incoming := fun _ => isClosed_halfEarly hs' (t.isCut.notMem' ())
      isClosed_outgoing := fun _ => isClosed_halfLate hs (t.isCut.notMem ())
      disjoint := by
        rintro (i | i) (j | j) hij
        · exact (hij (congrArg _ (Subsingleton.elim i j))).elim
        · exact hd.mono inter_subset_left inter_subset_left
        · exact hd.symm.mono inter_subset_left inter_subset_left
        · exact (hij (congrArg _ (Subsingleton.elim i j))).elim
      isCompact := fun r hr => by
        have h1 := isCompact_of_isCut t.isCut hD hr
        rwa [inter_eq_self_of_subset_right hDi, iUnion_const, iUnion_const,
            ← iUnion_const (ι := Fin 1) (halfEarly _ '' _),
            ← iUnion_const (ι := Fin 1) (halfLate _ '' _)] at h1
      exists_mem_target := fun x hx => by
        have : LocallyConnectedSpace Y :=
          ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 3)) Y
        rcases t.isCut.exists_mem hx with h1 | ⟨y, hy, ⟨-, h1⟩ | ⟨-, h1⟩⟩
        · obtain ⟨r, hr⟩ := (hD.image continuous_fst).isBounded.subset_closedBall 0
          have h2 := hr (mem_image_of_mem _ (hDi (connectedComponentIn_subset _ _
            (h1 (mem_connectedComponent_line x (|r| + 1))))))
          rw [mem_closedBall_zero_iff, Real.norm_of_nonneg (by positivity)] at h2
          linarith [le_abs_self r]
        · exact ⟨y, hy, .inl ⟨0, (mem_target_halfEarly hs').2 ((mem_target_earlyEnd hs').1 h1)⟩⟩
        · exact ⟨y, hy, .inr ⟨0, (mem_target_halfLate hs).2 ((mem_target_lateEnd hs).1 h1)⟩⟩ }
  obtain ⟨y⟩ := (inferInstance : Nonempty K.Slice)
  exact h.exists_isEmbedded ⟨_, t.isCut.mem_left () (-2⁻¹) y (by norm_num) (by norm_num)⟩

include hΨ ha in
/-- **The rest of the cylinder, closed by the tubes, is the cylinder.** -/
theorem TubeCut.exists_isClosure_inner {t : TubeCut o u K e}
    {L : Bordism (Fin.cons K N) (Fin.cons K N)} (hL : t.IsOuter a L) :
    ∃ (C : Bordism N N) (R : Bordism (fun _ : Fin 1 => K) fun _ => K) (l : _) (l' : _) (f : _),
      C.IsClosure L R l l' ∧ C.IsEmbedded t.frame univ (fun i p => (p.1 - far - 2, a i p.2))
        (fun i p => (p.1 + far + 2, a i p.2)) f := by
  obtain ⟨R, b, hR⟩ := t.exists_isInner hΨ
  obtain ⟨f, hL⟩ := hL
  have hu : Injective u := hΨ.isReglued.isOpenEmbedding_source.injective
  obtain ⟨C, l, l', g, hC, hC'⟩ := exists_isClosure_of_isCut t.isCut t.isPositive_exit
    t.isPositive_entry (fun y y' hy => by
      rw [t.exit_apply _ ((t.isCut.source_eq ()).ge ⟨by simp, trivial⟩),
        t.entry_apply _ ((t.isCut.source_eq' ()).ge ⟨by simp, trivial⟩)] at hy
      exact Sum.inl_ne_inr (Prod.ext_iff.1 (hu (Prod.ext_iff.1 hy).2)).1) hL hR fun x => by
        obtain ⟨⟨i, z⟩, hz⟩ := ha.bijective.surjective x.2
        refine ⟨_, mem_connectedComponent_line x (-1 - far - 2), .inl ⟨i, (-1, z), ?_, ?_⟩⟩
        · norm_num
        · exact Prod.ext rfl hz
  exact ⟨C, R, l, l', g, hC, hC'⟩

end FurtherProofs.MonopoleKnot
