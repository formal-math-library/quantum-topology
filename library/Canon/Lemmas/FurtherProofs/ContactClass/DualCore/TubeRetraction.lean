/-
The retraction of the complement of a knot to the complement of its open tube.
-/
import Canon.Lemmas.Knot.TubeTopology

/-!
# The retraction off an open tube

The points of the tube of a knot, except for the knot, are pushed along the radii to the boundary
torus; all other points stay.

## Main results

* `FurtherProofs.ContactClass.DualCore.exists_tube_retraction`
-/

open scoped Manifold
open Set Topology Filter

noncomputable section

namespace FurtherProofs.ContactClass.DualCore

/-- A point of the plane is pushed out to the unit circle, if it lies inside. -/
def pushOut (w : ℂ) : ℂ := (min 1 ‖w‖)⁻¹ • w

/-- Outside the open unit disc nothing moves. -/
theorem pushOut_of_one_le {w : ℂ} (hw : 1 ≤ ‖w‖) : pushOut w = w := by
  rw [pushOut, min_eq_left hw, inv_one, one_smul]

/-- The points of the disc go to the unit circle. -/
theorem norm_pushOut_of_le {w : ℂ} (h0 : w ≠ 0) (hw : ‖w‖ ≤ 1) : ‖pushOut w‖ = 1 := by
  rw [pushOut, min_eq_right hw, norm_smul, norm_inv, norm_norm,
    inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]

/-- No point except for the centre ends inside. -/
theorem one_le_norm_pushOut {w : ℂ} (h0 : w ≠ 0) : 1 ≤ ‖pushOut w‖ := by
  rcases le_total ‖w‖ 1 with h | h
  · exact (norm_pushOut_of_le h0 h).ge
  · rwa [pushOut_of_one_le h]

/-- Off the centre the push is continuous. -/
theorem continuousAt_pushOut {w : ℂ} (h0 : w ≠ 0) : ContinuousAt pushOut w :=
  ((continuous_const.min continuous_norm).continuousAt.inv₀
    (lt_min one_pos (norm_pos_iff.2 h0)).ne').smul continuousAt_id

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {K : Knot.Link (𝓡 3) M 1} (T : Knot.Tube K) {U : Set M}

open Classical in
/-- The points of the tube are pushed out along the radii. -/
def pushOff (x : M) : M :=
  if h : ∃ p : ℝ × ℂ, T 0 p = x then T 0 (h.choose.1, pushOut h.choose.2) else x

/-- In the coordinates of the tube only the second one moves. -/
theorem pushOff_apply (t : ℝ) (w : ℂ) : pushOff T (T 0 (t, w)) = T 0 (t, pushOut w) := by
  have h : ∃ p : ℝ × ℂ, T 0 p = T 0 (t, w) := ⟨_, rfl⟩
  rw [pushOff, dif_pos h]
  obtain ⟨-, h1, h2⟩ := T.apply_eq_iff.1 h.choose_spec
  exact T.apply_eq_iff.2 ⟨rfl, congrArg pushOut h1, h2⟩

/-- Off the open tube nothing moves. -/
theorem pushOff_eq_self {x : M} (hx : x ∉ T.openTube) : pushOff T x = x := by
  by_cases h : ∃ p : ℝ × ℂ, T 0 p = x
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    rw [T.apply_mem_openTube_iff, not_lt] at hx
    rw [pushOff_apply, pushOut_of_one_le hx]
  · exact dif_neg h

variable [T2Space M]

/-- Off the knot the push is continuous. -/
theorem continuousAt_pushOff {x : M} (hx : x ∉ range (K 0)) : ContinuousAt (pushOff T) x := by
  by_cases h : ∃ p : ℝ × ℂ, T 0 p = x
  · obtain ⟨⟨t, w⟩, rfl⟩ := h
    have hw : w ≠ 0 := by
      rintro rfl
      exact hx ⟨t, (T.core 0 t).symm⟩
    have h1 : Tendsto (fun p : ℝ × ℂ => pushOff T (T 0 p)) (𝓝 (t, w))
        (𝓝 (pushOff T (T 0 (t, w)))) := by
      have h2 : (fun p : ℝ × ℂ => pushOff T (T 0 p)) = fun p => T 0 (p.1, pushOut p.2) :=
        funext fun p => pushOff_apply T p.1 p.2
      rw [h2, pushOff_apply]
      exact (T.continuous 0).continuousAt.comp (f := fun p : ℝ × ℂ => (p.1, pushOut p.2))
        (continuousAt_fst.prodMk (ContinuousAt.comp (f := Prod.snd) (continuousAt_pushOut hw)
          continuousAt_snd))
    exact (tendsto_map'_iff.2 h1).mono_left ((T.isOpenMap 0).nhds_le _)
  · have h1 : x ∉ T.closedTube := fun h1 => by
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h1
      exact h ⟨p, by rwa [Subsingleton.elim i 0] at hp⟩
    refine continuousAt_id.congr ?_
    filter_upwards [T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds h1] with y hy
    refine (pushOff_eq_self T fun h2 => hy ?_).symm
    rw [T.closedTube_eq]
    exact .inl h2

/-- A piece without the knot retracts to the piece without the open tube. -/
theorem exists_tube_retraction (hT : T.closedTube ⊆ U) :
    ∃ ρ : C(↥(U \ range (K 0)), ↥(U \ T.openTube)),
      ∀ x : ↥(U \ range (K 0)), (x : M) ∉ T.openTube → (ρ x : M) = x := by
  have hmem : ∀ x : ↥(U \ range (K 0)), pushOff T x ∈ U \ T.openTube := by
    rintro ⟨x, hxU, hxK⟩
    by_cases h : ∃ p : ℝ × ℂ, T 0 p = x
    · obtain ⟨⟨t, w⟩, rfl⟩ := h
      have hw : w ≠ 0 := by
        rintro rfl
        exact hxK ⟨t, (T.core 0 t).symm⟩
      refine ⟨?_, ?_⟩
      · rcases le_total ‖w‖ 1 with h | h
        · rw [pushOff_apply]
          exact hT (mem_iUnion.2 ⟨0, _, ⟨mem_univ _, mem_closedBall_zero_iff.2
            (norm_pushOut_of_le hw h).le⟩, rfl⟩)
        · rwa [pushOff_apply, pushOut_of_one_le h]
      · rw [pushOff_apply, T.apply_mem_openTube_iff, not_lt]
        exact one_le_norm_pushOut hw
    · rw [show pushOff T x = x from dif_neg h]
      refine ⟨hxU, fun h1 => ?_⟩
      obtain ⟨i, p, -, hp⟩ := mem_iUnion.1 h1
      exact h ⟨p, by rwa [Subsingleton.elim i 0] at hp⟩
  exact ⟨⟨fun x => ⟨_, hmem x⟩, (continuous_iff_continuousAt.2 fun x =>
    (continuousAt_pushOff T x.2.2).comp continuousAt_subtype_val).subtype_mk _⟩,
      fun x hx => pushOff_eq_self T hx⟩

end FurtherProofs.ContactClass.DualCore

end
