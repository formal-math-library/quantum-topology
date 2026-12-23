/-
Circles of curves in the plane, and the curves without one of them.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Innermost
import Canon.Lemmas.FurtherProofs.SingularCube.Plane.Remove

/-!
# Curves without one of their circles

Different circles of a curve are disjoint.  Without one of them, the curve has the other circles and
the marked points on them.  As a circle with nothing inside can be removed, there is an induction
over the circles.

## Main results

* `FurtherProofs.SingularCube.IsCircleOf.eq_or_disjoint`
* `FurtherProofs.SingularCube.IsCircleOf.sdiff_iff`
* `FurtherProofs.SingularCube.IsPicture.induction_on`
-/

open Set Jordan

namespace FurtherProofs.SingularCube

variable {Z C D : Set ℂ}

namespace IsCircleOf

private theorem subset_of_mem (hC : IsCircleOf Z C) (hD : IsCircleOf Z D) {z : ℂ} (hz : z ∈ C)
    (hz' : z ∈ D) : C ⊆ D := fun w hw => by
  by_contra hw'
  obtain ⟨v, -, hv, hv'⟩ := isPreconnected_closed_iff.1 hC.isJordanCurve.isPreconnected D (Z \ D)
    hD.isJordanCurve.isCompact.isClosed hD.isClosed
      (fun v hv => or_iff_not_imp_left.2 fun h => ⟨hC.subset hv, h⟩) ⟨z, hz, hz'⟩
        ⟨w, hw, hC.subset hw, hw'⟩
  exact hv'.2 hv

/-- **Different circles are disjoint.** -/
theorem eq_or_disjoint (hC : IsCircleOf Z C) (hD : IsCircleOf Z D) : C = D ∨ Disjoint C D := by
  refine or_iff_not_imp_right.2 fun h => ?_
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 h
  exact (hC.subset_of_mem hD hz hz').antisymm (hD.subset_of_mem hC hz' hz)

/-- **The circles of a curve without one of them.** -/
theorem sdiff_iff (hC : IsCircleOf Z C) : IsCircleOf (Z \ C) D ↔ IsCircleOf Z D ∧ D ≠ C := by
  refine ⟨fun h => ⟨hC.of_sdiff h, ?_⟩, fun ⟨h, hne⟩ =>
    ⟨h.isJordanCurve, fun z hz => ⟨h.subset hz, fun hz' => ?_⟩, ?_⟩⟩
  · rintro rfl
    obtain ⟨z, hz⟩ := h.isJordanCurve.nonempty
    exact (h.subset hz).2 hz
  · exact hne ((h.eq_or_disjoint hC).resolve_right fun h' => h'.le_bot ⟨hz, hz'⟩)
  · convert hC.isClosed.inter h.isClosed using 1
    ext z
    simp only [mem_sdiff, mem_inter_iff]
    tauto

end IsCircleOf

theorem AreMarked.univ {X : Type*} {V S : X → Set ℂ} (h : AreMarked V S Z) :
    AreMarked (fun x : (univ : Set X) => V x) (fun x => S x) Z :=
  ⟨fun x => h.isOpen x, fun x => h.nonempty x, fun x => h.inter_eq x, fun x => h.exists_circle x,
    fun hC => (h.exists_point hC).imp' (fun x => ⟨x, trivial⟩) fun _ => id⟩

/-- The marked points on the other circles mark the curve without one of its circles. -/
theorem AreMarked.sdiff {X : Type*} {V S : X → Set ℂ} {P : Set X}
    (h : AreMarked (fun x : P => V x) (fun x => S x) Z) (hC : IsCircleOf Z C) :
    AreMarked (fun x : {x ∈ P | ¬S x ⊆ C} => V x) (fun x => S x) (Z \ C) where
  isOpen x := h.isOpen ⟨x, x.2.1⟩
  nonempty x := h.nonempty ⟨x, x.2.1⟩
  inter_eq x := by
    obtain ⟨D, hD, hx⟩ := h.exists_circle ⟨x, x.2.1⟩
    have h1 := (hD.eq_or_disjoint hC).resolve_left fun h' => x.2.2 (h' ▸ hx)
    rw [sdiff_eq, inter_right_comm, h.inter_eq ⟨x, x.2.1⟩]
    exact inter_eq_left.2 (h1.mono_left hx).subset_compl_right
  exists_circle x := by
    obtain ⟨D, hD, hx⟩ := h.exists_circle ⟨x, x.2.1⟩
    exact ⟨D, hC.sdiff_iff.2 ⟨hD, fun h' => x.2.2 (h' ▸ hx)⟩, hx⟩
  exists_point {D} hD := by
    obtain ⟨hD, hne⟩ := hC.sdiff_iff.1 hD
    obtain ⟨x, hx⟩ := h.exists_point hD
    obtain ⟨z, hz⟩ := h.nonempty x
    exact ⟨⟨x, x.2, fun h' => ((hD.eq_or_disjoint hC).resolve_left hne).le_bot ⟨hx hz, h' hz⟩⟩, hx⟩

/-- Two curves whose functions increase or decrease. -/
theorem areInOrder_of_le {o f g : ℂ → ℝ} (hf : IsPicture o f) (hg : IsPicture o g)
    (h : f ≤ g ∨ g ≤ f) : AreInOrder o (f ⁻¹' {0}) (f ⁻¹' {0}) (g ⁻¹' {0}) :=
  ⟨f, f, g, hf, hf, hg, rfl, rfl, rfl, h.imp (fun h => ⟨le_rfl, h⟩) fun h => ⟨h, le_rfl⟩⟩

/-- The number of the circles of a curve without one of them. -/
theorem IsCircleOf.ncard_sdiff_add_one (hC : IsCircleOf Z C) (h : {D | IsCircleOf Z D}.Finite) :
    {D | IsCircleOf (Z \ C) D}.ncard + 1 = {D | IsCircleOf Z D}.ncard := by
  rw [← Set.ncard_sdiff_singleton_add_one (s := {D | IsCircleOf Z D}) hC h]
  exact congrArg (Set.ncard · + 1) (ext fun D => hC.sdiff_iff)

/-- **Induction over circles.**  All curves arise from those without circles by births of circles
with nothing inside. -/
theorem IsPicture.induction_on {o f : ℂ → ℝ} {p : Set ℂ → Prop} (hf : IsPicture o f)
    (h0 : ∀ {f}, IsPicture o f → (∀ C, ¬IsCircleOf (f ⁻¹' {0}) C) → p (f ⁻¹' {0}))
    (h1 : ∀ {Z C}, IsCircleOf (Z ∪ C) C → Disjoint (cell C) Z → AreInOrder o Z Z (Z ∪ C) → p Z →
      p (Z ∪ C)) : p (f ⁻¹' {0}) := by
  induction hn : {C | IsCircleOf (f ⁻¹' {0}) C}.ncard generalizing f with
  | zero =>
    rw [Set.ncard_eq_zero hf.finite] at hn
    exact h0 hf fun C hC => hn.subset hC
  | succ n ih =>
    obtain ⟨C, hC⟩ := Set.nonempty_of_ncard_ne_zero (hn.trans_ne n.succ_ne_zero)
    obtain ⟨D, hD, -, h2⟩ := hf.exists_innermost hC
    obtain ⟨φ, hφ, h3, -, h4⟩ := hf.exists_remove hD h2 isClosed_empty (disjoint_empty _)
    have h5 : f ⁻¹' {0} = (f + φ) ⁻¹' {0} ∪ D := by rw [h3, sdiff_union_of_subset hD.subset]
    have h7 := hD.ncard_sdiff_add_one hf.finite
    rw [← h3, hn, Nat.add_right_cancel_iff] at h7
    have h6 := areInOrder_of_le hφ hf (h4.imp (fun h => add_le_of_nonpos_right h.1)
      fun h => le_add_of_nonneg_right h.1)
    rw [h5] at hD h6 ⊢
    refine h1 hD ?_ h6 (ih hφ h7)
    rw [h3]
    exact disjoint_union_left.2 ⟨h2.mono_right sdiff_subset, disjoint_sdiff_right⟩

end FurtherProofs.SingularCube
