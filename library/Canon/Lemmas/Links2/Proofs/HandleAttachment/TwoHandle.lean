/-
Two-handles attached along an annulus of a surface, in the proofs and officially.
-/
import Canon.Lemmas.FloerLinks.Greene.Recognition.TwoHandle
import Canon.Published2.HandleAttachment.Basic

/-!
# Two-handles attached along an annulus

The proofs attach a handle `D² × [-1, 1]` to a subset `H` of a three-manifold along an annulus
`(t, x) ↦ a (t, x)`, which has the period `2π` in `t`, and read the result in a space that may be
larger.  Officially the annulus is a map of `S¹ × [-1, 1]` to `H`, and the result is the whole
space.

## Main results

* `Published2.Links.HandleAttachment.exists_attachingMap`: an annulus is an attaching map.
* `Published2.Links.HandleAttachment.isHandleAttached_iff`: the attachments agree.
* `Published2.Links.HandleAttachment.handleBoundary_eq`: the new boundaries agree.
-/

open FloerLinks.Greene Metric Set Topology

namespace Published2.Links.HandleAttachment

variable {X Y : Type*} [TopologicalSpace Y] [TopologicalSpace X] {H : Set Y} {a : ℝ → ℝ → Y}

/-- The interval of the handle is the unit ball of the line. -/
def interval : closedBall (0 : ℝ) 1 ≃ₜ Icc (-1 : ℝ) 1 :=
  Homeomorph.setCongr (by simp [Real.closedBall_eq_Icc])

/-- The point of the unit circle with a given angle. -/
noncomputable def anglePoint (t : ℝ) : sphere (0 : ℂ) 1 :=
  ⟨Circle.exp t, mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩

/-- Every point of the unit circle has an angle. -/
theorem exists_anglePoint_eq (z : ℂ) (hz : ‖z‖ = 1) : ∃ t, (anglePoint t : ℂ) = z :=
  ⟨Complex.arg z, congrArg Subtype.val (Circle.exp_arg ⟨z, mem_sphere_zero_iff_norm.2 hz⟩)⟩

omit [TopologicalSpace Y] in
/-- The annulus of the proofs is given by a map of the attaching region. -/
theorem exists_attachingMap (hper : ∀ t x, a (t + 2 * Real.pi) x = a t x)
    (hH : ∀ t x, |x| ≤ 1 → a t x ∈ H) :
    ∃ φ : sphere (0 : ℂ) 1 × closedBall (0 : ℝ) 1 → H,
      ∀ t (x : closedBall (0 : ℝ) 1), (φ (anglePoint t, x) : Y) = a t x := by
  refine ⟨fun p => ⟨a (Complex.arg p.1) p.2, hH _ _ (mem_closedBall_zero_iff.1 p.2.2)⟩,
    fun t x => ?_⟩
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  show a (Complex.arg (Circle.exp t)) x = a t x
  rw [hm]
  exact Function.Periodic.int_mul (f := fun s => a s x) (fun s => hper s x) m t

variable {φ : sphere (0 : ℂ) 1 × closedBall (0 : ℝ) 1 → H}
  (hφ : ∀ t (x : closedBall (0 : ℝ) 1), (φ (anglePoint t, x) : Y) = a t x)
  (g : H → X) (d : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X)

include hφ in
/-- **The attachments of a two-handle agree**: let the annulus `a` lie in a part `N` of the piece,
such as its boundary. The handle `d` is attached to the piece `g` along `a` in the proofs exactly if
the union of the two is closed and arises officially by attaching one handle along the map `φ` that
belongs to `a`, where `N` is the boundary of the piece. -/
theorem isHandleAttached_iff {N : Set H} (hN : ∀ p, φ p ∈ N) :
    IsHandleAttached H a g d ↔ IsClosed (range g ∪ range d) ∧
      HandleAttachment.IsAttachment (fun _ : Fin 1 => φ)
        (codRestrict g (range g ∪ range d) fun y => .inl ⟨y, rfl⟩) (fun _ =>
          codRestrict (d ∘ Prod.map id interval) (range g ∪ range d) fun _ => .inr ⟨_, rfl⟩) N := by
  let e := (Homeomorph.refl (closedBall (0 : ℂ) 1)).prodCongr interval
  constructor
  · intro h
    have hZ := h.isClosedEmbedding_piece.isClosed_range.union
      h.isClosedEmbedding_handle.isClosed_range
    refine ⟨hZ, hZ.isClosedEmbedding_subtypeVal.of_comp_iff.1 h.isClosedEmbedding_piece,
      fun _ => hZ.isClosedEmbedding_subtypeVal.of_comp_iff.1
        (h.isClosedEmbedding_handle.comp e.isClosedEmbedding), fun _ => hN,
      fun _ x y => Subtype.ext ?_,
      fun _ p z hz => ?_, fun i j hij => absurd (Subsingleton.elim i j) hij,
      eq_univ_of_forall ?_⟩
    · obtain ⟨t, ht⟩ := exists_anglePoint_eq x (mem_sphere_zero_iff_norm.1 x.2)
      obtain rfl : anglePoint t = x := Subtype.ext ht
      exact (h.glue t (interval y) _ ⟨anglePoint t, _⟩ (hφ t y) rfl).symm
    · obtain ⟨t, -, ht⟩ := h.meet z p.1 (interval p.2) (congrArg Subtype.val hz).symm
      rw [ht, Circle.norm_coe]
    · rintro ⟨_, ⟨y, rfl⟩ | ⟨p, rfl⟩⟩
      · exact .inl ⟨y, rfl⟩
      · exact .inr (mem_iUnion.2 ⟨0, e.symm p, Subtype.ext (congrArg d (e.apply_symm_apply p))⟩)
  · rintro ⟨hZ, h⟩
    refine ⟨hZ.isClosedEmbedding_subtypeVal.comp h.isClosedEmbedding_base, ?_, ?_, ?_⟩
    · have := (hZ.isClosedEmbedding_subtypeVal.comp (h.isClosedEmbedding_handle 0)).comp
        e.symm.isClosedEmbedding
      refine (funext fun p => ?_ : _ = d) ▸ this
      exact congrArg d (e.apply_symm_apply p)
    · intro t x y z hy hz
      have hg := congrArg Subtype.val (h.glue 0 (anglePoint t) (interval.symm x))
      have hφy : φ (anglePoint t, interval.symm x) = y := Subtype.ext ((hφ t _).trans hy.symm)
      rw [hφy] at hg
      exact hg.symm.trans
        (congrArg d (Prod.ext (Subtype.ext hz.symm) (interval.apply_symm_apply x)))
    · intro y z x hyz
      have hz := h.norm_eq_one 0 (z, interval.symm x) y (Subtype.ext hyz.symm)
      obtain ⟨t, ht⟩ := exists_anglePoint_eq z hz
      refine ⟨t, ?_, ht.symm⟩
      have hg := h.glue 0 (anglePoint t) (interval.symm x)
      have hd : d (⟨anglePoint t, sphere_subset_closedBall (anglePoint t).2⟩, x) = g y :=
        (congrArg (fun w => d (w, x)) (Subtype.ext ht)).trans hyz.symm
      exact (h.isClosedEmbedding_base.injective (hg.symm.trans (Subtype.ext hd))) ▸ hφ t _

omit [TopologicalSpace X] in
include hφ in
/-- **The new boundaries agree**: in the proofs the boundary of the piece is its frontier. -/
theorem handleBoundary_eq :
    handleBoundary H a g d = HandleAttachment.newBoundary (fun _ : Fin 1 => φ) g
      (fun _ => d ∘ Prod.map id interval) {y | (y : Y) ∈ frontier H} := by
  refine congrArg₂ (· ∪ ·) (congrArg (g '' ·) (Set.ext fun y => and_congr_right fun _ => ?_)) ?_
  · refine ⟨fun h hy => ?_, fun h t x hx hy => h (mem_iUnion.2 ⟨0, (anglePoint t,
      ⟨x, mem_closedBall_zero_iff.2 hx.le⟩), hx, Subtype.ext ((hφ t _).trans hy.symm)⟩)⟩
    obtain ⟨_, ⟨z, x⟩, hx, hzx⟩ := mem_iUnion.1 hy
    obtain ⟨t, ht⟩ := exists_anglePoint_eq z (mem_sphere_zero_iff_norm.1 z.2)
    refine h t x hx ?_
    rw [← hzx, ← hφ t x, show anglePoint t = z from Subtype.ext ht]
  · rw [iUnion_const]
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, interval.symm p.2), hp, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨(p.1, interval p.2), hp, rfl⟩

end Published2.Links.HandleAttachment
