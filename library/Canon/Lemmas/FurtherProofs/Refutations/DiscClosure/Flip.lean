/-
The three-manifold of two surfaces with a hole, glued with fibres and boundary circles exchanged.
-/
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.FurtherProofs.InstantonKnot.Handle.Surface
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Bowl
import Canon.Lemmas.FurtherProofs.Refutations.DiscClosure.Hole

/-!
# A flip manifold

Let `f` be a function on a closed surface `A` that is positive in a disc only, and let `b` be the
function `bowl` of the torus.  The points of the product with `f = b` make up a
closed three-manifold.  Where `b` is small it is the product of the surface with a hole and a circle
about the point `s = t = 0`, and where `f` is positive it is the product of a circle in `A` and the
torus with a hole.

## Main definitions

* `FurtherProofs.DiscClosure.Hole.flip`: the three-manifold.
-/

open Set Metric Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.DiscClosure

namespace Hole

variable {g : ℕ} {A : Type} [TopologicalSpace A] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) A]
  (h : Hole g A)

/-- The difference of the two functions. -/
def defect (p : A × Circle × Circle) : ℝ := h.depth p.1 - bowl p.2

/-- The closed three-manifold on which both functions agree. -/
def flip : Set (A × Circle × Circle) := Manifold.zeroSet fun _ : Fin 1 => h.defect

variable {h}

/-- The points of the manifold are those at which the two functions agree. -/
theorem mem_flip_iff {p : A × Circle × Circle} : p ∈ h.flip ↔ h.depth p.1 = bowl p.2 :=
  ⟨fun hp => sub_eq_zero.1 (hp 0), fun hp _ => sub_eq_zero.2 hp⟩

variable (h) in
/-- The difference of the two functions is smooth. -/
theorem contMDiff_defect :
    ContMDiff ((𝓡 2).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) ∞ h.defect :=
  (h.contMDiff_depth.comp contMDiff_fst).sub (contMDiff_bowl.comp contMDiff_snd)

variable (h) in
/-- The manifold is a regular zero set. -/
theorem isRegularZeroSet [IsManifold (𝓡 2) ∞ A] :
    Manifold.IsRegularZeroSet ((𝓡 2).prod ((𝓡 1).prod (𝓡 1))) 3 fun _ : Fin 1 => h.defect where
  contMDiff _ := h.contMDiff_defect
  isInteriorPoint _ _ := BoundarylessManifold.isInteriorPoint
  finrank_eq := by simp [Module.finrank_prod]
  surjective := by
    rintro ⟨x, y⟩ hp w
    have h0 : h.depth x = bowl y := mem_flip_iff.1 hp
    have hd := (h.contMDiff_defect (x, y)).mdifferentiableAt (by simp)
    suffices h : ∃ v, mfderiv ((𝓡 2).prod ((𝓡 1).prod (𝓡 1))) 𝓘(ℝ, ℝ) h.defect (x, y) v = w 0 by
      obtain ⟨v, hv⟩ := h
      exact ⟨v, fun l => by rw [Subsingleton.elim l 0]; exact hv⟩
    rcases (h.depth_nonneg x).eq_or_lt with h1 | h1
    · obtain ⟨p, rfl⟩ := exists_torusPoint y
      refine InstantonKnot.Handle.Ball.exists_mfderiv_eq (g := fun p => (x, torusPoint p)) hd
        (mdifferentiableAt_const.prodMk ((contMDiff_torusPoint p).mdifferentiableAt (by simp)))
        (h := fun p => h.depth x - bowl (torusPoint p)) (.of_forall fun p => rfl) (fun h2 => ?_) _
      rw [((hasFDerivAt_bowl p).const_sub _).fderiv, neg_eq_zero] at h2
      have h3 : Real.sin p.1 = 0 := by simpa using DFunLike.congr_fun h2 (1, 0)
      have h4 : Real.sin p.2 = 0 := by simpa using DFunLike.congr_fun h2 (0, 1)
      rw [← h1, bowl_torusPoint] at h0
      rcases Real.sin_eq_zero_iff_cos_eq.1 h3 with h3 | h3 <;>
        rcases Real.sin_eq_zero_iff_cos_eq.1 h4 with h4 | h4 <;> rw [h3, h4] at h0 <;>
          norm_num at h0
    · have h2 : h.depth x ∈ Ioo (0 : ℝ) 8 := ⟨h1, by linarith [bowl_le y]⟩
      have h3 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞ (fun u : ℝ => h.point (h.angle x, u)) (h.depth x) :=
        (h.contMDiffOn_point.contMDiffAt ((isOpen_Ioo.preimage continuous_snd).mem_nhds h2)).comp _
          (contMDiffAt_const.prodMk contMDiffAt_id)
      have h4 : h.point (h.angle x, h.depth x) = x := h.point_angle x h2
      rw [← h4] at hd ⊢
      refine InstantonKnot.Handle.Ball.exists_mfderiv_eq
        (g := fun u : ℝ => (h.point (h.angle x, u), y)) hd
        ((h3.mdifferentiableAt (by simp)).prodMk mdifferentiableAt_const)
        (h := fun u => u - bowl y) ?_ (fun h5 => ?_) _
      · filter_upwards [isOpen_Ioo.mem_nhds h2] with u hu
        exact congrArg (· - bowl y) (h.depth_point _ u hu)
      · have h6 := ((hasFDerivAt_id (h.depth x)).sub_const (bowl y)).fderiv.symm.trans h5
        exact one_ne_zero (DFunLike.congr_fun h6 (1 : ℝ))

/-! ### Coordinates where the function is positive -/

variable (h) in
/-- The point with an angle in the disc and a place on the torus. -/
def spot (q : Circle × Circle × Circle) (hq : 0 < bowl q.2) : h.flip :=
  ⟨(h.point (q.1, bowl q.2), q.2),
    mem_flip_iff.2 (h.depth_point _ _ ⟨hq, by linarith [bowl_le q.2]⟩)⟩

instance : Nonempty h.flip := ⟨h.spot (1, -1, -1) (by norm_num [bowl])⟩

open Classical in
variable (h) in
/-- The same as a function that is defined everywhere. -/
def spotAt (q : Circle × Circle × Circle) : h.flip :=
  if hq : 0 < bowl q.2 then h.spot q hq else Classical.arbitrary _

/-- The coordinates of the point with a given angle and place. -/
theorem coe_spotAt {q : Circle × Circle × Circle} (hq : 0 < bowl q.2) :
    (h.spotAt q : A × Circle × Circle) = (h.point (q.1, bowl q.2), q.2) := by
  rw [spotAt, dif_pos hq]
  rfl

/-- Where the function is positive, these are coordinates. -/
theorem spotAt_angle {p : h.flip} (hp : 0 < bowl p.1.2) : h.spotAt (h.angle p.1.1, p.1.2) = p := by
  have h1 := mem_flip_iff.1 p.2
  refine Subtype.ext ((coe_spotAt hp).trans (Prod.ext ?_ rfl))
  rw [← h1] at hp ⊢
  exact h.point_angle _ ⟨hp, by linarith [bowl_le p.1.2]⟩

section Manifold

variable [IsManifold (𝓡 2) ∞ A]

instance : ChartedSpace (EuclideanSpace ℝ (Fin 3)) h.flip := h.isRegularZeroSet.chartedSpace

instance : IsManifold (𝓡 3) ∞ h.flip := h.isRegularZeroSet.isManifold

instance [CompactSpace A] : CompactSpace h.flip :=
  isCompact_iff_compactSpace.1 h.isRegularZeroSet.isClosed.isCompact

/-- The inclusion of the manifold is smooth. -/
theorem contMDiff_val :
    ContMDiff (𝓡 3) ((𝓡 2).prod ((𝓡 1).prod (𝓡 1))) ∞ (Subtype.val : h.flip → _) :=
  h.isRegularZeroSet.contMDiff_val

variable (h) in
/-- The point depends smoothly on its angle and place. -/
theorem contMDiffOn_spotAt :
    ContMDiffOn ((𝓡 1).prod ((𝓡 1).prod (𝓡 1))) (𝓡 3) ∞ h.spotAt {q | 0 < bowl q.2} := by
  refine h.isRegularZeroSet.contMDiffOn_of_comp_val (ContMDiffOn.congr ?_ fun q hq => coe_spotAt hq)
  refine ContMDiffOn.prodMk (h.contMDiffOn_point.comp (ContMDiff.contMDiffOn ?_) fun q hq => ?_)
    contMDiff_snd.contMDiffOn
  · exact contMDiff_fst.prodMk (contMDiff_bowl.comp contMDiff_snd)
  · exact ⟨hq, by linarith [bowl_le q.2]⟩

end Manifold

end Hole

end FurtherProofs.DiscClosure

-- Where this file says that a published claim fails, it means our formal reading of it. No mathematician has checked this.
