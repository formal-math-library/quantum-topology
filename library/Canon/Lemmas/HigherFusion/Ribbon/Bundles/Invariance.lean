import Canon.Lemmas.Analysis.TangentInvariance
import Canon.Lemmas.Analysis.TrajectoryFlow
import Canon.Lemmas.HigherFusion.Ribbon.Bundles.Vectors

/-!
# Flows on families of manifolds with walls

The trajectories of a smooth field that is tangent to a family of manifolds with walls, and to the
walls, stay in the manifolds as long as they lie over the parameters of the family, and do not enter
or leave the walls.

## Main results

* `HigherFusion.FramedFamily.mem_of_isTrajectory`
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace HigherFusion.FramedFamily

open ParameterSpace

variable {Q : ParameterSpace} {W : FramedFamily Q} {B : Set Q.Point} {w : Q.Points W.dim}
  {m : Set ℝ × Set ℝ} {φ : (Fin W.dim → ℝ) × Q.Vec → Fin 3 → ℝ}
  {κ : (Fin 3 → ℝ) × Q.Vec → Fin W.dim → ℝ}

/-- A set that is given near a point by a condition on its vectors. -/
theorem eventually_mem_image {S : Set (Q.Points W.dim)} {p : (Fin W.dim → ℝ) × Q.Vec → Prop}
    (h : ∀ᶠ z in 𝓝 w, z ∈ S ↔ z.2 ∈ B ∧ p (Q.toVec z)) :
    ∀ᶠ v in 𝓝 (Q.toVec w), v ∈ Q.toVec '' S ↔ v.2 ∈ Q.vec '' B ∧ p v := by
  filter_upwards [eventually_nhds_toVec h] with v hv
  rw [mem_image_toVec, hv]
  constructor
  · rintro ⟨h1, h2, h3⟩
    rw [toVec_ofVec h1] at h3
    exact ⟨⟨_, h2, congrArg Prod.snd (toVec_ofVec h1)⟩, h3⟩
  · rintro ⟨⟨s, hs, h1⟩, h3⟩
    have h2 : v.2 ∈ range Q.vec := ⟨s, h1⟩
    refine ⟨h2, ?_, (toVec_ofVec h2).symm ▸ h3⟩
    change Q.retract v.2 ∈ B
    rwa [← h1, Q.retract_vec]

/-- Near a point of a wall the wall is a hyperplane in the coordinates of the chart. -/
theorem IsChartAt.eventually_mem_wall (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.wall) :
    ∀ᶠ v in 𝓝 (Q.toVec w), v ∈ Q.toVec '' W.wall ↔
      v.2 ∈ Q.vec '' B ∧ φ v 2 = 0 ∧ κ (φ v, v.2) = v.1 := by
  have h1 := (h.mem_wall.self_of_nhds.1 hw).2
  have h2 : m.2 = {0} ∧ (0 : ℝ) ∈ m.1 := by
    have := h.mem_wallModels
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at this
    rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all
  refine eventually_mem_image ?_
  filter_upwards [h.mem_space, h.mem_wall] with z h3 h4
  rw [h4, h3, h2.1, mem_singleton_iff]
  constructor
  · exact fun h => ⟨h.1.1, h.2, h.1.2.2⟩
  · exact fun h => ⟨⟨h.1, h.2.1 ▸ h2.2, h.2.2⟩, h.2.1⟩

/-- Near a point outside the walls the manifold is a linear space in the coordinates of the
chart. -/
theorem IsChartAt.eventually_mem_space (h : W.IsChartAt B w m φ κ) (hw : w ∈ W.space)
    (hw' : w ∉ W.wall) : ∀ᶠ v in 𝓝 (Q.toVec w), v ∈ Q.toVec '' W.space ↔
      v.2 ∈ Q.vec '' B ∧ κ (φ v, v.2) = v.1 := by
  have h1 := (h.mem_space.self_of_nhds.1 hw).2.1
  have h2 : φ (Q.toVec w) 2 ∉ m.2 := fun h' => hw' (h.mem_wall.self_of_nhds.2 ⟨hw, h'⟩)
  have h3 : m.1 ∈ 𝓝 (φ (Q.toVec w) 2) := by
    have := h.mem_wallModels
    simp only [wallModels, mem_insert_iff, mem_singleton_iff] at this
    rcases this with rfl | rfl | rfl | rfl | rfl
    · exact univ_mem
    · exact univ_mem
    · exact Ici_mem_nhds (lt_of_le_of_ne h1 fun h => h2 h.symm)
    · exact Iic_mem_nhds (lt_of_le_of_ne h1 h2)
    · exact absurd h1 h2
  have h4 : ContinuousAt (fun z => φ (Q.toVec z) 2) w :=
    (continuous_apply 2).continuousAt.comp
      (h.contDiffAt.self_of_nhds.continuousAt.comp continuous_toVec.continuousAt)
  refine eventually_mem_image ?_
  filter_upwards [h.mem_space, h4 h3] with z h5 h6
  rw [h5]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h => ⟨h.1, h6, h.2⟩⟩

section

variable {X : (Fin W.dim → ℝ) × Q.Vec → (Fin W.dim → ℝ) × Q.Vec}
  {γ : ℝ → (Fin W.dim → ℝ) × Q.Vec} {a b τ : ℝ}
  (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt B w m φ κ) (hsub : W.wall ⊆ W.space)
  (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (X (γ t)) t) (hγB : ∀ t ∈ Icc a b, (γ t).2 ∈ Q.vec '' B)
  (hτ : τ ∈ Icc a b)

include hW hsub hγ hγB hτ

/-- Trajectories of a field tangent to the walls do not leave them. -/
theorem eventually_mem_wall
    (hXw : ∀ v ∈ Q.toVec '' W.wall, X v ∈ Submodule.span ℝ (tangentConeAt ℝ (Q.toVec '' W.wall) v))
    (hX : ContDiffAt ℝ ∞ X (γ τ)) (h : γ τ ∈ Q.toVec '' W.wall) :
    ∀ᶠ t in 𝓝[Icc a b] τ, γ t ∈ Q.toVec '' W.wall := by
  obtain ⟨w, hw, hwγ⟩ := h
  obtain ⟨m, φ, κ, hc⟩ := hW w (hsub hw)
  refine TangentFlow.eventually_mem_of_chart (S := Q.toVec '' W.wall) (w := Q.toVec w)
    (l := .proj 2) (e := Pi.single 2 1) ⟨w, hw, rfl⟩
    (fun y => by simp) hc.contDiffAt.self_of_nhds hc.contDiffAt_symm.self_of_nhds hc.left_inv
      (hc.eventually_mem_wall hw) (hwγ ▸ hX) hXw hγ hγB hτ hwγ.symm

/-- Trajectories of a field tangent to the manifold and its walls do not leave the manifold. -/
theorem eventually_mem_space
    (hXs : ∀ v ∈ Q.toVec '' W.space,
      X v ∈ Submodule.span ℝ (tangentConeAt ℝ (Q.toVec '' W.space) v))
    (hXw : ∀ v ∈ Q.toVec '' W.wall, X v ∈ Submodule.span ℝ (tangentConeAt ℝ (Q.toVec '' W.wall) v))
    (hX : ContDiffAt ℝ ∞ X (γ τ)) (h : γ τ ∈ Q.toVec '' W.space) :
    ∀ᶠ t in 𝓝[Icc a b] τ, γ t ∈ Q.toVec '' W.space := by
  obtain ⟨w, hw, hwγ⟩ := h
  by_cases hw' : w ∈ W.wall
  · exact (eventually_mem_wall hW hsub hγ hγB hτ hXw hX ⟨w, hw', hwγ⟩).mono fun t ht =>
      image_mono hsub ht
  obtain ⟨m, φ, κ, hc⟩ := hW w hw
  refine TangentFlow.eventually_mem_of_chart (S := Q.toVec '' W.space) (w := Q.toVec w)
    (l := 0) (e := 0) ⟨w, hw, rfl⟩
    (fun y => by simp) hc.contDiffAt.self_of_nhds hc.contDiffAt_symm.self_of_nhds hc.left_inv
      ?_ (hwγ ▸ hX) hXs hγ hγB hτ hwγ.symm
  simpa using hc.eventually_mem_space hw hw'

end

/-- **Trajectories of a field tangent to the manifolds and their walls** stay in the manifolds, and
do not enter or leave the walls. -/
theorem mem_of_isTrajectory (hW : ∀ w ∈ W.space, ∃ m φ κ, W.IsChartAt B w m φ κ)
    (hsub : W.wall ⊆ W.space)
    {O Z Z' : Set ((Fin W.dim → ℝ) × Q.Vec)} (hO : IsOpen O) (hZ : IsClosed Z) (hZ' : IsClosed Z')
    (hs : Q.toVec '' W.space = O ∩ Z) (hw : Q.toVec '' W.wall = O ∩ Z')
    {X : (Fin W.dim → ℝ) × Q.Vec → (Fin W.dim → ℝ) × Q.Vec} (hX : ContDiffOn ℝ ∞ X O)
    (hXs : ∀ v ∈ Q.toVec '' W.space,
      X v ∈ Submodule.span ℝ (tangentConeAt ℝ (Q.toVec '' W.space) v))
    (hXw : ∀ v ∈ Q.toVec '' W.wall, X v ∈ Submodule.span ℝ (tangentConeAt ℝ (Q.toVec '' W.wall) v))
    {R : ℝ} {γ : ℝ → (Fin W.dim → ℝ) × Q.Vec} (hγ : SmoothFlow.IsTrajectory O X R γ)
    (hγB : ∀ t ∈ uIcc 0 R, (γ t).2 ∈ Q.vec '' B) (h0 : γ 0 ∈ Q.toVec '' W.space) :
    ∀ t ∈ uIcc 0 R, γ t ∈ Q.toVec '' W.space ∧
      (γ t ∈ Q.toVec '' W.wall ↔ γ 0 ∈ Q.toVec '' W.wall) := by
  have hXO : ∀ t ∈ uIcc 0 R, ContDiffAt ℝ ∞ X (γ t) := fun t ht =>
    hX.contDiffAt (hO.mem_nhds (hγ t ht).1)
  have hd : ∀ t ∈ uIcc 0 R, HasDerivAt γ (X (γ t)) t := fun t ht => (hγ t ht).2
  -- a relatively closed set that is not left is not entered
  have key : ∀ S C, IsClosed C → S = O ∩ C →
      (∀ t ∈ uIcc 0 R, γ t ∈ S → ∀ᶠ s in 𝓝[uIcc 0 R] t, γ s ∈ S) →
        ∀ t ∈ uIcc 0 R, γ t ∈ S ↔ γ 0 ∈ S := fun S C hC hS h t ht => by
    refine isPreconnected_uIcc.induction₂ (fun s t => γ s ∈ S ↔ γ t ∈ S) (fun t ht => ?_)
      (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ht left_mem_uIcc
    by_cases h' : γ t ∈ S
    · exact (h t ht h').mono fun s hs => iff_of_true h' hs
    · have hC' : γ t ∉ C := fun h1 => h' (hS.ge ⟨(hγ t ht).1, h1⟩)
      exact (hγ.continuousOn t ht |>.eventually (hC.isOpen_compl.mem_nhds hC')).mono fun s hs =>
        iff_of_false h' fun h1 => hs (hS.le h1).2
  exact fun t ht => ⟨(key _ Z hZ hs (fun t ht => eventually_mem_space hW hsub hd hγB ht hXs hXw
    (hXO t ht)) t ht).2 h0, key _ Z' hZ' hw (fun t ht => eventually_mem_wall hW hsub hd hγB ht hXw
      (hXO t ht)) t ht⟩

end HigherFusion.FramedFamily

end
