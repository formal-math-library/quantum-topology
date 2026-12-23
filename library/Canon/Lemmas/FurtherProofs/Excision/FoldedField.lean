/-
Functions and fields carried across an excision.
-/
import Canon.Lemmas.TopologicalTheories.Excision.StandardEnds
import Canon.Lemmas.GaugeAnalysis.ExcisionDataExample.TorusPieces
import Canon.Lemmas.Manifold.CutSurgeryUnique
import Mathlib.Geometry.Manifold.VectorField.Pullback

/-!
# Functions and fields on the new side of an excision

The identification of the complements of the tori extends to all points, but not continuously.  A
smooth function with the same values on the two collars still gives a smooth function of the new
side, and a field that is the direction of the height in the collars gives a smooth field.

## Main definitions

* `FarTopology.Excision.TorusExcision.fold`: the map from the new side to the old one.
* `FarTopology.Excision.TorusExcision.pushField`: the field of the new side.

## Main results

* `FarTopology.Excision.IsShared.contMDiff_comp_fold`: functions of the new side are smooth.
* `FarTopology.Excision.TorusExcision.contMDiff_pushField`: so are fields.
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open GaugeAnalysis.ExcisionDataExample (exists_torusCoord mfderiv_torusCoord_up)

noncomputable section

namespace FarTopology.Excision

/-- The function has the same values on the two collars, up to the height `3 / 2`. -/
def IsShared {Y : Type} (c : Fin 2 → TorusLine → Y) (G : Y → ℝ) : Prop :=
  ∀ p, |p.2| < 3 / 2 → G (c 0 p) = G (c 1 p)

theorem exists_coord_of_mem_coreTori {Y : Type} {c : Fin 2 → TorusLine → Y} {y : Y}
    (hy : y ∈ coreTori c) : ∃ (k : Fin 2) (q : Coord 3), q 2 = 0 ∧ (c k ∘ torusCoord) q = y := by
  obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
  obtain ⟨q, hq, e⟩ := exists_torusCoord (θ, 0)
  exact ⟨k, q, hq, congrArg (c k) e⟩

variable {X X' : TwistedLink}

section Collars

variable {F : Finset (Circle × Circle)} {c : Fin 2 → TorusLine → X.Y} (hc : IsCollarPair X F c)
  (k : Fin 2) (q : Coord 3)

include hc

/-- The angles and the height are coordinates in the collars. -/
theorem IsCollarPair.isLocalDiffeomorphAt_coord :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (c k ∘ torusCoord) q :=
  (isLocalDiffeomorph_torusCoord q).comp _ _ (hc.isLocalDiffeomorph k _)

/-- The direction of the height in the collars. -/
theorem IsCollarPair.mfderiv_up :
    mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (c k ∘ torusCoord) q (EuclideanSpace.single 2 (1 : ℝ)) =
      mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (c k) (torusCoord q)
        ((0, 0), (1 : ℝ)) := by
  rw [← mfderiv_torusCoord_up q]
  exact DFunLike.congr_fun (mfderiv_comp q (((hc.1 k).2.1 _).mdifferentiableAt (by simp))
    ((isLocalDiffeomorph_torusCoord q).contMDiffAt.mdifferentiableAt (by simp))) _

end Collars

variable (D : TorusExcision X X')

/-- The identification of the complements of the tori, extended over the new tori. -/
def TorusExcision.fold : X'.Y → X.Y :=
  Function.extend (fun p : Fin 2 × (Circle × Circle) => D.collar' p.1 (p.2, 0))
    (fun p => D.collar p.1 (p.2, 0)) D.uncut

theorem TorusExcision.fold_of_notMem {y : X'.Y} (hy : y ∉ D.symm.tori) : D.fold y = D.uncut y :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)

theorem TorusExcision.fold_core (k : Fin 2) (θ : Circle × Circle) :
    D.fold (D.collar' k (θ, 0)) = D.collar k (θ, 0) :=
  D.isCollarPair'.injective_core.extend_apply _ _ (k, θ)

variable {D} in
/-- A function that is the same on the two collars keeps its values in them. -/
theorem IsShared.comp_fold {G : X.Y → ℝ} (hG : IsShared D.collar G) (k : Fin 2) {p : TorusLine}
    (hp : |p.2| < 3 / 2) : G (D.fold (D.collar' k p)) = G (D.collar k p) := by
  obtain ⟨θ, s⟩ := p
  rcases lt_trichotomy s 0 with h | rfl | h
  · rw [D.fold_of_notMem (D.isCollarPair'.notMem_coreTori k θ h.ne)]
    exact congrArg G (D.symm.cut_neg k θ s h)
  · rw [D.fold_core]
  · rw [D.fold_of_notMem (D.isCollarPair'.notMem_coreTori k θ h.ne')]
    refine (congrArg G (D.symm.cut_pos k θ s h)).trans ?_
    fin_cases k
    · exact (hG (θ, s) hp).symm
    · exact hG (θ, s) hp

variable {D} in
/-- A smooth function that is the same on the two collars gives one of the new side. -/
theorem IsShared.contMDiff_comp_fold {G : X.Y → ℝ} (hG : IsShared D.collar G)
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ G) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (G ∘ D.fold) := by
  intro y
  by_cases hy : y ∈ D.symm.tori
  · obtain ⟨k, θ, rfl⟩ := mem_iUnion.1 hy
    refine Manifold.contMDiffAt_of_eventually_comp_eq (D.isCollarPair'.isLocalDiffeomorph k (θ, 0))
      ((hs.comp (D.isCollarPair.1 k).2.1) (θ, 0)) ?_
    have hc : ContinuousAt (fun p : TorusLine => |p.2|) (θ, 0) := by fun_prop
    filter_upwards [hc.eventually (gt_mem_nhds (by norm_num : |(0 : ℝ)| < 3 / 2))] with p hp
    exact hG.comp_fold k hp
  · have ho := (isClosed_tori D.symm).isOpen_compl.mem_nhds hy
    refine (hs.contMDiffAt.comp y (D.contMDiffOn_uncut.contMDiffAt ho)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with z hz
    exact congrArg G (D.fold_of_notMem hz)

theorem TorusExcision.isLocalDiffeomorphAt_cut {y : X.Y} (hy : y ∉ D.tori) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ D.cut y :=
  (D.preserves_cut y hy).isLocalDiffeomorphAt BoundarylessManifold.isInteriorPoint (by
    have ho : IsOpen D.toriᶜ := (isClosed_tori D).isOpen_compl
    filter_upwards [ho.mem_nhds hy] with z hz using
      D.contMDiffOn_cut.contMDiffAt (ho.mem_nhds hz))

theorem TorusExcision.isInvertible_mfderiv_cut {y : X.Y} (hy : y ∉ D.tori) :
    (mfderiv (𝓡 3) (𝓡 3) D.cut y).IsInvertible :=
  have h := D.isLocalDiffeomorphAt_cut hy
  ⟨h.mfderivToContinuousLinearEquiv (by simp), h.mfderivToContinuousLinearEquiv_coe (by simp)⟩

/-- The field of the new side: off the new tori it is carried by the identification of the
complements, and on them it is the direction of the height. -/
def TorusExcision.pushField (V : (y : X.Y) → TangentSpace (𝓡 3) y) (y : X'.Y) :
    TangentSpace (𝓡 3) y :=
  Function.extend (fun p : Fin 2 × (Circle × Circle) => D.collar' p.1 (p.2, 0))
    (fun p => (mfderiv (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)) (𝓡 3) (D.collar' p.1) (p.2, 0)
      ((0, 0), (1 : ℝ)) : Coord 3))
    (fun y => (VectorField.mpullback (𝓡 3) (𝓡 3) D.uncut V y : Coord 3)) y

variable {V : (y : X.Y) → TangentSpace (𝓡 3) y}

theorem TorusExcision.pushField_of_notMem {y : X'.Y} (hy : y ∉ D.symm.tori) :
    D.pushField V y = VectorField.mpullback (𝓡 3) (𝓡 3) D.uncut V y :=
  Function.extend_apply' _ _ _ fun ⟨p, hp⟩ => hy (mem_iUnion.2 ⟨p.1, p.2, hp⟩)

theorem TorusExcision.mfderiv_uncut_pushField {y : X'.Y} (hy : y ∉ D.symm.tori) :
    mfderiv (𝓡 3) (𝓡 3) D.uncut y (D.pushField V y) = V (D.uncut y) := by
  rw [D.pushField_of_notMem hy]
  exact (D.symm.isInvertible_mfderiv_cut hy).self_apply_inverse _

/-- Up to the height one the new field is the direction of the height. -/
theorem TorusExcision.pushField_collar
    (hV : ∀ k q, |q 2| ≤ 1 → V (D.collar k (torusCoord q)) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q (EuclideanSpace.single 2 (1 : ℝ)))
    (k : Fin 2) {q : Coord 3} (hq : |q 2| ≤ 1) : D.pushField V (D.collar' k (torusCoord q)) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar' k ∘ torusCoord) q
        (EuclideanSpace.single 2 (1 : ℝ)) := by
  by_cases h0 : q 2 = 0
  · rw [D.isCollarPair'.mfderiv_up k q]
    have e : torusCoord q = ((Circle.exp (q 0), Circle.exp (q 1)), 0) := by rw [← h0]; rfl
    rw [e]
    exact D.isCollarPair'.injective_core.extend_apply _ _ (k, (Circle.exp (q 0), Circle.exp (q 1)))
  · have hy : D.collar' k (torusCoord q) ∉ D.symm.tori :=
      D.isCollarPair'.notMem_coreTori k _ h0
    obtain ⟨j, hj⟩ : ∃ j, ∀ᶠ z in 𝓝 q, D.uncut (D.collar' k (torusCoord z)) =
        D.collar j (torusCoord z) := by
      have hc : ContinuousAt (fun z : Coord 3 => z 2) q := by fun_prop
      rcases lt_or_gt_of_ne h0 with h | h
      · exact ⟨k, (hc.eventually (gt_mem_nhds h)).mono fun z hz => D.symm.cut_neg k _ _ hz⟩
      · exact ⟨k.rev, (hc.eventually (lt_mem_nhds h)).mono fun z hz => D.symm.cut_pos k _ _ hz⟩
    refine (D.symm.isInvertible_mfderiv_cut hy).bijective.1 ?_
    refine (D.mfderiv_uncut_pushField hy).trans ?_
    have hc := mfderiv_comp (g := D.uncut) (f := D.collar' k ∘ torusCoord) q
      ((D.symm.isLocalDiffeomorphAt_cut hy).mdifferentiableAt (by simp))
      ((D.isCollarPair'.isLocalDiffeomorphAt_coord k q).mdifferentiableAt (by simp))
    have he : D.uncut ∘ D.collar' k ∘ torusCoord =ᶠ[𝓝 q] D.collar j ∘ torusCoord := hj
    rw [he.mfderiv_eq] at hc
    rw [hj.self_of_nhds, hV j q hq]
    exact DFunLike.congr_fun hc _

/-- The new field is smooth. -/
theorem TorusExcision.contMDiff_pushField
    (hs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, V y⟩ : TangentBundle (𝓡 3) X.Y))
    (hV : ∀ k q, |q 2| ≤ 1 → V (D.collar k (torusCoord q)) =
      mfderiv 𝓘(ℝ, Coord 3) (𝓡 3) (D.collar k ∘ torusCoord) q
        (EuclideanSpace.single 2 (1 : ℝ))) :
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun y => (⟨y, D.pushField V y⟩ : TangentBundle (𝓡 3) X'.Y) := by
  intro y
  by_cases hy : y ∈ D.symm.tori
  · obtain ⟨k, q, hq, rfl⟩ := exists_coord_of_mem_coreTori hy
    have hl := D.isCollarPair'.isLocalDiffeomorphAt_coord k q
    set c : Coord 3 → X'.Y := D.collar' k ∘ torusCoord with hc
    have hcs : ContMDiff (𝓡 3) (𝓡 3) ∞ c :=
      (D.isCollarPair'.1 k).2.1.comp isLocalDiffeomorph_torusCoord.contMDiff
    have hup : ContMDiff 𝓘(ℝ, Coord 3) 𝓘(ℝ, Coord 3).tangent ∞
        fun z => (⟨z, EuclideanSpace.single 2 (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, Coord 3) (Coord 3)) :=
      contMDiff_vectorSpace_iff_contDiff.2 contDiff_const
    have h1 := (hcs.contMDiff_tangentMap (m := ∞) (by simp)).comp hup
    refine ((h1 _).comp (c q) hl.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
    have hnear : ∀ᶠ z in 𝓝 (c q), |hl.localInverse z 2| < 1 := by
      have hcont : ContinuousAt (fun z => |hl.localInverse z 2|) (c q) :=
        continuous_abs.continuousAt.comp ((EuclideanSpace.proj (𝕜 := ℝ)
          (2 : Fin 3)).continuous.continuousAt.comp hl.localInverse_contMDiffAt.continuousAt)
      refine hcont.eventually (gt_mem_nhds ?_)
      show |hl.localInverse (c q) 2| < 1
      rw [hl.localInverse_left_inv hl.localInverse_mem_target, hq]
      norm_num
    filter_upwards [hl.localInverse.open_source.mem_nhds hl.localInverse_mem_source, hnear]
      with z hz hz1
    have ez : c (hl.localInverse z) = z := hl.localInverse_right_inv hz
    exact (congrArg (fun w => (⟨w, D.pushField V w⟩ : TangentBundle (𝓡 3) X'.Y)) ez.symm).trans
      (congrArg (Bundle.TotalSpace.mk (c (hl.localInverse z))) (D.pushField_collar hV k hz1.le))
  · have ho := (isClosed_tori D.symm).isOpen_compl.mem_nhds hy
    refine ((hs _).mpullback_vectorField_preimage (n := ∞) (D.contMDiffOn_uncut.contMDiffAt ho)
      (D.symm.isInvertible_mfderiv_cut hy) (by simp)).congr_of_eventuallyEq ?_
    filter_upwards [ho] with z hz
    rw [D.pushField_of_notMem hz]

end FarTopology.Excision
