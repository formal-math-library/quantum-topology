/-
Diffeomorphisms of the plane that move nothing out of a round disc.
-/
import Canon.Lemmas.FloerLinks.MoveStep.EndPush
import Canon.Diagram.Plane

/-!
# Shrinkings of a round disc

A diffeomorphism of the plane that keeps the orientation, moves no point out of a closed round
disc or its open disc, and is inverse to the end of an isotopy of the plane.  Pushes that make
arcs enter a disc transversally have inverses of this kind, and such maps compose.

## Main definitions

* `FloerLinks.MoveStep.DiscShrink`: such maps.
* `FloerLinks.MoveStep.DiscShrink.refl`, `FloerLinks.MoveStep.DiscShrink.trans`,
  `FloerLinks.MoveStep.DiscShrink.ofPush`: the identity, composites and inverse pushes.
-/

noncomputable section

open Metric Set
open scoped ContDiff

open Diagram (planeDet)

namespace FloerLinks.MoveStep

/-- A diffeomorphism of the plane that keeps the orientation and moves nothing out of the disc,
with an isotopy to its inverse. -/
structure DiscShrink (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) where
  /-- The map. -/
  map : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2)
  contDiff : ContDiff ℝ ∞ map
  contDiff_symm : ContDiff ℝ ∞ map.symm
  mem_closedBall : ∀ y ∈ closedBall c r, map y ∈ closedBall c r
  mem_ball : ∀ y ∈ ball c r, map y ∈ ball c r
  exists_isotopy : ∃ G : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2),
    Continuous (fun q : ℝ × EuclideanSpace ℝ (Fin 2) => G q.1 q.2) ∧ (∀ x, G 0 x = x) ∧
      ∀ x, G 1 x = map.symm x
  planeDet_pos : ∀ y u v, 0 < planeDet (fderiv ℝ map y u) (fderiv ℝ map y v) ↔ 0 < planeDet u v

namespace DiscShrink

variable {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ}

/-- The identity. -/
def refl (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) : DiscShrink c r where
  map := Homeomorph.refl _
  contDiff := contDiff_id
  contDiff_symm := contDiff_id
  mem_closedBall _ h := h
  mem_ball _ h := h
  exists_isotopy := ⟨fun _ => Homeomorph.refl _, continuous_snd, fun _ => rfl, fun _ => rfl⟩
  planeDet_pos y u v := by
    rw [show ⇑(Homeomorph.refl (EuclideanSpace ℝ (Fin 2))) = id from rfl, fderiv_id]
    rfl

/-- One map, then the other. -/
def trans (K K' : DiscShrink c r) : DiscShrink c r where
  map := K.map.trans K'.map
  contDiff := K'.contDiff.comp K.contDiff
  contDiff_symm := K.contDiff_symm.comp K'.contDiff_symm
  mem_closedBall y h := K'.mem_closedBall _ (K.mem_closedBall y h)
  mem_ball y h := K'.mem_ball _ (K.mem_ball y h)
  exists_isotopy := by
    obtain ⟨G, hG, hG0, hG1⟩ := K.exists_isotopy
    obtain ⟨G', hG', hG0', hG1'⟩ := K'.exists_isotopy
    exact ⟨fun t => (G' t).trans (G t), hG.comp (continuous_fst.prodMk hG'),
      fun x => by simp [hG0, hG0'], fun x => by simp [hG1, hG1']⟩
  planeDet_pos y u v := by
    rw [show ⇑(K.map.trans K'.map) = ⇑K'.map ∘ ⇑K.map from rfl,
      fderiv_comp y (K'.contDiff.differentiable (by simp) _)
        (K.contDiff.differentiable (by simp) _)]
    exact (K'.planeDet_pos _ _ _).trans (K.planeDet_pos _ _ _)

/-- The inverse of a push that moves nothing out of the disc. -/
def ofPush (P : PushData (EuclideanSpace ℝ (Fin 2)))
    (hc : ∀ y ∈ closedBall c r, (P.homeo 1).symm y ∈ closedBall c r)
    (ho : ∀ y ∈ ball c r, (P.homeo 1).symm y ∈ ball c r) : DiscShrink c r where
  map := (P.homeo 1).symm
  contDiff := P.contDiff_homeo_symm 1
  contDiff_symm := P.contDiff_map 1
  mem_closedBall := hc
  mem_ball := ho
  exists_isotopy := ⟨P.homeo, P.continuous_map, P.map_zero, fun _ => rfl⟩
  planeDet_pos y u v := by
    set x := (P.homeo 1).symm y
    set T := P.mapDeriv 1 x
    have hd : HasFDerivAt (P.homeo 1).symm (T.symm : _ →L[ℝ] EuclideanSpace ℝ (Fin 2)) y :=
      HasFDerivAt.of_local_left_inverse (P.homeo 1).symm.continuous.continuousAt
        (P.hasFDerivAt_map 1 x)
        (Filter.Eventually.of_forall fun z => (P.homeo 1).apply_symm_apply z)
    have hs := P.stretch_pos 1 x
    set L := PushData.time 1 • fderiv ℝ P.dist x
    have hL : 0 < 1 + L P.dir := by simpa [L] using hs
    have key : ∀ a b, planeDet (T a) (T b) = (1 + L P.dir) * planeDet a b := by
      intro a b
      have hT : ∀ z, T z = z + L z • P.dir := fun z => rfl
      have hz : ∀ z : EuclideanSpace ℝ (Fin 2), L z =
          z 0 * L (EuclideanSpace.single 0 1) + z 1 * L (EuclideanSpace.single 1 1) := fun z => by
        have : z = z 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
            z 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
          ext i
          fin_cases i <;> simp
        conv_lhs => rw [this]
        simp
      simp only [hT, planeDet, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hz a, hz b, hz P.dir]
      ring
    rw [hd.fderiv]
    have h := key (T.symm u) (T.symm v)
    rw [T.apply_symm_apply, T.apply_symm_apply] at h
    rw [show (T.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) u = T.symm u from
        rfl,
      show (T.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) v = T.symm v from rfl,
      h]
    exact (mul_pos_iff_of_pos_left hL).symm

end DiscShrink

end FloerLinks.MoveStep

end
