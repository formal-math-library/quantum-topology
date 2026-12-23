import Canon.Lemmas.LatticeConjectures.LevinWen.General.Descent
import Canon.Lemmas.LatticeConjectures.LevinWen.General.FaceStep
import Canon.Lemmas.LatticeConjectures.LevinWen.General.LabelKeeping
import Canon.Lemmas.LatticeConjectures.LevinWen.General.LegMove
import Canon.Lemmas.LatticeConjectures.LevinWen.General.DisjointCommute
import Canon.Lemmas.LatticeConjectures.LevinWen.General.RegionAlgebra
import Canon.Lemmas.LatticeConjectures.LevinWen.General.Vacuum

/-!
# Local operators are scalars on the projection of a hull

An operator on the vertices whose corners all lie in a hull, between two copies of the projection
of the hull, is a multiple of the projection.

## Main results

* `LatticeConjectures.LevinWenNet.exists_regionProjection_mul_mul_eq_smul`
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB
open LatticeConjectures.Surface

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V] [DecidableEq F]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  {K : Bond T → Bond T → State T → State T → Bond T → ℂ}

/-- **Local operators are scalars on a hull.** An operator on the vertices with all corners in a
hull, between two copies of the projection of the hull, is a multiple of the projection. -/
theorem exists_regionProjection_mul_mul_eq_smul (hK : IsNormalisedGauge T K)
    (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir) {H : Finset F}
    (hout : ∀ d, Γ.face d ∈ (H : Set F) →
      ∃ s ∈ Subgroup.closure {Γ.rot, Γ.flip}, Γ.face (s d) ∉ (H : Set F))
    (hcyc : ∀ z : D → ZMod 2, (∀ d, z (Γ.flip d) = z d) →
      (∀ d, z d ≠ 0 → Γ.face d ∈ (H : Set F) ∨ Γ.face (Γ.flip d) ∈ (H : Set F)) →
      (∀ v, ∑ d ∈ Finset.univ.filter (fun d => Γ.vert d = v), z d = 0) →
      ∃ m : F → ZMod 2, (∀ p, p ∉ (H : Set F) → m p = 0) ∧
        ∀ d, z d = m (Γ.face d) + m (Γ.face (Γ.flip d)))
    {I : Finset V} (hIW : I ⊆ regionVerts Γ H) (hI : ∀ d, Γ.vert d ∈ I → Γ.face d ∈ H)
    {A : Matrix (V → State T) (V → State T) ℂ} (hA : IsLocalOn I A) :
    ∃ c : ℂ, regionProjection T Γ dir H * A * regionProjection T Γ dir H =
      c • regionProjection T Γ dir H := by
  classical
  set W := regionVerts Γ H
  set gl := regionDarts Γ H
  set P := regionProjection T Γ dir H
  set Q := loopNet T Γ dir W gl fun _ => T.one
  have hPQ : P * Q = P := regionProjection_mul_vacuum hΓ hdir H
  have hR := isRegion_of_faces Γ H
  have hgl : ∀ p ∈ H, ∀ d, Γ.face d = p → d ∈ gl := fun p hp d hd =>
    mem_regionDarts_of_mem Γ hp (Or.inl hd)
  have hAW : IsLocalOn W A := hA.mono hIW
  have hQloc : IsLocalOn W Q := isLocalOn_loopNet T Γ dir W gl _
  have hAkeep : KeepsLabels T Γ dir {d | Γ.vert d ∈ W ∧ d ∉ gl} A := fun y' y h d hd => by
    rw [hA.1 y' y h (Γ.vert d) fun hdI => hd.2 (mem_regionDarts_of_mem Γ (hI d hdI) (Or.inl rfl))]
  have hQkeep : KeepsLabels T Γ dir {d | Γ.vert d ∈ W ∧ d ∉ gl} Q := fun y' y h d hd =>
    keepsLabels_loopNet hΓ hdir W gl _ y' y h d ⟨hd.1, rfl, rfl⟩
  obtain ⟨hPloc, hPkeep⟩ := regionProjection_local_keeps (T := T) hΓ hdir H
  obtain ⟨c, hc⟩ := exists_mul_mul_eq_smul_of_moves (T := T) (dir := dir) (P := P)
    (X := Q * A * Q) hΓ hout hcyc hPloc ((hQloc.mul hAW).mul hQloc)
    (fun y' y h d hd hd' => hPkeep y' y h d ⟨hd, hd'⟩)
    (fun y' y h d hd hd' => ((hQkeep.mul hAkeep).mul hQkeep) y' y h d ⟨hd, hd'⟩)
    (fun y d hd hne y' => regionProjection_apply_eq_zero_of_disagree hΓ hdir hd hne y')
    (fun p hp d hd hsep y => exists_mulVec_eq_of_face hdir hΓ hK (isRegion_of_faces Γ H)
      (fun e he => mem_regionDarts_of_mem Γ hp (Or.inl he))
      (regionProjection_mul_netPlaquette hΓ hdir hp) hd hsep y)
    (fun b hb => exists_legMove hK hΓ hdir hPQ hb fun a β => by
      have hquiet : ∀ e, Γ.face e ∈ H →
          openLabels T Γ dir (segmentSet hΓ b) (legDart Γ b) a e = T.one := fun e he =>
        if_neg fun h => face_not_mem_of_mem_segmentSet hΓ h he
      refine ⟨(commute_regionProjection (fun p hp => (commute_netPlaquette_net hK hΓ hdir hR
          (hgl p hp) (fun e he => hquiet e (he ▸ hp)) β).symm)
          (commute_loopNet_net hK hΓ hdir hR (fun _ _ => Or.inl rfl) (fun _ _ => rfl)
          (fun d hd => if_congr (segmentSet_closed hΓ b d hd) rfl rfl)
          (fun _ _ => ⟨rfl, rfl⟩) β).symm).symm,
        commute_loopNet_mul_mul_loopNet_net hdir hΓ hR (fun d hd => hquiet d (hI d hd)) hIW
          (fun d hd => mem_regionDarts_of_mem Γ (hI d hd) (Or.inl rfl)) hA β⟩)
    (fun y d h₁ h₂ => stateLabel_eq_one_of_rot hdir hΓ (y (Γ.vert d))
      (by rwa [regionLabel, vert_rot_eq Γ] at h₁)
      (by rwa [regionLabel, vert_rot_eq Γ, vert_rot_eq Γ] at h₂))
    (fun _ => ⟨T.one, T.one, T.one, T.unitR T.one⟩)
    (fun d => by unfold regionLabel stateLabel; split_ifs <;> rfl)
    (fun y v h => eq_vacuumState hdir hΓ (y v) (v := v) fun d hd => by
      subst hd
      exact h d rfl)
  refine ⟨c, ?_⟩
  calc P * A * P = (P * Q) * A * (Q * P) := by
        rw [hPQ, vacuum_mul_regionProjection hΓ hdir H]
    _ = P * (Q * A * Q) * P := by simp only [mul_assoc]
    _ = c • P := hc

end LatticeConjectures.LevinWenNet
