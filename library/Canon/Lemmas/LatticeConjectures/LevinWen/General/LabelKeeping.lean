import Canon.Lemmas.FusionTheory.Vacuum
import Canon.Lemmas.LatticeConjectures.LevinWen.Corner.Units
import Canon.Lemmas.LatticeConjectures.LevinWen.General.NetSupport
import Canon.Lemmas.LatticeConjectures.LevinWen.General.RegionProjection

/-!
# Where strings keep the labels

A string operator keeps the label at a dart whose two corners carry the vacuum. So the plaquette
operators and the projection of a region keep the labels on the legs, and the plaquette operator
of one face keeps those off its sides.

## Main results

* `LatticeConjectures.LevinWenNet.keepsLabels_net`, `keepsLabels_netPlaquette`,
  `regionProjection_local_keeps`.
-/

namespace LatticeConjectures.LevinWenNet

open FusionTheory CombinatorialMapB

universe u

variable {M D : Type u} [Fintype M] [DecidableEq M] {V E F : Type*}
  [Fintype D] [DecidableEq D] [Fintype V] [DecidableEq V]
  {T : FusionTheory M} {Γ : CombinatorialMapB D V E F} {dir : E → D}
  (hΓ : Γ.IsTrivalent) (hdir : Γ.IsBranching dir)

/-- The darts of a region at which both corners carry the vacuum. -/
def quietDarts (T : FusionTheory M) (Γ : CombinatorialMapB D V E F) (W : Finset V) (σ : D → M) :
    Set D :=
  {d | Γ.vert d ∈ W ∧ σ d = T.one ∧ σ (Γ.rot.symm d) = T.one}

include hΓ hdir

/-- A string operator keeps the labels at the quiet darts. -/
theorem keepsLabels_net (W : Finset V) (gl : Finset D) (σ : D → M) (β : D → Bond T) :
    KeepsLabels T Γ dir (quietDarts T Γ W σ) (net T Γ dir W gl σ β) := by
  rintro y' y h d ⟨hd, h1, h2⟩
  simp only [net, Matrix.of_apply] at h
  split_ifs at h
  · obtain ⟨g, -, hg⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    split_ifs at hg
    · obtain ⟨f1, f2, f3, f4, f5⟩ := bondFits_of_term_ne_zero hdir hΓ hg hd
      have e1 : σ (leftCorner Γ dir d) = T.one := by unfold leftCorner; split_ifs <;> assumption
      have e2 : σ (rightCorner Γ dir d) = T.one := by unfold rightCorner; split_ifs <;> assumption
      rw [e1] at f1
      rw [e2, dual_vacuum T] at f2
      have q1 : ∀ j : State T, j.1 = T.one → j.2.2.1 = j.2.1 := fun ⟨_, _, _, ψ⟩ e => by
        subst e
        exact (T.vacuum_left _ _ ψ).symm
      have q2 : ∀ j : State T, j.2.1 = T.one → j.1 = j.2.2.1 := fun ⟨_, _, _, χ⟩ e => by
        subst e
        exact T.vacuum_right _ _ χ
      rw [← f5, ← f3, ← q2 _ f2, ← f4, q1 _ f1]
    · exact absurd rfl hg
  · exact absurd rfl h

/-- The strings that do not leave a region keep the labels at the quiet darts. -/
theorem keepsLabels_loopNet (W : Finset V) (gl : Finset D) (σ : D → M) :
    KeepsLabels T Γ dir (quietDarts T Γ W σ) (loopNet T Γ dir W gl σ) := by
  refine keepsLabels_sum _ fun β _ => ?_
  split_ifs
  · exact keepsLabels_net hΓ hdir W gl σ β
  · intro y' y h
    exact absurd rfl h

variable [DecidableEq F]

/-- The plaquette operator of a face keeps the labels off the sides of the face. -/
theorem keepsLabels_netPlaquette (W : Finset V) (gl : Finset D) (p : F) :
    KeepsLabels T Γ dir
      {d | Γ.vert d ∈ W ∧ Γ.face d ≠ p ∧ Γ.face (Γ.flip d) ≠ p}
      (netPlaquette T Γ dir W gl p) := by
  refine KeepsLabels.smul (keepsLabels_sum _ fun s _ => KeepsLabels.smul ?_ _) _
  intro y' y h d hd
  refine keepsLabels_loopNet hΓ hdir W gl _ y' y h d ⟨hd.1, if_neg hd.2.1, if_neg ?_⟩
  rw [← face_flip_eq]
  exact hd.2.2

/-- The projection of a region acts on its registers alone and keeps the labels on its legs. -/
theorem regionProjection_local_keeps (H : Finset F) :
    IsLocalOn (regionVerts Γ H) (regionProjection T Γ dir H) ∧
      KeepsLabels T Γ dir {d | Γ.vert d ∈ regionVerts Γ H ∧ d ∉ regionDarts Γ H}
        (regionProjection T Γ dir H) := by
  have hsplit : ∀ A ∈ H.toList.map (netPlaquette T Γ dir (regionVerts Γ H) (regionDarts Γ H)),
      IsLocalOn (regionVerts Γ H) A ∧
        KeepsLabels T Γ dir {d | Γ.vert d ∈ regionVerts Γ H ∧ d ∉ regionDarts Γ H} A := by
    intro A hA
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hA
    rw [Finset.mem_toList] at hp
    refine ⟨isLocalOn_netPlaquette T Γ dir _ _ p, fun y' y h d hd => ?_⟩
    refine keepsLabels_netPlaquette hΓ hdir _ _ p y' y h d ⟨hd.1, fun e => hd.2 ?_,
          fun e => hd.2 ?_⟩
    · exact mem_regionDarts_of_mem Γ hp (Or.inl e)
    · exact mem_regionDarts_of_mem Γ hp (Or.inr (by rwa [← face_flip_eq]))
  obtain ⟨h1, h2⟩ := list_prod_local_keeps hsplit
  refine ⟨h1.mul (isLocalOn_loopNet T Γ dir _ _ _), h2.mul fun y' y h d hd => ?_⟩
  exact keepsLabels_loopNet hΓ hdir _ _ _ y' y h d ⟨hd.1, rfl, rfl⟩

end LatticeConjectures.LevinWenNet
