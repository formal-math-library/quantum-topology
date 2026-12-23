/-
A topologically ordered ground space is a proper subspace.
-/
import Canon.Lemmas.LatticeDynamics.EmbeddedNet
import Canon.Quantum.TorusTopologicalOrder

/-!
# The ground space of a topologically ordered model is proper

With at least two states at a site, the operators on one site are not all scalars, so TQO-1 for
one site rules out that every state is a ground state.

* `LatticeDynamics.finrank_lt_card_of_scalar`: the bound on the dimension.
* `LatticeDynamics.finrank_localGroundSpace_lt_card`: the same for models with topological order.
-/

open Quantum

namespace LatticeDynamics

/-- When the operators on one site are scalars on a subspace, some state is not in it. -/
theorem finrank_lt_card_of_scalar {D L d : ℕ} [NeZero L] (hd : 2 ≤ d)
    {G : Submodule ℂ (EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d))}
    (hscalar : ∀ O, support O ⊆ (torusCube (0 : Fin D → ZMod L) 1 : Set (Fin D → ZMod L)) →
      ∃ c : ℂ, G.starProjection * O * G.starProjection = c • G.starProjection) :
    Module.finrank ℂ G < Fintype.card ((Fin D → ZMod L) → Fin d) := by
  classical
  have : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  by_contra hcon
  have htop : G = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
    rw [finrank_euclideanSpace]
    exact not_lt.1 hcon
  have hone : G.starProjection = 1 :=
    ContinuousLinearMap.ext fun v => Submodule.starProjection_eq_self_iff.2 (by rw [htop]; trivial)
  set A := torusCube (0 : Fin D → ZMod L) 1
  have hu : (0 : Fin D → ZMod L) ∈ A := Finset.mem_image.2 ⟨fun _ => 0, Finset.mem_univ _, by
    funext i
    simp⟩
  let a : (i : A) → Fin d := fun _ => ⟨0, by omega⟩
  let b : (i : A) → Fin d := fun _ => ⟨1, by omega⟩
  have hab : a ≠ b := fun h => by simpa [a, b, Fin.ext_iff] using congrFun h ⟨0, hu⟩
  let M : Matrix ((i : A) → Fin d) ((i : A) → Fin d) ℂ :=
    Matrix.diagonal fun c => if c = a then 1 else 0
  obtain ⟨c, hc⟩ := hscalar (localOpOn A M)
    (mem_operatorNet_iff_support_subset.1 (mem_operatorNet.2 ⟨M, rfl⟩))
  simp only [hone, one_mul, mul_one] at hc
  have hM : M = c • 1 := localOpHom_injective (L := fun _ => Fin d) A (by
    rw [map_smul, map_one, localOpHom_apply, hc])
  have ha := congrFun (congrFun hM a) a
  have hb := congrFun (congrFun hM b) b
  simp [M, hab.symm] at ha hb
  rw [← hb] at ha
  exact one_ne_zero ha

/-- Topological order up to a length of at least one leaves a state outside the ground space. -/
theorem finrank_localGroundSpace_lt_card {D L d r : ℕ} [NeZero L] (hd : 2 ≤ d)
    {Q : (Fin D → ZMod L) → EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d) →L[ℂ]
      EuclideanSpace ℂ ((Fin D → ZMod L) → Fin d)}
    {T : (Fin D → ZMod L) → Finset (Fin D → ZMod L)} {Lstar : ℝ}
    (h : IsTopologicallyOrdered r Q Lstar T) (h1 : 1 ≤ Lstar) :
    Module.finrank ℂ (localGroundSpace T Q Finset.univ) <
      Fintype.card ((Fin D → ZMod L) → Fin d) :=
  finrank_lt_card_of_scalar hd (h.2.2 0 1 le_rfl (by exact_mod_cast h1)).1

end LatticeDynamics
