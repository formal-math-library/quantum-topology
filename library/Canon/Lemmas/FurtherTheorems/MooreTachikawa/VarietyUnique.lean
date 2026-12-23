/-
The correspondence of a symplectic variety with commuting actions.
-/
import Canon.Lemmas.GarsideBaxter.MooreTachikawa.Holonomic.Contraction
import Canon.Lemmas.FurtherTheorems.MooreTachikawa.HamiltonianVariety

/-!
# The correspondence of a symplectic variety with commuting actions

The moment maps that a correspondence records are no choice: they are determined by the variety, the
two actions and the scaling.

## Main results

* `FurtherTheorems.MooreTachikawa.Correspondence.IsModel.isIsomorphism`: correspondences on one variety
  are isomorphic over it.
* `FurtherTheorems.MooreTachikawa.Correspondence.exists_isomorphic_iff_isModel`: a symplectic variety
  with such actions is one correspondence when it has finitely many symplectic leaves, and none
  otherwise.
-/

noncomputable section

open TensorProduct HopfAlgebra GarsideBaxter.MooreTachikawa

namespace FurtherTheorems.MooreTachikawa.Correspondence

variable {G H : ComplexAlgebraicGroup} {X Y : Correspondence G H}
  {V : HamiltonianAlgebra (Sum.elim (fun _ : Unit ↦ G) fun _ : Unit ↦ H)} {s : Scaling V.poisson}
  {e : X.carrier ≃ₐ[ℂ] V.carrier}

/-- Two correspondences on one variety are isomorphic over it. -/
theorem IsModel.isIsomorphism {f : Y.carrier ≃ₐ[ℂ] V.carrier} (he : X.IsModel V s e)
    (hf : Y.IsModel V s f) : IsIsomorphism X Y (e.trans f.symm) := by
  have := Y.isSymplectic.finiteType
  have := Y.isSymplectic.isReduced
  have hb : ∀ a b, e.trans f.symm (X.poisson.bracket a b) =
      Y.poisson.bracket (e.trans f.symm a) (e.trans f.symm b) := fun a b ↦
    f.symm_apply_eq.2 (by simp [he.bracket, hf.bracket])
  have hs : ∀ g a, e.trans f.symm (X.source.act g a) = Y.source.act g (e.trans f.symm a) :=
    fun g a ↦ f.symm_apply_eq.2 (by simp [he.source_act, hf.source_act])
  have ht : ∀ h a, e.trans f.symm (X.target.act h a) = Y.target.act h (e.trans f.symm a) :=
    fun h a ↦ f.symm_apply_eq.2 (by simp [he.target_act, hf.target_act])
  have hc : ∀ t a, e.trans f.symm (X.scaling.act t a) = Y.scaling.act t (e.trans f.symm a) :=
    fun t a ↦ f.symm_apply_eq.2 (by simp [he.scaling_act, hf.scaling_act])
  exact ⟨hb, hs, ht,
    map_comoment_eq Y.isHolonomic hb hs hc X.scale_source_comoment Y.scale_source_comoment,
    map_comoment_eq Y.isHolonomic hb ht hc X.scale_target_comoment Y.scale_target_comoment, hc⟩

/-- A correspondence isomorphic to one on a variety lives on that variety. -/
theorem IsModel.of_isIsomorphism (he : X.IsModel V s e) {i : X.carrier ≃ₐ[ℂ] Y.carrier}
    (hi : IsIsomorphism X Y i) : Y.IsModel V s (i.symm.trans e) where
  bracket := i.forall_congr_right.1 fun a ↦ i.forall_congr_right.1 fun b ↦ by
    simp [← hi.bracket, he.bracket]
  source_act g := i.forall_congr_right.1 fun a ↦ by simp [← hi.source_act, he.source_act]
  target_act h := i.forall_congr_right.1 fun a ↦ by simp [← hi.target_act, he.target_act]
  scaling_act t := i.forall_congr_right.1 fun a ↦ by simp [← hi.scaling_act, he.scaling_act]

/-- A symplectic variety with Hamiltonian actions of two groups and with a scaling, all of which
commute, is exactly one correspondence up to isomorphism when it has finitely many symplectic
leaves, and none otherwise. -/
theorem exists_isomorphic_iff_isModel (hV : V.poisson.IsHolomorphicSymplecticVariety)
    (hs : ∀ t i g x, s.act t ((V.action i).act g x) = (V.action i).act g (s.act t x)) :
    (∃ X : Correspondence G H, ∀ Y : Correspondence G H,
      X.Isomorphic Y ↔ ∃ e, Y.IsModel V s e) ↔ IsHolonomic V.poisson := by
  refine ⟨fun ⟨X, hX⟩ ↦ ?_, fun hP ↦ ?_⟩
  · obtain ⟨e, he⟩ := (hX X).1 ⟨.refl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl,
      fun _ ↦ rfl, fun _ _ ↦ rfl⟩
    exact X.isHolonomic.of_algEquiv e he.bracket
  · obtain ⟨X, e, he⟩ := exists_isModel hV hs hP
    exact ⟨X, fun Y ↦ ⟨fun ⟨i, hi⟩ ↦ ⟨_, he.of_isIsomorphism hi⟩, fun ⟨f, hf⟩ ↦
      ⟨_, he.isIsomorphism hf⟩⟩⟩

end FurtherTheorems.MooreTachikawa.Correspondence
