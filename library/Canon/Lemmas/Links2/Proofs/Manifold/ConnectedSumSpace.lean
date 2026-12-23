import Canon.Lemmas.Links2.Proofs.Manifold.ConnectedSum
import Canon.Other.Proofs.Lemmas.Manifold.ConnectedSum.Existence

/-!
# The connected sum as a quotient space

The proofs glue the two punctured summands along the punctured unit discs by reversal of the radius.
The quotient space is the connected sum in the official sense: it is homeomorphic to one, and every
connected sum is homeomorphic to such a quotient.

## Main statements

* `Published2.Links.ConnectedSumSpace.homeomorph`: a sum along given discs is their glued space.
* `Published2.Links.ConnectedSumSpace.exists_homeomorph`: every official connected sum is a glued
  space.
* `Published2.Links.ConnectedSumSpace.exists_isConnectedSum`: every glued space is an official
  connected sum.
-/

open Canon Canon.ConnectedSumGlue Function Set
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.ConnectedSumSpace

universe u v w

variable {n : ℕ} {H : Type u} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H} {M₁ : Type v} {M₂ : Type w}
  [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I ∞ M₁]
  [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I ∞ M₂]
  {P : Type*} [TopologicalSpace P] [ChartedSpace H P] [IsManifold I ∞ P]
  {o₁ : ManifoldOrientation I M₁} {o₂ : ManifoldOrientation I M₂} {o : ManifoldOrientation I P}
  {i₁ : EuclideanSpace ℝ (Fin n) → M₁} {i₂ : EuclideanSpace ℝ (Fin n) → M₂}
  {ψ₁ : puncturedAt I (i₁ 0) → P} {ψ₂ : puncturedAt I (i₂ 0) → P}

/-- The two maps of a connected sum agree exactly on the glued points. -/
theorem eq_iff_glued (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂)
    (p : puncturedAt I (i₁ 0)) (q : puncturedAt I (i₂ 0)) :
    ψ₁ p = ψ₂ q ↔ Glued i₁ i₂ (Sum.inl p) (Sum.inr q) := by
  refine (h.eq_iff p q).trans ((exists_radiusFlip_iff
    (P := fun a b => (p : M₁) = i₁ a ∧ (q : M₂) = i₂ b)).trans ?_)
  exact ⟨fun ⟨v, hv, hp, hq⟩ => ⟨v, hv, p, q, rfl, rfl, hp, hq⟩,
    fun ⟨v, hv, p', q', hp, hq, hp', hq'⟩ => by
      obtain rfl := Sum.inl_injective hp
      obtain rfl := Sum.inr_injective hq
      exact ⟨v, hv, hp', hq'⟩⟩

/-- The map of the glued space to a connected sum along the same discs. -/
def toSum (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂) : Space (I := I) i₁ i₂ → P :=
  Quot.lift (Sum.elim ψ₁ ψ₂) fun _ _ ⟨v, hv, p, q, hp, hq, h'⟩ => by
    rw [hp, hq]
    exact (eq_iff_glued h p q).2 ⟨v, hv, p, q, rfl, rfl, h'⟩

/-- No two points of the glued space go to one point. -/
theorem bijective_toSum (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂) :
    Bijective (toSum h) := by
  refine ⟨?_, fun x => ?_⟩
  · rintro ⟨p | p⟩ ⟨q | q⟩ hpq
    · exact congrArg (fun p => Quot.mk _ (Sum.inl p)) (h.injective₁ hpq)
    · exact Quot.sound ((eq_iff_glued h p q).1 hpq)
    · exact (Quot.sound ((eq_iff_glued h q p).1 hpq.symm)).symm
    · exact congrArg (fun p => Quot.mk _ (Sum.inr p)) (h.injective₂ hpq)
  · rcases h.cover.ge (mem_univ x) with ⟨p, rfl⟩ | ⟨q, rfl⟩
    exacts [⟨Quot.mk _ (Sum.inl p), rfl⟩, ⟨Quot.mk _ (Sum.inr q), rfl⟩]

/-- **Sums along given discs.** A connected sum along the discs `i₁` and `i₂` is homeomorphic to
their glued space, by a map that is `ψ₁` and `ψ₂` on the two summands. -/
def homeomorph (h : IsOrientedConnectedSumBy o₁ o₂ o i₁ i₂ ψ₁ ψ₂) :
    Space (I := I) i₁ i₂ ≃ₜ P :=
  (Equiv.ofBijective (toSum h) (bijective_toSum h)).toHomeomorphOfContinuousOpen
    (continuous_quot_lift _ (h.isLocalDiffeomorph₁.contMDiff.continuous.sumElim
      h.isLocalDiffeomorph₂.contMDiff.continuous)) fun U hU => by
    have hf : IsOpenMap (Sum.elim ψ₁ ψ₂) :=
      h.isLocalDiffeomorph₁.isOpenMap.sumElim h.isLocalDiffeomorph₂.isOpenMap
    have e : toSum h '' U = Sum.elim ψ₁ ψ₂ '' (Quot.mk _ ⁻¹' U) := by
      ext x
      constructor
      · rintro ⟨⟨a⟩, ha, rfl⟩
        exact ⟨a, ha, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨_, ha, rfl⟩
    exact e ▸ hf _ (hU.preimage continuous_quot_mk)

/-! ### The official connected sums -/

variable {m : ℕ} {K : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin (m + 1))) H}
  {M : Type v} [TopologicalSpace M] [ChartedSpace H M] [IsManifold K ∞ M] [ConnectedSpace M]
  {N : Type w} [TopologicalSpace N] [ChartedSpace H N] [IsManifold K ∞ N] [ConnectedSpace N]
  {oM : ManifoldOrientation K M} {oN : ManifoldOrientation K N}

/-- **From the official notion to the glued spaces.** An official connected sum of connected
manifolds is homeomorphic to the glued space of two discs, of which the first preserves and the
second reverses orientation. -/
theorem exists_homeomorph [T2Space M] [T2Space N] {P : Type*} [TopologicalSpace P]
    [ChartedSpace H P] [IsManifold K ∞ P] {oP : ManifoldOrientation K P}
    (h : Manifold3.IsConnectedSum (Manifold.Orientation.ofOther oM)
      (Manifold.Orientation.ofOther oN) (Manifold.Orientation.ofOther oP)) :
    ∃ i₁ i₂, IsOrientedDisc oM i₁ ∧ IsOrientedDisc (-oN) i₂ ∧
      Nonempty (Space (I := K) i₁ i₂ ≃ₜ P) :=
  have ⟨_, _, i₁, i₂, _, _, h⟩ := ConnectedSum.isOrientedConnectedSum_of_isConnectedSum h
  ⟨i₁, i₂, h.disc₁, h.disc₂, ⟨homeomorph h⟩⟩

/-- **From the glued spaces to the official notion.** The glued space of two discs, of which the
first preserves and the second reverses orientation, is homeomorphic to an official connected
sum. -/
theorem exists_isConnectedSum {i₁ : EuclideanSpace ℝ (Fin (m + 1)) → M}
    {i₂ : EuclideanSpace ℝ (Fin (m + 1)) → N} (h₁ : IsOrientedDisc oM i₁)
    (h₂ : IsOrientedDisc (-oN) i₂) :
    ∃ (P : Type (max v w)) (_ : TopologicalSpace P) (_ : ChartedSpace H P) (_ : IsManifold K ∞ P)
      (oP : ManifoldOrientation K P), Manifold3.IsConnectedSum (Manifold.Orientation.ofOther oM)
        (Manifold.Orientation.ofOther oN) (Manifold.Orientation.ofOther oP) ∧
          Nonempty (Space (I := K) i₁ i₂ ≃ₜ P) :=
  have ⟨P, t, c, hP, oP, _, _, h⟩ := exists_isOrientedConnectedSumBy h₁ h₂
  ⟨P, t, c, hP, oP,
    IsOrientedConnectedSum.isConnectedSum ⟨inferInstance, inferInstance, _, _, _, _, h⟩,
    ⟨homeomorph h⟩⟩

end Published2.Links.ConnectedSumSpace
