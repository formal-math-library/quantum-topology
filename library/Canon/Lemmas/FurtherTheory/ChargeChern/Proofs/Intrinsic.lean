/-
The Chern class of an Euler structure, read in the torsor of Euler structures.
-/
import Canon.GPPV.Conjecture.Proofs.ConjectureProofs.ChernClass.Presentation
import Canon.Lemmas.EulerStructure.TranslateKnot
import Canon.Lemmas.FurtherTheory.ChargeChern.Proofs.Equivalence

/-!
# The Chern class is intrinsic

On a closed connected oriented three-manifold first homology acts freely and transitively on the
Euler structures, every class by one twist, and every Euler structure has one Chern class
`σ / σ⁻¹`, which is the class that every surgery presentation of the structure gives.

## Main results

* `FurtherTheory.ChargeChern.homologyAction_iff_isTranslate`
* `FurtherTheory.ChargeChern.existsUnique_homologyAction`: the action is free and transitive.
* `FurtherTheory.ChargeChern.existsUnique_isEulerChernClass`
* `FurtherTheory.ChargeChern.isEulerChernClass_iff_exists_presentation`
-/

open scoped Manifold ContDiff
open Set AlgebraicTopology FurtherTheory.IsEulerChernClass

noncomputable section

namespace FurtherTheory.ChargeChern

variable {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] [ConnectedSpace M]

/-- Coordinates of the torsor, in which a class acts by translation. -/
theorem exists_coordinates_homologyAction_iff (o : Manifold.Orientation (𝓡 3) M) :
    ∃ δ : SmoothEulerStructure (𝓡 3) M ≃ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M),
      ∀ h (s t : SmoothEulerStructure (𝓡 3) M), HomologyAction h s t ↔ δ t - δ s = h := by
  obtain ⟨T, hT⟩ := TriangulationB.exists_isOfClass_one (I := 𝓡 3) (M := M)
  let cw := T.cwComplex
  have fin := T.finite_cwComplex
  obtain ⟨e₀, δ, hcan⟩ := SmoothEulerStructure.exists_isCanonical_vadd o hT
  exact ⟨δ, homologyAction_iff o hcan⟩

/-- **The action is free and transitive.** -/
theorem existsUnique_homologyAction (o : Manifold.Orientation (𝓡 3) M) :
    (∀ (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (s : SmoothEulerStructure (𝓡 3) M),
      ∃! t, HomologyAction h s t) ∧
      ∀ s t : SmoothEulerStructure (𝓡 3) M, ∃! h, HomologyAction h s t := by
  obtain ⟨δ, hδ⟩ := exists_coordinates_homologyAction_iff o
  refine ⟨fun h s => ⟨δ.symm (h + δ s), (hδ _ _ _).2 (by simp), fun t ht => ?_⟩,
    fun s t => ⟨_, (hδ _ _ _).2 rfl, fun h hh => ((hδ _ _ _).1 hh).symm⟩⟩
  rw [← (hδ _ _ _).1 ht, sub_add_cancel, Equiv.symm_apply_apply]

/-- Every class acts by one twist along one knot. -/
theorem homologyAction_iff_isTranslate (o : Manifold.Orientation (𝓡 3) M)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) (s t : SmoothEulerStructure (𝓡 3) M) :
    HomologyAction h s t ↔ SmoothEulerStructure.IsTranslate h s t := by
  refine Iff.trans ?_ (SmoothEulerStructure.isTranslate_iff_exists_isTwistOn o).symm
  constructor
  · intro H
    obtain ⟨l, V, γ, hγ, hc⟩ := exists_knot_of_class o h
    obtain ⟨u, v, hu, hv, rfl, htw⟩ := Manifold3.ZeroSurgery.exists_twist V s
    exact ⟨l, V, γ, u, v, hu, hv, hγ, hc, htw, rfl,
      ((existsUnique_homologyAction o).1 h _).unique (.of_isTwistOn V hu hv hγ hc htw) H⟩
  · rintro ⟨l, V, γ, u, v, hu, hv, hγ, hc, htw, rfl, rfl⟩
    exact .of_isTwistOn V hu hv hγ hc htw

variable [TopologicalSpace.MetrizableSpace M]

/-- In coordinates of the torsor the Chern class is the difference of the structure and its
opposite. -/
theorem exists_coordinates_isEulerChernClass_iff (o : Manifold.Orientation (𝓡 3) M) :
    ∃ δ : SmoothEulerStructure (𝓡 3) M ≃ ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M),
      ∀ (o' : Manifold.Orientation (𝓡 3) M) σ h,
        IsEulerChernClass o' σ h ↔ h = δ σ - δ σ.conj := by
  obtain ⟨δ, hδ⟩ := exists_coordinates_homologyAction_iff o
  exact ⟨δ, fun o' σ h => isEulerChernClass_iff.trans ((hδ _ _ _).trans eq_comm)⟩

/-- Every Euler structure has exactly one Chern class, and it is the same for both
orientations. -/
theorem existsUnique_isEulerChernClass (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃! h, ∀ o', IsEulerChernClass o' σ h := by
  obtain ⟨δ, hδ⟩ := exists_coordinates_isEulerChernClass_iff o
  exact ⟨_, fun o' => (hδ o' σ _).2 rfl, fun h hh => (hδ o σ h).1 (hh o)⟩

/-- A structure has at most one Chern class, whatever knots, fields and orientation give it. -/
theorem eq_of_isEulerChernClass {o o' : Manifold.Orientation (𝓡 3) M}
    {σ : SmoothEulerStructure (𝓡 3) M}
    {h h' : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)}
    (hh : IsEulerChernClass o σ h) (hh' : IsEulerChernClass o' σ h') : h = h' := by
  obtain ⟨δ, hδ⟩ := exists_coordinates_isEulerChernClass_iff o
  exact ((hδ o σ h).1 hh).trans ((hδ o' σ h').1 hh').symm

omit [TopologicalSpace.MetrizableSpace M] in
/-- Every Euler structure is the structure of a charge on a surgery link. -/
theorem exists_presentation (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M) :
    ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
      (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
      (k : Fin n → ℤ), Manifold3.IsChargeStructure o Tb φ k σ := by
  obtain ⟨⟨G, hG⟩, rfl⟩ := Quotient.exists_rep σ
  obtain ⟨F, τ, ψ, s, L, T, φ, k, -, -, hk, -⟩ :=
    ConjectureProofs.GPPV.exists_chargeStructure_hasCharge o hG
  exact ⟨_, L, T, φ, k, hk⟩

/-- The surgery data take nothing away: a class is the Chern class exactly when it is that of
some presented structure. -/
theorem isEulerChernClass_iff_exists_presentation (o : Manifold.Orientation (𝓡 3) M)
    (σ : SmoothEulerStructure (𝓡 3) M)
    (h : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) :
    IsEulerChernClass o σ h ↔
      ∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n)
        (Tb : Knot.Tube L) (φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M)
        (k : Fin n → ℤ), Manifold3.IsChargeChernClass o Tb φ k σ h := by
  refine ⟨fun hh => ?_, fun ⟨_, _, _, _, _, _, _, hh⟩ => hh⟩
  obtain ⟨n, L, Tb, φ, k, hk⟩ := exists_presentation o σ
  exact ⟨n, L, Tb, φ, k, hk, ‹_›, hh⟩

end FurtherTheory.ChargeChern
