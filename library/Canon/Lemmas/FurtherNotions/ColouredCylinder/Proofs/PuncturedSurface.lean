/-
The skeins of a thickened punctured surface modulo the radical.
-/
import Canon.Bridge.Proofs.BHMV.LagrangianExists
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.Kernel
import Canon.Lemmas.FurtherNotions.ColouredCylinder.Proofs.SpaceEmbedding
import Canon.Lemmas.FurtherNotions.ColouredCylinder.RoundedHandlebody
import Canon.Lemmas.Skein.AlgebraMap

/-!
# The skeins of a thickened punctured surface

Let `S` be a connected closed surface with finitely many marked points, at least one.  The skeins of
the thickened punctured surface, modulo the radical, are the vector space `V_p(T)` of a connected
closed surface `T`, the boundary of a compact 3-manifold with the thickened surface as its inside.
So the operator spaces have finite dimension, and the skeins of the radical vanish in every closed
3-manifold.

## Main definitions

* `FurtherNotions.ColouredCylinder.puncturedOrientation S M`: the orientation of the thickened punctured
  surface.

## Main results

* `FurtherNotions.ColouredCylinder.exists_equiv_stateSpace`: the skeins modulo the radical.
* `FurtherNotions.ColouredCylinder.finite_operatorSpace`: the operator spaces have finite dimension.
* `FurtherNotions.ColouredCylinder.value_punctured_eq_zero`: the radical vanishes in every closed
  3-manifold.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT

noncomputable section

namespace FurtherNotions.ColouredCylinder

/-- The orientation of the thickened punctured surface. -/
abbrev puncturedOrientation (S : ClosedOrientedManifold 2) (M : Set S.carrier) :
    Manifold.Orientation ((𝓡 2).prod 𝓘(ℝ, ℝ)) (QuantumRep.punctured M × ℝ) :=
  thickenedOrientation (S.orientation.restrictOpens (QuantumRep.punctured M))

variable (S : ClosedOrientedManifold 2) [ConnectedSpace S.carrier] {M : Set S.carrier}

/-- The thickened punctured surface embeds into `ℝ³`. -/
theorem exists_embedding_punctured (M : Set S.carrier) :
    ∃ f : QuantumRep.punctured M × ℝ → EuclideanSpace ℝ (Fin 3),
      ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ f ∧ Injective f ∧
      (puncturedOrientation S M).Preserves (Manifold.Orientation.euclidean 3) f := by
  obtain ⟨f, hf, hfi, hfo⟩ := exists_thickened_embedding S.orientation
  have hv : ContMDiff (𝓡 2) (𝓡 2) ∞ (Subtype.val : QuantumRep.punctured M → S.carrier) :=
    contMDiff_subtype_val
  have hv' := contMDiff_prodMap_id hv
  exact ⟨f ∘ Prod.map Subtype.val id, hf.comp hv',
    hfi.comp (Subtype.val_injective.prodMap injective_id), fun q => (hfo _).comp
      (preserves_prodMap_id_of_contMDiff hv (S.orientation.restrictOpens_preserves _) q)
      (hf.mdifferentiable (by simp) _) (hv'.mdifferentiable (by simp) q)⟩

variable (hM : M.Finite) (hMn : M.Nonempty)
include hM hMn

/-- The thickened punctured surface is the inside of a connected extended 3-manifold with connected
boundary. -/
theorem exists_filling_punctured :
    ∃ (T : ExtendedSurface) (H : ExtendedBordismB ExtendedSurface.empty T)
      (ι : QuantumRep.punctured M × ℝ → H.toBordismB.carrier),
      ConnectedSpace T.surface.carrier ∧ ConnectedSpace H.toBordismB.carrier ∧
      IsInside (puncturedOrientation S M) H.toBordismB ι := by
  obtain ⟨T, H, ι, hT, hH, hι, -⟩ := exists_roundedHandlebody S hM hMn
  obtain ⟨L, hL⟩ := T.exists_isLagrangianB
  exact ⟨⟨T, L, hL⟩, ⟨H, 0⟩, ι, hT, hH, hι⟩

/-- The punctured surface has a point. -/
theorem nonempty_punctured : Nonempty (QuantumRep.punctured M) := by
  obtain ⟨D⟩ := nonempty_planeSystem S hM
  obtain ⟨p, hp⟩ := hMn
  refine ⟨⟨D.disc p (EuclideanSpace.single 0 1), fun h => ?_⟩⟩
  rw [hM.isClosed.closure_eq, D.disc_mem_iff hp] at h
  simpa using congrArg norm h

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p)
include hp hA

/-- **The skeins modulo the radical** are the vector space of a connected closed surface. -/
theorem exists_equiv_stateSpace : ∃ T : ExtendedSurface, ConnectedSpace T.surface.carrier ∧
    Nonempty ((SkeinModule (puncturedOrientation S M) ℂ A ⧸
      QuantumRep.radical (puncturedOrientation S M) A) ≃ₗ[ℂ] StateSpace p A T) := by
  obtain ⟨T, H, ι, hT, hH, h⟩ := exists_filling_punctured S hM hMn
  obtain ⟨f, hf, hfi, hfo⟩ := exists_embedding_punctured S M
  obtain ⟨r, hr⟩ := Export.exists_skeinModule_toStateSpace hp
    (IsPrimitiveRoot.coe_units_iff.2 (hA ▸ IsPrimitiveRoot.orderOf A)) H
  let Φ := r.comp (SkeinModule.map (puncturedOrientation S M) H.toBordismB.orientation ℂ A ι)
  have hΦ : ∀ L, Φ (SkeinModule.mk _ ℂ A L) = StateSpace.mk p A H (L.map ι) := fun L => by
    rw [LinearMap.comp_apply, SkeinModule.map_mk h.isLocalDiffeomorph.contMDiff h.injective
      h.preserves, hr]
  have := nonempty_punctured S hM hMn
  have hker : QuantumRep.radical (puncturedOrientation S M) A = LinearMap.ker Φ :=
    Submodule.ext fun x => ⟨fun hx => eq_zero_of_mem_radical hp hA h hΦ hf hfi hfo hx,
      fun hx => mem_radical_of_eq_zero hp hA h hΦ hx⟩
  exact ⟨T, hT, ⟨(Submodule.quotEquivOfEq _ _ hker).trans
    (Φ.quotKerEquivOfSurjective (surjective_of_connectedSpace hp hA h hΦ))⟩⟩

/-- **The operator spaces have finite dimension.** -/
theorem finite_operatorSpace (c : ConnectedComponents ((𝓡 2).boundary S.carrier) → ℕ)
    (d : S.carrier → ℕ) : Module.Finite ℂ (QuantumRep.OperatorSpace S.orientation M A c d) := by
  obtain ⟨T, -, ⟨e⟩⟩ := exists_equiv_stateSpace S hM hMn hp hA
  have := (exists_tqft_proved p hp A hA).2.1 T
  have := Module.Finite.equiv e.symm
  exact Module.Finite.of_surjective (Submodule.factor (le_sup_left : _ ≤ QuantumRep.relations
    (puncturedOrientation S M) A c d)) (Submodule.factor_surjective _)

/-- **The radical vanishes in every closed 3-manifold**, with every framed link off the thickened
punctured surface. -/
theorem value_punctured_eq_zero {x : SkeinModule (puncturedOrientation S M) ℂ A}
    (hx : x ∈ QuantumRep.radical (puncturedOrientation S M) A) {E₀ E' : ExtendedSurface}
    [IsEmpty E₀.surface.carrier] [IsEmpty E'.surface.carrier] {X : ExtendedBordismB E₀ E'}
    {φ : SkeinModule X.toBordismB.orientation ℂ A →ₗ[ℂ] ℂ}
    (hφ : ∀ L, IsExtendedValue p A X L (φ (SkeinModule.mk X.toBordismB.orientation ℂ A L)))
    {c : QuantumRep.punctured M × ℝ → X.toBordismB.carrier}
    (hc : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡∂ (2 + 1)) ∞ c) (hci : Injective c)
    (hco : (puncturedOrientation S M).Preserves X.toBordismB.orientation c)
    {J : FramedLink (𝓡∂ (2 + 1)) X.toBordismB.carrier}
    (hd : Disjoint (range c) (J : Set X.toBordismB.carrier)) :
    φ (SkeinModule.unionRight (puncturedOrientation S M) X.toBordismB.orientation ℂ A c J x) =
      0 := by
  obtain ⟨T, H, ι, hT, -, h⟩ := exists_filling_punctured S hM hMn
  obtain ⟨f, hf, hfi, hfo⟩ := exists_embedding_punctured S M
  have := nonempty_punctured S hM hMn
  exact value_unionRight_eq_zero hp hA h hf hfi hfo hx hφ hc hci hco hd

end FurtherNotions.ColouredCylinder
