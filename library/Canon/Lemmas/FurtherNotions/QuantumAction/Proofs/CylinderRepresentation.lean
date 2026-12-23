/-
The quantum representation on the space of a Heegaard splitting by mapping cylinders.
-/
import Canon.Bridge.Proofs.WRT.PointVectors
import Canon.Lemmas.FurtherNotions.OperatorAgreement
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkConjugation
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SplittingRepresentation
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# The quantum representation by mapping cylinders

Let `s` be a Heegaard splitting of the 3-sphere along a surface `F`.  In the theory of index `p`
the mapping class group of `F` acts on the space of the splitting by the operators of mapping
cylinders, up to scalars.  The lifts of this representation are the automorphisms which carry the
operator of every framed link of `F × ℝ` to that of its image.  So for every splitting and at every
odd index `r ≥ 3` the representation exists, and there is only one.

## Main results

* `FurtherNotions.QuantumAction.exists_linearEquiv_stateSpace`: the space of a splitting is that of its
  surface.
* `FurtherNotions.QuantumAction.isBHMVRepresentation_iff`: the representation by operators of links.
* `FurtherNotions.QuantumAction.existsUnique_isBHMVRepresentation`: existence and uniqueness.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.ColouredCylinder

noncomputable section

namespace FurtherNotions.QuantumAction

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} (s : HeegaardSplitting oF g)
  {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ}

include hp

/-- **The space of a splitting is the space of its surface.**  Sending every framed link of the
first handlebody to the vector of the closed first handlebody `H` with this link identifies the
space of the splitting with the space `V_p` of the boundary of `H`. -/
theorem exists_linearEquiv_stateSpace (hA : IsPrimitiveRoot A (2 * p)) {S : ExtendedSurface}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (h : IsFirstHandlebody s e H.toBordismB j) :
    ∃ Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S,
      ∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
        j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) →
          Θ (BHMVSpace.ofLink s ℂ A L) = StateSpace.mk p A H K := by
  obtain ⟨he, hj, hji, hjo, hjr, hjb⟩ := h
  obtain ⟨H₀, j₀, ι, ε, hj₀, hji₀, hjo₀, hjr₀, hjb₀, hjι, hι, hε, hcol⟩ :=
    exists_handlebody_isInside s S.surface he
  let W : ExtendedBordismB ExtendedSurface.empty S := ⟨H₀, H.weight⟩
  obtain ⟨Θ, hΘ, -⟩ := exists_linearEquiv_of_collar s hp hA.eq_orderOf.symm he hε (H := W) hι hcol
  refine ⟨Θ, fun L K hL => (hΘ L).trans (mk_eq_mk_of_image_eq (H := W) (H' := H)
    (hasUniqueValues hp (IsPrimitiveRoot.coe_units_iff.2 hA)).hasInvariantVectors rfl hj₀ hji₀ hjo₀
    hj hji hjo (hjr₀.trans hjr.symm) (fun y => ?_) ?_)⟩
  · obtain ⟨x, rfl⟩ := e.surjective y
    exact (hjb₀ x).trans (hjb x).symm
  · rw [hL, FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves,
      image_image]
    exact image_congr fun y _ => hjι y

/-- **The quantum representation by operators of links.**  The mapping class group acts by mapping
cylinders exactly when all lifts carry the operator of a framed link of `F × ℝ` to that of its
image. -/
theorem isBHMVRepresentation_iff (hodd : Odd p)
    {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)} :
    IsBHMVRepresentation s p A ρ ↔ IsPrimitiveRoot A (2 * p) ∧
      ∀ (f : Surface.diffeoGroup oF (∅ : Set F)) (T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A),
        QuotientGroup.mk T = ρ (QuotientGroup.mk f) →
          ∀ L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
            (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ)) →
              T.toLinearMap ∘ₗ
                  skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
                skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ
                  T.toLinearMap := by
  refine (and_iff_right hodd).trans (and_congr_right fun hA => ?_)
  have hA' := hA.eq_orderOf.symm
  refine ⟨fun h f T hT L L' => IsBHMVRepresentation.comp_skeinOperator ⟨hodd, hA, h⟩ hT,
    fun h S e H j hH => ?_⟩
  obtain ⟨Θ, hΘ⟩ := exists_linearEquiv_stateSpace s hp hA hH
  obtain ⟨R, hR⟩ := (theory hp hA').toExtendedTQFTB.exists_monoidHom_mappingCylinder S
  refine ⟨Θ, hΘ, fun f f' hf' hff' => ?_⟩
  let T := (Θ.trans (R (ClosedOrientedManifold.IsotopyClass.mk ⟨f', hf'⟩, 0))).trans Θ.symm
  have hT : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
      (Θ.conj T.toLinearMap) := by
    intro E _ M X L K j₁ j₂ hg hK
    have h1 := theory_linkMap_mk hp hA' hg (K := L) (L := ∅) (hK.trans (by simp))
    rw [(theory hp hA').linkMap_empty] at h1
    simpa [T, LinearEquiv.conj_apply] using (LinearMap.congr_fun (hR ⟨f', hf'⟩ 0) _).trans h1
  refine ⟨T, ?_, hT⟩
  obtain ⟨T₀, hT₀⟩ := QuotientGroup.mk_surjective (ρ (QuotientGroup.mk f))
  rw [← hT₀]
  refine mk_eq_mk_of_comp_skeinOperator s (span_range_skeinOperator_eq_top s hp hA') f ?_
  rintro U (rfl | rfl)
  exacts [h f _ hT₀, fun L L' => comp_skeinOperator_of_isBordismOperator hH hΘ hff' hT]

/-- The representation by mapping cylinders is the homomorphism characterised by the operators of
links. -/
theorem isBHMVRepresentation_iff_isQuantumRepresentation (hodd : Odd p)
    {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)} :
    IsBHMVRepresentation s p A ρ ↔ IsQuantumRepresentation s p A ρ :=
  (isBHMVRepresentation_iff s hp hodd).trans
    ((and_iff_right hp).symm.trans (isQuantumRepresentation_iff s).symm)

/-- **Existence and uniqueness.**  For every splitting and at every odd index of the theory there is
one representation of the mapping class group by mapping cylinders. -/
theorem existsUnique_isBHMVRepresentation (hodd : Odd p) (hA : IsPrimitiveRoot A (2 * p)) :
    ∃! ρ, IsBHMVRepresentation s p A ρ := by
  obtain ⟨-, hS, -⟩ := compactSpace_of_bicollar s.isHeegaardSplitting s.isLocalDiffeomorph
    s.injective s.image_zero
  have : ConnectedSpace F := hS
  have := s.t2Space
  have := s.finrank_and_boundaryless.2
  have : IsEmpty (J.boundary F) := by
    rw [ModelWithCorners.Boundaryless.boundary_eq_empty]
    infer_instance
  have hA' := hA.eq_orderOf.symm
  have hspan := span_range_skeinOperator_eq_top s hp hA'
  obtain ⟨-, ρ, -, -, hρ⟩ := exists_linearEquiv_end (c := 0) (d := 0) s
    (exists_skeinOperator_eq_and_mem_radical s hp hA').2 hspan
  refine ⟨ρ, (isBHMVRepresentation_iff_isQuantumRepresentation s hp hodd).2 (hρ p hp hA),
    fun ρ' h' => ?_⟩
  exact ((hρ p hp hA).2.2 ρ').1 ((isBHMVRepresentation_iff s hp hodd).1 h').2

end FurtherNotions.QuantumAction
