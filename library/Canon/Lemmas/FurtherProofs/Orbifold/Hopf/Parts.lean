/-
Hopf maps on open parts of a manifold, and their bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Exists

/-!
# Hopf maps on open parts

If a bundle over an orbifold is that of a Hopf map over an open part, then so it is along each piece
of this part.

## Main results

* `FurtherProofs.Orbifold.IsHopfSpace.onPart`: the orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfAlong.trans`: isomorphic bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.IsHopfBy.isHopfAlong`: the bundle along a piece.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Function Module TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **The orbifold of a Hopf map** over an open part of the manifold. -/
theorem IsHopfSpace.onPart [ChartedSpace H X] {ψ : X → ℂ × ℂ} (h : IsHopfSpace I ψ) (O : Opens X) :
    IsHopfSpace I fun x : O => ψ x where
  contMDiff_proj := fun y => (ContMDiffAt.subtypeVal_comp_iff _ _ _).1
    ((h.contMDiff_proj.comp contMDiff_subtype_val) y)
  mem_regular_iff {y} := h.mem_regular_iff (y := y.1)
  exists_isRoot (y : coverOver I O) := by
    obtain ⟨W, r, hy, hr, hi⟩ := h.exists_isRoot y.1
    refine ⟨Subtype.val ⁻¹' W, fun z => r z.1, hy, ⟨hr.isOpen.preimage continuous_subtype_val,
      hr.contMDiffOn.comp contMDiff_subtype_val.contMDiffOn fun _ hz => hz, fun hz => hr.sq_eq hz⟩,
      fun z hz => ?_⟩
    have hv := Manifold.isLocalDiffeomorph_subtype_val (I := I) (n := ∞) (coverOver I O)
    have hr' := (hr.contMDiffOn.contMDiffAt (hr.isOpen.mem_nhds hz))
    have h1 := (hi z.1 hz).comp ((hv z).mfderivToContinuousLinearEquiv (by simp)).injective
    have h2 := mfderiv_comp z
      ((h.contMDiff_proj.contMDiffAt.prodMk hr').mdifferentiableAt (by simp))
      (hv.mdifferentiable (by simp) z)
    have hp : ContMDiffAt I I ∞ (proj : Cover I O → O) z :=
      (ContMDiffAt.subtypeVal_comp_iff _ _ _).1 ((h.contMDiff_proj.comp contMDiff_subtype_val) z)
    have h3 := mfderiv_comp z (g := Prod.map (Subtype.val : O → X) (id : ℂ × ℂ → ℂ × ℂ))
      (f := fun z : Cover I O => (proj z, r z.1)) (I' := I.prod 𝓘(ℝ, ℂ × ℂ))
      (I'' := I.prod 𝓘(ℝ, ℂ × ℂ)) ((contMDiff_subtype_val.prodMap contMDiff_id).mdifferentiableAt
        one_ne_zero) ((hp.prodMk (hr'.comp z (hv.contMDiff z))).mdifferentiableAt (by simp))
    refine .of_comp (f := mfderiv (I.prod 𝓘(ℝ, ℂ × ℂ)) (I.prod 𝓘(ℝ, ℂ × ℂ))
      (Prod.map (Subtype.val : O → X) (id : ℂ × ℂ → ℂ × ℂ)) (proj z, r z.1)) ?_
    have h4 : (_ : E →L[ℝ] E × ℂ × ℂ) = _ := h3.symm.trans h2
    exact (congrArg (fun L : E →L[ℝ] E × ℂ × ℂ => Injective L) h4).mpr h1

namespace QuaternionBundle

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I X n}
  {F : QuaternionBundle T}

/-- **Isomorphic bundles** are those of a Hopf map along the same pieces. -/
theorem IsHopfAlong.trans {M : Type*} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M]
    {o : Manifold.Orientation J M} {ψ : M → ℂ × ℂ} {j : OpenPartialHomeomorph M X}
    (h : F.IsHopfAlong o ψ j) {E'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E'']
    [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
    {I'' : ModelWithCorners ℝ E'' H''} {X'' : Type*} [TopologicalSpace X''] [OrbifoldSpace I'' X'']
    {T'' : MetricFrame I'' X'' n} {F'' : QuaternionBundle T''} {i : OpenPartialHomeomorph X X''}
    (hT : T.IsPositive T'' i) {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    (hU : ∀ x p q, U x (p * q) = U x p * U x q)
    (hF : F.toMetricBundle.IsCovered F''.toMetricBundle i U) : F''.IsHopfAlong o ψ (j.trans i) := by
  obtain ⟨_, T', F', U', V, h1, h2, h3, h4⟩ := h
  exact ⟨_, T', F', U', _, h1, h2.trans hT, fun x p q => by simp [h3, hU], h4.trans hF⟩

/-- **Pieces of an open part** over which the bundle is that of a Hopf map. -/
theorem IsHopfBy.isHopfAlong [I.Boundaryless] [J.Boundaryless] [ChartedSpace H X] [IsManifold I ∞ X]
    {O : Opens X} {φ : O → ℂ × ℂ} {U : O → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hF : (F.onPart O).IsHopfBy φ U)
    (hφ : IsHopfSpace I φ) {oX : Manifold.Orientation I X} (hT : T.IsOver oX)
    (hp : ∀ y ∈ regular, MDifferentiableAt I I (proj : Cover I X → X) y)
    {M : Type} [TopologicalSpace M] [ChartedSpace H' M] [IsManifold J ∞ M] [T2Space M]
    [SigmaCompactSpace M] {ψ : M → ℂ × ℂ} (hψ : IsHopfMap J ψ) {o : Manifold.Orientation J M}
    {j : OpenPartialHomeomorph M X} (hj : ContMDiffOn J I ∞ j j.source)
    (hj' : ContMDiffOn I J ∞ j.symm j.target)
    (hjO : ∀ x ∈ j.source, ∃ h : j x ∈ O, φ ⟨j x, h⟩ = ψ x)
    (ho : ∀ x ∈ j.source, o.PreservesAt oX j x) (hn : finrank ℝ E' = n) (h0 : 0 < n) :
    F.IsHopfAlong o ψ j := by
  obtain ⟨_, h1, -, -, T', F', U', hT', hF', -⟩ := hψ.exists_isFlatBy o hn h0
  suffices h : ∃ V : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ], (∀ x p q, V x (p * q) = V x p * V x q) ∧
      F'.toMetricBundle.IsCovered F.toMetricBundle j V by
    obtain ⟨V, hV, h2⟩ := h
    refine ⟨_, T', F', U', V, ⟨hF', hψ, h1, hT'⟩, ?_, hV, h2⟩
    exact hT'.isPositive_of_isLift hT (fun y _ => h1.contMDiff_proj.mdifferentiableAt (by simp)) hp
      (fun y _ hy => ⟨(hj.contMDiffAt (j.open_source.mem_nhds hy)).mdifferentiableAt (by simp),
        ho _ hy⟩) fun x hx => (h2 x hx).imp fun e ⟨_, he⟩ => he.toIsLift
  obtain hO | hO := isEmpty_or_nonempty O
  · exact ⟨fun _ => .refl ℝ ℍ[ℝ], fun _ _ _ => rfl, fun x hx => (hO.false ⟨_, (hjO x hx).1⟩).elim⟩
  let c := O.openPartialHomeomorphSubtypeCoe hO
  have hc : ContMDiffOn I I ∞ c.symm c.target :=
    Manifold.contMDiffOn_symm_of_isLocalDiffeomorphAt fun x _ =>
      Manifold.isLocalDiffeomorph_subtype_val O x
  have h2 := QuaternionBundle.IsHopfBy.isCovered hψ h1 hφ hF hF' (j := c.trans j.symm)
    (hj'.comp' contMDiff_subtype_val.contMDiffOn) (hc.comp' hj) fun x hx => by
      obtain ⟨h, h'⟩ := hjO (j.symm x.1) (j.map_target hx.2)
      exact h'.symm.trans (congrArg φ (Subtype.ext (j.right_inv hx.2)))
  have h3 := h2.symm.trans (F.isIdentification_onPart (j := c) fun _ _ => rfl).isCovered
  have h4 {A : ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} (hA : ∀ p q, A (p * q) = A p * A q) (p q : ℍ[ℝ]) :
      A.symm (p * q) = A.symm p * A.symm q := A.injective (by simp [hA])
  have h5 {x : M} (hx : x ∈ j.source) : j x ∈ c.target :=
    (O.openPartialHomeomorphSubtypeCoe_target hO).ge (hjO x hx).1
  refine ⟨_, fun x => h4 (A := (U _).symm.trans (U' _)) fun p q => ?_,
    .of_forall fun x hx => ⟨_, .rfl, _, ?_, ?_, h3⟩⟩
  · simp [h4 (hF.map_mul _), hF'.map_mul]
  · exact ⟨⟨hx, h5 hx⟩, mem_univ _⟩
  · filter_upwards [j.open_source.mem_nhds hx] with y hy using c.right_inv (h5 hy)

end QuaternionBundle

end FurtherProofs.Orbifold
