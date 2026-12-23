/-
Uniformisations of a marked surface, with the lifts of its diffeomorphisms.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Teichmuller.Existence
import Canon.Lemmas.FurtherProofs.LaszloTransport.MarkedDeck

/-!
# The base curve of a marked surface

A closed surface of genus at least two, with a marking of the central extension of its fundamental
group read off a point, is the quotient of the upper half-plane by the group of a point of
Teichmüller space, in such a way that every diffeomorphism has a lift that is equivariant along the
automorphism of the extension it induces.

## Main results

* `LaszloTransport.exists_uniformisation_of_marking`: the point of Teichmüller space.
* `LaszloTransport.exists_markedUniformisation`: the conjugate curve, for a marking that reverses
  the orientation.
-/

open FarTopology.ConformalBlocks FurtherTheory.Faithful FlatConnection LowDimensionalTopology.TwistedHodge
  LaszloRoute QuantumRep.SUn Set UpperHalfPlane
open scoped ComplexConjugate ContDiff Manifold MatrixGroups Topology

noncomputable section

namespace LaszloTransport

variable {g : ℕ}

/-- **Marked uniformisation**, for a marking that preserves the orientation of the surface. -/
theorem exists_uniformisation_of_marking (hg : 2 ≤ g) (S : BordismB.ClosedOrientedManifold 2)
    (hS : Surface.IsOfType S.carrier g 0 0) {p : S.carrier} {q : ({p}ᶜ : Set S.carrier)}
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (hμ : MarkingPreservesOrientation S.orientation μ) :
    ∃ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (P : ℂ → S.carrier), IsTeichmullerPoint h ∧
      IsSmoothUniformisation S h.range P ∧
      ∀ (f : Surface.diffeoGroup S.orientation ({p} : Set S.carrier))
        (α : SurfaceGroupExtension.centreAut g),
        Surface.Mod.InducesExtensionAut ⟨S.orientation, hS⟩ μ (QuotientGroup.mk f) α →
        ∃ F : ℍ → ℍ, Continuous F ∧ (∀ z, P (F z) = (f : S.carrier ≃ₜ S.carrier) (P z)) ∧
          ∀ y z, F (h y • z) = h ((α : MulAut (SurfaceGroupExtension g)) y) • F z := by
  have := simplyConnectedSpace_upperHalfPlane
  obtain ⟨j, hh⟩ := exists_isTeichmullerPoint hg
  have hp := isProperCocompact_of_isDiscreteFaithful hg (isTeichmullerPoint_inflate_iff.1 hh).1
  replace hp : IsProperCocompact j := by
    have hc : ∀ K : Set ℂ, IsCompact K → K ⊆ upperHalfPlaneSet →
        IsCompact (((↑) : ℍ → ℂ) ⁻¹' K) := fun K hK hK' =>
      (UpperHalfPlane.isEmbedding_coe.isInducing.isCompact_preimage_iff
        fun z hz => ⟨⟨z, hK' hz⟩, rfl⟩).2 hK
    obtain ⟨K, hK, hKz⟩ := hp.2
    refine ⟨fun K L hK hK' hL hL' => (hp.1 _ _ (hc K hK hK') (hc L hL hL')).subset ?_,
      ((↑) : ℍ → ℂ) '' K, hK.image UpperHalfPlane.continuous_coe, ?_, fun z hz => ?_⟩
    · rintro γ ⟨z, hz, hγ⟩
      refine ⟨⟨z, hK' hz⟩, hz, ?_⟩
      rw [mem_preimage, ← moebius_coe]
      exact hγ
    · rintro _ ⟨z, -, rfl⟩
      exact z.im_pos
    · obtain ⟨γ, hγ⟩ := hKz ⟨z, hz⟩
      exact ⟨γ, _, hγ, (moebius_coe _ _).symm⟩
  obtain ⟨ζ, r, hr, hball, hfar⟩ := exists_closedBall_disjoint hp fun x : Fin g × Fin 2 =>
    isEdge_basePath (moebius (markedGenerator (inflate j) x) Complex.I)
  obtain ⟨P, hP, rfl, hPI⟩ := exists_isSmoothUniformisation_apply hg hp hh S hS
    (hball (Metric.mem_closedBall_self hr.le)) UpperHalfPlane.I.im_pos (fun γ => dist_pos.1 (by
      have := hfar γ (⟨0, by omega⟩, 0) 0 (left_mem_Icc.2 zero_le_one)
      rw [basePath_zero] at this
      exact hr.trans this)) (Ne.symm q.2)
  obtain ⟨h, hT, hrange, hκ⟩ :=
    exists_isTeichmullerPoint_puncturedDeck hg hp hh hS hP hr hball hfar hPI μ hμ
  refine ⟨h, P, hT, hrange ▸ hP, fun f α hα => ?_⟩
  have := (hS.compl_of_closed (finite_singleton (P ζ))).pathConnectedSpace
  let γ := PathConnectedSpace.somePath (Surface.puncturedHomeo f q) q
  obtain ⟨Φ, hΦ, hΦκ⟩ := exists_equivariant_lift (hπ := hP.isQuotientCoveringMap)
    (e := ⟨UpperHalfPlane.I, hPI⟩) (Surface.puncturedHomeo f) f (fun _ => rfl) γ
  let A : MulAut (SurfaceGroupExtension g) := MulAut.congr μ
    (Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f (fun _ => rfl) γ)
  have hA : ∀ y, μ.symm (A y) = Surface.puncturedExtensionAut (Surface.puncturedHomeo f) f
      (fun _ => rfl) γ (μ.symm y) := fun y => μ.symm_apply_apply _
  have hΦh : ∀ y z, Φ (h y • z) = h (A y) • Φ z := fun y z => by
    rw [hκ, hκ, hA]
    exact hΦκ (μ.symm y) z
  obtain ⟨a, ha⟩ := QuotientGroup.eq.1
    ((Surface.diffeoExtensionClass_eq ⟨S.orientation, hS⟩ μ f γ).symm.trans hα)
  replace ha : A * MulAut.conj a = α := by rw [ha, mul_inv_cancel_left]
  refine ⟨fun z => h (A a) • Φ z, (continuous_const_smul _).comp Φ.continuous, fun z =>
    (hP.isQuotientCoveringMap.map_smul ⟨h (A a), hrange ▸ ⟨_, rfl⟩⟩).trans (hΦ z), fun y z => ?_⟩
  change h (A a) • Φ (h y • z) = h ((α : MulAut (SurfaceGroupExtension g)) y) • h (A a) • Φ z
  rw [hΦh, ← ha, MulAut.mul_apply, MulAut.conj_apply, ← mul_smul, ← mul_smul, ← map_mul h,
    ← map_mul h, ← map_mul A, ← map_mul A, inv_mul_cancel_right]

/-- **The base curve.**  For a marking that reverses the orientation of the surface, the surface is
the conjugate curve of a point of Teichmüller space, and its diffeomorphisms have lifts that are
equivariant along the automorphisms they induce. -/
theorem exists_markedUniformisation {g : ℕ} (hg : 2 ≤ g) (S : BordismB.ClosedOrientedManifold 2)
    (hS : Surface.IsOfType S.carrier g 0 0) {p : S.carrier} {q : ({p}ᶜ : Set S.carrier)}
    (μ : Surface.PuncturedExtension p q ≃* SurfaceGroupExtension g)
    (hμ : MarkingPreservesOrientation (-S.orientation) μ) :
    ∃ (h : SurfaceGroupExtension g →* SL(2, ℝ)) (P : ℂ → S.carrier), IsTeichmullerPoint h ∧
      IsSmoothUniformisation S (mirrorMarking h).range P ∧
      ∀ (f : Surface.diffeoGroup (-S.orientation) ({p} : Set S.carrier))
        (α : SurfaceGroupExtension.centreAut g),
        Surface.Mod.InducesExtensionAut ⟨-S.orientation, hS⟩ μ (QuotientGroup.mk f) α →
        ∃ F : ℍ → ℍ, Continuous F ∧ (∀ z, P (F z) = (f : S.carrier ≃ₜ S.carrier) (P z)) ∧
          ∀ y z, F (mirrorMarking h y • z) =
            mirrorMarking h ((α : MulAut (SurfaceGroupExtension g)) y) • F z := by
  obtain ⟨h, P, hh, hP, hf⟩ := exists_uniformisation_of_marking hg S.reverse hS μ hμ
  have hm : ∀ z : ℍ, 0 < (-conj (z : ℂ)).im := fun z => neg_conj_mem z.im_pos
  let c : ℍ → ℍ := fun z => ⟨-conj (z : ℂ), hm z⟩
  have hc : Continuous c :=
    isEmbedding_coe.continuous_iff.2 (reflectionCLE.continuous.comp continuous_coe)
  have hcc : ∀ z, c (c z) = z := fun z => UpperHalfPlane.ext (neg_conj_neg_conj z)
  have key : ∀ y z, h y • c z = c (mirrorMarking h y • z) := fun y z => by
    refine UpperHalfPlane.ext ((moebius_coe _ _).symm.trans ?_)
    show moebius (h y) (-conj (z : ℂ)) = -conj ((mirrorMarking h y • z : ℍ) : ℂ)
    rw [← moebius_coe, ← neg_conj_neg_conj (moebius (h y) _), ← moebius_reflectConj,
      neg_conj_neg_conj]
    rfl
  refine ⟨h, fun z => P (-conj z), hh, ?_, fun f α hα => ?_⟩
  · have := hP.mirror
    exact ⟨this.isQuotientCoveringMap, this.isLocalDiffeomorphAt, fun z =>
      S.orientation.neg_neg ▸ this.preservesAt z⟩
  · obtain ⟨F, hF, hPF, hFh⟩ := hf f α hα
    refine ⟨fun z => c (F (c z)), hc.comp (hF.comp hc), fun z => ?_, fun y z => ?_⟩
    · exact (congrArg (fun z : ℍ => P z) (hcc (F (c z)))).trans (hPF (c z))
    · change c (F (c _)) = mirrorMarking h _ • c (F (c z))
      rw [← key, hFh, ← hcc (mirrorMarking h _ • _), ← key, hcc]

end LaszloTransport
