/-
The quantum representation of a closed surface on links and on its vector space.
-/
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.MappingCylinder
import Canon.Lemmas.FurtherNotions.QuantumAction.Proofs.SurfaceAction
import Canon.Lemmas.QuantumRep.RepTransport
import Canon.Lemmas.WRT.PointStateSpace.EmptyRepresentation

/-!
# The quantum representation of a closed surface

The mapping class group of a surface acts on the operator space `QuantumRep.OperatorSpace` by
moving links.  For a connected closed surface this space is the algebra of endomorphisms of the
vector space `V_p` of the surface, a framed link of the thickened surface acting by gluing the
cylinder with the link in it, and the action of a mapping class is the conjugation by its operator
on `V_p`.

## Main results

* `FurtherNotions.QuantumAction.exists_operatorSpace_equiv`: the operator space is the algebra of
  endomorphisms.
-/

open scoped Manifold ContDiff
open BordismB Function Module Set Skein WRT

noncomputable section

namespace FurtherNotions.QuantumAction

variable {p : ℕ} (hp : 3 ≤ p) {A : ℂˣ} (hA : orderOf A = 2 * p) (S : ExtendedSurface)
  [ConnectedSpace S.surface.carrier]
  (c : ConnectedComponents ((𝓡 2).boundary S.surface.carrier) → ℕ) (d : S.surface.carrier → ℕ)

/-- The operator space of a connected closed surface is the space of endomorphisms of its vector
space: the class of a framed link goes to its operator. -/
theorem exists_operatorSpace_equiv :
    ∃ Ψ : QuantumRep.OperatorSpace S.surface.orientation ∅ A c d ≃ₗ[ℂ]
        Module.End ℂ (StateSpace p A S),
      ∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (QuantumRep.punctured (∅ : Set S.surface.carrier) × ℝ))
        (K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ)),
        (K : Set (S.surface.carrier × ℝ)) = QuantumRep.shadow L →
        Ψ (QuantumRep.OperatorSpace.mk S.surface.orientation ∅ A c d L) =
          surfaceMap hp hA S (SkeinModule.mk _ ℂ A K) := by
  have : IsEmpty ((𝓡 2).boundary S.surface.carrier) := by
    rw [isEmpty_coe_sort]
    exact ModelWithCorners.Boundaryless.boundary_eq_empty
  let Φ := QuantumRep.forgetDiffeomorph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
  have hΦ := QuantumRep.preserves_forgetDiffeomorph (Diffeomorph.refl (𝓡 2) S.surface.carrier ∞)
    (Manifold.Orientation.Preserves.id S.surface.orientation)
  let φ := SkeinModule.mapEquiv (R := ℂ) (A := A) Φ hΦ
  have hker : QuantumRep.relations (thickenedOrientation (S.surface.orientation.restrictOpens
      (QuantumRep.punctured (∅ : Set S.surface.carrier)))) A c d =
      LinearMap.ker ((surfaceMap hp hA S).comp φ.toLinearMap) := by
    ext x
    rw [QuantumRep.relations_eq_radical, LinearMap.mem_ker, LinearMap.comp_apply,
      ← LinearMap.mem_ker, ker_surfaceMap]
    exact (QuantumRep.map_mem_radical_iff Φ hΦ).symm
  refine ⟨(Submodule.quotEquivOfEq _ _ hker).trans (((surfaceMap hp hA S).comp
    φ.toLinearMap).quotKerEquivOfSurjective ((surjective_surfaceMap hp hA S).comp φ.surjective)),
    fun L K hK => ?_⟩
  exact congrArg (surfaceMap hp hA S) (SkeinModule.map_mk_of_coe_eq Φ.contMDiff Φ.injective hΦ hK)

omit [ConnectedSpace S.surface.carrier] in
/-- The operator of an extended mapping class on the vector space of a surface without banded
points is the linear map of its mapping cylinder. -/
theorem mappingClassOperator_apply {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} {n : ℤ}
    {T : PointStateSpace p A (BandedPoints.empty S) →ₗ[ℂ]
      PointStateSpace p A (BandedPoints.empty S)}
    (hT : PointStateSpace.IsMappingClassOperator p A (BandedPoints.empty S) f hf n T)
    {e : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
    (he : ∀ (E : ExtendedSurface) (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
        (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      e (StateSpace.mk p A M L) = PointStateSpace.mk p A
        ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩)
    (v : StateSpace p A S) :
    T (e v) = e ((theory hp hA).linkMap
      { ExtendedBordismB.mappingCylinder f hf with weight := n } ∅ v) := by
  induction v using stateSpace_induction with
  | zero => simp
  | add v w hv hw => simp only [map_add, hv, hw]
  | smul a v hv => simp only [map_smul, hv]
  | mk E M K =>
    obtain ⟨X, LX, j₁, j₂, hg, hLX⟩ := M.exists_gluing_links
      { ExtendedBordismB.mappingCylinder f hf with weight := n } K ∅
    rw [theory_linkMap_mk hp hA hg hLX, he, he]
    refine hT.2 ⟨⟨E, _⟩, M, K, _⟩ X LX _ j₁ j₂ hg (hLX.trans ?_)
    rw [BandedPoints.slidStrands_empty]
    rfl

include hp hA in
/-- **The action on links is the conjugation by the action on the vector space.**  For a connected
closed surface `Σ` the operator space is the space of endomorphisms of the vector space `V_p(Σ)` of
the universal construction, by an isomorphism `Ψ` with the following two properties.

* The operator of a framed link of the thickened surface is given by gluing: it sends the vector of
  a 3-manifold with boundary `Σ`, with a link in it, to the vector of the gluing of this manifold
  and the cylinder over `Σ` with the framed link in it.
* The quantum representation of the mapping class group on the operator space is, for every
  diffeomorphism `f` and every integer `n`, the conjugation by the operator on `V_p(Σ)` of the
  extended mapping class `(f, n)`. -/
theorem exists_equiv_end_rep_eq_conj :
    ∃ Ψ : QuantumRep.OperatorSpace S.surface.orientation ∅ A c d ≃ₗ[ℂ]
        Module.End ℂ (PointStateSpace p A (BandedPoints.empty S)),
      (∀ (L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (QuantumRep.punctured (∅ : Set S.surface.carrier) × ℝ))
        (F : PointFilling (BandedPoints.empty S)) (X : ExtendedBordismB F.1.1 S)
        (LX : Set X.toBordismB.carrier)
        (hLX : (BandedPoints.empty S).IsTangle X.toBordismB.outCollar LX)
        (j₁ : F.2.1.toBordismB.carrier → X.toBordismB.carrier)
        (j₂ : (BordismB.cylinder S.surface).carrier → X.toBordismB.carrier),
        F.2.1.IsGluing (cylinder S) X j₁ j₂ →
        LX = j₁ '' F.2.2.1 ∪ j₂ '' (squeeze S.surface '' QuantumRep.shadow L) →
        Ψ (QuantumRep.OperatorSpace.mk S.surface.orientation ∅ A c d L)
            (PointStateSpace.mk p A F) = PointStateSpace.mk p A ⟨F.1, X, LX, hLX⟩) ∧
      ∀ ρ, PointStateSpace.IsQuantumRepresentation p A S ρ →
        ∀ (f : Surface.diffeoGroup S.surface.orientation (∅ : Set S.surface.carrier))
          (g : ClosedOrientedManifold.OrientedDiffeo S.surface S.surface),
          (∀ x, g.toFun x = (f : S.surface.carrier ≃ₜ S.surface.carrier) x) → ∀ (n : ℤ) x,
            Ψ (QuantumRep.rep S.surface.orientation ∅ A c d (QuotientGroup.mk f)
              (QuantumRep.preservesColours_empty d _) x) =
                (ρ (ClosedOrientedManifold.IsotopyClass.mk g, n)).conj (Ψ x) := by
  obtain ⟨Ψ, hΨ⟩ := exists_operatorSpace_equiv hp hA S c d
  obtain ⟨e, he⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  have hK : ∀ L : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
      (QuantumRep.punctured (∅ : Set S.surface.carrier) × ℝ),
      ∃ K : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ)) (S.surface.carrier × ℝ),
        (K : Set (S.surface.carrier × ℝ)) = QuantumRep.shadow L := fun L =>
    ⟨_, FramedLink.coe_map (QuantumRep.forgetDiffeomorph (Diffeomorph.refl _ _ ∞)).contMDiff
      (QuantumRep.forgetDiffeomorph (Diffeomorph.refl _ _ ∞)).injective
      (QuantumRep.preserves_forgetDiffeomorph (Diffeomorph.refl _ _ ∞)
        (Manifold.Orientation.Preserves.id S.surface.orientation)) L⟩
  refine ⟨Ψ.trans e.conj, ?_, fun ρ hρ f g hfg n x => ?_⟩
  · rintro L ⟨⟨E, hE⟩, M, LM, hLM⟩ X LX hLX j₁ j₂ hg hLXeq
    obtain ⟨K, hK⟩ := hK L
    obtain ⟨LM, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff M LM).1 hLM
    obtain ⟨LX, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff X LX).1 hLX
    have hKs := FramedLink.coe_map (contMDiff_squeeze S.surface) (injective_squeeze S.surface)
      (preserves_squeeze S.surface) K
    have h := theory_linkMap_mk (M := M) (W := cylinder S) (X := X) hp hA hg (K := LM)
      (L := K.map (squeeze S.surface)) (J := LX)
      (hLXeq.trans (congrArg (fun T => j₁ '' (LM : Set M.toBordismB.carrier) ∪ j₂ '' T)
        (hKs.trans (congrArg _ hK)).symm))
    rw [LinearEquiv.trans_apply, hΨ L K hK, surfaceMap_mk hp hA hKs, LinearEquiv.conj_apply_apply,
      ← he E hE M LM, LinearEquiv.symm_apply_apply]
    exact (congrArg e h).trans (he E hE X LX)
  · have hT := hρ g n
    set T := ρ (ClosedOrientedManifold.IsotopyClass.mk g, n)
    set U := (theory hp hA).linkMap { ExtendedBordismB.mappingCylinder g.1 g.2 with weight := n } ∅
    have hU : ∀ v, T (e v) = e (U v) := mappingClassOperator_apply hp hA S hT he
    refine LinearMap.congr_fun (f := (Ψ.trans e.conj).toLinearMap.comp (QuantumRep.rep
      S.surface.orientation ∅ A c d (QuotientGroup.mk f) _).toLinearMap)
      (g := T.conj.toLinearMap.comp (Ψ.trans e.conj).toLinearMap)
      (LinearMap.ext_on_range (QuantumRep.span_range_operatorSpace_mk S.surface.orientation ∅ A c d)
        fun L => ?_) x
    obtain ⟨L', hL'⟩ := QuantumRep.exists_shadow_eq_image f.2 L
    obtain ⟨K, hK⟩ := hK L
    have hF : ContMDiff ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (Prod.map g.1 (id : ℝ → ℝ)) := g.1.contMDiff.prodMap contMDiff_id
    have hFi : Injective (Prod.map g.1 (id : ℝ → ℝ)) := g.1.injective.prodMap injective_id
    have hFo : (thickenedOrientation S.surface.orientation).Preserves
        (thickenedOrientation S.surface.orientation) (Prod.map g.1 (id : ℝ → ℝ)) :=
      Manifold.Orientation.Preserves.prodMap g.2 (Manifold.Orientation.Preserves.id _)
        (g.1.contMDiff.mdifferentiable (by simp)) mdifferentiable_id
    have hK' : ((K.map (Prod.map g.1 (id : ℝ → ℝ)) : FramedLink ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (S.surface.carrier × ℝ)) : Set (S.surface.carrier × ℝ)) = QuantumRep.shadow L' := by
      rw [FramedLink.coe_map hF hFi hFo, hK, hL', show ⇑g.1 =
        (f : S.surface.carrier ≃ₜ S.surface.carrier) from funext hfg]
    have hnat := linkMap_mappingCylinder_surfaceMap hp hA g.1 g.2 n (SkeinModule.mk _ ℂ A K)
    rw [SkeinModule.map_mk hF hFi hFo] at hnat
    refine LinearMap.ext fun w => ?_
    obtain ⟨v, rfl⟩ := (e.trans T).surjective w
    have h1 := QuantumRep.rep_mk_of_shadow (A := A) (c := c)
      (QuantumRep.preservesColours_empty d _) f rfl hL'
    show e.conj (Ψ (QuantumRep.rep S.surface.orientation ∅ A c d _ _ _)) (T (e v)) =
      T.conj (e.conj (Ψ _)) (T (e v))
    rw [h1, hΨ L' _ hK', hΨ L K hK, LinearEquiv.conj_apply_apply, LinearEquiv.conj_apply_apply,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, hU,
      hU, LinearEquiv.symm_apply_apply]
    exact congrArg e (LinearMap.congr_fun hnat v).symm

end FurtherNotions.QuantumAction
