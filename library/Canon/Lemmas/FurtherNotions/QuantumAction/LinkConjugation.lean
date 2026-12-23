/-
The quantum representation on the space of a splitting carries operators of links to each other.
-/
import Canon.Lemmas.LinearAlgebra.SkolemNoether
import Canon.Lemmas.FurtherNotions.PointAction.CylinderMap
import Canon.Lemmas.FurtherNotions.QuantumAction.CollarAction
import Canon.Lemmas.FurtherNotions.QuantumAction.HandlebodyVector
import Canon.Lemmas.FurtherNotions.QuantumAction.LinkOperator
import Canon.Lemmas.FurtherNotions.QuantumAction.SplittingSurface
import Canon.Lemmas.StatementNotions.WRT.RibbonRepresentation
import Canon.WRT.QuantumRepresentation.MappingCylinder

/-!
# Mapping cylinders carry operators of links to operators of links

A framed link of `F × ℝ` has an operator on the space of a Heegaard splitting along `F`.  The
mapping cylinder of `f` carries it to the operator of the image of the link under `f × id`: a link
in the collar of a 3-manifold can be put there before or after the mapping cylinder is glued to it.

## Main results

* `FurtherNotions.QuantumAction.comp_skeinOperator_of_isBordismOperator`: for one automorphism.
* `FurtherNotions.IsBHMVRepresentation.comp_skeinOperator`: for the quantum representation.
-/

open scoped Manifold ContDiff
open BordismB Function Set Skein WRT FurtherNotions.ColouredCylinder
open FurtherNotions.PointAction (cylinderMap cylinderMap_squeeze isGluing_mapped)

noncomputable section

namespace FurtherNotions.QuantumAction

variable {p : ℕ} {A : ℂˣ}

/-- **Mapping cylinders carry operators of links to operators of links.**  The operator of the
mapping cylinder of `f` carries the map of the cylinder with a framed link to that of the cylinder
with its image under `f`. -/
theorem comp_linkOperator {S : ExtendedSurface}
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f} {n : ℤ}
    {U B B' : Module.End ℂ (PointStateSpace p A (BandedPoints.empty S))}
    (hU : PointStateSpace.IsMappingClassOperator p A (BandedPoints.empty S) f hf n U)
    {K K' : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier}
    (hB : IsLinkOperator (cylinder S) K B) (hB' : IsLinkOperator (cylinder S) K' B')
    (hK : (K' : Set (BordismB.cylinder S.surface).carrier) = cylinderMap f '' K) :
    U ∘ₗ B = B' ∘ₗ U := by
  have hfP : (BandedPoints.empty S).IsCarried (BandedPoints.empty S) f :=
    ⟨1, fun i => i.elim0, fun i => i.elim0⟩
  refine PointStateSpace.hom_ext fun F => ?_
  obtain ⟨X, LX, j₁, j₂, hX, hset⟩ := exists_framedLink_isGluing F (cylinder S) K
  have hLX := (PointStateSpace.isTangle_empty_outCollar_iff X _).2 ⟨LX, rfl⟩
  refine (congrArg U (hB F X LX hLX j₁ j₂ hX hset)).trans
    ((StatementNotions.apply_mk_of_isCarried hfP hU _).trans (Eq.trans (Eq.symm ?_)
      (congrArg B' (StatementNotions.apply_mk_of_isCarried hfP hU F)).symm))
  refine hB' _ _ _ _ j₁ _ (isGluing_mapped hf hfP hLX hX n)
    (hset.trans (congrArg (j₁ '' F.2.2.1 ∪ ·) ?_))
  exact ((image_congr fun q _ => congrArg j₂ ((cylinderMap f).symm_apply_apply q).symm).trans
    (image_image (j₂ ∘ (cylinderMap f).symm) (cylinderMap f) _).symm).trans
      (congrArg (image (j₂ ∘ (cylinderMap f).symm)) hK.symm)

/-- Without banded points the operator of a mapping class is that of its mapping cylinder. -/
theorem isMappingClassOperator_conj {S : ExtendedSurface}
    {Ψ : StateSpace p A S ≃ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
    (hΨ : ∀ (E : ExtendedSurface) (hE : IsEmpty E.surface.carrier) (M : ExtendedBordismB E S)
      (L : FramedLink (𝓡∂ (2 + 1)) M.toBordismB.carrier),
      Ψ (StateSpace.mk p A M L) = PointStateSpace.mk p A
        ⟨⟨E, hE⟩, M, L, (PointStateSpace.isTangle_empty_outCollar_iff M L).2 ⟨L, rfl⟩⟩)
    {f : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf : S.surface.orientation.Preserves S.surface.orientation f}
    {U : Module.End ℂ (StateSpace p A S)}
    (hU : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f hf) U) :
    PointStateSpace.IsMappingClassOperator p A (BandedPoints.empty S) f hf 0 (Ψ.conj U) := by
  refine ⟨⟨1, fun i => i.elim0, fun i => i.elim0⟩, ?_⟩
  rintro ⟨⟨E, hE⟩, M, L, hL⟩ X LX hLX j₁ j₂ hg hset
  obtain ⟨L, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff M L).1 hL
  obtain ⟨LX, rfl⟩ := (PointStateSpace.isTangle_empty_outCollar_iff X LX).1 hLX
  rw [BandedPoints.slidStrands_empty, image_empty, union_empty] at hset
  refine (congrArg (Ψ ∘ U) ((congrArg Ψ.symm (hΨ E hE M L)).symm.trans
    (Ψ.symm_apply_apply _))).trans ?_
  exact (congrArg Ψ (hU M X L LX j₁ j₂ hg hset)).trans (hΨ E hE X LX)

/-- An automorphism carries one operator to another exactly when the conjugation by it does. -/
theorem comp_eq_comp_iff {V : Type*} [AddCommGroup V] [Module ℂ V] {T : V ≃ₗ[ℂ] V}
    {a b : Module.End ℂ V} :
    T.toLinearMap ∘ₗ a = b ∘ₗ T.toLinearMap ↔ LinearEquiv.conjAlgAut ℂ V T a = b := by
  rw [LinearEquiv.conjAlgAut_apply, ← LinearMap.comp_assoc, LinearEquiv.comp_toLinearMap_symm_eq]

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- A diffeomorphism of `F` as one of a closed surface diffeomorphic to `F`. -/
theorem exists_diffeomorph_apply_eq {S : ClosedOrientedManifold 2} {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.carrier}
    (he : oF.Preserves S.orientation e) (f : Surface.diffeoGroup oF (∅ : Set F)) :
    ∃ f' : S.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.carrier, S.orientation.Preserves S.orientation f' ∧
      ∀ x, f' (e x) = e ((f : F ≃ₜ F) x) := by
  let φ : F ≃ₘ^∞⟮J, J⟯ F := ⟨(f : F ≃ₜ F).toEquiv, Surface.contMDiff_of_mem_diffeoGroup f.2,
    Surface.contMDiff_symm_of_mem_diffeoGroup f.2⟩
  have hφ : oF.Preserves oF φ := f.2.1.1.2.2
  exact ⟨(e.symm.trans φ).trans e, ((Manifold.Orientation.Preserves.diffeomorph_symm
    he).diffeomorph_trans hφ).diffeomorph_trans he,
      fun x => congrArg (e ∘ φ) (e.symm_apply_apply x)⟩

variable [FiniteDimensional ℝ E₀] (s : HeegaardSplitting oF g)

/-- A linear map on the space of the splitting is determined by its values at framed links. -/
theorem hom_ext_ofLink {V : Type*} [AddCommGroup V] [Module ℂ V]
    {Φ Ψ : BHMVSpace s ℂ A →ₗ[ℂ] V}
    (h : ∀ L, Φ (BHMVSpace.ofLink s ℂ A L) = Ψ (BHMVSpace.ofLink s ℂ A L)) : Φ = Ψ :=
  Submodule.linearMap_qext _ (SkeinModule.hom_ext _ ℂ A h)

/-- **The operator of a framed link by gluing.**  Let `H` be the first handlebody as a 3-manifold
with boundary `S`, its collar being the two-sided collar of the splitting, and let `Θ` send the
vectors of framed links of the first handlebody to those of `H` with these links.  The operator of a
framed link of `F × ℝ` on the space of the splitting is then the map of the cylinder with this
link. -/
theorem comp_skeinOperator_of_isLinkOperator {S E : ExtendedSurface}
    [hE : IsEmpty E.surface.carrier] {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} {ε : ℝ} (hε : 0 < ε)
    {H : ExtendedBordismB E S} {ι : s.lower → H.toBordismB.carrier}
    (hι : IsInside s.lowerOrientation H.toBordismB ι)
    (hcol : ∀ (x : F) (t : ℝ) (ht : t < 0), -ε < t →
      ι ⟨s.bicollar (x, t), s.mem_lower x t ht⟩ =
        H.toBordismB.outCollar (Manifold.halfLineMk (-t), e x))
    {Θ : BHMVSpace s ℂ A →ₗ[ℂ] PointStateSpace p A (BandedPoints.empty S)}
    (hΘ : ∀ L : FramedLink (𝓡 3) s.lower, Θ (BHMVSpace.ofLink s ℂ A L) =
      PointStateSpace.mk p A ⟨⟨E, hE⟩, H, (L.map ι : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
        (PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨_, rfl⟩⟩)
    {K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {Kc : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier}
    (hK : (Kc : Set (BordismB.cylinder S.surface).carrier) =
      squeeze S.surface '' (Prod.map e id '' (K : Set (F × ℝ))))
    {B : Module.End ℂ (PointStateSpace p A (BandedPoints.empty S))}
    (hB : IsLinkOperator (cylinder S) Kc B) :
    Θ ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A K) = B ∘ₗ Θ := by
  refine hom_ext_ofLink s fun L' => ?_
  obtain ⟨L, W, j₁, j₂, hg, hset, hL, hW⟩ := exists_isGluing_collarAction s hε hι hcol A K L'
  have hmap := FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves
  have h1 : BHMVSpace.ofLink s ℂ A L' = BHMVSpace.ofLink s ℂ A L :=
    congrArg (Submodule.Quotient.mk (p := BHMVSpace.kernel s ℂ A)) hL
  have h2 : skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A K)
      (BHMVSpace.ofLink s ℂ A L') = BHMVSpace.ofLink s ℂ A W :=
    congrArg (Submodule.Quotient.mk (p := BHMVSpace.kernel s ℂ A)) hW
  show Θ (skeinOperator s ℂ A _ (BHMVSpace.ofLink s ℂ A L')) = B (Θ (BHMVSpace.ofLink s ℂ A L'))
  rw [h2, h1, hΘ W, hΘ L]
  refine (hB ⟨⟨E, hE⟩, H, (L.map ι : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
    (PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨_, rfl⟩⟩ H _
    ((PointStateSpace.isTangle_empty_outCollar_iff H _).2 ⟨W.map ι, rfl⟩) j₁ j₂ hg ?_).symm
  exact (hmap W).trans (hset.trans (congrArg₂ (fun C D => j₁ '' C ∪ j₂ '' D) (hmap L).symm hK.symm))

variable {s}

/-- **Mapping cylinders carry operators of links to operators of links** on the space of a
splitting.  Let `Θ` identify this space with that of the surface, links of the first handlebody `H`
going to the vectors of `H` with these links.  An automorphism `T` which is the operator of the
mapping cylinder of `f` on the second space carries the operator of a framed link of `F × ℝ` to that
of its image under `f × id`. -/
theorem comp_skeinOperator_of_isBordismOperator {S : ExtendedSurface}
    {e : F ≃ₘ^∞⟮J, 𝓡 2⟯ S.surface.carrier} {H : ExtendedBordismB ExtendedSurface.empty S}
    {j : H.toBordismB.carrier → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hH : IsFirstHandlebody s e H.toBordismB j) {Θ : BHMVSpace s ℂ A ≃ₗ[ℂ] StateSpace p A S}
    (hΘ : ∀ (L : FramedLink (𝓡 3) s.lower) (K : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier),
      j '' (K : Set H.toBordismB.carrier) = Subtype.val '' (L : Set s.lower) →
        Θ (BHMVSpace.ofLink s ℂ A L) = StateSpace.mk p A H K)
    {f : F → F} {f' : S.surface.carrier ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ S.surface.carrier}
    {hf' : S.surface.orientation.Preserves S.surface.orientation f'}
    (hff' : ∀ x, f' (e x) = e (f x)) {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (hT : IsBordismOperator (StateSpace.mk p A) (ExtendedBordismB.mappingCylinder f' hf')
      (Θ.conj T.toLinearMap)) {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L' : Set (F × ℝ)) = Prod.map f id '' (L : Set (F × ℝ))) :
    T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap := by
  obtain ⟨he, hj, hji, hjo, hjr, hjb⟩ := hH
  have hS : HasInvariantVectors p A S :=
    hasInvariantVectors_of_isBordismOperator ((Θ.symm.trans T).trans Θ).injective hT
  -- the handlebody may be taken with the collar of the splitting
  obtain ⟨H₀, j₀, ι, ε, hj₀, hji₀, hjo₀, hjr₀, hjb₀, hjι, hι, hε, hcol⟩ :=
    exists_handlebody_isInside s S.surface he
  obtain ⟨ι', hjι', hι'⟩ := exists_isInside s hj hji hjo hjr hjb
  let W : ExtendedBordismB ExtendedSurface.empty S := ⟨H₀, H.weight⟩
  obtain ⟨Ψ, hΨ⟩ := PointStateSpace.exists_linearEquiv_stateSpace S p A
  have hΘ' : ∀ L : FramedLink (𝓡 3) s.lower, (Θ.trans Ψ).toLinearMap (BHMVSpace.ofLink s ℂ A L) =
      PointStateSpace.mk p A ⟨⟨ExtendedSurface.empty, inferInstance⟩, W,
        (L.map ι : FramedLink (𝓡∂ (2 + 1)) W.toBordismB.carrier),
        (PointStateSpace.isTangle_empty_outCollar_iff W _).2 ⟨_, rfl⟩⟩ := fun L => by
    have h1 : j '' (L.map ι' : FramedLink (𝓡∂ (2 + 1)) H.toBordismB.carrier) =
        Subtype.val '' (L : Set s.lower) := by
      rw [FramedLink.coe_map hι'.isLocalDiffeomorph.contMDiff hι'.injective hι'.preserves,
        image_image]
      exact image_congr fun y _ => hjι' y
    have h2 : j₀ '' (L.map ι : FramedLink (𝓡∂ (2 + 1)) H₀.carrier) =
        Subtype.val '' (L : Set s.lower) := by
      rw [FramedLink.coe_map hι.isLocalDiffeomorph.contMDiff hι.injective hι.preserves, image_image]
      exact image_congr fun y _ => hjι y
    refine (congrArg Ψ ((hΘ L _ h1).trans ?_)).trans (hΨ _ _ W _)
    refine mk_eq_mk_of_image_eq (H := H) (H' := W) hS rfl hj hji hjo hj₀ hji₀ hjo₀
      (hjr.trans hjr₀.symm) (fun y => ?_) (h1.trans h2.symm)
    obtain ⟨x, rfl⟩ := e.surjective y
    exact (hjb x).trans (hjb₀ x).symm
  have hF : ContMDiff (J.prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
      (Prod.map e (id : ℝ → ℝ)) := e.contMDiff.prodMap contMDiff_id
  have hFi : Injective (Prod.map e (id : ℝ → ℝ)) := e.injective.prodMap injective_id
  have hc : ∀ K : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ),
      ∃ Kc : FramedLink (𝓡∂ (2 + 1)) (BordismB.cylinder S.surface).carrier,
        (Kc : Set (BordismB.cylinder S.surface).carrier) =
          squeeze S.surface '' (Prod.map e id '' (K : Set (F × ℝ))) := fun K =>
    ⟨(K.map (Prod.map e id)).map (squeeze S.surface), by
      rw [FramedLink.coe_map (contMDiff_squeeze _) (injective_squeeze _) (preserves_squeeze _),
        FramedLink.coe_map hF hFi (preserves_prodMap_id he)]⟩
  obtain ⟨K, hK⟩ := hc L
  obtain ⟨K', hK'⟩ := hc L'
  obtain ⟨B, hB⟩ := exists_isLinkOperator hS (cylinder S) K
  obtain ⟨B', hB'⟩ := exists_isLinkOperator hS (cylinder S) K'
  have h := LinearMap.congr_fun (comp_linkOperator (isMappingClassOperator_conj hΨ hT) hB hB' (by
    rw [hK, hK', hL, image_image, image_image, image_image, image_image]
    refine image_congr fun q _ => ?_
    rw [cylinderMap_squeeze]
    exact congrArg (fun y => squeeze S.surface (y, q.2)) (hff' q.1).symm))
  have h1 := LinearMap.congr_fun
    (comp_skeinOperator_of_isLinkOperator s hε (H := W) hι hcol hΘ' hK hB)
  have h2 := LinearMap.congr_fun
    (comp_skeinOperator_of_isLinkOperator s hε (H := W) hι hcol hΘ' hK' hB')
  have hU : ∀ w, (Θ.trans Ψ) (T w) = Ψ.conj (Θ.conj T.toLinearMap) ((Θ.trans Ψ) w) := fun w =>
    (congrArg (Θ.trans Ψ ∘ T) ((Θ.trans Ψ).symm_apply_apply w)).symm
  refine LinearMap.ext fun w => (Θ.trans Ψ).injective ?_
  exact (hU _).trans ((congrArg _ (h1 w)).trans ((h (Θ.trans Ψ w)).trans
    ((congrArg B' (hU w)).symm.trans (h2 (T w)).symm)))

/-- **The quantum representation carries operators of links to operators of links.**  Every
automorphism in the class `ρ [f]` carries the operator of a framed link of `F × ℝ` to that of its
image under `f × id`. -/
theorem _root_.FurtherNotions.IsBHMVRepresentation.comp_skeinOperator
    {ρ : Surface.Mod oF (∅ : Set F) →* (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A) ⧸
      Subgroup.center (BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A)} (h : IsBHMVRepresentation s p A ρ)
    {f : Surface.diffeoGroup oF (∅ : Set F)} {T : BHMVSpace s ℂ A ≃ₗ[ℂ] BHMVSpace s ℂ A}
    (hT : QuotientGroup.mk T = ρ (QuotientGroup.mk f))
    {L L' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    (hL : (L' : Set (F × ℝ)) = Prod.map (f : F ≃ₜ F) id '' (L : Set (F × ℝ))) :
    T.toLinearMap ∘ₗ skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L) =
      skeinOperator s ℂ A (SkeinModule.mk (thickenedOrientation oF) ℂ A L') ∘ₗ T.toLinearMap := by
  obtain ⟨S, e, he⟩ := s.exists_extendedSurface
  obtain ⟨H, j, hj, hji, hjo, hjr, hjb, -⟩ := exists_handlebody s S.surface he
  have hH : IsFirstHandlebody s e H j := ⟨he, hj, hji, hjo, hjr, hjb⟩
  obtain ⟨Θ, hΘ, hop⟩ := h.2.2 S e ⟨H, 0⟩ j hH
  obtain ⟨f', hf', hff'⟩ := exists_diffeomorph_apply_eq he f
  obtain ⟨T', hT', hU⟩ := hop f f' hf' hff'
  have hc := congrArg (LinearEquiv.quotientCenterEquivAlgAut ℂ _) (hT.trans hT')
  rw [LinearEquiv.quotientCenterEquivAlgAut_mk, LinearEquiv.quotientCenterEquivAlgAut_mk] at hc
  rw [comp_eq_comp_iff, hc, ← comp_eq_comp_iff]
  exact comp_skeinOperator_of_isBordismOperator (H := ⟨H, 0⟩) hH hΘ hff' hU hL

end FurtherNotions.QuantumAction
