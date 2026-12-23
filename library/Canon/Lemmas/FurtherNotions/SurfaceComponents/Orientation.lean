/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.CircleBlocks
import Canon.Lemmas.KTheory.PushForward.PowerProducts
import Canon.Lemmas.KTheory.PushForward.TubeIdentification
import Canon.Lemmas.KTheory.Spinors.TorusLines
import Canon.Lemmas.FurtherNotions.SurfaceComponents.ConnectionSpace
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Rigid
import Canon.Lemmas.FurtherNotions.SurfaceComponents.SurfaceTube
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubePush

/-!
# The orientation of a tube of a surface

A tube of a surface with several components over the restriction to the outgoing circles gives a
`K`-orientation of this restriction.  Pull-back followed by push-forward is then the image along
the tube.

## Main definitions

* `FurtherNotions.SurfaceComponents.SurfaceTube.orientation`: the `K`-orientation.

## Main results

* `FurtherNotions.SurfaceComponents.SurfaceTube.pushPull_eq`: pull-back followed by push-forward.
-/

noncomputable section

open KTheory KTheory.ConjugationTwisting KTheory.CompactOperatorBundle Topology
open scoped TensorProduct

namespace FurtherNotions.SurfaceComponents

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G : Type} [Group G] [TopologicalSpace G] {d p q : ℕ} {S : SurfaceType p q}

variable (S G d) in
/-- The flat connections of a surface times `ℝ^{dp}`, with a vector of `ℝ^d` for each incoming
circle. -/
def surfaceBlocks : EquivariantMap (Fin q → G) (Suspended (Fin q → G) (S.Connection G) (d * p))
    (S.Connection G × WithTrivialAction (Fin q → G) (Fin p → EuclideanSpace ℝ (Fin d))) :=
  ⟨⟨fun y => (y.1, WithTrivialAction.mk (vectorBlocks d p y.2.out)),
    continuous_fst.prodMk ((vectorBlocks d p).continuous.comp continuous_snd)⟩, fun _ _ => rfl⟩

/-- It is a homeomorphism. -/
theorem isHomeomorph_surfaceBlocks : IsHomeomorph (surfaceBlocks G d S).1 :=
  IsHomeomorph.id.prodMap (vectorBlocks d p).isHomeomorph

variable [IsTopologicalGroup G]

/-- The tube lies over the restriction to the outgoing circles, in other coordinates. -/
theorem symm_circlesMap_zero {C : SurfaceTube G d S}
    (hC : ∀ y k, ((C.map.1 (y, 0)).1 k).1 = (S.outMap G).1 y.1 k) (x t) :
    (((circlesMap G d q).symm (isHomeomorph_circlesMap G d q)).1
      (C.map.1 ((surfaceBlocks G d S).1 (x, t), 0)).1).1 = (S.outMap G).1 x :=
  funext fun k => (congrArg (fun w : CirclePower G d q => (w k).1)
    (((isHomeomorph_circlesMap G d q).homeomorph _).apply_symm_apply _)).trans (hC _ k)

variable [CompactSpace G] [T2Space G]

/-- **The `K`-orientation of the restriction** to the outgoing circles by a tube of a surface. -/
def SurfaceTube.orientation (C : SurfaceTube G d S)
    (hC : ∀ y k, ((C.map.1 (y, 0)).1 k).1 = (S.outMap G).1 y.1 k) :
    KOrientation (S.outMap G) (d * p) (d * q) :=
  KOrientation.ofTube C.source C.target (isHomeomorph_circlesMap G d q) isHomeomorph_surfaceBlocks
    C.isOpenEmbedding_map (symm_circlesMap_zero hC)

variable [SimplyConnectedSpace (Fin q → G)] [LocallyPathConnectedSpace (Fin q → G)]

/-- **The twistings of the flat connections on a surface** pulled back from the incoming and the
outgoing circles can be identified, if some class has an image along the tube. -/
theorem SurfaceTube.nonempty_identification {C : SurfaceTube G d S}
    (hC : ∀ y k, ((C.map.1 (y, 0)).1 k).1 = (S.outMap G).1 y.1 k) (τ : Twisting G (Conjugation G))
    {K P' Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P'] [MulAction G P'] {τ' : CompactOperatorBundle G (Conjugation G) K P'}
    [TopologicalSpace Q] [MulAction G Q]
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}
    (ν : Pairing τ.bundle κ τ' EquivariantMap.fst) {r : Q} (hr : ∀ g : G, g • r = r)
    {c : equivariantK0 κ.action}
    (hc : κ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    (T : PowerSystem τ' d) {M : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM : ∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K × K => M q.1 q.2)).topologicalClosure = ⊤) {x y}
    (h : C.IsImage (pulledTwisting (S.inMap G) T) (T.twisting q) x y) :
    Nonempty ((C.orientation hC).Identification (S.inMap G) (τ.power p).bundle
      (τ.power q).bundle) := by
  have h₁ := exists_power τ ν hr hc hM hd T p
  have h₂ := exists_power τ ν hr hc hM hd T q
  obtain ⟨R, iR, aR, σ, t, u, ρ, ht, hu, -⟩ := h₁
  obtain ⟨R', iR', aR', σ', t', u', ρ', ht', hu', -⟩ := h₂
  obtain ⟨Q₀, _, _, σ₀, c₀, A, _, _, α, μ, x', P, _, _, τ₁, μ', y', -, -, -, F, hF, -⟩ := h
  let e : EquivariantMap (Fin q → G) ((S.Connection G × WithTrivialAction (Fin q → G)
    (Fin p → EuclideanSpace ℝ (Fin d))) × C.Source) (CirclePower G d q) :=
    EquivariantMap.fst.compMap C.map
  have hE : IsBundleMap (α.prodSpace C.Source) (τ₁.pullback e) id fun q =>
      ⟨((α.prodSpace C.Source).proj q, (F q).1), (congrArg Prod.fst (hF.proj_map q)).symm⟩ :=
    { continuous_map := ((α.prodSpace C.Source).continuous_proj.prodMk
        (continuous_fst.comp hF.continuous_map)).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun q u => Subtype.ext (Prod.ext ((α.prodSpace C.Source).proj_act q u)
        (congrArg Prod.fst (hF.map_act q u)))
      map_smul := fun g q => Subtype.ext (Prod.ext ((α.prodSpace C.Source).proj_smul g q)
        (congrArg Prod.fst (hF.map_smul g q))) }
  exact KOrientation.nonempty_identification_of_tube C.source C.target (S.inMap G)
    (isHomeomorph_circlesMap G d q) isHomeomorph_surfaceBlocks C.isOpenEmbedding_map
    (symm_circlesMap_zero hC) (O := C.orientation hC) rfl ρ ρ' ht ht' hM hd
    (e := suspendedMap (S.inMap G) d) (isProperMap_suspendedMap _) (fun _ => rfl) hu hu' μ' μ
    (c₀ := e) (fun _ => rfl) ((α.prodPairing C.Source).mapTarget hE fun _ => rfl)

variable [SimplyConnectedSpace G] [LocallyPathConnectedSpace G] [SecondCountableTopology G]

/-- Automorphisms of multiples of the pulled back twisting fix all classes. -/
theorem SurfaceTube.isRigid (C : SurfaceTube G d S) {K F P Q R R' A : Type} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [CompleteSpace F] [Nontrivial F] [TopologicalSpace P] [MulAction G P]
    [TopologicalSpace Q] [MulAction (Fin p → G) Q] [TopologicalSpace R] [MulAction (Fin p → G) R]
    [TopologicalSpace R'] [MulAction (Fin q → G) R'] [TopologicalSpace A] [MulAction (Fin q → G) A]
    {τ : CompactOperatorBundle G (Conjugation G) K P} (T : PowerSystem τ d)
    {τ₀ : CompactOperatorBundle (Fin p → G) (Fin p → Conjugation G) F Q}
    {σ : CompactOperatorBundle (Fin p → G) (WithTrivialAction (Fin p → G) PUnit.{1}) K R}
    (ρ : Pairing (τ₀.suspension (d * p)) σ (T.twisting p)
      ((circlesMap G d p).compMap EquivariantMap.fst))
    {σ' : CompactOperatorBundle (Fin q → G) (WithTrivialAction (Fin q → G) PUnit.{1}) K R'}
    {α : CompactOperatorBundle (Fin q → G) (S.Connection G ×
      WithTrivialAction (Fin q → G) (Fin p → EuclideanSpace ℝ (Fin d))) K A}
    (μ : Pairing (pulledTwisting (S.inMap G) T) σ' α EquivariantMap.fst) :
    IsRigid (α.prodSpace C.Source) := by
  have := simplyConnectedSpace_connection S G
  have := locallyPathConnectedSpace_connection S G
  refine isRigid_pulledTwisting T ρ (S.inMap G) (hasTrivialLineBundles_connection S G)
    (fun g t v => ?_) μ
  obtain ⟨f, hf⟩ := C.source.exists_linearMap_smul g
  rw [← hf, ← hf, map_smul]

-- The search for unused instances takes minutes.
set_option linter.unusedSectionVars false in
/-- **Pull-back followed by push-forward** of products of classes for the orientation of a tube is
the image along the tube. -/
theorem SurfaceTube.pushPull_eq {C : SurfaceTube G d S}
    (hC : ∀ y k, ((C.map.1 (y, 0)).1 k).1 = (S.outMap G).1 y.1 k) (τ : Twisting G (Conjugation G))
    {K P' Q : Type} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
    [TopologicalSpace P'] [MulAction G P'] {τ' : CompactOperatorBundle G (Conjugation G) K P'}
    [TopologicalSpace Q] [MulAction G Q]
    {κ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}
    (ν : Pairing τ.bundle κ τ' EquivariantMap.fst) {r : Q} (hr : ∀ g : G, g • r = r)
    {c : equivariantK0 κ.action}
    (hc : κ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c)
    (T : PowerSystem τ' d) (s : τ.bundle.TwistedKDegree d ≃+ τ'.TwistedKDegree d)
    (hs : ∀ x, (ν.suspension d).IsProduct x.val c (s x).val)
    (Ψ : ∀ k, (⨂[ℤ]^k (τ'.TwistedKDegree d)) ≃+ T.CirclesK k)
    (hΨ : ∀ k x, T.IsPowerClass k x (Ψ k (PiTensorProduct.tprod ℤ x)))
    (θ : MoritaEquivalence ((((τ.power p).bundle.along (S.inHom G)).pullback (S.inMap G)).pullback
      ((C.orientation hC).normal.toBase (d * p)))
      ((τ.power q).bundle.pullback (C.orientation hC).tubeToBase))
    (hM : ∃ M : θ.left.Space →ₗ[ℂ] K →ₗ[ℂ] K,
      (∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ
        (Set.range fun q : θ.left.Space × K => M q.1 q.2)).topologicalClosure = ⊤)
    {M' : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hM' : ∀ v v' w w', inner ℂ (M' v w) (M' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (Set.range fun q : K × K => M' q.1 q.2)).topologicalClosure = ⊤)
    (hM₂ : ∃ M : θ.Fibre →ₗ[ℂ] K →ₗ[ℂ] K,
      (∀ v v' w w', inner ℂ (M v w) (M v' w') = inner ℂ v v' * inner ℂ w w') ∧
      (Submodule.span ℂ (Set.range fun q : θ.Fibre × K => M q.1 q.2)).topologicalClosure = ⊤)
    (v : ⨂[ℤ]^p (τ.bundle.TwistedKDegree d)) (w : ⨂[ℤ]^q (τ.bundle.TwistedKDegree d))
    (h : C.IsImage (pulledTwisting (S.inMap G) T) (T.twisting q)
      (pulledClass (S.inMap G) T
        (Ψ p (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) v)).val)
      (Ψ q (PiTensorProduct.map (fun _ => s.toIntLinearEquiv.toLinearMap) w)).val) :
    (C.orientation hC).pushPull (S.inMap G) θ (PiTensorProduct.lift (τ.powerProduct d p) v) =
      PiTensorProduct.lift (τ.powerProduct d q) w := by
  have h₁ := τ.exists_powerMultiplication ν hr hc hM' hd' T s hs (Ψ p) (hΨ p)
  have h₂ := τ.exists_powerMultiplication ν hr hc hM' hd' T s hs (Ψ q) (hΨ q)
  obtain ⟨R, iR, aR, σ, t, u, ρ, E, ht, hu, -, hE, -, hv⟩ := h₁
  obtain ⟨R', iR', aR', σ', t', u', ρ', E', ht', hu', hE₁, hE', -, hv'⟩ := h₂
  obtain ⟨M, hM, hd⟩ := hM
  obtain ⟨M₂, hM₂, hd₂⟩ := hM₂
  have h₃ := isStableTubeImage_pushPull C.source C.target (S.inMap G)
    (isHomeomorph_circlesMap G d q) isHomeomorph_surfaceBlocks C.isOpenEmbedding_map
    (symm_circlesMap_zero hC) (O := C.orientation hC) rfl θ ρ ρ' ht ht' hM hd hM' hd' hM₂ hd₂
    (e := suspendedMap (S.inMap G) d) (isProperMap_suspendedMap _) (fun _ => rfl) hu hu'
    (PiTensorProduct.lift (τ.powerProduct d p) v) (hE _) (hE' _)
  have h₄ := (congrArg (fun z : T.CirclesK p => C.IsImage (pulledTwisting (S.inMap G) T)
    (T.twisting q) (pulledClass (S.inMap G) T z.val) _) (hv v)).mp h₃
  refine hE₁ ((Subtype.ext (IsStableTubeImage.unique C.target ?_ h₄ h)).trans (hv' w).symm)
  intro Q A _ _ _ _ σ α μ
  exact C.isRigid T ρ μ

end FurtherNotions.SurfaceComponents
