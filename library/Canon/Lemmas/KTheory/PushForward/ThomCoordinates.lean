/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ClassPullback

/-!
# The Thom homomorphism in coordinates

On a bundle that is a product in suitable coordinates the Thom homomorphism is the product with the
Thom class of a representation.

## Main results

* `KTheory.KOrientedBundle.isProduct_thomHom`: this product.
-/

open Topology

noncomputable section

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

/-- Pull-backs of classes of the twisted groups, as classes of sections with a unit. -/
theorem CompactOperatorBundle.IsBundleMap.val_twistedMap {G K X Y H P Q : Type*} [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [TopologicalSpace X]
    [MulAction G X] [ContinuousSMul G X] [TopologicalSpace Y] [MulAction K Y] [ContinuousSMul K Y]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction K Q] {φ : K →ₜ* G}
    {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle K Y H Q} {f : Y → Along φ X}
    {F : Q → Along φ P} (hF : IsBundleMap σ (τ.along φ) f F) (hf : IsProperMap f) (x : τ.twistedK) :
    (hF.twistedMap hf x).1 =
      (FurtherNotions.TwistedDegree.isBundleMapAlong_out hF).pullClass hf φ.continuous x.1 :=
  FurtherNotions.TwistedDegree.k0Map_eq_pullClass hF hf x.1

section source

variable {G X Y₀ V H P A₀ : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace A₀] [MulAction G A₀]
  {σ : CompactOperatorBundle G X H P} {α : CompactOperatorBundle G Y₀ H A₀}
  {q : V → ℝ} {S : SpinorModule G V q}

/-- **The Thom homomorphism in coordinates** is the product with the Thom class of the spinors. -/
theorem KOrientedBundle.isProduct_thomHom (N : KOrientedBundle G X) {a : ℕ}
    {c : EquivariantMap G N.Total V} {hc : IsProperMap c.1}
    (hN : N.thomClass = (isBundleMap_trivial c).twistedMap hc S.compactThomClass)
    {e : EquivariantMap G Y₀ (Suspended G X a)} (he : IsHomeomorph e.1)
    {F : A₀ → σ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)}
    (hF : IsBundleMap α (σ.suspension a) e.1 F)
    {t : EquivariantMap G (Y₀ × V) (Suspended G N.Total a)} (ht : IsHomeomorph t.1)
    (htc : ∀ y, N.coordinates a c (t.1 y) = (e.1 y.1, y.2))
    {F₁ : A₀ × V → σ.PullbackFrames (N.toBase a)}
    (hF₁ : IsBundleMap (α.prodSpace V) (σ.pullback (N.toBase a)) t.1 F₁)
    (hF' : ∀ p, (F₁ p).1.2 = (F p.1).1.2) (x : σ.TwistedKDegree a) :
    (α.prodPairing V).IsProduct
      (hF.isBundleMapAlong_id.pullClass he.homeomorph.isProperMap continuous_id x.1) S.thomClass
      (hF₁.isBundleMapAlong_id.pullClass ht.homeomorph.isProperMap continuous_id
        (N.thomHom a σ x).1) := by
  let e' : EquivariantMap G (Y₀ × V) (Suspended G X a × V) :=
    ⟨⟨fun y => (e.1 y.1, y.2), by fun_prop⟩, fun g y => Prod.ext (e.2 g y.1) rfl⟩
  have he' : IsHomeomorph e'.1 := he.prodMap IsHomeomorph.id
  have hpf : IsBundleMap (α.prodSpace V) α Prod.fst Prod.fst :=
    ⟨continuous_fst, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₀ := (((σ.isBundleMap_pullback (EquivariantMap.fst :
    EquivariantMap G (Suspended G X a) X)).comp hF).comp hpf).lift (compFst (V := V)
      (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) e' fun _ => rfl
  have h := (Pairing.exteriorProduct_eq_iff (σ.scalarPairing (V := V)
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)) IsHomeomorph.id x
      S.compactThomClass _).1 rfl
  refine h.pullClass_eq (μ' := α.prodPairing V) (h₀ := h₀.isBundleMapAlong_id)
    (hg := he'.homeomorph.isProperMap) IsHomeomorph.id rfl rfl
    (fun p q => Subtype.ext (Prod.ext (Prod.ext (hF.proj_map p).symm rfl) rfl)) rfl
    (pullClass_self (trivialTwisting G V ℂ).isBundleMap_id.isBundleMapAlong_id S.thomClass) ?_
  refine Eq.trans ?_ (congrArg (hF₁.isBundleMapAlong_id.pullClass ht.homeomorph.isProperMap
    continuous_id) ((congrArg Subtype.val (N.thomHom_eq a c hc σ S hN x)).trans
      ((N.isBundleMap_coordinates a c σ).val_twistedMap _ _))).symm
  refine ((FurtherNotions.TwistedDegree.isBundleMapAlong_out
    (N.isBundleMap_coordinates a c σ)).pullClass_pullClass
    (N.isProperMap_coordinates a c hc) continuous_id hF₁.isBundleMapAlong_id
    ht.homeomorph.isProperMap continuous_id h₀.isBundleMapAlong_id he'.homeomorph.isProperMap
    continuous_id (fun _ => rfl) (fun p => Subtype.ext (Prod.ext ?_ (hF' p).symm)) _).symm
  exact (htc _).symm.trans (congrArg (N.coordinates a c) (hF₁.proj_map p).symm)

end source
end KTheory
