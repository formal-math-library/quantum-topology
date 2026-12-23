/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.ThomCoordinates
import Canon.Lemmas.KTheory.PushForward.StablePushforward
import Canon.Lemmas.KTheory.PushForward.MappedSource

/-!
# Push-forwards in a multiple of the twistings

The push-forward along a `K`-oriented map, for twistings that are identified on its tube by a Morita
equivalence, is known from a tubular embedding, once the twistings have been multiplied with a
twisting of a point.

## Main results

* `KTheory.KOrientation.exists_multiple`: the push-forward in this multiple.
-/

open Topology

noncomputable section

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section official

variable {G X Y X₀ Y₀ V H₁ H₂ K₁ K₂ P₁ P₂ A₀ P₀ Q R : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace Y₀] [T2Space Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace A₀] [MulAction G A₀] [TopologicalSpace P₀] [MulAction G P₀]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace R] [MulAction G R]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {α : CompactOperatorBundle G Y₀ H₁ A₀} {τ₀ : CompactOperatorBundle G X₀ H₂ P₀}
  {E : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K₁ Q}
  {ρ : CompactOperatorBundle G (Suspended G O.normal.Total a) K₂ R}
  {q : V → ℝ} (S : SpinorModule G V q)

/-- **The push-forward of a `K`-oriented map**, with the twistings multiplied. -/
theorem KOrientation.exists_multiple
    (c : EquivariantMap G O.normal.Total V) (hc : IsProperMap c.1)
    (hN : O.normal.thomClass = (isBundleMap_trivial c).twistedMap hc S.compactThomClass)
    {eX : EquivariantMap G X₀ (Suspended G Y b)} (hX : IsHomeomorph eX.1) (hX' : IsProperMap eX.1)
    {eY : EquivariantMap G Y₀ (Suspended G X a)} (hY : IsHomeomorph eY.1) (hY' : IsProperMap eY.1)
    {t : EquivariantMap G (Y₀ × V) (Suspended G O.normal.Total a)} (ht : IsHomeomorph t.1)
    (htc : ∀ y, O.normal.coordinates a c (t.1 y) = (eY.1 y.1, y.2))
    {j : EquivariantMap G (Y₀ × V) (X₀ × O.Thickening)} (hj : IsOpenEmbedding j.1)
    (htj : ∀ y, O.tube.1 (t.1 y) = (eX.1 (j.1 y).1, (j.1 y).2))
    {Fα : A₀ → σ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)}
    {Fτ : P₀ → τ.PullbackFrames (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)}
    (hα : IsBundleMap α (σ.suspension a) eY.1 Fα) (hτ : IsBundleMap τ₀ (τ.suspension b) eX.1 Fτ)
    (L : Pairing (σ.pullback (O.normal.toBase a)) E ρ EquivariantMap.fst)
    (M : Pairing (τ.pullback O.tubeToBase) E ρ EquivariantMap.fst)
    {x : σ.TwistedKDegree a} {w : (τ.pullback O.tubeToBase).twistedK} {y : τ.TwistedKDegree b} {e s}
    (hs : L.IsProduct (O.normal.thomHom a σ x).1 e s)
    (hw : M.IsProduct w.1 e s)
    (hy : τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) O.spinors y =
      τ.twistedPushOpen O.tubeToBase (compFst (V := O.Thickening)
        (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) O.tube (fun _ => rfl)
        O.isOpenEmbedding_tube w)
    {i : EquivariantMap G X₀ X₀} (hi : ∀ y, i.1 y = y) (hi' : IsProperMap i.1) :
    ∃ (P₂ : Type) (_ : TopologicalSpace P₂) (_ : MulAction G P₂)
      (τ₂ : CompactOperatorBundle G X₀ K₂ P₂) (A₂ : Type) (_ : TopologicalSpace A₂)
      (_ : MulAction G A₂) (α₂ : CompactOperatorBundle G Y₀ K₂ A₂)
      (ν₂ : Pairing τ₀ E τ₂ EquivariantMap.fst) (μ₂ : Pairing α E α₂ EquivariantMap.fst)
      (x₂ : equivariantK0 α₂.action) (y₂ : equivariantK0 τ₂.action)
      (z : equivariantK0 (τ₂.pullback (compFst (V := O.Thickening) i)).action),
      μ₂.IsProduct (hα.isBundleMapAlong_id.pullClass hY' continuous_id x.1)
        e x₂ ∧
      ν₂.IsProduct (hτ.isBundleMapAlong_id.pullClass hX' continuous_id y.1)
        e y₂ ∧
      (∃ κ, τ₂.IsTubularPushforward (compFst (V := O.Thickening) i) j hj κ S x₂ z) ∧
      τ₂.IsThomImage i O.spinors (τ₂.pullbackK0 i hi' y₂) z := by
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  let a₀ : EquivariantMap G (Y₀ × V) X₀ :=
    ⟨⟨fun y => (j.1 y).1, continuous_fst.comp j.1.continuous⟩,
    fun g y => congrArg Prod.fst (j.2 g y)⟩
  have hα' : IsBundleMap α σ (fun y => (eY.1 y).1) (fun p => (Fα p).1.2) :=
    (σ.isBundleMap_pullback (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)).comp hα
  have hτ' : IsBundleMap τ₀ τ (fun y => (eX.1 y).1) (fun p => (Fτ p).1.2) :=
    (τ.isBundleMap_pullback (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)).comp hτ
  have hpf : IsBundleMap (α.prodSpace V) α Prod.fst Prod.fst :=
    ⟨continuous_fst, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hu := (hα'.comp hpf).lift (O.normal.toBase a) t fun y => congrArg (fun z => z.1.1) (htc y)
  have hw₁ := (hτ'.comp (τ₀.isBundleMap_pullback a₀)).lift O.tubeToBase t
    fun y => congrArg (fun z => z.1.1) (htj y)
  have hf : ∀ q : (Y₀ × V) × WithTrivialAction G PUnit.{1},
      (t.compMap
        (EquivariantMap.fst : EquivariantMap G (_ × WithTrivialAction G PUnit.{1}) _)).1 q =
        t.1 q.1 := fun _ => rfl
  have hL : IsHomeomorph (t.compMap (EquivariantMap.fst :
    EquivariantMap G ((Y₀ × V) × WithTrivialAction G PUnit.{1}) (Y₀ × V))).1 := ht.comp hfst
  have hs' := hs.mapSource hu ht.homeomorph.isProperMap hL hf
  have hw' := hw.mapSource hw₁ ht.homeomorph.isProperMap hL hf
  have hv := IsThomImage.pullClass O.isOpenEmbedding_tube (fun _ => rfl)
    ((Pairing.exteriorProduct_eq_iff (τ.scalarPairing (EquivariantMap.fst :
      EquivariantMap G (Suspended G Y b) Y)) IsHomeomorph.id y O.spinors.compactThomClass _).1 hy)
      hX hτ ht hi hi' hj
      (a₀ := a₀) (fun _ => hi _) htj hw₁ fun _ => rfl
  exact exists_pushforward_of_stable hi' hj (fun _ => hi _) ht _ _
    (hτ.isBundleMapAlong_id.augmentation_pullClass hX' continuous_id y.2)
    (O.normal.isProduct_thomHom hN hY hα ht htc hu (fun _ => rfl) x) hs' hw' hv

end official
end KTheory
