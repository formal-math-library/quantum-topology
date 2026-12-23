/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.OrientationMultiples
import Canon.Lemmas.KTheory.PushForward.CommonMultiples

/-!
# Push-forwards in given multiples of the twistings

The push-forward along a `K`-oriented map is known from a tubular embedding, once the twistings have
been multiplied with given twistings of a point.

## Main results

* `KTheory.KOrientation.exists_correspondence`: the push-forward in these multiples.
-/

open Topology

noncomputable section

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section official

variable {G X Y X₀ Y₀ V H₁ H₂ K K₁ K₂ P₁ P₂ A₀ P₀ A₁ T₁ Q R Q₂ Q₃ : Type} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [SimplyConnectedSpace G]
  [LocallyPathConnectedSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X₀] [T2Space X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace Y₀] [T2Space Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁] [Nontrivial K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂] [Nontrivial K₂]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace A₀] [MulAction G A₀] [TopologicalSpace P₀] [MulAction G P₀]
  [TopologicalSpace A₁] [MulAction G A₁] [TopologicalSpace T₁] [MulAction G T₁]
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace R] [MulAction G R]
  [TopologicalSpace Q₂] [MulAction G Q₂] [TopologicalSpace Q₃] [MulAction G Q₃]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {α : CompactOperatorBundle G Y₀ H₁ A₀} {τ₀ : CompactOperatorBundle G X₀ H₂ P₀}
  {α₁ : CompactOperatorBundle G Y₀ K A₁} {τ₁ : CompactOperatorBundle G X₀ K T₁}
  {E : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K₁ Q}
  {A : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₂}
  {B : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₃}
  {ρ : CompactOperatorBundle G (Suspended G O.normal.Total a) K₂ R}
  {q : V → ℝ} (S : SpinorModule G V q)

/-- **The push-forward of a `K`-oriented map**, with the twistings multiplied. -/
theorem KOrientation.exists_correspondence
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
    (he : E.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) e)
    (hs : L.IsProduct (O.normal.thomHom a σ x).1 e s) (hw : M.IsProduct w.1 e s)
    (hy : τ.thomHom (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y) O.spinors y =
      τ.twistedPushOpen O.tubeToBase (compFst (V := O.Thickening)
        (EquivariantMap.fst : EquivariantMap G (Suspended G Y b) Y)) O.tube (fun _ => rfl)
        O.isOpenEmbedding_tube w)
    {i : EquivariantMap G X₀ X₀} (hi : ∀ y, i.1 y = y) (hi' : IsProperMap i.1)
    (ν₁ : Pairing τ₀ A τ₁ EquivariantMap.fst) (μ₁ : Pairing α B α₁ EquivariantMap.fst)
    {r : Q₂} (hr : ∀ g : G, g • r = r) {r' : Q₃} (hr' : ∀ g : G, g • r' = r')
    {T : K₁ →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT : ∀ v v' w w', inner ℂ (T v w) (T v' w') = inner ℂ v v' * inner ℂ w w')
    (hd : (Submodule.span ℂ (Set.range fun q : K₁ × K => T q.1 q.2)).topologicalClosure = ⊤)
    {T' : K →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT' : ∀ v v' w w', inner ℂ (T' v w) (T' v' w') = inner ℂ v v' * inner ℂ w w')
    (hd' : (Submodule.span ℂ (Set.range fun q : K × K => T' q.1 q.2)).topologicalClosure = ⊤)
    {T₂ : K₂ →ₗ[ℂ] K →ₗ[ℂ] K}
    (hT₂ : ∀ v v' w w', inner ℂ (T₂ v w) (T₂ v' w') = inner ℂ v v' * inner ℂ w w')
    (hd₂ : (Submodule.span ℂ (Set.range fun q : K₂ × K => T₂ q.1 q.2)).topologicalClosure = ⊤)
    {u u' x₁ y₁} (hu : A.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u)
    (hu' : B.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) u')
    (hx₁ : μ₁.IsProduct (hα.isBundleMapAlong_id.pullClass hY' continuous_id x.1)
      u' x₁)
    (hy₁ : ν₁.IsProduct (hτ.isBundleMapAlong_id.pullClass hX' continuous_id y.1)
      u y₁) :
    ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q₀)
      (c₀ : equivariantK0 σ₀.action) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ' : CompactOperatorBundle G X₀ K P) (ν : Pairing τ₁ σ₀ τ' EquivariantMap.fst)
      (y : equivariantK0 τ'.action) (A' : Type) (_ : TopologicalSpace A') (_ : MulAction G A')
      (α' : CompactOperatorBundle G Y₀ K A') (μ : Pairing α₁ σ₀ α' EquivariantMap.fst)
      (x : equivariantK0 α'.action)
      (z : equivariantK0 (τ'.pullback (compFst (V := O.Thickening) i)).action),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧
      ν.IsProduct y₁ c₀ y ∧ μ.IsProduct x₁ c₀ x ∧
      (∃ κ, τ'.IsTubularPushforward (compFst (V := O.Thickening) i) j hj κ S x z) ∧
      τ'.IsThomImage i O.spinors (τ'.pullbackK0 i hi' y) z := by
  obtain ⟨P₂, _, _, τ₂, A₂, _, _, α₂, ν₂, μ₂, x₂, y₂, z, hx₂, hy₂, h, h'⟩ :=
    O.exists_multiple S c hc hN hX hX' hY hY' ht htc hj htj hα hτ L M hs hw hy hi hi'
  exact exists_multiple_correspondence ν₂ μ₂ ν₁ μ₁ hr hr' hT hd hT' hd' hT₂ hd₂ he hu hu' hx₂
    hy₂ hx₁ hy₁ h h'

end official
end KTheory
