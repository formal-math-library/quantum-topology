/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.OrientationMultiples
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.Exchange

/-!
# Morita equivalences from a tube

Two twistings of the tube of a `K`-oriented map are Morita equivalent if they become equal after a
multiplication with a twisting of a point.

## Main definitions

* `KTheory.CompactOperatorBundle.Pairing.toPullback`: products of twistings over a map to a
  pull-back.

## Main results

* `KTheory.KOrientation.nonempty_moritaEquivalence`: the Morita equivalence.
-/

open Topology

noncomputable section

namespace KTheory

open CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

section pullback

variable {G X₁ X₂ X Z H₁ H₂ H P₁ P₂ P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X₁] [MulAction G X₁] [ContinuousSMul G X₁]
  [TopologicalSpace X₂] [MulAction G X₂] [ContinuousSMul G X₂]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace P] [MulAction G P] {τ₁ : CompactOperatorBundle G X₁ H₁ P₁}
  {τ₂ : CompactOperatorBundle G X₂ H₂ P₂} {τ : CompactOperatorBundle G X H P}
  {f : EquivariantMap G (X₁ × X₂) X}

/-- A product of twistings over a map to a pull-back. -/
def CompactOperatorBundle.Pairing.toPullback (μ : Pairing τ₁ τ₂ τ f) (b : EquivariantMap G Z X)
    (f' : EquivariantMap G (X₁ × X₂) Z) (h : ∀ q, b.1 (f'.1 q) = f.1 q) :
    Pairing τ₁ τ₂ (τ.pullback b) f' where
  tensor := μ.tensor
  inner_tensor := μ.inner_tensor
  dense_tensor := μ.dense_tensor
  left := μ.left
  left_tensor := μ.left_tensor
  right := μ.right
  right_tensor := μ.right_tensor
  frame p q := ⟨(f'.1 (τ₁.proj p, τ₂.proj q), μ.frame p q), (h _).trans (μ.proj_frame p q).symm⟩
  continuous_frame := ((f'.1.continuous.comp ((τ₁.continuous_proj.comp continuous_fst).prodMk
    (τ₂.continuous_proj.comp continuous_snd))).prodMk μ.continuous_frame).subtype_mk _
  proj_frame _ _ := rfl
  frame_smul k p q := Subtype.ext (Prod.ext
    ((congrArg f'.1 (Prod.ext (τ₁.proj_smul k p) (τ₂.proj_smul k q))).trans (f'.2 k _))
    (μ.frame_smul k p q))
  frame_act_left p q u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p q u
    exact ⟨w, hw, Subtype.ext (Prod.ext
      (congrArg (fun x => f'.1 (x, τ₂.proj q)) (τ₁.proj_act p u)) h)⟩
  frame_act_right p q v := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_right p q v
    exact ⟨w, hw, Subtype.ext (Prod.ext
      (congrArg (fun x => f'.1 (τ₁.proj p, x)) (τ₂.proj_act q v)) h)⟩

end pullback

section morita

variable {G X Y X₀ Y₀ V H₁ H₂ K P₁ P₂ A₀ P₀ Q : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X₀] [MulAction G X₀] [ContinuousSMul G X₀]
  [TopologicalSpace Y₀] [MulAction G Y₀] [ContinuousSMul G Y₀]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁] [Nontrivial H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂] [Nontrivial H₂]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [Nontrivial K]
  [TopologicalSpace P₁] [MulAction G P₁] [TopologicalSpace P₂] [MulAction G P₂]
  [TopologicalSpace A₀] [MulAction G A₀] [TopologicalSpace P₀] [MulAction G P₀]
  [TopologicalSpace Q] [MulAction G Q]
  {f : EquivariantMap G X Y} {a b : ℕ} (O : KOrientation f a b)
  {σ : CompactOperatorBundle G X H₁ P₁} {τ : CompactOperatorBundle G Y H₂ P₂}
  {σ' : CompactOperatorBundle G Y₀ K A₀} {τ' : CompactOperatorBundle G X₀ K P₀}
  {W : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) K Q}

/-- **Morita equivalences from a tube.** -/
theorem KOrientation.nonempty_moritaEquivalence (c : EquivariantMap G O.normal.Total V)
    {eX : EquivariantMap G (Suspended G Y b) X₀} {eY : EquivariantMap G (Suspended G X a) Y₀}
    (hY : IsHomeomorph eY.1) {c₀ : EquivariantMap G (Y₀ × V) X₀}
    (h : ∀ v, c₀.1 (eY.1 (O.normal.coordinates a c v).1, (O.normal.coordinates a c v).2) =
      eX.1 (O.tube.1 v).1)
    {w : equivariantK0 W.action} (hw : W.IsSplitRepresentationClass
      (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) w)
    (ν : Pairing (τ.suspension b) W τ' (eX.compMap EquivariantMap.fst))
    (μ : Pairing (σ.suspension a) W σ' (eY.compMap EquivariantMap.fst))
    (κ : Pairing σ' (trivialTwisting G V ℂ) (τ'.pullback c₀) ⟨ContinuousMap.id _, fun _ _ => rfl⟩) :
    Nonempty (MoritaEquivalence (σ.pullback (O.normal.toBase a)) (τ.pullback O.tubeToBase)) := by
  let t : EquivariantMap G (Suspended G O.normal.Total a) (Suspended G Y b) :=
    ⟨⟨fun v => (O.tube.1 v).1, continuous_fst.comp O.tube.1.continuous⟩,
      fun g v => congrArg Prod.fst (O.tube.2 g v)⟩
  let e₀ : EquivariantMap G (Suspended G O.normal.Total a) X₀ :=
    ⟨⟨fun v => eX.1 (O.tube.1 v).1, eX.1.continuous.comp t.1.continuous⟩,
      fun g v => (congrArg eX.1 (t.2 g v)).trans (eX.2 g _)⟩
  have hM := (τ.isBundleMap_pullback O.tubeToBase).lift (EquivariantMap.fst :
    EquivariantMap G (Suspended G Y b) Y) t fun _ => rfl
  let M := (ν.mapSource (f' := e₀.compMap EquivariantMap.fst) hM W.isBundleMap_id
    fun _ => rfl).toPullback e₀ EquivariantMap.fst fun _ => rfl
  let g : EquivariantMap G ((Suspended G X a × V) × WithTrivialAction G PUnit.{1}) (Y₀ × V) :=
    ⟨⟨fun q => (eY.1 q.1.1, q.1.2), by fun_prop⟩, fun g q => Prod.ext (eY.2 g q.1.1) rfl⟩
  have hg : IsHomeomorph g.1 :=
    (hY.prodMap IsHomeomorph.id).comp (Homeomorph.prodUnique _ _).isHomeomorph
  obtain ⟨L₀, -⟩ := Pairing.exists_exchange μ κ ((σ.suspension a).prodPairing V) (g' := g)
    (hY.comp (Homeomorph.prodUnique _ _).isHomeomorph) IsHomeomorph.id IsHomeomorph.id hg
    fun _ _ _ => rfl
  have hs : IsBundleMap (σ.pullback (compFst (V := V) (EquivariantMap.fst :
      EquivariantMap G (Suspended G X a) X))) ((σ.suspension a).prodSpace V) id
      (fun p => (⟨(p.1.1.1, p.1.2), p.2⟩, p.1.1.2)) :=
    ⟨(Continuous.subtype_mk ((continuous_fst.comp (continuous_fst.comp
      continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)) _).prodMk
        (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)),
      fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hp (g : G) (v) : (O.normal.coordinates a c (g • v)).1 = g • (O.normal.coordinates a c v).1 :=
    Prod.ext (O.normal.proj_smul g v.1) rfl
  let e₁ : EquivariantMap G (Suspended G O.normal.Total a) (Y₀ × V) :=
    ⟨⟨fun v => (eY.1 (O.normal.coordinates a c v).1, (O.normal.coordinates a c v).2),
      (eY.1.continuous.comp ((O.normal.toBase a).1.continuous.prodMk continuous_snd)).prodMk
        (c.1.continuous.comp continuous_fst)⟩, fun g v => Prod.ext ((congrArg eY.1
          (hp g v)).trans (eY.2 g _)) (c.2 g v.1)⟩
  let L := ((L₀.mapSource (f' := e₁.compMap EquivariantMap.fst)
    (hs.comp (O.normal.isBundleMap_coordinates a c σ)) W.isBundleMap_id fun _ => rfl).mapTarget
      (f' := e₀.compMap EquivariantMap.fst) (τ'.isBundleMap_pullback c₀) fun q =>
        (h q.1).symm).toPullback e₀ EquivariantMap.fst fun _ => rfl
  obtain ⟨q, -, χ, -, -, -, hχ⟩ := IsSplitRepresentationClass.exists_isRepresentationClass
    (c := ⟨w, hw.augmentation_eq_zero⟩) hw
  exact ⟨{
    Fibre := K
    Frames := _
    stable := τ'.pullback e₀
    left :=
      { Space := K
        Frames := Q
        point := W
        frame := q
        character := χ
        unit := ⟨w, hw.augmentation_eq_zero⟩
        isRepresentationClass_unit := hχ
        pairing := L }
    pairing := M }⟩

end morita
end KTheory
