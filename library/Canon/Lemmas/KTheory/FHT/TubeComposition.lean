/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ProductAssoc
import Canon.Lemmas.KTheory.FHT.ZeroSection
import Canon.Lemmas.KTheory.SpinorSum
import Canon.Lemmas.KTheory.TensorHilbert

/-!
# Push-forwards along composites of zero sections

A tube `Y × V → Z` and a tube `Z × W → Z'` give the tube `Y × (V × W) → Z'`, and identifications of
the twistings along the two give one along the third.  The push-forward along the composite of the
zero sections is the composite of the push-forwards.

## Main definitions

* `KTheory.EquivariantMap.compTube`: the tube of a composite.
* `KTheory.CompactOperatorBundle.Pairing.compTube`: the identification of the twistings along it.

## Main results

* `KTheory.CompactOperatorBundle.tubularPushforward_tubularPushforward`: push-forwards compose.
-/

noncomputable section

open Topology

namespace KTheory

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction
  MulAction.toSemigroupAction SemigroupAction.toSMul

namespace EquivariantMap

variable {G Y V Z W Z' : Type*} [TopologicalSpace Y] [TopologicalSpace V] [TopologicalSpace Z]
  [TopologicalSpace W] [TopologicalSpace Z'] [SMul G Y] [SMul G V] [SMul G Z] [SMul G W] [SMul G Z']

/-- The tube `Y × (V × W) → Z'` of the composite of two zero sections. -/
def compTube (j : EquivariantMap G (Y × V) Z) (k : EquivariantMap G (Z × W) Z') :
    EquivariantMap G (Y × (V × W)) Z' :=
  ⟨⟨fun y => k.1 (j.1 (y.1, y.2.1), y.2.2), by fun_prop⟩, fun g y =>
    (congrArg (fun z => k.1 (z, g • y.2.2)) (j.2 g (y.1, y.2.1))).trans
      (k.2 g (j.1 (y.1, y.2.1), y.2.2))⟩

/-- It is an open embedding. -/
theorem isOpenEmbedding_compTube {j : EquivariantMap G (Y × V) Z} {k : EquivariantMap G (Z × W) Z'}
    (hj : IsOpenEmbedding j.1) (hk : IsOpenEmbedding k.1) : IsOpenEmbedding (compTube j k).1 := by
  have h := (hk.comp (hj.prodMap .id)).comp (Homeomorph.prodAssoc Y V W).symm.isOpenEmbedding
  exact h

end EquivariantMap

namespace CompactOperatorBundle

open EquivariantMap

variable {G X X' Y Z Z' V W H₀ H H' Q P P' : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Z'] [MulAction G Z'] [ContinuousSMul G Z']
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace P'] [MulAction G P']
  {σ : CompactOperatorBundle G Y H₀ Q} {τ : CompactOperatorBundle G X H P}
  {τ' : CompactOperatorBundle G X' H' P'} {b : EquivariantMap G Z X} {b' : EquivariantMap G Z' X'}
  {j : EquivariantMap G (Y × V) Z} {k : EquivariantMap G (Z × W) Z'}

/-- The restriction to a tube of an identification of twistings. -/
def Pairing.restrictTube (j : EquivariantMap G (Y × V) Z)
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W))) :
    Pairing (τ.pullback (b.compMap j)) (trivialTwisting G W ℂ)
      (τ'.pullback (b'.compMap (compTube j k))) (prodAssoc G Y V W) where
  tensor := κ.tensor
  inner_tensor := κ.inner_tensor
  dense_tensor := κ.dense_tensor
  left := κ.left
  left_tensor := κ.left_tensor
  right := κ.right
  right_tensor := κ.right_tensor
  frame p r := ⟨((p.1.1.1, (p.1.1.2, r.1)),
      (κ.frame (τ.frameMap (b.compMap j) b j (fun _ => rfl) p) r).1.2), by
    have h := congrArg (fun z => b'.1 (k.1 z)) (κ.proj_frame (τ.frameMap (b.compMap j) b j
      (fun _ => rfl) p) r)
    exact h.symm.trans (κ.frame (τ.frameMap (b.compMap j) b j (fun _ => rfl) p) r).2⟩
  continuous_frame := by
    have hb := (τ.isBundleMap_frameMap (b.compMap j) b j fun _ => rfl).continuous_map
    exact Continuous.subtype_mk (Continuous.prodMk (by fun_prop) (continuous_snd.comp
      (continuous_subtype_val.comp (κ.continuous_frame.comp
        ((hb.comp continuous_fst).prodMk continuous_snd))))) _
  proj_frame _ _ := rfl
  frame_smul g p r := by
    have hb := (τ.isBundleMap_frameMap (b.compMap j) b j fun _ => rfl).map_smul g p
    exact Subtype.ext (Prod.ext rfl (congrArg (fun e => e.1.2)
      ((congrArg (κ.frame · (g • r)) hb).trans (κ.frame_smul g _ r))))
  frame_act_left p r u := by
    obtain ⟨w, hw, h⟩ := κ.frame_act_left (τ.frameMap (b.compMap j) b j (fun _ => rfl) p) r u
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl (congrArg (fun e => e.1.2) h))⟩
  frame_act_right p r v := by
    obtain ⟨w, hw, h⟩ := κ.frame_act_right (τ.frameMap (b.compMap j) b j (fun _ => rfl) p) r v
    exact ⟨w, hw, Subtype.ext (Prod.ext rfl (congrArg (fun e => e.1.2) h))⟩

/-- The identification of twistings along the tube of a composite. -/
def Pairing.compTube
    (μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W))) :
    Pairing σ (trivialTwisting G (V × W) ℂ) (τ'.pullback (b'.compMap (compTube j k)))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ :
        EquivariantMap G (Y × (V × W)) (Y × (V × W))) where
  tensor := κ.tensor ∘ₗ μ.tensor.flip 1
  inner_tensor v v' w w' := by
    simp [κ.inner_tensor, μ.inner_tensor]
  dense_tensor := by
    let S := (Submodule.span ℂ (Set.range fun q : H₀ × ℂ =>
      (κ.tensor ∘ₗ μ.tensor.flip 1) q.1 q.2)).topologicalClosure
    have hS : ∀ u z, κ.tensor u z ∈ S := fun u z => by
      let L : H →L[ℂ] H' := (κ.tensor.flip z).mkContinuous ‖z‖ fun v => by
        rw [LinearMap.flip_apply, norm_tensor_eq κ.inner_tensor, mul_comm]
      have hL : (Submodule.span ℂ (Set.range fun q : H₀ × ℂ => μ.tensor q.1 q.2)).topologicalClosure
          ≤ S.comap L.toLinearMap := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          ((Submodule.isClosed_topologicalClosure _).preimage L.continuous)
        rintro _ ⟨q, rfl⟩
        have hq : μ.tensor q.1 q.2 = μ.tensor (q.2 • q.1) 1 := by
          rw [map_smul, LinearMap.smul_apply, ← map_smul, smul_eq_mul, mul_one]
        refine Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨(q.2 • q.1, z), ?_⟩)
        exact (congrArg (κ.tensor · z) hq).symm
      exact hL (μ.dense_tensor ▸ Submodule.mem_top)
    refine top_unique (κ.dense_tensor ▸ Submodule.topologicalClosure_minimal _
      (Submodule.span_le.2 ?_) (Submodule.isClosed_topologicalClosure _))
    rintro _ ⟨q, rfl⟩
    exact hS q.1 q.2
  left := κ.left.comp μ.left
  left_tensor T v w := by
    simp [κ.left_tensor, μ.left_tensor]
  right := κ.right
  right_tensor T v w := by
    simp [κ.right_tensor]
  frame p r := (κ.restrictTube j).frame (μ.frame p (r.1.1, r.2)) (r.1.2, r.2)
  continuous_frame := by
    have h : Continuous fun q : Q × (trivialProjectiveRep G ℂ).Frames (V × W) =>
        (q.1, ((q.2.1.1, q.2.2) : (trivialProjectiveRep G ℂ).Frames V)) :=
      continuous_fst.prodMk (((continuous_fst.comp continuous_fst).prodMk continuous_snd).comp
        continuous_snd)
    have h' : Continuous fun q : Q × (trivialProjectiveRep G ℂ).Frames (V × W) =>
        ((q.2.1.2, q.2.2) : (trivialProjectiveRep G ℂ).Frames W) :=
      ((continuous_snd.comp continuous_fst).prodMk continuous_snd).comp continuous_snd
    exact (κ.restrictTube j).continuous_frame.comp ((μ.continuous_frame.comp h).prodMk h')
  proj_frame p r := ((κ.restrictTube j).proj_frame _ _).trans
    (congrArg (fun y : Y × V => (y.1, (y.2, r.1.2))) (μ.proj_frame p (r.1.1, r.2)))
  frame_smul g p r :=
    (congrArg ((κ.restrictTube j).frame · _) (μ.frame_smul g p (r.1.1, r.2))).trans
      ((κ.restrictTube j).frame_smul g (μ.frame p (r.1.1, r.2)) (r.1.2, r.2))
  frame_act_left p r u := by
    obtain ⟨w, hw, h⟩ := μ.frame_act_left p (r.1.1, r.2) u
    obtain ⟨w', hw', h'⟩ :=
      (κ.restrictTube j).frame_act_left (μ.frame p (r.1.1, r.2)) (r.1.2, r.2) w
    exact ⟨w', hw'.trans (congrArg κ.left hw), (congrArg ((κ.restrictTube j).frame · _) h).trans h'⟩
  frame_act_right p r v := by
    have := subsingleton_frame_complex
    obtain ⟨w, hw, h⟩ := (κ.restrictTube j).frame_act_right (μ.frame p (r.1.1, r.2)) (r.1.2, r.2) v
    refine ⟨w, hw, Eq.trans ?_ h⟩
    exact congrArg (fun s : Frame ℂ => (κ.restrictTube j).frame (μ.frame p (r.1.1, s))
      ((trivialTwisting G W ℂ).act (r.1.2, r.2) v))
        (Subsingleton.elim ((trivialTwisting G (V × W) ℂ).act r v).2 r.2)

/-- An operator of `ℂ` is a scalar. -/
theorem eq_algebraMap_scalar (T : ℂ →L[ℂ] ℂ) : T = algebraMap ℂ _ (T 1) :=
  ContinuousLinearMap.ext_ring (by simp [Algebra.algebraMap_eq_smul_one])

omit [ContinuousSMul G Z'] in
/-- The two identifications, one after the other, agree with that along the composite. -/
theorem isAssociated_compTube
    (μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W))) :
    Pairing.IsAssociated μ (κ.restrictTube j) (trivialPairing G V W) (μ.compTube κ) where
  frame_eq p q r := by
    have := subsingleton_frame_complex
    exact congrArg (fun s : Frame ℂ => (κ.restrictTube j).frame (μ.frame p (q.1, q.2)) (r.1, s))
      (Subsingleton.elim _ _)
  left_eq _ := rfl
  middle_eq T := by
    rw [eq_algebraMap_scalar T, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  right_eq T := by
    rw [eq_algebraMap_scalar T, AlgHom.commutes, AlgHom.commutes]
    exact (AlgHom.commutes _ _).symm

end CompactOperatorBundle

namespace CompactOperatorBundle

open EquivariantMap

variable {G X X' Y Z Z' V W H₀ H H' Q P P' : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace Z'] [T2Space Z'] [MulAction G Z'] [ContinuousSMul G Z']
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [LocallyCompactSpace V]
  [MulAction G V] [ContinuousSMul G V]
  [AddCommGroup W] [Module ℝ W] [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
  [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H₀] [InnerProductSpace ℂ H₀] [CompleteSpace H₀] [Nontrivial H₀]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H'] [Nontrivial H']
  [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace P'] [MulAction G P']
  {σ : CompactOperatorBundle G Y H₀ Q} {τ : CompactOperatorBundle G X H P}
  {τ' : CompactOperatorBundle G X' H' P'} {b : EquivariantMap G Z X} {b' : EquivariantMap G Z' X'}
  {j : EquivariantMap G (Y × V) Z} {k : EquivariantMap G (Z × W) Z'} {q : V → ℝ} {r : W → ℝ}

omit [T2Space Z'] [ContinuousSMul G Z'] [AddCommGroup V] [Module ℝ V] [T2Space V]
  [LocallyCompactSpace V] [AddCommGroup W] [Module ℝ W] [LocallyCompactSpace W] in
/-- The extension by zero along tubes takes products to products. -/
theorem isProduct_restrictTube (hj : IsOpenEmbedding j.1)
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W)))
    {z : equivariantK0 (τ.pullback (b.compMap j)).action}
    {y : equivariantK0 (trivialTwisting G W ℂ).action}
    {w : equivariantK0 (τ'.pullback (b'.compMap (compTube j k))).action}
    (h : (κ.restrictTube j).IsProduct z y w) (l : EquivariantMap G (Y × (V × W)) (Z × W))
    (hl : ∀ y, l.1 y = (j.1 (y.1, y.2.1), y.2.2)) (hlo : IsOpenEmbedding l.1)
    (hkl : ∀ y, (b'.compMap k).1 (l.1 y) = (b'.compMap (compTube j k)).1 y) :
    κ.IsProduct (τ.pushOpen (b.compMap j) b j (fun _ => rfl) hj z) y
      (τ'.pushOpen (b'.compMap (compTube j k)) (b'.compMap k) l hkl hlo w) := by
  have hb := τ.isBundleMap_frameMap (b.compMap j) b j fun _ => rfl
  have hE := τ'.isBundleMap_frameMap (b'.compMap (compTube j k)) (b'.compMap k) l hkl
  have hid : IsBundleMap (trivialTwisting G W ℂ) (trivialTwisting G W ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hfr : ∀ p r, κ.frame (τ.frameMap (b.compMap j) b j (fun _ => rfl) p) r =
      τ'.frameMap (b'.compMap (compTube j k)) (b'.compMap k) l hkl
        ((κ.restrictTube j).frame p r) := fun p r =>
    Subtype.ext (Prod.ext ((κ.proj_frame (τ.frameMap (b.compMap j) b j (fun _ => rfl) p) r).trans
      (hl (p.1.1.1, (p.1.1.2, r.1))).symm) rfl)
  have h₄ := h.push (μ := κ.restrictTube j) (μ' := κ) hb hid hE hj .id hlo rfl rfl hfr
    IsHomeomorph.id fun y => (hl ((prodAssoc G Y V W).1 y)).symm
  rw [hid.push_eq_self .id (fun _ => rfl) y] at h₄
  exact h₄

omit [T2Space Z'] [ContinuousSMul G Z'] in
/-- The products with the Thom classes of two representations, one after the other and at once. -/
theorem exists_isProduct_compTube (hj : IsOpenEmbedding j.1)
    (μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W)))
    (S : SpinorModule G V q) (T : SpinorModule G W r) (x : σ.twistedK)
    (l : EquivariantMap G (Y × (V × W)) (Z × W)) (hl : ∀ y, l.1 y = (j.1 (y.1, y.2.1), y.2.2))
    (hlo : IsOpenEmbedding l.1)
    (hkl : ∀ y, (b'.compMap k).1 (l.1 y) = (b'.compMap (compTube j k)).1 y) :
    ∃ z w, μ.IsProduct x.1 S.thomClass z ∧ (μ.compTube κ).IsProduct x.1 (S.prod T).thomClass w ∧
      κ.IsProduct (τ.pushOpen (b.compMap j) b j (fun _ => rfl) hj z) T.thomClass
        (τ'.pushOpen (b'.compMap (compTube j k)) (b'.compMap k) l hkl hlo w) := by
  obtain ⟨z, hz, -⟩ := μ.existsUnique_isProduct IsHomeomorph.id x.2
    S.augmentation_thomClass_eq_zero
  obtain ⟨w, hw, -⟩ := (κ.restrictTube j).existsUnique_isProduct isHomeomorph_prodAssoc
    hz.augmentation_product T.augmentation_thomClass_eq_zero
  exact ⟨z, w, hz, .assoc (isAssociated_compTube μ κ) IsHomeomorph.id hz (S.isProduct_thomClass T)
    hw, isProduct_restrictTube hj κ hw l hl hlo hkl⟩

/-- **The push-forward along a composite of zero sections** is the composite of the
push-forwards. -/
theorem tubularPushforward_tubularPushforward (hj : IsOpenEmbedding j.1) (hk : IsOpenEmbedding k.1)
    (μ : Pairing σ (trivialTwisting G V ℂ) (τ.pullback (b.compMap j))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Y × V) (Y × V)))
    (κ : Pairing (τ.pullback b) (trivialTwisting G W ℂ) (τ'.pullback (b'.compMap k))
      (⟨ContinuousMap.id _, fun _ _ => rfl⟩ : EquivariantMap G (Z × W) (Z × W)))
    (S : SpinorModule G V q) (T : SpinorModule G W r) (x : σ.twistedK) :
    τ'.tubularPushforward b' k hk κ T (τ.tubularPushforward b j hj μ S x) =
      τ'.tubularPushforward b' (compTube j k) (isOpenEmbedding_compTube hj hk) (μ.compTube κ)
        (S.prod T) x := by
  let l : EquivariantMap G (Y × (V × W)) (Z × W) :=
    ⟨⟨fun y => (j.1 (y.1, y.2.1), y.2.2), by fun_prop⟩, fun g y =>
      Prod.ext (j.2 g (y.1, y.2.1)) rfl⟩
  have hl : IsOpenEmbedding l.1 :=
    (hj.prodMap .id).comp (Homeomorph.prodAssoc Y V W).symm.isOpenEmbedding
  obtain ⟨z, w, hz, hw, h⟩ :=
    exists_isProduct_compTube hj μ κ S T x l (fun _ => rfl) hl fun _ => rfl
  have e : (τ.tubularPushforward b j hj μ S x).1 =
      τ.pushOpen (b.compMap j) b j (fun _ => rfl) hj z := tubularPushforward_eq hj μ S x hz
  rw [← e] at h
  refine Subtype.ext ((tubularPushforward_eq hk κ T _ h).trans (Eq.trans ?_
    (tubularPushforward_eq (isOpenEmbedding_compTube hj hk) (μ.compTube κ) (S.prod T) x hw).symm))
  exact pushOpen_pushOpen τ' (b'.compMap (compTube j k)) (b'.compMap k) b' l k (fun _ => rfl)
    (fun _ => rfl) hl hk (compTube j k) (fun _ => rfl) (fun _ => rfl)
    (isOpenEmbedding_compTube hj hk) w

end CompactOperatorBundle

end KTheory
