/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.PushForward.EmbeddingValue

/-!
# The push-forward along an open embedding

An open embedding is `K`-oriented, with any representation with spinors as normal bundle, and its
push-forward is the extension by zero.

## Main results

* `KTheory.CompactOperatorBundle.isBundleMap_pullbackFrames`: maps of pull-backs.
* `KTheory.KOrientation.pushforward_openEmbedding`: the push-forward along an open embedding.
-/

noncomputable section

open Topology

namespace KTheory

namespace CompactOperatorBundle

section pullback

variable {G X X' Z Z' H P P' : Type*} [Group G] [TopologicalSpace G] [TopologicalSpace X]
  [MulAction G X] [ContinuousSMul G X] [TopologicalSpace X'] [MulAction G X'] [ContinuousSMul G X']
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z] [TopologicalSpace Z'] [MulAction G Z']
  [ContinuousSMul G Z'] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] [TopologicalSpace P] [MulAction G P] [TopologicalSpace P'] [MulAction G P']
  {σ : CompactOperatorBundle G X' H P'} {τ : CompactOperatorBundle G X H P} {f : X' → X}
  {F : P' → P} (hF : IsBundleMap σ τ f F) (a : EquivariantMap G Z' X') (b : EquivariantMap G Z X)
  (k : EquivariantMap G Z' Z) (h : ∀ z, b.1 (k.1 z) = f (a.1 z))

/-- The map of the frames of pull-backs that a map of twistings gives. -/
def pullbackFrames (q : σ.PullbackFrames a) : τ.PullbackFrames b :=
  ⟨(k.1 q.1.1, F q.1.2), (h q.1.1).trans ((congrArg f q.2).trans (hF.proj_map q.1.2).symm)⟩

/-- It is a map of the pull-backs. -/
theorem isBundleMap_pullbackFrames :
    IsBundleMap (σ.pullback a) (τ.pullback b) k.1 (pullbackFrames hF a b k h) where
  continuous_map := ((k.1.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
    (hF.continuous_map.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  proj_map _ := rfl
  map_act q u := Subtype.ext (Prod.ext rfl (hF.map_act q.1.2 u))
  map_smul g q := Subtype.ext (Prod.ext (k.2 g q.1.1) (hF.map_smul g q.1.2))

end pullback

end CompactOperatorBundle

namespace KOrientation

open CompactOperatorBundle

/-- The product of an equivariant map with a space. -/
abbrev timesMap {G X Y : Type*} [Group G] [TopologicalSpace X] [MulAction G X] [TopologicalSpace Y]
    [MulAction G Y] (i : EquivariantMap G X Y) (Z : Type*) [TopologicalSpace Z] [MulAction G Z] :
    EquivariantMap G (X × Z) (Y × Z) :=
  i.prodMap ⟨.id Z, fun _ _ => rfl⟩

variable {G V X Y : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace X] [T2Space X] [CompactSpace X] [MulAction G X]
  [ContinuousSMul G X] [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V]
  [ContinuousSMul ℝ V] [MulAction G V] [ContinuousSMul G V] {q : V → ℝ} (S : SpinorModule G V q)
  {i : EquivariantMap G X Y} (hi : IsOpenEmbedding i.1) (a : ℕ) {H P Q : Type}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {σ : CompactOperatorBundle G X H P} {τ : CompactOperatorBundle G Y H Q} {F : P → Q}
  (hF : IsBundleMap σ τ i.1 F)

omit [CompactSpace X] [T2Space X] [T2Space Y] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] in
/-- **The Thom homomorphism commutes with push-forwards** along maps of twistings over open
embeddings. -/
theorem thomHom_push {Z Z' : Type} [TopologicalSpace Z] [T2Space Z] [MulAction G Z]
    [ContinuousSMul G Z] [TopologicalSpace Z'] [T2Space Z'] [MulAction G Z'] [ContinuousSMul G Z']
    (c : EquivariantMap G Z X) (d : EquivariantMap G Z' Y) {k : EquivariantMap G Z Z'}
    (hk : IsOpenEmbedding k.1) (h : ∀ z, d.1 (k.1 z) = i.1 (c.1 z)) (x : (σ.pullback c).twistedK) :
    τ.thomHom d S ⟨(isBundleMap_pullbackFrames hF c d k h).push hk x.1,
        IsBundleMap.push_mem_twistedK _ _ x.2⟩ =
      ⟨(isBundleMap_pullbackFrames hF (compFst c) (compFst d) (timesMap k V) fun z => h z.1).push
        (hk.prodMap .id) (σ.thomHom c S x).1,
          IsBundleMap.push_mem_twistedK _ _ (Subtype.prop _)⟩ := by
  have hid : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h₀ : (σ.scalarPairing (V := V) c).IsProduct x.1 S.thomClass (σ.thomHom c S x).1 :=
    (Pairing.exteriorProduct_eq_iff _ IsHomeomorph.id x S.compactThomClass _).1 rfl
  have h' := h₀.push (μ' := τ.scalarPairing (V := V) d) (isBundleMap_pullbackFrames hF c d k h) hid
    (isBundleMap_pullbackFrames hF (compFst c) (compFst d) (timesMap k V) fun z => h z.1) hk .id
    (hk.prodMap .id) rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [hid.push_eq_self .id (fun _ => rfl)] at h'
  exact (Pairing.exteriorProduct_eq_iff (τ.scalarPairing (V := V) d) IsHomeomorph.id _
    S.compactThomClass _).2 h'

/-- **The push-forward along an open embedding is the extension by zero.** -/
theorem pushforward_openEmbedding (x : σ.TwistedKDegree a) :
    (ofEmbedding S S (timesMap (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) V)
        ((hi.prodMap .id).prodMap .id) (fun _ _ => rfl) : KOrientation i a a).pushforward σ τ
      (.ofIsBundleMap (isBundleMap_tubeFrames _ (KOrientedBundle.productCoordinate S)
        (timesMap (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) V)
        (fun _ => rfl) σ τ (isBundleMap_pullbackFrames hF (compFst EquivariantMap.fst)
          (compFst EquivariantMap.fst) (timesMap (timesMap i
            (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) V) fun _ => rfl))) x =
      ⟨(isBundleMap_pullbackFrames hF EquivariantMap.fst EquivariantMap.fst
        (timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) fun _ => rfl).push
          (hi.prodMap .id) x.1, IsBundleMap.push_mem_twistedK _ _ x.2⟩ := by
  refine (pushforward_ofEmbedding_eq_iff σ τ S S _ _ _ x _).2 ?_
  exact congrArg Subtype.val (thomHom_push S hF
    (EquivariantMap.fst : EquivariantMap G (Suspended G X a) X)
    (EquivariantMap.fst : EquivariantMap G (Suspended G Y a) Y)
    (k := timesMap i (WithTrivialAction G (EuclideanSpace ℝ (Fin a)))) (hi.prodMap .id)
    (fun _ => rfl) x)

end KOrientation

end KTheory
