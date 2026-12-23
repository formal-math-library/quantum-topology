/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PushforwardUnique

/-!
# Thom images along maps of twistings

A map of twistings over an open embedding `k` of the bases gives one over `k × id` on the
products with a representation, which takes the images under the Thom homomorphism to those of
the push-forwards.

## Main results

* `KTheory.CompactOperatorBundle.exists_isBundleMap_compFst`: the map over `k × id`.
* `KTheory.CompactOperatorBundle.IsThomImage.push`: naturality of the Thom homomorphism.
-/

open Topology

noncomputable section

namespace KTheory.CompactOperatorBundle

variable {G X Y Z V H P : Type*} [Group G] [TopologicalSpace G]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [MulAction G Z] [ContinuousSMul G Z]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] {τ : CompactOperatorBundle G X H P}
  {a : EquivariantMap G Y X} {b : EquivariantMap G Z X} {k : Y → Z}
  {F : τ.PullbackFrames a → τ.PullbackFrames b}

variable (V) in
/-- A map of twistings gives one on the products with a space of parameters. -/
theorem exists_isBundleMap_compFst (hF : IsBundleMap (τ.pullback a) (τ.pullback b) k F) :
    ∃ F' : τ.PullbackFrames (compFst (V := V) a) → τ.PullbackFrames (compFst (V := V) b),
      IsBundleMap (τ.pullback (compFst (V := V) a)) (τ.pullback (compFst (V := V) b))
        (Prod.map k id) F' ∧
      ∀ q, (F' q).1 = ((k q.1.1.1, q.1.1.2), (F ⟨(q.1.1.1, q.1.2), q.2⟩).1.2) := by
  let drop : τ.PullbackFrames (compFst (V := V) a) → τ.PullbackFrames a := fun q =>
    ⟨(q.1.1.1, q.1.2), q.2⟩
  have hd : Continuous drop :=
    ((continuous_fst.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)).subtype_mk _
  have hk : ∀ q, (F (drop q)).1.1 = k q.1.1.1 := fun q => hF.proj_map (drop q)
  have hmem : ∀ q, (((k q.1.1.1, q.1.1.2), (F (drop q)).1.2) : (Z × V) × P) ∈
      τ.pullbackSet (compFst (V := V) b) := fun q => by
    have h := (F (drop q)).2
    change b.1 (F (drop q)).1.1 = τ.proj (F (drop q)).1.2 at h
    rwa [hk] at h
  have hkc : Continuous fun q => k (drop q).1.1 :=
    (continuous_fst.comp (continuous_subtype_val.comp (hF.continuous_map.comp hd))).congr hk
  refine ⟨fun q => ⟨_, hmem q⟩, ⟨?_, fun _ => rfl, fun q u => ?_, fun g q => ?_⟩, fun _ => rfl⟩
  · exact (((hkc.prodMk (continuous_snd.comp (continuous_fst.comp continuous_subtype_val)))).prodMk
      (continuous_snd.comp (continuous_subtype_val.comp
        (hF.continuous_map.comp hd)))).subtype_mk _
  · have h := congrArg Prod.snd (congrArg Subtype.val (hF.map_act (drop q) u))
    exact Subtype.ext (Prod.ext rfl h)
  · have h := congrArg Subtype.val (hF.map_smul g (drop q))
    have h₁ : (F (drop (g • q))).1.1 = g • (F (drop q)).1.1 := congrArg Prod.fst h
    rw [hk, hk] at h₁
    have h₂ := congrArg Prod.snd h
    exact Subtype.ext (Prod.ext (Prod.ext h₁ rfl) h₂)

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space Z] [T2Space V] [AddCommGroup V]
  [Module ℝ V] {q : V → ℝ} {S : SpinorModule G V q}

/-- **Thom images are carried along maps of twistings.** -/
theorem IsThomImage.push {x : equivariantK0 (τ.pullback a).action}
    {z : equivariantK0 (τ.pullback (compFst (V := V) a)).action}
    (h : τ.IsThomImage a S x z) (hF : IsBundleMap (τ.pullback a) (τ.pullback b) k F)
    (hk : IsOpenEmbedding k)
    {F' : τ.PullbackFrames (compFst (V := V) a) → τ.PullbackFrames (compFst (V := V) b)}
    (hF' : IsBundleMap (τ.pullback (compFst (V := V) a)) (τ.pullback (compFst (V := V) b))
      (Prod.map k id) F')
    (hF'v : ∀ q, (F' q).1 = ((k q.1.1.1, q.1.1.2), (F ⟨(q.1.1.1, q.1.2), q.2⟩).1.2)) :
    τ.IsThomImage b S (hF.push hk x) (hF'.push (hk.prodMap IsOpenEmbedding.id) z) := by
  have hid : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have hmap := Pairing.IsProduct.push (μ := τ.scalarPairing a (V := V))
    (μ' := τ.scalarPairing b (V := V)) hF hid hF' hk IsOpenEmbedding.id
    (hk.prodMap IsOpenEmbedding.id) rfl rfl (fun p r => ?_) IsHomeomorph.id (fun _ => rfl) h
  · have he : hid.extendSection IsOpenEmbedding.id = NonUnitalAlgHom.id ℂ _ :=
      NonUnitalAlgHom.ext fun s => Subtype.ext (funext fun r =>
        (Function.injective_id).extend_apply s.1 0 r)
    have hth : hid.push IsOpenEmbedding.id S.thomClass = S.thomClass :=
      (k0_map_congr (congrArg sectionUnitMap he) _
        (sectionUnitMap_action _ fun _ _ => rfl) _).trans (map_sectionUnitMap_id _ _)
    rw [hth] at hmap
    exact hmap
  · refine Subtype.ext ?_
    rw [hF'v]
    exact Prod.ext (Prod.ext (hF.proj_map p) rfl) rfl

end KTheory.CompactOperatorBundle
