/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesMul
import Canon.Lemmas.FurtherProofs.PushForward.PointFramesPull

/-!
# Push-forwards in stages

If a class on a space comes from the functions on an open part, so do its push-forwards along tubes
of the space and its Thom images.

## Main results

* `KTheory.CompactOperatorBundle.PointFrames.IsPush.exists_of_isTubularPushforward`: push-forwards.
* `KTheory.CompactOperatorBundle.PointFrames.IsPush.exists_of_isThomImage`: Thom images.
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle.PointFrames

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G W W' V X Y Z H P Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace W] [T2Space W] [CompactSpace W] [MulAction G W]
  [ContinuousSMul G W] [TopologicalSpace W'] [T2Space W'] [MulAction G W'] [ContinuousSMul G W']
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [TopologicalSpace X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace Z] [T2Space Z] [MulAction G Z] [ContinuousSMul G Z]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P] [MulAction G P] [TopologicalSpace Q] [MulAction G Q]
  {τ : CompactOperatorBundle G X H P} {σ : CompactOperatorBundle G Y H Q} {q : V → ℝ}
  {S : SpinorModule G V q}

/-- **Push-forwards in stages.**  If a class comes from functions on an open part of `Y`, constant
in the directions of a compact space, so does its push-forward along a tube of `Y`. -/
theorem IsPush.exists_of_isTubularPushforward {k : EquivariantMap G (W × W') Y}
    {hk : IsOpenEmbedding k.1} {D : σ.PointFrames k} {u : ScalarK G W'}
    {c : equivariantK0 σ.action}
    (hc : D.IsPush hk (scalarPull (ψ := MonoidHom.id G) continuous_id (v := Prod.snd)
      isProperMap_snd_of_compactSpace (fun _ _ => rfl) u) c)
    {b : EquivariantMap G Z X} {j : EquivariantMap G (Y × V) Z} {hj : IsOpenEmbedding j.1}
    {z : equivariantK0 (τ.pullback b).action} (hz : ∃ κ, τ.IsTubularPushforward b j hj κ S c z)
    {s : ScalarK G (W' × V)} (hs : (trivialPairing G W' V).IsProduct u S.thomClass s)
    {J : EquivariantMap G (W × W' × V) Z} (hJ : ∀ y, J.1 y = j.1 (k.1 (y.1, y.2.1), y.2.2)) :
    ∃ (hJ' : IsOpenEmbedding J.1) (D' : (τ.pullback b).PointFrames J),
      D'.IsPush hJ' (scalarPull (ψ := MonoidHom.id G) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) s) z := by
  have hS := S.augmentation_thomClass_eq_zero
  have hc₀ : σ.augmentation c = 0 := by
    obtain ⟨a, ha, rfl⟩ := hc
    exact D.isBundleMap.push_mem_twistedK _ ha.augmentation_product
  obtain ⟨w, hw⟩ := ((σ.prodPairing V).existsUnique_isProduct IsHomeomorph.id hc₀ hS).exists
  obtain ⟨E, hE, rfl⟩ := exists_isBundleMap_of_isTubularPushforward τ σ S hz hw
  obtain ⟨D₁, hD₁⟩ := D.exists_prodSpace hk hE hj
  have hs' := isProduct_scalarPull (K := G) (ψ := MonoidHom.id G) continuous_id
    (v := Prod.snd (α := W)) isProperMap_snd_of_compactSpace (fun _ _ => rfl) (v' := id)
    isProperMap_id (fun _ _ => rfl) hs
  rw [scalarPull_id isProperMap_id _ fun _ => rfl] at hs'
  have hD₂ := hD₁ hc hs' hw
  let e : EquivariantMap G (W × W' × V) ((W × W') × V) :=
    ⟨⟨fun y => ((y.1, y.2.1), y.2.2), by fun_prop⟩, fun _ _ => rfl⟩
  have he : IsHomeomorph e.1 := (Homeomorph.prodAssoc W W' V).symm.isHomeomorph
  have hD₃ := hD₂.comp hs'.augmentation_product he
  obtain rfl : J = (j.compMap (k.prodMap ⟨ContinuousMap.id V, fun _ _ => rfl⟩)).compMap e :=
    Subtype.ext (ContinuousMap.ext hJ)
  have hs'' := scalarPull_scalarPull (G := G) (K := G) (L := G) (ψ := MonoidHom.id G)
    (χ := MonoidHom.id G) (ω := MonoidHom.id G) continuous_id
    (v := Prod.map (Prod.snd (α := W) (β := W')) (id : V → V))
    (isProperMap_snd_of_compactSpace.prodMap isProperMap_id) (fun _ _ => rfl) continuous_id
    (w := e.1) he.isClosedEmbedding.isProperMap e.2 continuous_id (y := Prod.snd)
    isProperMap_snd_of_compactSpace (fun _ _ => rfl) (fun _ => rfl) (fun _ => rfl) s
  exact ⟨_, D₁.comp e, (congrArg (fun r => (D₁.comp e).IsPush _ r _) hs'').mp hD₃⟩

/-- **Thom images near an open part.** -/
theorem IsPush.exists_of_isThomImage [T2Space X] {k : EquivariantMap G W' X}
    {hk : IsOpenEmbedding k.1} {D : τ.PointFrames k} {u : ScalarK G W'}
    {y : equivariantK0 τ.action} (hy : D.IsPush hk u y) {i : EquivariantMap G X X}
    (hi : ∀ x, i.1 x = x) {hi' : IsProperMap i.1}
    {z : equivariantK0 (τ.pullback (compFst (V := V) i)).action}
    (hz : τ.IsThomImage i S (τ.pullbackK0 i hi' y) z) {s : ScalarK G (W' × V)}
    (hs : (trivialPairing G W' V).IsProduct u S.thomClass s) {J : EquivariantMap G (W' × V) (X × V)}
    (hJ : ∀ q, J.1 q = (k.1 q.1, q.2)) :
    ∃ (hJ' : IsOpenEmbedding J.1) (D' : (τ.pullback (compFst (V := V) i)).PointFrames J),
      D'.IsPush hJ' s z := by
  obtain rfl : i = ⟨ContinuousMap.id X, fun _ _ => rfl⟩ := Subtype.ext (ContinuousMap.ext hi)
  have hS := S.augmentation_thomClass_eq_zero
  have hy₀ : τ.augmentation y = 0 := by
    obtain ⟨a, ha, rfl⟩ := hy
    exact D.isBundleMap.push_mem_twistedK _ ha.augmentation_product
  obtain ⟨w, hw⟩ := ((τ.prodPairing V).existsUnique_isProduct IsHomeomorph.id hy₀ hS).exists
  let id' : EquivariantMap G X X := ⟨ContinuousMap.id X, fun _ _ => rfl⟩
  have hF : IsBundleMap τ (τ.pullback id') id fun q => ⟨(τ.proj q, q), rfl⟩ :=
    ⟨(τ.continuous_proj.prodMk continuous_id).subtype_mk _, fun _ => rfl,
      fun q u => Subtype.ext (Prod.ext (τ.proj_act q u) rfl),
      fun g q => Subtype.ext (Prod.ext (τ.proj_smul g q) rfl)⟩
  have hE : IsBundleMap (τ.prodSpace V) (τ.pullback (compFst (V := V) id'))
      (⟨ContinuousMap.id (X × V), fun _ _ => rfl⟩ : EquivariantMap G (X × V) (X × V)).1
      fun q => ⟨((τ.proj q.1, q.2), q.1), rfl⟩ :=
    ⟨(((τ.continuous_proj.comp continuous_fst).prodMk continuous_snd).prodMk
      continuous_fst).subtype_mk _, fun _ => rfl,
      fun q u => Subtype.ext (Prod.ext (Prod.ext (τ.proj_act q.1 u) rfl) rfl),
      fun g q => Subtype.ext (Prod.ext (Prod.ext (τ.proj_smul g q.1) rfl) rfl)⟩
  have hpush : hF.push IsOpenEmbedding.id y = τ.pullbackK0 id' hi' y := by
    have he : hF.extendSection IsOpenEmbedding.id = τ.pullbackSection id' hi' :=
      NonUnitalAlgHom.ext fun a => Subtype.ext (funext fun r => by
        obtain ⟨⟨x, q⟩, h⟩ := r
        obtain rfl : x = τ.proj q := h
        exact (hF.injective Function.injective_id).extend_apply a.1 0 q)
    exact k0_map_congr (congrArg sectionUnitMap he) _ (τ.pullbackUnit_action id' hi') y
  have hV : IsBundleMap (trivialTwisting G V ℂ) (trivialTwisting G V ℂ) id id :=
    ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
  have h := hw.push (μ' := τ.scalarPairing (V := V) id') hF hV hE IsOpenEmbedding.id
    IsOpenEmbedding.id IsOpenEmbedding.id rfl rfl (fun _ _ => rfl) IsHomeomorph.id fun _ => rfl
  rw [hpush, hV.push_eq_self _ fun _ => rfl] at h
  obtain rfl := h.unique hz
  obtain ⟨D₁, hD₁⟩ := D.exists_prodSpace hk hE IsOpenEmbedding.id
  obtain rfl : J = EquivariantMap.compMap
      (⟨ContinuousMap.id (X × V), fun _ _ => rfl⟩ : EquivariantMap G (X × V) (X × V))
      (k.prodMap ⟨ContinuousMap.id V, fun _ _ => rfl⟩) := Subtype.ext (ContinuousMap.ext hJ)
  exact ⟨_, D₁, hD₁ hy hs hw⟩

end KTheory.CompactOperatorBundle.PointFrames
