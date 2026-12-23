/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.RestrictionClasses
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.FramesProduct
import Canon.Lemmas.FurtherProofs.PushForward.Pairings.StableMultiple
import Canon.Lemmas.FurtherProofs.PushForward.StagePush

/-!
# The pushed class of a correspondence

A class `x` of a space `Y` is pushed forward along a tube to the Thom image of a class `y` of `X`.
If both come from functions on open parts, then the pushed class comes from functions in two ways.

## Main results

* `KTheory.CompactOperatorBundle.exists_isPush_of_correspondence`
-/

noncomputable section

open Topology

namespace KTheory.CompactOperatorBundle

attribute [local instance high] CompactOperatorBundle.pullbackFramesAction

variable {G C T₁ T₂ V V' X Y H P₀ A₀ M : Type} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  [TopologicalSpace C] [T2Space C] [CompactSpace C] [MulAction G C] [ContinuousSMul G C]
  [TopologicalSpace T₁] [T2Space T₁] [MulAction G T₁] [ContinuousSMul G T₁]
  [TopologicalSpace T₂] [T2Space T₂] [MulAction G T₂] [ContinuousSMul G T₂]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [T2Space V] [MulAction G V]
  [ContinuousSMul G V]
  [AddCommGroup V'] [Module ℝ V'] [TopologicalSpace V'] [T2Space V'] [MulAction G V']
  [ContinuousSMul G V']
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace Y] [T2Space Y] [MulAction G Y] [ContinuousSMul G Y]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace P₀] [MulAction G P₀] [TopologicalSpace A₀] [MulAction G A₀]
  {τ₀ : CompactOperatorBundle G X H P₀} {α₀ : CompactOperatorBundle G Y H A₀}
  {q : V → ℝ} {q' : V' → ℝ} {S : SpinorModule G V q} {S' : SpinorModule G V' q'}
  {R : ∀ (_ : M) (j : EquivariantMap G (Y × V) (X × V')), IsOpenEmbedding j.1 → Prop}

/-- **The two descriptions of the pushed class of a correspondence.**  In a multiple of the twisting
of `X` the pushed class comes from functions on an open part of `Y` and from those on one of `X`. -/
theorem exists_isPush_of_correspondence {x : equivariantK0 α₀.action} {y₀ : equivariantK0 τ₀.action}
    {i : EquivariantMap G X X} {hi' : IsProperMap i.1}
    (h : ∃ (Q₀ : Type) (_ : TopologicalSpace Q₀) (_ : MulAction G Q₀)
      (σ₀ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q₀)
      (c₀ : equivariantK0 σ₀.action) (P : Type) (_ : TopologicalSpace P) (_ : MulAction G P)
      (τ : CompactOperatorBundle G X H P) (ν : Pairing τ₀ σ₀ τ EquivariantMap.fst)
      (y : equivariantK0 τ.action) (A : Type) (_ : TopologicalSpace A) (_ : MulAction G A)
      (α : CompactOperatorBundle G Y H A) (μ : Pairing α₀ σ₀ α EquivariantMap.fst)
      (c : equivariantK0 α.action) (π : M) (j : EquivariantMap G (Y × V) (X × V'))
      (hj : IsOpenEmbedding j.1) (z : equivariantK0 (τ.pullback (compFst (V := V') i)).action),
      σ₀.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c₀ ∧ ν.IsProduct y₀ c₀ y ∧
        μ.IsProduct x c₀ c ∧ R π j hj ∧
        (∃ κ, τ.IsTubularPushforward (compFst (V := V') i) j hj κ S c z) ∧
        τ.IsThomImage i S' (τ.pullbackK0 i hi' y) z)
    (hi : ∀ x, i.1 x = x) {k₁ : EquivariantMap G (C × T₁) Y} {hk₁ : IsOpenEmbedding k₁.1}
    {u₁ : ScalarK G T₁} (hu₁ : u₁ ∈ (trivialTwisting G T₁ ℂ).twistedK)
    (hx : α₀.IsStablePush hk₁ (scalarPull (ψ := MonoidHom.id G)
      continuous_id (v := Prod.snd) isProperMap_snd_of_compactSpace (fun _ _ => rfl) u₁) x)
    {k₂ : EquivariantMap G T₂ X} {hk₂ : IsOpenEmbedding k₂.1} {u₂ : ScalarK G T₂}
    (hu₂ : u₂ ∈ (trivialTwisting G T₂ ℂ).twistedK) (hy : τ₀.IsStablePush hk₂ u₂ y₀)
    {s₁ : ScalarK G (T₁ × V)} (hs₁ : (trivialPairing G T₁ V).IsProduct u₁ S.thomClass s₁)
    {s₂ : ScalarK G (T₂ × V')} (hs₂ : (trivialPairing G T₂ V').IsProduct u₂ S'.thomClass s₂)
    {J₁ : EquivariantMap G (Y × V) (X × V') → EquivariantMap G (C × T₁ × V) (X × V')}
    (hJ₁ : ∀ j q, (J₁ j).1 q = j.1 (k₁.1 (q.1, q.2.1), q.2.2))
    {J₂ : EquivariantMap G (T₂ × V') (X × V')} (hJ₂ : ∀ q, J₂.1 q = (k₂.1 q.1, q.2)) :
    ∃ (R₀ : Type) (_ : TopologicalSpace R₀) (_ : MulAction G R₀)
      (ρ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H R₀)
      (e : equivariantK0 ρ.action)
      (P' : Type) (_ : TopologicalSpace P') (_ : MulAction G P')
      (τ' : CompactOperatorBundle G X H P') (_ : Pairing τ₀ ρ τ' EquivariantMap.fst)
      (π : M) (j : EquivariantMap G (Y × V) (X × V')) (hj : IsOpenEmbedding j.1)
      (h₁ : IsOpenEmbedding (J₁ j).1) (h₂ : IsOpenEmbedding J₂.1)
      (D₁ : (τ'.pullback (compFst (V := V') i)).PointFrames (J₁ j))
      (D₂ : (τ'.pullback (compFst (V := V') i)).PointFrames J₂)
      (z' : equivariantK0 (τ'.pullback (compFst (V := V') i)).action),
      ρ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) e ∧ R π j hj ∧
      D₁.IsPush h₁ (scalarPull (ψ := MonoidHom.id G) continuous_id (v := Prod.snd)
        isProperMap_snd_of_compactSpace (fun _ _ => rfl) s₁) z' ∧ D₂.IsPush h₂ s₂ z' := by
  obtain ⟨Q₀, _, _, σ₀, c₀, P, _, _, τ, ν, y, A, _, _, α, μ, c, π, j, hj, z, hc₀, hy', hc, hπ, hz,
    hz'⟩ := h
  have hfst : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  have hz₁ : (τ.pullback (compFst (V := V') i)).augmentation z = 0 :=
    Pairing.IsProduct.augmentation_product hz'
  have hpull := scalarPull_mem_twistedK (ψ := MonoidHom.id G) continuous_id
    (v := Prod.snd (α := C)) isProperMap_snd_of_compactSpace (fun _ _ => rfl) hu₁
  -- frames in a multiple `αa` of `α` and in a multiple `τb` of `τ`
  obtain ⟨Qa, _, _, σa, ca, Ra, _, _, αa, μa, Da, xa, hca, hxa, hDa⟩ := hx.mul hpull μ hc₀ hc
  obtain ⟨Qb, _, _, σb, cb, Rb, _, _, τb, νb, Db, yb, hcb, hyb, hDb⟩ := hy.mul hu₂ ν hc₀ hy'
  have ha := hca.augmentation_eq_zero
  have hb := hcb.augmentation_eq_zero
  -- the multiples by both twistings of the point
  obtain ⟨R₁, _, _, αb, ⟨μb⟩⟩ := exists_pairing_of_tensor α σb ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨R₂, _, _, αab, ⟨μab⟩⟩ := exists_pairing_of_tensor αb σa ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨R₃, _, _, τab, ⟨νab⟩⟩ := exists_pairing_of_tensor τb σa ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨xb, hxb⟩ := (μb.existsUnique_isProduct hfst hc.augmentation_product hb).exists
  obtain ⟨xab, hxab⟩ := (μab.existsUnique_isProduct hfst hxb.augmentation_product ha).exists
  obtain ⟨yab, hyab⟩ := (νab.existsUnique_isProduct hfst hyb.augmentation_product ha).exists
  obtain ⟨zb, hzb⟩ := ((νb.comap (compFst (V := V') i)).existsUnique_isProduct hfst hz₁ hb).exists
  obtain ⟨zab, hzab⟩ := ((νab.comap (compFst (V := V') i)).existsUnique_isProduct hfst
    hzb.augmentation_product ha).exists
  have hzab' := IsTubularPushforward.mul νab μab (IsTubularPushforward.mul νb μb hz hxb hzb) hxab
    hzab
  have hzab'' := IsThomImage.mul νab (IsThomImage.mul νb hz' (hyb.comap i hi') hzb)
    (hyab.comap i hi') hzab
  -- their frames
  obtain ⟨μ', hμ'⟩ := Pairing.exists_exchange μb μab μa (g' := EquivariantMap.fst) hfst hfst hfst
    hfst fun _ _ _ => rfl
  obtain ⟨D₁, hD₁⟩ := Da.exists_mul hk₁ hcb μ'
  obtain ⟨h₁, E₁, hE₁⟩ := PointFrames.IsPush.exists_of_isTubularPushforward
    (hD₁ hpull hDa (hμ' hxb hxab hxa)) hzab' hs₁ (hJ₁ j)
  obtain ⟨D₂, hD₂⟩ := Db.exists_mul hk₂ hca νab
  obtain ⟨h₂, E₂, hE₂⟩ := PointFrames.IsPush.exists_of_isThomImage (hD₂ hu₂ hDb hyab) hi hzab''
    hs₂ hJ₂
  -- the product of the twistings of the point
  obtain ⟨R₄, _, _, ρb, ⟨κb⟩⟩ := exists_pairing_of_tensor σ₀ σb ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨R₅, _, _, ρab, ⟨κab⟩⟩ := exists_pairing_of_tensor ρb σa ν.inner_tensor ν.dense_tensor
    EquivariantMap.fst hfst
  obtain ⟨ν₁, -⟩ := Pairing.exists_isAssociated ν νb κb (g' := EquivariantMap.fst) hfst
    fun _ _ _ => rfl
  obtain ⟨ν₂, -⟩ := Pairing.exists_isAssociated ν₁ νab κab (g' := EquivariantMap.fst) hfst
    fun _ _ _ => rfl
  obtain ⟨e', -, he'⟩ := κb.exists_isProduct_one hfst hc₀ hcb
  obtain ⟨e, -, he⟩ := κab.exists_isProduct_one hfst he' hca
  exact ⟨R₅, _, _, ρab, e, R₃, _, _, τab, ν₂, π, j, hj, h₁, h₂, E₁, E₂, zab, he, hπ, hE₁, hE₂⟩

end KTheory.CompactOperatorBundle
