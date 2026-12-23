/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.CompactThom.TwistedThom
import Canon.Lemmas.KTheory.FHT.PushforwardExists
import Canon.Lemmas.FurtherNotions.SurfaceComponents.Automorphisms
import Canon.Lemmas.FurtherNotions.SurfaceComponents.ConjugatePairing
import Canon.Lemmas.FurtherNotions.SurfaceComponents.TubeImage
import Canon.Lemmas.FurtherProofs.PushForward.PointTwisting

/-!
# Uniqueness of images along tubes

If automorphisms of a twisting fix all classes, as over simply connected spaces, then a class has
at most one image along a tube with spinors.

## Main results

* `FurtherNotions.SurfaceComponents.IsStableTubeImage.unique`: **images along a tube are unique.**
-/

noncomputable section

open KTheory KTheory.CompactOperatorBundle Topology

namespace FurtherNotions.SurfaceComponents

variable {G Y X V W H A A' P P' Q : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TopologicalSpace Y] [MulAction G Y] [ContinuousSMul G Y]
  [TopologicalSpace X] [T2Space X] [MulAction G X] [ContinuousSMul G X]
  [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
  [TopologicalSpace W] [T2Space W] [MulAction G W] [ContinuousSMul G W]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
  [TopologicalSpace A] [MulAction G A] [TopologicalSpace P] [MulAction G P]
  [TopologicalSpace A'] [MulAction G A'] [TopologicalSpace P'] [MulAction G P']
  [TopologicalSpace Q] [MulAction G Q]
  {α : CompactOperatorBundle G Y H A} {τ : CompactOperatorBundle G X H P}
  {α' : CompactOperatorBundle G Y H A'} {τ' : CompactOperatorBundle G X H P'}
  {j : EquivariantMap G (Y × V) (X × W)} {hj : IsOpenEmbedding j.1} {a : ScalarK G V}
  {b : ScalarK G W} {x x' y y'}

/-- **Images along a tube times a class of a point.** -/
theorem IsTubeImage.mul {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q} {c}
    (h : IsTubeImage α τ hj a b x y) {μ : Pairing α σ α' EquivariantMap.fst}
    (hx : μ.IsProduct x c x') {ν : Pairing τ σ τ' EquivariantMap.fst} (hy : ν.IsProduct y c y') :
    IsTubeImage α' τ' hj a b x' y' := by
  obtain ⟨F, hF, u, hu, hv⟩ := h
  obtain ⟨ν', hT, hν'⟩ := exists_pairing_tensor_eq ν μ.inner_tensor μ.dense_tensor
  have hpt : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  let s : EquivariantMap G ((Y × V) × WithTrivialAction G PUnit.{1}) (X × W) :=
    j.compMap EquivariantMap.fst
  let κ := (ν'.prodLeft W).mapSource (f' := s) hF σ.isBundleMap_id fun _ => rfl
  obtain ⟨F', hF', hFe⟩ := (μ.prodLeft V).exists_isBundleMap κ
    (EquivariantMap.isHomeomorph_prodLeft V hpt) hT (h := j.1) fun _ => rfl
  obtain ⟨u', hu'⟩ := ((α'.prodPairing V).existsUnique_isProduct IsHomeomorph.id
    hx.augmentation_product hu.augmentation_right).exists
  obtain ⟨v', hv'⟩ := ((τ'.prodPairing W).existsUnique_isProduct IsHomeomorph.id
    hy.augmentation_product hv.augmentation_right).exists
  have hp := (hx.prodLeft hu hu').push (μ' := ν'.prodLeft W) hF σ.isBundleMap_id hF' hj
    IsOpenEmbedding.id hj (Pairing.left_eq_of_tensor_eq (μ := μ.prodLeft V) (μ' := κ) hT)
    (Pairing.right_eq_of_tensor_eq (μ := μ.prodLeft V) (μ' := κ) hT)
    (fun p q => (hFe p q).symm) (EquivariantMap.isHomeomorph_prodLeft W hpt) fun _ => rfl
  rw [push_id] at hp
  exact ⟨F', hF', u', hu', hp.unique ((hν' hy).prodLeft hv hv') ▸ hv'⟩

variable [T2Space Y] [T2Space V]

/-- **Images along a tube are unique** up to factors of the class on `W`. -/
theorem IsTubeImage.exists_isProduct (hα : IsRigid (α.prodSpace V))
    (h : IsTubeImage α τ hj a b x y) (h' : IsTubeImage α τ hj a b x y') :
    ∃ v, (τ.prodPairing W).IsProduct y b v ∧ (τ.prodPairing W).IsProduct y' b v := by
  obtain ⟨F, hF, u, hu, hv⟩ := h
  obtain ⟨F', hF', u', hu', hv'⟩ := h'
  obtain rfl := hu'.unique hu
  have hFo := hF.isOpenEmbedding hj
  have hrange : ∀ p, ∃ p', F p' = F' p := fun p => by
    show F' p ∈ Set.range F
    rw [hF.range_eq]
    exact ⟨(α.prodSpace V).proj p, (hF'.proj_map p).symm⟩
  choose D hD using hrange
  have hDb : IsBundleMap (α.prodSpace V) (α.prodSpace V) id D :=
    { continuous_map := hFo.isInducing.continuous_iff.2
        (hF'.continuous_map.congr fun p => (hD p).symm)
      proj_map := fun p => hj.injective ((hF.proj_map (D p)).symm.trans
        ((congrArg (τ.prodSpace W).proj (hD p)).trans (hF'.proj_map p)))
      map_act := fun p u => hFo.injective (by rw [hD, hF.map_act, hD, hF'.map_act])
      map_smul := fun g p => hFo.injective (by rw [hD, hF.map_smul, hD, hF'.map_smul]) }
  have hAD : hF.push hj (hDb.push IsOpenEmbedding.id u') = hF'.push hj u' := by
    rw [hF.push_push hj hDb IsOpenEmbedding.id]
    exact IsBundleMap.push_congr _ _ hF' _ hD u'
  rw [hα _ hDb u' hu.augmentation_product] at hAD
  exact ⟨_, hv, hAD ▸ hv'⟩

/-- **The Thom homomorphism is injective**, for products with a representation. -/
theorem eq_of_isProduct_thomClass {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [T2Space W] [MulAction G W] [ContinuousSMul G W] {r : W → ℝ} (S : SpinorModule G W r)
    {y y' : equivariantK0 τ.action} {v} (h : (τ.prodPairing W).IsProduct y S.thomClass v)
    (h' : (τ.prodPairing W).IsProduct y' S.thomClass v) : y = y' := by
  let i : EquivariantMap G X X := ⟨ContinuousMap.id _, fun _ _ => rfl⟩
  have h₁ : IsBundleMap τ (τ.pullback i) id fun p => ⟨(τ.proj p, p), rfl⟩ :=
    { continuous_map := (τ.continuous_proj.prodMk continuous_id).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun p u => Subtype.ext (Prod.ext (τ.proj_act p u) rfl)
      map_smul := fun g p => Subtype.ext (Prod.ext (τ.proj_smul g p) rfl) }
  have h₂ : IsBundleMap (τ.prodSpace W) (τ.pullback (compFst (V := W) i)) id
      fun q => ⟨((τ.proj q.1, q.2), q.1), rfl⟩ :=
    { continuous_map := (((τ.continuous_proj.comp continuous_fst).prodMk continuous_snd).prodMk
        continuous_fst).subtype_mk _
      proj_map := fun _ => rfl
      map_act := fun q u => Subtype.ext (Prod.ext (Prod.ext (τ.proj_act q.1 u) rfl) rfl)
      map_smul := fun g q => Subtype.ext (Prod.ext (Prod.ext (τ.proj_smul g q.1) rfl) rfl) }
  have key : ∀ {y : equivariantK0 τ.action} (h : (τ.prodPairing W).IsProduct y S.thomClass v),
      (τ.thomHom i S ⟨h₁.push IsOpenEmbedding.id y, h₁.push_mem_twistedK _ h.augmentation_left⟩).1 =
        h₂.push IsOpenEmbedding.id v := fun {y} h => by
    have hp := h.push (μ' := τ.scalarPairing i) h₁ (trivialTwisting G W ℂ).isBundleMap_id h₂
      IsOpenEmbedding.id IsOpenEmbedding.id IsOpenEmbedding.id rfl rfl (fun _ _ => rfl)
      IsHomeomorph.id fun _ => rfl
    rw [push_id] at hp
    exact (τ.isThomImage_thomHom i S _).unique hp
  have he := congrArg Subtype.val ((τ.thomHom_bijective i S).injective
    (Subtype.ext ((key h).trans (key h').symm)))
  have hid : ∀ y, (τ.isBundleMap_pullback i).push IsOpenEmbedding.id
      (h₁.push IsOpenEmbedding.id y) = y := fun y =>
    ((τ.isBundleMap_pullback i).push_push _ h₁ _ y).trans (push_id _ y)
  rw [← hid y, ← hid y']
  exact congrArg _ he

/-- **Images along a tube with spinors are unique** where automorphisms fix all classes. -/
theorem IsStableTubeImage.unique {W : Type} [AddCommGroup W] [Module ℝ W] [TopologicalSpace W]
    [T2Space W] [MulAction G W] [ContinuousSMul G W] {r : W → ℝ} (S : SpinorModule G W r)
    {j : EquivariantMap G (Y × V) (X × W)} {hj : IsOpenEmbedding j.1}
    (hα : ∀ {Q A' : Type} [TopologicalSpace Q] [MulAction G Q] [TopologicalSpace A']
      [MulAction G A'] {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q}
      {α' : CompactOperatorBundle G Y H A'}, Pairing α σ α' EquivariantMap.fst →
        IsRigid (α'.prodSpace V)) {y y' : equivariantK0 τ.action}
    (h : IsStableTubeImage α τ hj a S.thomClass x y)
    (h' : IsStableTubeImage α τ hj a S.thomClass x y') : y = y' := by
  obtain ⟨Q₁, _, _, σ₁, c₁, A₁, _, _, α₁, μ₁, x₁, P₁, _, _, τ₁, ν₁, y₁, hc₁, hx₁, hy₁, h⟩ := h
  obtain ⟨Q₂, _, _, σ₂, c₂, A₂, _, _, α₂, μ₂, x₂, P₂, _, _, τ₂, ν₂, y₂, hc₂, hx₂, hy₂, h'⟩ := h'
  have hpt : ∀ {Z : Type} [TopologicalSpace Z] [MulAction G Z], IsHomeomorph (EquivariantMap.fst :
      EquivariantMap G (Z × WithTrivialAction G PUnit.{1}) Z).1 := fun {Z} _ _ =>
    (Homeomorph.prodUnique Z _).isHomeomorph
  obtain ⟨A₃, _, _, α₃, ⟨μ₃⟩⟩ := exists_pairing_of_tensor α₁ σ₂ μ₁.inner_tensor μ₁.dense_tensor
    EquivariantMap.fst hpt
  obtain ⟨P₃, _, _, τ₃, ⟨ν₃⟩⟩ := exists_pairing_of_tensor τ₁ σ₂ μ₁.inner_tensor μ₁.dense_tensor
    EquivariantMap.fst hpt
  obtain ⟨Q, _, _, σ, ⟨κ⟩⟩ := exists_pairing_of_tensor σ₁ σ₂ μ₁.inner_tensor μ₁.dense_tensor
    EquivariantMap.fst hpt
  obtain ⟨μ, -⟩ := Pairing.exists_isAssociated μ₁ μ₃ κ (g' := EquivariantMap.fst) hpt
    fun _ _ _ => rfl
  obtain ⟨μ₄, hμ₄⟩ := Pairing.exists_exchange μ₁ μ₃ μ₂ (g' := EquivariantMap.fst) hpt hpt hpt hpt
    fun _ _ _ => rfl
  obtain ⟨ν₄, hν₄⟩ := Pairing.exists_exchange ν₁ ν₃ ν₂ (g' := EquivariantMap.fst) hpt hpt hpt hpt
    fun _ _ _ => rfl
  obtain ⟨x₃, hx₃⟩ := (μ₃.existsUnique_isProduct hpt hx₁.augmentation_product
    hx₂.augmentation_right).exists
  obtain ⟨y₃, hy₃⟩ := (ν₃.existsUnique_isProduct hpt hy₁.augmentation_product
    hx₂.augmentation_right).exists
  obtain ⟨z₁, hz₁⟩ := (ν₁.existsUnique_isProduct hpt hy₂.augmentation_left
    hx₁.augmentation_right).exists
  obtain ⟨z₃, hz₃⟩ := (ν₃.existsUnique_isProduct hpt hz₁.augmentation_product
    hx₂.augmentation_right).exists
  obtain ⟨v, hv, hv'⟩ := (h.mul hx₃ hy₃).exists_isProduct (hα μ)
    (h'.mul (hμ₄ hx₁ hx₃ hx₂) (hν₄ hz₁ hz₃ hy₂))
  obtain rfl := eq_of_isProduct_thomClass S hv hv'
  have hinj : ∀ {P P' Q : Type} [TopologicalSpace P] [MulAction G P] [TopologicalSpace P']
      [MulAction G P'] [TopologicalSpace Q] [MulAction G Q] {τ : CompactOperatorBundle G X H P}
      {σ : CompactOperatorBundle G (WithTrivialAction G PUnit.{1}) H Q}
      {τ' : CompactOperatorBundle G X H P'} {ν : Pairing τ σ τ' EquivariantMap.fst} {y y' c z},
      σ.IsSplitRepresentationClass (1 : G →* Matrix (Fin 1) (Fin 1) ℂ) c → ν.IsProduct y c z →
      ν.IsProduct y' c z → y = y' := fun {P P' Q} _ _ _ _ _ _ {τ σ τ' ν y y' c z} hc h h' =>
    (existsUnique_isProduct_point ν hc h.augmentation_product).unique
      ⟨h.augmentation_left, h⟩ ⟨h'.augmentation_left, h'⟩
  obtain rfl := hinj hc₂ hy₃ hz₃
  exact hinj hc₁ hy₁ hz₁

end FurtherNotions.SurfaceComponents
