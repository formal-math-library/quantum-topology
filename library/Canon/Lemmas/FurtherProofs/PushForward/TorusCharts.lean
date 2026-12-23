/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.KTheory.FHT.PairingTransport
import Canon.Lemmas.KTheory.FHT.ThomRestrict
import Canon.Lemmas.KTheory.PointScalarClasses
import Canon.Lemmas.FurtherProofs.PushForward.OpenEmbedding
import Canon.Lemmas.FurtherProofs.PushForward.PowerSpan
import Canon.Lemmas.FurtherProofs.PushForward.ThomGenerator
import Canon.Lemmas.FurtherProofs.PushForward.TorusFrames

/-!
# Charts of a product of tori

Two charts of a product of tori at the same point push the Thom class forward to the same class, up
to a sign.

## Main results

* `KTheory.exists_scalarPush_chart`: the sign of two charts.
-/

noncomputable section

open Topology

namespace KTheory

open CompactOperatorBundle FurtherProofs.CoherentStates FurtherProofs.PushForward

/-- A pull-back of functions is one along a map of twistings. -/
theorem isBundleMapAlong_scalar {G K V W : Type*} [Group G] [TopologicalSpace G] [Group K]
    [TopologicalSpace K] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    [TopologicalSpace W] [MulAction K W] [ContinuousSMul K W] {ψ : K →* G} {v : W → V}
    (hv : Continuous v) (hvg : ∀ k w, v (k • w) = ψ k • v w) :
    IsBundleMapAlong ψ (trivialTwisting K W ℂ) (trivialTwisting G V ℂ) v fun r => (v r.1, r.2) :=
  ⟨(hv.comp continuous_fst).prodMk continuous_snd, fun _ => rfl, fun _ _ => rfl,
    fun k r => (congrArg (fun r : W × Frame ℂ => (v r.1, r.2)) (smul_trivialTwisting k r)).trans
      ((Prod.ext (hvg k r.1) rfl : (v (k • r.1), r.2) = (ψ k • v r.1, r.2)).trans
        (smul_trivialTwisting (ψ k) (v r.1, r.2)).symm)⟩

/-- **Base change for functions**, extended by zero. -/
theorem scalarPull_scalarPush {G K V V' W W' : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [TopologicalSpace V] [MulAction G V] [ContinuousSMul G V]
    [TopologicalSpace V'] [T2Space V'] [MulAction G V'] [ContinuousSMul G V'] [TopologicalSpace W]
    [MulAction K W] [ContinuousSMul K W] [TopologicalSpace W'] [T2Space W'] [MulAction K W']
    [ContinuousSMul K W'] {ψ : K →* G} (hψ : Continuous ψ) {v : W → V} (hv : IsProperMap v)
    (hvg : ∀ k w, v (k • w) = ψ k • v w) {v' : W' → V'} (hv' : IsProperMap v')
    (hvg' : ∀ k w, v' (k • w) = ψ k • v' w) {J : EquivariantMap G V V'} (hJ : IsOpenEmbedding J.1)
    {J' : EquivariantMap K W W'} (hJ' : IsOpenEmbedding J'.1) (h : ∀ w, v' (J'.1 w) = J.1 (v w))
    (hr : ∀ w, v' w ∈ Set.range J.1 → w ∈ Set.range J'.1) (u : ScalarK G V) :
    scalarPull hψ hv' hvg' (scalarPush J hJ u) = scalarPush J' hJ' (scalarPull hψ hv hvg u) :=
  (isBundleMapAlong_scalar hv'.continuous hvg').pullClass_push hv' hψ
    (isBundleMapAlong_scalar hv.continuous hvg) hv (isBundleMap_scalar J) hJ (isBundleMap_scalar J')
      hJ' (fun r => Prod.ext (h r.1) rfl) hr u

section subsingleton

variable {L V : Type} [CommGroup L] [Subsingleton L] [TopologicalSpace L]

/-- The classes of representations of the group with one element are the integers. -/
theorem exists_eq_zsmul_repOne (r : equivariantK0 (1 : L →* (ℂ →ₐ[ℂ] ℂ))) :
    ∃ m : ℤ, r = m • repOne L := by
  obtain ⟨k, m, A, hA, B, hB, rfl⟩ := exists_eq_repClass_sub r
  refine ⟨(k : ℤ) - m, equivariantK0.eq_of_character_eq fun t => ?_⟩
  rw [Subsingleton.elim t 1, map_sub, map_zsmul, character_repOne, repClass, repClass,
    equivariantK0.character_idemClass_one, equivariantK0.character_idemClass_one]
  simp

variable [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [MulAction L V] [ContinuousSMul L V]
  {q : V → ℝ}

/-- Spinors that the group moves trivially come from the group with one element. -/
theorem exists_scalarPull_thomClass {K : Type} [Group K] [TopologicalSpace K] [MulAction K V]
    [ContinuousSMul K V] (hV : ∀ (k : K) (v : V), k • v = v) (S₀ : SpinorModule K V q)
    (hS₀ : ∀ k, S₀.rep k = 1) : ∃ S₁ : SpinorModule L V q,
      scalarPull (ψ := (1 : K →* L)) continuous_const (v := id) isProperMap_id
        (fun k v => (hV k v).trans (one_smul L v).symm) S₁.thomClass = S₀.thomClass := by
  have hL (l : L) (v : V) : l • v = v := by rw [Subsingleton.elim l 1, one_smul]
  have hg (k : K) (v : V) : k • v = (1 : K →* L) k • v := (hV k v).trans (one_smul L v).symm
  let S₁ : SpinorModule L V q :=
    { S₀ with
      rep := 1
      continuous_rep := continuous_const
      rep_mem_unitary := fun _ => one_mem _
      rep_even := fun _ i j hij => Matrix.one_apply_ne fun h => hij (congrArg S₀.even h)
      rep_clifford := fun l v => (one_mul _).trans (by rw [hL]; exact (mul_one _).symm) }
  have key : ∀ r, r = S₀.rep → ∀ h₁ h₂ h₃ h₄, ({ S₀ with
      rep := r
      continuous_rep := h₁
      rep_mem_unitary := h₂
      rep_even := h₃
      rep_clifford := h₄ } : SpinorModule K V q) = S₀ := by
    rintro _ rfl _ _ _ _
    rfl
  have hS : S₁.comap (1 : K →* L) continuous_const hg = S₀ :=
    key _ (MonoidHom.ext fun k => (hS₀ k).symm) _ _ _ _
  have h := S₁.restrictMap_thomClass (1 : K →* L) continuous_const hg
  rw [hS] at h
  exact ⟨S₁, h⟩

variable [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [FiniteDimensional ℝ V]

/-- **Open embeddings of a vector space in itself** take the Thom class to itself, up to a sign. -/
theorem exists_scalarPush_thomClass_of_subsingleton (S : SpinorModule L V q)
    {j : EquivariantMap L V V} (hj : IsOpenEmbedding j.1) (h : j.1 0 = 0) :
    ∃ ε : ℤˣ, scalarPush j hj S.thomClass = (ε : ℤ) • S.thomClass := by
  have := LocallyCompactSpace.of_finiteDimensional_of_complete ℝ V
  have hS : IsFreeGenerator S.thomClass := S.isFreeGenerator_thomClass fun f z =>
    existsUnique_isThomImage _ f S (S.thomHom_bijective_of_comm _) z
  refine exists_scalarPush_eq_of_units (fun r r' hr => ?_) (fun g c v => ?_) hS.1 hS.1
    (fun z hz => (hS.2 z hz).exists.imp fun _ => Eq.symm)
    (fun z hz => (hS.2 z hz).exists.imp fun _ => Eq.symm) (fun r hr => ?_) j hj h
  · obtain ⟨m, rfl⟩ := exists_eq_zsmul_repOne r
    obtain ⟨m', rfl⟩ := exists_eq_zsmul_repOne r'
    have h1 := (character_k0Product _ 1 (m • repOne L) (m' • repOne L)).symm.trans (congrArg _ hr)
    rw [map_zsmul, map_zsmul, character_repOne, zsmul_one, zsmul_one] at h1
    rcases Int.eq_one_or_neg_one_of_mul_eq_one (by exact_mod_cast h1 : m * m' = 1) with rfl | rfl
    · exact .inl (one_smul _ _)
    · exact .inr (neg_one_zsmul _)
  · rw [Subsingleton.elim g 1, one_smul, one_smul]
  · exact (hS.2 0 (zero_mem _)).unique hr (by simp)

end subsingleton

variable {K κ : Type} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
  [Fintype κ]

/-- **Open embeddings of a vector space in itself** take Thom classes to themselves, up to a sign,
if the group moves nothing. -/
theorem exists_scalarPush_thomClass_of_trivial {V : Type} [AddCommGroup V] [Module ℝ V]
    [TopologicalSpace V] [T2Space V] [IsTopologicalAddGroup V] [ContinuousSMul ℝ V]
    [FiniteDimensional ℝ V] [MulAction K V] [ContinuousSMul K V] (hV : ∀ (k : K) (v : V), k • v = v)
    {q : V → ℝ} (S₀ : SpinorModule K V q) (hS₀ : ∀ k, S₀.rep k = 1) {j : EquivariantMap K V V}
    (hj : IsOpenEmbedding j.1) (h : j.1 0 = 0) :
    ∃ ε : ℤˣ, scalarPush j hj S₀.thomClass = (ε : ℤ) • S₀.thomClass := by
  let : MulAction PUnit.{1} V :=
    { smul := fun _ v => v
      one_smul := fun _ => rfl
      mul_smul := fun _ _ _ => rfl }
  have : ContinuousSMul PUnit.{1} V := ⟨continuous_snd⟩
  obtain ⟨S₁, hS₁⟩ := exists_scalarPull_thomClass (L := PUnit.{1}) hV S₀ hS₀
  let j₁ : EquivariantMap PUnit.{1} V V := ⟨j.1, fun _ _ => rfl⟩
  obtain ⟨ε, hε⟩ := exists_scalarPush_thomClass_of_subsingleton S₁ (j := j₁) hj h
  refine ⟨ε, ?_⟩
  have hg : ∀ (k : K) (v : V), id (k • v) = (1 : K →* PUnit.{1}) k • id v := fun k v => hV k v
  have h1 := scalarPull_scalarPush (ψ := (1 : K →* PUnit.{1})) continuous_const (v := id)
    isProperMap_id hg (v' := id) isProperMap_id hg (J := j₁) hj (J' := j) hj (fun _ => rfl)
    (fun _ hw => hw) S₁.thomClass
  exact (congrArg (scalarPush j hj) hS₁.symm).trans (h1.symm.trans ((congrArg _ hε).trans
    ((map_zsmul _ _ _).trans (congrArg ((ε : ℤ) • ·) hS₁))))

/-- **Charts of the tori at the same point** push the Thom class forward to the same class, up to
one sign. -/
theorem exists_scalarPush_chart {q₀ : TorusPlane K κ → ℝ} (S₀ : SpinorModule K (TorusPlane K κ) q₀)
    (hS₀ : ∀ k, S₀.rep k = 1) {c c' : EquivariantMap K (TorusPlane K κ) (TorusPair K κ)}
    (hc : IsOpenEmbedding c.1) (hc' : IsOpenEmbedding c'.1) (h : c.1 0 = c'.1 0) :
    ∃ ε : ℤˣ, ∀ (W : Type) [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W] [MulAction K W]
      [ContinuousSMul K W] (x : ScalarK K W) (y : ScalarK K (TorusPlane K κ × W)),
      (trivialPairing K (TorusPlane K κ) W).IsProduct S₀.thomClass x y →
      scalarPush (c.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
          (hc.prodMap IsOpenEmbedding.id) y =
        (ε : ℤ) • scalarPush (c'.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
          (hc'.prodMap IsOpenEmbedding.id) y := by
  have : IsTopologicalAddGroup (TorusPlane K κ) :=
    inferInstanceAs (IsTopologicalAddGroup ((κ → ℝ) × (κ → ℝ)))
  have : ContinuousSMul ℝ (TorusPlane K κ) :=
    inferInstanceAs (ContinuousSMul ℝ ((κ → ℝ) × (κ → ℝ)))
  have : FiniteDimensional ℝ (TorusPlane K κ) :=
    inferInstanceAs (FiniteDimensional ℝ ((κ → ℝ) × (κ → ℝ)))
  -- a squeeze of the plane into the preimage of the other range
  have h0 : c.1 0 ∈ Set.range c'.1 := ⟨0, h.symm⟩
  obtain ⟨δ, hδ, hball⟩ := exists_orbitNorm_lt_imp_mem (G := K)
    ((hc'.isOpen_range.preimage c.1.continuous).mem_nhds h0)
  obtain ⟨s, hs, hs0, hsδ, hsu⟩ := exists_squeeze (G := K) (V' := TorusPlane K κ)
    (fun _ _ _ => rfl) hδ
  choose k₀ hk₀ using fun v => hball _ (hsδ v)
  have hk : IsOpenEmbedding k₀ := IsOpenEmbedding.of_comp k₀ hc' (by
    rw [show c'.1 ∘ k₀ = c.1 ∘ s.1 from funext hk₀]
    exact hc.comp hs)
  let k : EquivariantMap K (TorusPlane K κ) (TorusPlane K κ) :=
    ⟨⟨k₀, hk.continuous⟩, fun _ _ => rfl⟩
  have hk0 : k.1 0 = 0 := hc'.injective ((hk₀ 0).trans ((congrArg c.1 hs0).trans h))
  obtain ⟨ε, hε⟩ := exists_scalarPush_thomClass_of_trivial (fun _ _ => rfl) S₀ hS₀ (j := k) hk hk0
  refine ⟨ε, fun W _ _ _ _ _ x y hy => ?_⟩
  -- products with the class over the other factor
  have hpush {j : EquivariantMap K (TorusPlane K κ) (TorusPlane K κ)} (hj : IsOpenEmbedding j.1) :
      (trivialPairing K (TorusPlane K κ) W).IsProduct (scalarPush j hj S₀.thomClass) x
        (scalarPush (j.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
          (hj.prodMap IsOpenEmbedding.id) y) := by
    have hid : IsBundleMap (trivialTwisting K W ℂ) (trivialTwisting K W ℂ) id id :=
      ⟨continuous_id, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩
    have h := Pairing.IsProduct.push (μ' := trivialPairing K (TorusPlane K κ) W)
      (isBundleMap_scalar j) hid
      (isBundleMap_scalar (j.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)) hj IsOpenEmbedding.id
      (hj.prodMap IsOpenEmbedding.id) rfl rfl (fun _ _ => rfl) IsHomeomorph.id (fun _ => rfl) hy
    rwa [push_id] at h
  have h1 : scalarPush (s.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
      (hs.prodMap IsOpenEmbedding.id) y = y := by
    have h1 := hpush hs
    rw [hsu _ S₀.augmentation_thomClass_eq_zero] at h1
    exact h1.unique hy
  have h2 : scalarPush (k.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
      (hk.prodMap IsOpenEmbedding.id) y = (ε : ℤ) • y := by
    have h2 := hpush (j := k) hk
    rw [hε] at h2
    exact h2.unique (hy.zsmul_fst ε)
  have h3 := scalarPush_scalarPush (hs.prodMap (IsOpenEmbedding.id (X := W)))
    (J := s.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
    (J' := c.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩) (hc.prodMap IsOpenEmbedding.id)
    (J'' := (c.compMap s).prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
    ((hc.comp hs).prodMap IsOpenEmbedding.id) (fun _ => rfl) y
  have h4 := scalarPush_scalarPush (hk.prodMap (IsOpenEmbedding.id (X := W)))
    (J := k.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
    (J' := c'.prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩) (hc'.prodMap IsOpenEmbedding.id)
    (J'' := (c.compMap s).prodMap ⟨ContinuousMap.id W, fun _ _ => rfl⟩)
    ((hc.comp hs).prodMap IsOpenEmbedding.id) (fun v => Prod.ext (hk₀ v.1).symm rfl) y
  rw [← map_zsmul, ← h2, h4, ← h3, h1]

end KTheory
