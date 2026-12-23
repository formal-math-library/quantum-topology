/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DefectTQFT.HQFT.Surgery.Proofs.Related.Regroup.SeamMap

/-!
# Regrouping two gluings of X-cobordisms

Two X-cobordisms glued to a third one, one after the other, are their composite glued to it.

## Main results

* `HQFT.XCobordism.Gluing.exists_regroup`: regrouping.
-/

open Set Topology Function Manifold ShortProofs.SurgeryHQFT
open scoped Manifold ContDiff

universe v

noncomputable section

namespace HQFT.XCobordism.Gluing

variable {X : Type v} [TopologicalSpace X] {x : X} {A B C AB BC Q : XCobordism.{0} X x 2}
  {f₀ : A.xBase₁.XHomeomorph B.xBase₀} {f₁ : AB.xBase₁.XHomeomorph C.xBase₀}
  {f : B.xBase₁.XHomeomorph C.xBase₀}

/-- **Regrouping**: `(A ∪ B) ∪ C` is, with its map changed by a homotopy relative to the boundary,
glued from `A` and `B ∪ C`. -/
theorem exists_regroup (D₀ : Gluing A B AB f₀) (D₁ : Gluing AB C Q f₁) (D : Gluing B C BC f)
    (hf : ∀ m, f₁.toDiffeomorph (D₀.base₁.toDiffeomorph m) = f.toDiffeomorph m) :
    ∃ (u : C(Q.W, X)) (h₀ : ∀ p ∈ Q.base₀.basepoints, u (Q.incl₀ p) = x)
      (h₁ : ∀ p ∈ Q.base₁.basepoints, u (Q.incl₁ p) = x)
      (K : Gluing A BC (XCobordism.mk Q.toCobordism u h₀ h₁) (f₀.trans D.base₀)),
      (∀ m, K.base₀.toDiffeomorph m = D₁.base₀.toDiffeomorph (D₀.base₀.toDiffeomorph m)) ∧
      (∀ m, K.base₁.toDiffeomorph (D.base₁.toDiffeomorph m) = D₁.base₁.toDiffeomorph m) ∧
      u.HomotopicRel Q.charMap ((𝓡∂ (2 + 1)).boundary Q.W) := by
  let e : B.xBase₁.M ≃ₘ⟮𝓡 2, 𝓡 2⟯ AB.xBase₁.M := D₀.base₁.toDiffeomorph
  -- the two embeddings and their collars
  let i₀ : B.W → Q.W := D₁.j₀ ∘ D₀.j₁
  let i₁ : C.W → Q.W := D₁.j₁
  have hmeet : ∀ p q, i₀ p = i₁ q ↔ ∃ m, p = B.incl₁ m ∧ q = C.incl₀ (f.toDiffeomorph m) :=
    fun p q => by
    refine ⟨fun h => ?_, ?_⟩
    · obtain ⟨y, hy⟩ := D₁.range_inter.subset ⟨⟨_, rfl⟩, ⟨q, h.symm⟩⟩
      obtain ⟨m, rfl⟩ := e.surjective y
      refine ⟨m, D₀.isClosedEmbedding₁.injective ((D₁.isClosedEmbedding₀.injective hy).symm.trans
        (D₀.incl₁_comp m).symm), D₁.isClosedEmbedding₁.injective ?_⟩
      exact (h.symm.trans hy.symm).trans ((D₁.glue (e m)).trans
        (congrArg (fun z => D₁.j₁ (C.incl₀ z)) (hf m)))
    · rintro ⟨m, rfl, rfl⟩
      exact (congrArg D₁.j₀ (D₀.incl₁_comp m)).trans ((D₁.glue (e m)).trans
        (congrArg (fun z => D₁.j₁ (C.incl₀ z)) (hf m)))
  have hid : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 2)) ((𝓡∂ 1).prod (𝓡 2)) ∞
      (Prod.map id e : EuclideanHalfSpace 1 × B.xBase₁.M → _) :=
    ((Diffeomorph.refl (𝓡∂ 1) (EuclideanHalfSpace 1) ∞).prodCongr e).isLocalDiffeomorph
  obtain ⟨c₀, c₁, ⟨hc₀, hci₀, hce₀⟩, ⟨hc₁, hci₁, hce₁⟩, hseam₁⟩ := exists_fitting_collars D₁
  obtain ⟨d₀, hd₀, hdi₀, hde₀, -, ε, hε, hdc⟩ := exists_collar_lift (A := B.toCobordism)
    (i := D₀.j₁) (c := c₀ ∘ Prod.map id e) D₀.isClosedEmbedding₁.injective
    B.isClosedEmbedding₀.isClosed_range.isOpen_compl
    (fun w hw => (isLocalDiffeomorphAt_gluing₁ D₀ hw).1)
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hid p) (hc₀ _))
    (hci₀.comp (injective_id.prodMap e.injective)) (ι := B.incl₁)
    (fun y ⟨z, hz⟩ => disjoint_left.1 B.disjoint_range ⟨z, rfl⟩ ⟨y, hz.symm⟩)
    (fun y => (hce₀ (e y)).trans (D₀.incl₁_comp y).symm)
  have hseam : ∀ m, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞
      (fun p : ℝ × B.xBase₁.M => if p.1 ≤ 0 then i₀ (d₀ (halfLineMk (-p.1), p.2))
        else i₁ ((c₁ ∘ Prod.map id e) (halfLineMk p.1, p.2))) (0, m) := fun m => by
    have hprod : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id e : ℝ × B.xBase₁.M → _) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).prodCongr e).isLocalDiffeomorph
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp _ _ (hprod (0, m)) (hseam₁ (e m))) ?_
    have hsmall : ∀ᶠ p : ℝ × B.xBase₁.M in 𝓝 (0, m), |p.1| < ε :=
      (continuous_abs.comp continuous_fst).continuousAt.preimage_mem_nhds
        (Iio_mem_nhds (by simpa using hε))
    filter_upwards [hsmall] with p hp
    show (if p.1 ≤ 0 then D₁.j₀ (c₀ (halfLineMk (-p.1), e p.2))
      else D₁.j₁ (c₁ (halfLineMk p.1, e p.2))) = _
    split_ifs with ht
    · refine (congrArg D₁.j₀ (hdc (halfLineMk (-p.1), p.2) ?_)).symm
      rw [halfLineCoord_mk_of_nonneg (neg_nonneg.2 ht)]
      exact (neg_le_abs _).trans_lt hp
    · rfl
  obtain ⟨Φ₀, Φ₁, k, hk, hkc, hkp, hkr, hk₀, hk₁, hΦ₀, hΦ₁⟩ := exists_seamMap D
    Q.toCobordism (i₀ := i₀) (i₁ := i₁) (D₁.contMDiff₀.comp D₀.contMDiff₁)
    (D₁.isClosedEmbedding₀.injective.comp D₀.isClosedEmbedding₁.injective)
    (D₁.isPreserving₀.comp D₀.isPreserving₁ (fun z => (D₁.contMDiff₀ z).mdifferentiableAt (by simp))
      fun z => (D₀.contMDiff₁ z).mdifferentiableAt (by simp))
    D₁.contMDiff₁ D₁.isClosedEmbedding₁.injective D₁.isPreserving₁ hmeet hd₀ hdi₀
    (fun p => IsLocalDiffeomorphAt.comp _ _ (hid p) (hc₁ _))
    (hci₁.comp (injective_id.prodMap e.injective))
    hde₀ (fun m => (hce₁ (e m)).trans (congrArg C.incl₀ (hf m))) hseam
  have hfix₀ : ∀ y, Φ₀ (B.incl₀ y) = B.incl₀ y := fun y =>
    (hΦ₀.fst_eq_snd (B.range_union ▸ Or.inl ⟨y, rfl⟩)).symm
  have hfix₁ : ∀ y, Φ₁ (C.incl₁ y) = C.incl₁ y := fun y =>
    (hΦ₁.fst_eq_snd (C.range_union ▸ Or.inr ⟨y, rfl⟩)).symm
  -- the two pieces meet in the base of the first one
  have hjk : ∀ m, D₁.j₀ (D₀.j₀ (A.incl₁ m)) =
      k (BC.incl₀ ((f₀.trans D.base₀).toDiffeomorph m)) := fun m =>
    (congrArg D₁.j₀ (D₀.glue m)).trans ((congrArg i₀ (hfix₀ _).symm).trans
      ((hk₀ _).symm.trans (congrArg k (D.incl₀_comp _))))
  have hinter : range (D₁.j₀ ∘ D₀.j₀) ∩ range k = range ((D₁.j₀ ∘ D₀.j₀) ∘ A.incl₁) := by
    refine Subset.antisymm ?_ fun z ⟨m, hm⟩ => hm ▸ ⟨⟨_, rfl⟩, _, (hjk m).symm⟩
    rintro _ ⟨⟨p, rfl⟩, hp⟩
    have hp' : D₀.j₀ p ∈ range D₀.j₁ := by
      rcases hkr.subset hp with ⟨q, hq⟩ | ⟨q, hq⟩
      · exact ⟨q, D₁.isClosedEmbedding₀.injective hq⟩
      · obtain ⟨y, hy⟩ := D₁.range_inter.subset ⟨⟨_, rfl⟩, ⟨q, hq⟩⟩
        obtain ⟨m, rfl⟩ := e.surjective y
        exact ⟨_, (D₀.incl₁_comp m).trans (D₁.isClosedEmbedding₀.injective hy)⟩
    obtain ⟨m, hm⟩ := D₀.range_inter.subset ⟨⟨p, rfl⟩, hp'⟩
    exact ⟨m, congrArg D₁.j₀ hm⟩
  have hcov : range (D₁.j₀ ∘ D₀.j₀) ∪ range k = univ := by
    refine eq_univ_of_forall fun z => ?_
    rcases (Set.ext_iff.1 D₁.range_union z).2 trivial with ⟨w, rfl⟩ | ⟨w, rfl⟩
    · rcases (Set.ext_iff.1 D₀.range_union w).2 trivial with ⟨p, rfl⟩ | ⟨p, rfl⟩
      exacts [Or.inl ⟨p, rfl⟩, Or.inr (hkr.symm.subset (Or.inl ⟨p, rfl⟩))]
    · exact Or.inr (hkr.symm.subset (Or.inr ⟨w, rfl⟩))
  have hj := D₁.isClosedEmbedding₀.comp D₀.isClosedEmbedding₀
  -- the map
  obtain ⟨u, hu, huk⟩ := FieldTheoryResults.HQFTUnique.exists_continuousMap_of_cover hj.continuous
    hkc.continuous hj.injective hkc.injective hcov A.charMap BC.charMap fun p q h => by
      obtain ⟨m, hm⟩ := hinter.subset ⟨⟨p, rfl⟩, ⟨q, h.symm⟩⟩
      obtain rfl : A.incl₁ m = p := hj.injective hm
      obtain rfl : BC.incl₀ ((f₀.trans D.base₀).toDiffeomorph m) = q :=
        hkc.injective ((hjk m).symm.trans h)
      exact ((f₀.trans D.base₀).charMap_comp m).symm
  have hout : ∀ m, k (BC.incl₁ (D.base₁.toDiffeomorph m)) =
      Q.incl₁ (D₁.base₁.toDiffeomorph m) := fun m => (congrArg k (D.incl₁_comp m).symm).trans
    ((hk₁ _).trans ((congrArg i₁ (hfix₁ m)).trans (D₁.incl₁_comp m)))
  have hu₀ : ∀ m, u (Q.incl₀ ((D₀.base₀.trans D₁.base₀).toDiffeomorph m)) =
      A.charMap (A.incl₀ m) := fun m => (congrArg u ((congrArg D₁.j₀ (D₀.incl₀_comp m)).trans
    (D₁.incl₀_comp _)).symm).trans (hu _)
  have hu₁ : ∀ m, u (Q.incl₁ ((D.base₁.symm.trans D₁.base₁).toDiffeomorph m)) =
      BC.charMap (BC.incl₁ m) := fun m => by
    obtain ⟨m, rfl⟩ := D.base₁.toDiffeomorph.surjective m
    exact (congrArg (fun m => u (Q.incl₁ (D₁.base₁.toDiffeomorph m)))
      (D.base₁.toDiffeomorph.symm_apply_apply m)).trans ((congrArg u (hout m).symm).trans (huk _))
  let K : Gluing A BC (XCobordism.mk Q.toCobordism u (fun p hp => by
        obtain ⟨m, hm, rfl⟩ := (D₀.base₀.trans D₁.base₀).image_basepoints.symm.subset hp
        exact (hu₀ m).trans (A.charMap_basepoint₀ m hm)) (fun p hp => by
        obtain ⟨m, hm, rfl⟩ := (D.base₁.symm.trans D₁.base₁).image_basepoints.symm.subset hp
        exact (hu₁ m).trans (BC.charMap_basepoint₁ m hm))) (f₀.trans D.base₀) :=
    { j₀ := D₁.j₀ ∘ D₀.j₀
      j₁ := k
      isClosedEmbedding₀ := hj
      isClosedEmbedding₁ := hkc
      contMDiff₀ := D₁.contMDiff₀.comp D₀.contMDiff₀
      contMDiff₁ := hk
      isPreserving₀ := D₁.isPreserving₀.comp D₀.isPreserving₀
        (fun z => (D₁.contMDiff₀ z).mdifferentiableAt (by simp))
        fun z => (D₀.contMDiff₀ z).mdifferentiableAt (by simp)
      isPreserving₁ := hkp
      glue := hjk
      range_inter := hinter
      range_union := hcov
      base₀ := ⟨_, (D₀.base₀.trans D₁.base₀).isPreserving,
        (D₀.base₀.trans D₁.base₀).image_basepoints, hu₀⟩
      base₁ := ⟨_, (D.base₁.symm.trans D₁.base₁).isPreserving,
        (D.base₁.symm.trans D₁.base₁).image_basepoints, hu₁⟩
      incl₀_comp := fun m => (congrArg D₁.j₀ (D₀.incl₀_comp m)).trans (D₁.incl₀_comp _)
      incl₁_comp := fun m => by
        obtain ⟨m, rfl⟩ := D.base₁.toDiffeomorph.surjective m
        exact (hout m).trans (congrArg (fun m => Q.incl₁ (D₁.base₁.toDiffeomorph m))
          (D.base₁.toDiffeomorph.symm_apply_apply m).symm)
      charMap₀ := hu
      charMap₁ := huk }
  refine ⟨u, _, _, K, fun _ => rfl, fun m => congrArg D₁.base₁.toDiffeomorph
    (D.base₁.toDiffeomorph.symm_apply_apply m), homotopicRel_of_gluing K (u := u) (u' := Q.charMap)
      hu (fun p => (D₁.charMap₀ _).trans (D₀.charMap₀ p)) huk
      (b' := Q.charMap.comp ⟨k, hkc.continuous⟩)
      (fun _ => rfl) (.refl _) (homotopicRel_of_gluing D D.charMap₀
        (fun p => (congrArg Q.charMap (hk₀ p)).trans ((D₁.charMap₀ _).trans (D₀.charMap₁ _)))
        D.charMap₁ (fun p => (congrArg Q.charMap (hk₁ p)).trans (D₁.charMap₁ _))
        (hΦ₀.comp_continuousMap B.charMap) (hΦ₁.comp_continuousMap C.charMap))⟩

end HQFT.XCobordism.Gluing

end
