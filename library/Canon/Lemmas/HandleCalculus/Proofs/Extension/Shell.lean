/-
Straightening a diffeomorphism near a sphere which it keeps.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Extension.Moves
import Canon.Lemmas.Manifold.InteriorInverse

/-!
# The shell move

A diffeomorphism which carries a collared sphere to itself is, after an isotopy supported in the
collar, one of four standard maps near the sphere: the identity or the reflection along the
sphere, times the identity or the reflection of the height.

## Main results

* `HandleCalculus.exists_isotopy_sphere`: up to the reflection a diffeomorphism of the sphere is
  isotopic to the identity.
* `HandleCalculus.IsSphereChart.exists_isIsotopicToIdIn_shell`
-/

open Set Metric Filter Function Topology Module
open scoped Manifold ContDiff

noncomputable section

namespace HandleCalculus

/-- The unit sphere of space. -/
private abbrev S2 := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

/-- Space has rank more than one. -/
private theorem one_lt_rank_space : 1 < Module.rank ℝ (EuclideanSpace ℝ (Fin 3)) := by
  rw [← finrank_eq_rank, finrank_euclideanSpace_fin]
  norm_num

/-- The reflection as a diffeomorphism. -/
def flipSphereDiffeomorph : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 where
  toFun := flipSphere
  invFun := flipSphere
  left_inv := flipSphere_flipSphere
  right_inv := flipSphere_flipSphere
  contMDiff_toFun := contMDiff_flipSphere
  contMDiff_invFun := contMDiff_flipSphere

/-- The reflection reverses the orientation of the sphere. -/
theorem isOrientationReversing_flipSphere :
    Canon.IsOrientationReversing (Canon.ManifoldOrientation.sphere 2)
      (Canon.ManifoldOrientation.sphere 2) flipSphere := by
  refine Canon.isOrientationReversing_sphereIsometryMap _ ?_
  rw [Submodule.det_reflection, Submodule.orthogonal_orthogonal,
    finrank_span_singleton (by simp)]
  norm_num

/-- A diffeomorphism of the sphere becomes, followed by a map isotopic to the identity, the
identity or the reflection. -/
theorem exists_isotopy_sphere (φ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) :
    ∃ (G : ℝ → S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (e : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2),
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S2 => G p.1 p.2) ∧
      (∀ v, G 0 v = v) ∧ (e = Diffeomorph.refl _ S2 ∞ ∨ e = flipSphereDiffeomorph) ∧
      ∀ v, G 1 (φ v) = e v := by
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  set o := Canon.ManifoldOrientation.sphere 2
  have key : ∀ ψ : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2, Canon.IsOrientationPreserving o o ψ →
      ∃ G : ℝ → S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2,
        ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × S2 => G p.1 p.2) ∧
        (∀ v, G 0 v = v) ∧ ∀ v, G 1 (ψ v) = v := by
    intro ψ ho
    have := Canon.MappingClassGroup.subsingleton_sphere o
    obtain ⟨F, H, hF, hH, hHF, hFH, -, h0, h1⟩ := Canon.MappingClassGroup.mk_eq_one_iff.1
      (Subsingleton.elim
        (Canon.MappingClassGroup.mk o ∅ ⟨ψ.toHomeomorph, ⟨ψ.contMDiff, ψ.symm.contMDiff⟩, ho,
          image_empty _⟩) 1)
    refine ⟨fun s => ⟨⟨fun v => H (s, v), fun v => F (s, v), fun v => hFH s v, fun v => hHF s v⟩,
      hH.comp (contMDiff_const.prodMk contMDiff_id),
      hF.comp (contMDiff_const.prodMk contMDiff_id)⟩, hH, fun v => ?_, fun v => ?_⟩
    · show H (0, v) = v
      conv_lhs => rw [← h0 v]
      exact hHF 0 v
    · show H (1, ψ v) = v
      rw [show ψ v = F (1, v) from (h1 v).symm]
      exact hHF 1 v
  by_cases ho : Canon.IsOrientationPreserving o o φ
  · obtain ⟨G, hG, hG0, hG1⟩ := key φ ho
    exact ⟨G, _, hG, hG0, .inl rfl, hG1⟩
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere one_lt_rank_space 0 1)
  have hb : ∀ u, Bijective (Canon.differential (𝓡 2) (𝓡 2) φ u) := fun u =>
    Canon.bijective_differential (φ.isLocalDiffeomorph u) (by simp)
  have hr : Canon.IsOrientationPreserving o (-o) φ := fun u => by
    rcases Canon.preservesOrientationAt_or_neg (o := o) (o' := o) (hb u) with h | h
    · exact (ho fun y => h.of_isPreconnected (s := univ) isPreconnected_univ
        (fun z _ => (φ.contMDiff.of_le (by simp)) z) (fun z _ => hb z)
          (mem_univ _) (mem_univ y)).elim
    · exact h
  have hr' : Canon.IsOrientationPreserving (-o) o φ := by
    have h := Canon.isOrientationPreserving_neg_neg_iff.2 hr
    rwa [neg_neg] at h
  obtain ⟨G, hG, hG0, hG1⟩ := key (flipSphereDiffeomorph.trans φ)
    (hr'.comp isOrientationReversing_flipSphere (φ.contMDiff.mdifferentiable (by simp))
      (contMDiff_flipSphere.mdifferentiable (by simp)))
  refine ⟨G, _, hG, hG0, .inr rfl, fun v => ?_⟩
  have h := hG1 (flipSphere v)
  change G 1 (φ (flipSphere (flipSphere v))) = flipSphere v at h
  rwa [flipSphere_flipSphere] at h

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] {c : S2 × ℝ → N}

omit [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N] in
/-- The inverse of a collar is a local diffeomorphism on its range. -/
theorem IsSphereChart.isLocalDiffeomorphAt_invFun (hc : IsSphereChart c) (p : S2 × ℝ)
    [Nonempty (S2 × ℝ)] :
    IsLocalDiffeomorphAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (invFun c) (c p) := by
  have h := hc.isLocalDiffeomorph p
  refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h.localInverse_isLocalDiffeomorphAt ?_
  filter_upwards [h.localInverse.open_source.mem_nhds h.localInverse_mem_source] with y hy
  have hy' : c (h.localInverse y) = y := h.localInverse_right_inv hy
  conv_rhs => rw [← hy']
  exact (leftInverse_invFun hc.injective _).symm

omit [T2Space N] [SigmaCompactSpace N] in
/-- The differential of a map of the collar which keeps the middle level and moves it by `e` is
injective when the height grows at a non-zero rate. -/
theorem injective_mfderiv_of_middle {f : S2 × ℝ → S2 × ℝ} {v : S2}
    (hf : MDifferentiableAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f (v, 0))
    (e : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (hmid : ∀ u, f (u, 0) = (e u, 0)) {d : ℝ} (hd : d ≠ 0)
    (hder : HasDerivAt (fun t => (f (v, t)).2) d 0) :
    Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f (v, 0)) := by
  refine (injective_iff_map_eq_zero
    (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f (v, 0))).2 fun w hw => ?_
  obtain ⟨u, τ⟩ := w
  have hsplit : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) f (v, 0) (u, τ) =
      mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => f (z, 0)) v u +
        mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => f (v, t)) 0 τ :=
    mfderiv_prod_eq_add_apply hf
  have h1 : mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => f (z, 0)) v u =
      (mfderiv (𝓡 2) (𝓡 2) e v u, (0 : ℝ)) := by
    rw [show (fun z => f (z, 0)) = fun z => (e z, (0 : ℝ)) from funext hmid,
      mfderiv_prodMk ((e.contMDiff v).mdifferentiableAt (by simp)) mdifferentiableAt_const,
      mfderiv_const]
    rfl
  have hline : MDifferentiableAt 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => f (v, t)) 0 :=
    hf.comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  have h2 : (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => f (v, t)) 0 τ).2 = τ * d := by
    have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (f (v, t)).2) 0
        ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
          (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => f (v, t)) 0)) :=
      (hasMFDerivAt_snd (x := f (v, 0))).comp 0 hline.hasMFDerivAt
    have h4 := hasMFDerivAt_unique h3 hder.hasFDerivAt.hasMFDerivAt
    have h5 := DFunLike.congr_fun h4 τ
    exact h5.trans (show (τ • d : ℝ) = τ * d from rfl)
  rw [hw, h1] at hsplit
  have hτ : τ = 0 := by
    have h6 : (0 : ℝ) = 0 + τ * d := (congrArg Prod.snd hsplit).trans (by rw [← h2]; rfl)
    simpa [hd] using h6.symm
  subst hτ
  have hz : mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => f (v, t)) 0 (0 : ℝ) = 0 := map_zero _
  rw [hz] at hsplit
  replace hsplit := hsplit.trans (add_zero _)
  have hu : u = 0 := (((e.isLocalDiffeomorph v).mfderivToContinuousLinearEquiv
    (by simp)).injective) ((congrArg Prod.fst hsplit).symm.trans (map_zero _).symm)
  rw [hu]
  rfl

/-- **The shell move.** A diffeomorphism which carries a collared sphere to itself is standard
near it after an isotopy supported in the collar. -/
theorem IsSphereChart.exists_isIsotopicToIdIn_shell (hc : IsSphereChart c)
    (g : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (hg : g '' core c = core c) :
    ∃ (h : N → N) (e : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2) (σ δ : ℝ),
      Canon.IsIsotopicToIdIn (𝓡 3) (range c) h ∧
      (e = Diffeomorph.refl _ S2 ∞ ∨ e = flipSphereDiffeomorph) ∧ (σ = 1 ∨ σ = -1) ∧ 0 < δ ∧
      ∀ v t, |t| ≤ δ → h (g (c (v, t))) = c (e v, σ * t) := by
  obtain ⟨v₀⟩ : Nonempty S2 := ⟨⟨EuclideanSpace.single 0 1, by simp⟩⟩
  have : Nonempty (S2 × ℝ) := ⟨(v₀, 0)⟩
  have : Fact (finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have : PreconnectedSpace S2 := Subtype.preconnectedSpace
    (isPreconnected_sphere one_lt_rank_space 0 1)
  have hgmem : ∀ v, g (c (v, 0)) ∈ core c := fun v =>
    hg.le (mem_image_of_mem g (mem_core c v))
  have hgmem' : ∀ v, g.symm (c (v, 0)) ∈ core c := fun v => by
    obtain ⟨x, hx, hxv⟩ := hg.ge (mem_core c v)
    rw [← hxv, g.symm_apply_apply]
    exact hx
  choose φ hφ using hgmem
  choose φ' hφ' using hgmem'
  replace hφ : ∀ v, c (φ v, 0) = g (c (v, 0)) := hφ
  replace hφ' : ∀ v, c (φ' v, 0) = g.symm (c (v, 0)) := hφ'
  have hsmooth : ∀ (k : N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N) (ψ : S2 → S2), (∀ v, c (ψ v, 0) = k (c (v, 0))) →
      ContMDiff (𝓡 2) (𝓡 2) ∞ ψ := by
    intro k ψ hψ v
    have h1 : ContMDiffAt (𝓡 2) (𝓡 3) ∞ (fun u => k (c (u, 0))) v :=
      (k.contMDiff.comp (hc.isLocalDiffeomorph.contMDiff.comp
        (contMDiff_id.prodMk contMDiff_const))).contMDiffAt
    have h2 : ContMDiffAt (𝓡 3) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ (invFun c) (k (c (v, 0))) :=
      hψ v ▸ (hc.isLocalDiffeomorphAt_invFun (ψ v, 0)).contMDiffAt
    refine (contMDiffAt_fst.comp v (h2.comp v h1)).congr_of_eventuallyEq
      (Eventually.of_forall fun u => ?_)
    show ψ u = (invFun c (k (c (u, 0)))).1
    rw [← hψ u, leftInverse_invFun hc.injective]
  let φD : S2 ≃ₘ⟮𝓡 2, 𝓡 2⟯ S2 :=
    { toFun := φ
      invFun := φ'
      left_inv := fun v => (Prod.mk.inj (hc.injective
        ((hφ' (φ v)).trans (by rw [hφ v, g.symm_apply_apply])))).1
      right_inv := fun v => (Prod.mk.inj (hc.injective
        ((hφ (φ' v)).trans (by rw [hφ' v, g.apply_symm_apply])))).1
      contMDiff_toFun := hsmooth g φ hφ
      contMDiff_invFun := hsmooth g.symm φ' hφ' }
  obtain ⟨G, e, hG, hG0, he, hGe⟩ := exists_isotopy_sphere φD
  -- straighten the sphere
  obtain ⟨h₁, hh₁, hh₁e⟩ := hc.exists_isIsotopicToIdIn_family
    (G := fun p => (G p.1 p.2.1, p.2.2)) isOpen_univ
    ((hG.comp (contMDiff_fst.prodMk (contMDiff_fst.comp contMDiff_snd))).prodMk
      (contMDiff_snd.comp contMDiff_snd)).contMDiffOn
    (isCompact_univ.prod (isCompact_Icc (a := (-1 : ℝ)) (b := 1))) (subset_univ _)
    (fun s _ => (((G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).injective.injOn :))
    (fun s _ x _ => ⟨((((G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞))).contMDiff
        x).mdifferentiableAt (by simp),
      ((((G s).prodCongr (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞)).isLocalDiffeomorph
        x).mfderivToContinuousLinearEquiv (by simp)).injective⟩)
  obtain ⟨H₁, hH₁⟩ := hh₁.exists_diffeomorph
  let g₂ := g.trans H₁
  have hg₂ : ∀ v, g₂ (c (v, 0)) = c (e v, 0) := fun v => by
    change H₁ (g (c (v, 0))) = _
    rw [hH₁, ← hφ v]
    have := hh₁e (φ v, 0) ⟨mem_univ _, by norm_num⟩
    simp only [hG0] at this
    rw [this]
    congr 2
    exact hGe v
  have hg₂' : g₂ '' core c = core c := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
      exact (hg₂ v).symm ▸ mem_core c _
    · rintro _ ⟨v, rfl⟩
      exact ⟨_, mem_core c (e.symm v), by rw [hg₂, e.apply_symm_apply]⟩
  -- straighten the height
  set V : Set (S2 × ℝ) := (g₂ ∘ c) ⁻¹' range c
  have hV : IsOpen V := hc.isOpenEmbedding.isOpen_range.preimage
    (g₂.continuous.comp hc.isOpenEmbedding.continuous)
  set T : S2 × ℝ → S2 × ℝ := fun p => invFun c (g₂ (c p))
  have hT : ∀ p ∈ V, c (T p) = g₂ (c p) := fun p hp => invFun_eq hp
  have hTd : ∀ p ∈ V,
      IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ T p := fun p hp => by
    have h1 : IsLocalDiffeomorphAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ (g₂ ∘ c) p :=
      (hc.isLocalDiffeomorph p).comp (g := g₂) (hg := g₂.isLocalDiffeomorph _)
    refine h1.comp (g := invFun c) (hg := ?_)
    have h := hc.isLocalDiffeomorphAt_invFun (T p)
    rwa [hT p hp] at h
  have hT0 : ∀ v, T (v, 0) = (e v, 0) := fun v => by
    simp only [T, hg₂]
    exact leftInverse_invFun hc.injective _
  have hV0 : ∀ v, ((v, (0 : ℝ)) : S2 × ℝ) ∈ V := fun v => ⟨_, (hg₂ v).symm⟩
  have hT2 : ∀ p ∈ V, (T p).2 = 0 → p.2 = 0 := by
    intro p hp h0
    have h1 : g₂ (c p) ∈ core c :=
      ⟨(T p).1, (congrArg c (show ((T p).1, (0 : ℝ)) = T p from Prod.ext rfl h0.symm)).trans
        (hT p hp)⟩
    obtain ⟨_, ⟨u, rfl⟩, hu⟩ := hg₂'.ge h1
    exact (congrArg Prod.snd (hc.injective (g₂.injective hu))).symm
  obtain ⟨u₁, w₁, -, hw₁, hu₁, hw0, huw₁⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : ℝ))) hV (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact hV0 v)
  obtain ⟨δ₁, hδ₁, hδw₁⟩ := nhds_basis_closedBall.mem_iff.1 (hw₁.mem_nhds (hw0 rfl))
  have hin : ∀ v t, |t| ≤ δ₁ → ((v, t) : S2 × ℝ) ∈ V := fun v t ht => huw₁ ⟨hu₁ (mem_univ v),
    hδw₁ (by rwa [mem_closedBall, Real.dist_eq, sub_zero])⟩
  obtain ⟨σ, hσ, hσpos⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
      ∀ v t, 0 < t → t ≤ δ₁ → 0 < σ * (T (v, t)).2 := by
    have hcon : IsPreconnected ((univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁) :=
      isPreconnected_univ.prod isPreconnected_Ioc
    have hsub : ((univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁) ⊆ V := fun p hp =>
      hin p.1 p.2 (by rw [abs_of_pos hp.2.1]; exact hp.2.2)
    have hcts : ContinuousOn (fun p => (T p).2) ((univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁) := fun p hp =>
      (continuous_snd.continuousAt.comp
        (hTd p (hsub hp)).contMDiffAt.continuousAt).continuousWithinAt
    have hne : ∀ p ∈ ((univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁), (T p).2 ≠ 0 := fun p hp h =>
      hp.2.1.ne' (hT2 p (hsub hp) h)
    have hp₀ : ((v₀, δ₁) : S2 × ℝ) ∈ (univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁ :=
      ⟨mem_univ _, hδ₁, le_rfl⟩
    rcases (hne _ hp₀).lt_or_gt with h | h
    · refine ⟨-1, .inr rfl, fun v t ht ht' => ?_⟩
      by_contra hcon'
      obtain ⟨p, hp, hp0⟩ := hcon.intermediate_value hp₀
        (show ((v, t) : S2 × ℝ) ∈ (univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁ from ⟨mem_univ _, ht, ht'⟩)
        hcts ⟨h.le, by linarith⟩
      exact hne p hp hp0
    · refine ⟨1, .inl rfl, fun v t ht ht' => ?_⟩
      by_contra hcon'
      obtain ⟨p, hp, hp0⟩ := hcon.intermediate_value
        (show ((v, t) : S2 × ℝ) ∈ (univ : Set S2) ×ˢ Ioc (0 : ℝ) δ₁ from ⟨mem_univ _, ht, ht'⟩) hp₀
        hcts ⟨by linarith, h.le⟩
      exact hne p hp hp0
  have hσsq : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hslope : ∀ v, ∃ d, HasDerivAt (fun t => (T (v, t)).2) d 0 ∧ 0 < σ * d := by
    intro v
    have hm : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (T (v, t)).2) 0 :=
      (mdifferentiableAt_snd.comp _ ((hTd _ (hV0 v)).contMDiffAt.mdifferentiableAt (by simp))).comp
        0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    have hd := hm.differentiableAt.hasDerivAt
    refine ⟨_, hd, lt_of_le_of_ne ?_ fun h0 => ?_⟩
    · have h1 := ((hd.const_mul σ).tendsto_slope_zero).mono_left
        (nhdsWithin_mono 0
          (show Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ from fun s (hs : (0 : ℝ) < s) => hs.ne'))
      refine ge_of_tendsto h1 ?_
      filter_upwards [Ioo_mem_nhdsGT hδ₁] with t ht
      have h2 : (T (v, 0)).2 = 0 := by rw [hT0]
      simp only [zero_add, smul_eq_mul, h2, mul_zero, sub_zero]
      exact mul_nonneg (inv_nonneg.2 ht.1.le) (hσpos v t ht.1 ht.2.le).le
    · have hd0 : deriv (fun t => (T (v, t)).2) 0 = 0 := by
        have := congrArg (σ * ·) h0.symm
        simpa [← mul_assoc, hσsq] using this
      rw [hd0] at hd
      have hTv := (hTd _ (hV0 v)).contMDiffAt.mdifferentiableAt (n := ∞) (by simp)
      obtain ⟨a, ha⟩ := ((e.isLocalDiffeomorph v).mfderivToContinuousLinearEquiv
        (by simp)).surjective
          (-(mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => T (v, t)) 0 (1 : ℝ)).1)
      have hinj := ((hTd _ (hV0 v)).mfderivToContinuousLinearEquiv (by simp)).injective
      have hline : (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => T (v, t)) 0 (1 : ℝ)).2 = 0 := by
        have h3 : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t => (T (v, t)).2) 0
            ((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).comp
              (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => T (v, t)) 0)) :=
          (hasMFDerivAt_snd (x := T (v, 0))).comp 0
            (hTv.comp 0 (mdifferentiableAt_const.prodMk mdifferentiableAt_id)).hasMFDerivAt
        exact (DFunLike.congr_fun (hasMFDerivAt_unique h3 hd.hasFDerivAt.hasMFDerivAt)
          (1 : ℝ)).trans (show ((1 : ℝ) • (0 : ℝ)) = 0 from smul_zero _)
      have hsplit : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) T (v, 0) (a, (1 : ℝ)) =
          mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => T (z, 0)) v a +
            mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => T (v, t)) 0 (1 : ℝ) :=
        mfderiv_prod_eq_add_apply hTv
      have hmid : mfderiv (𝓡 2) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun z => T (z, 0)) v a =
          (mfderiv (𝓡 2) (𝓡 2) e v a, (0 : ℝ)) := by
        rw [show (fun z => T (z, 0)) = fun z => (e z, (0 : ℝ)) from funext hT0,
          mfderiv_prodMk ((e.contMDiff v).mdifferentiableAt (by simp)) mdifferentiableAt_const,
          mfderiv_const]
        rfl
      rw [hmid] at hsplit
      have hzero : mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ)) T (v, 0) (a, (1 : ℝ)) = 0 := by
        rw [hsplit]
        refine Prod.ext ?_ ?_
        · exact eq_neg_iff_add_eq_zero.1 ha
        · show (0 : ℝ) +
            (mfderiv 𝓘(ℝ, ℝ) ((𝓡 2).prod 𝓘(ℝ, ℝ)) (fun t => T (v, t)) 0 (1 : ℝ)).2 = 0
          rw [hline, add_zero]
      exact one_ne_zero (α := ℝ) (congrArg Prod.snd (hinj (hzero.trans (map_zero _).symm)))
  -- the straightening family
  let L : S2 × ℝ → EuclideanSpace ℝ (Fin 3) := fun p =>
    ((T p).1 : EuclideanSpace ℝ (Fin 3)) - (e p.1 : EuclideanSpace ℝ (Fin 3))
  have hLc : ContinuousOn L V := fun p hp => ((continuous_subtype_val.continuousAt.comp
    (continuous_fst.continuousAt.comp (hTd p hp).contMDiffAt.continuousAt)).sub
    (continuous_subtype_val.comp (e.continuous.comp continuous_fst)).continuousAt
    ).continuousWithinAt
  set O : Set (S2 × ℝ) := V ∩ L ⁻¹' ball 0 1
  have hO : IsOpen O := hLc.isOpen_inter_preimage hV isOpen_ball
  let W : ℝ → S2 × ℝ → EuclideanSpace ℝ (Fin 3) := fun s p =>
    (e p.1 : EuclideanSpace ℝ (Fin 3)) + (1 - s) • L p
  have hWne : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, W s p ≠ 0 := fun s hs p hp h0 => by
    have h1 := congrArg norm (eq_neg_of_add_eq_zero_left h0)
    rw [norm_neg, norm_eq_of_mem_sphere] at h1
    rw [norm_smul, Real.norm_of_nonneg (by linarith [hs.2])] at h1
    nlinarith [mem_ball_zero_iff.1 hp.2, norm_nonneg (L p), hs.1, hs.2]
  let S : ℝ × (S2 × ℝ) → S2 × ℝ := fun q =>
    (Canon.Manifold.RadialCollar.direction (W q.1 q.2),
      (1 - q.1) * (T q.2).2 + q.1 * (σ * q.2.2))
  set D : Set (ℝ × (S2 × ℝ)) := {q | q.2 ∈ O ∧ W q.1 q.2 ≠ 0}
  have hWc : ContMDiffOn (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
      (fun q : ℝ × (S2 × ℝ) => W q.1 q.2) (univ ×ˢ O) := by
    intro q hq
    have hA : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun p => ((T p).1 : EuclideanSpace ℝ (Fin 3))) q.2 :=
      ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst).contMDiffAt.comp q.2
        (hTd q.2 hq.2.1).contMDiffAt
    have he' : ContMDiffAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞
        (fun p : S2 × ℝ => (e p.1 : EuclideanSpace ℝ (Fin 3))) q.2 :=
      ((contMDiff_coe_sphere (n := 2)).comp (e.contMDiff.comp contMDiff_fst)).contMDiffAt
    exact ((he'.comp q contMDiffAt_snd).add ((contMDiffAt_const.sub contMDiffAt_fst).smul
      ((hA.sub he').comp q contMDiffAt_snd))).contMDiffWithinAt
  have hD : IsOpen D := by
    have := hWc.continuousOn.isOpen_inter_preimage (isOpen_univ.prod hO)
      (isOpen_compl_singleton (x := (0 : EuclideanSpace ℝ (Fin 3))))
    convert this using 1
    ext q
    simp [D]
  have hSd : ∀ q ∈ D, ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞ S q := by
    intro q hq
    have hT' : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × (S2 × ℝ) => T z.2) q :=
      (hTd q.2 hq.1.1).contMDiffAt.comp q contMDiffAt_snd
    have hdir : ContMDiffAt (𝓡 3) (𝓡 2) ∞ Canon.Manifold.RadialCollar.direction (W q.1 q.2) :=
      Canon.Manifold.RadialCollar.contMDiffOn_direction.contMDiffAt
        (isOpen_compl_singleton.mem_nhds hq.2)
    have hW' : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 3) ∞
        (fun z : ℝ × (S2 × ℝ) => W z.1 z.2) q :=
      hWc.contMDiffAt ((isOpen_univ.prod hO).mem_nhds ⟨mem_univ _, hq.1⟩)
    have hfst : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓡 2) ∞
        (fun z : ℝ × (S2 × ℝ) => Canon.Manifold.RadialCollar.direction (W z.1 z.2)) q :=
      ContMDiffAt.comp (f := fun z : ℝ × (S2 × ℝ) => W z.1 z.2) q hdir hW'
    refine hfst.prodMk ?_
    have hs : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun z : ℝ × (S2 × ℝ) => z.1) q := contMDiffAt_fst
    have hTs : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun z : ℝ × (S2 × ℝ) => (T z.2).2) q := contMDiffAt_snd.comp q hT'
    have ht : ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ) ∞
        (fun z : ℝ × (S2 × ℝ) => z.2.2) q := contMDiffAt_snd.comp q contMDiffAt_snd
    exact ((contMDiffAt_const.sub hs).mul hTs).add (hs.mul (contMDiffAt_const.mul ht))
  have hsub : Icc (0 : ℝ) 1 ×ˢ O ⊆ D := fun q hq => ⟨hq.2, hWne _ hq.1 _ hq.2⟩
  have hO0 : ∀ v, ((v, (0 : ℝ)) : S2 × ℝ) ∈ O := fun v => ⟨hV0 v, by simp [L, hT0]⟩
  have hS0 : ∀ s v, S (s, (v, 0)) = (e v, 0) := fun s v => by
    simp only [S, W, L, hT0, sub_self, smul_zero, add_zero, mul_zero]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [Canon.Manifold.RadialCollar.coe_direction (ne_zero_of_mem_unit_sphere (e v)),
      norm_eq_of_mem_sphere, inv_one, one_smul]
  let Tot : ℝ × (S2 × ℝ) → ℝ × (S2 × ℝ) := fun q => (q.1, S q)
  have hTot : ∀ q ∈ D, ContMDiffAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞ Tot q := fun q hq => contMDiffAt_fst.prodMk (hSd q hq)
  have hslice : ∀ q ∈ D, ∀ w : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) Tot q
          ((0 : ℝ), w) =
        ((0 : ℝ), mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
          (fun x => S (q.1, x)) q.2 w) := by
    intro q hq w
    have h1 : HasMFDerivAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) Tot q
        ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).prod
          (mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) S q)) :=
      HasMFDerivAt.prodMk (hasMFDerivAt_fst _) ((hSd q hq).mdifferentiableAt (by simp)).hasMFDerivAt
    rw [h1.mfderiv]
    refine Prod.ext rfl ?_
    have h2 : HasMFDerivAt ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun x => S (q.1, x)) q.2
        ((mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) S q).comp
          ((0 : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] ℝ).prod
            (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)))) :=
      HasMFDerivAt.comp q.2 (g := S) (f := fun x => (q.1, x))
        (show HasMFDerivAt _ _ S (q.1, q.2) _ from
          ((hSd q hq).mdifferentiableAt (by simp)).hasMFDerivAt)
        ((hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2))
    rw [h2.mfderiv]
    rfl
  have hinjD : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v,
      Injective (mfderiv ((𝓡 2).prod 𝓘(ℝ, ℝ)) ((𝓡 2).prod 𝓘(ℝ, ℝ))
        (fun x => S (s, x)) (v, 0)) := by
    intro s hs v
    obtain ⟨d, hd, hσd⟩ := hslope v
    refine injective_mfderiv_of_middle
      (((hSd _ (hsub ⟨hs, hO0 v⟩)).comp _
        (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt (by simp))
      e (hS0 s) (d := (1 - s) * d + s * σ) (fun h0 => ?_)
      ((hd.const_mul (1 - s)).add ((((hasDerivAt_id' (0 : ℝ)).const_mul σ).const_mul s).congr_deriv
        (by ring)))
    have h1 : (1 - s) * (σ * d) + s = 0 := by linear_combination σ * h0 - s * hσsq
    rcases hs.1.eq_or_lt with h | h
    · rw [← h] at h1
      linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 hs.2) hσd.le]
  have hTotd : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v, IsLocalDiffeomorphAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞ Tot (s, (v, 0)) := by
    intro s hs v
    have hq : ((s, (v, (0 : ℝ))) : ℝ × (S2 × ℝ)) ∈ D := hsub ⟨hs, hO0 v⟩
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint
      (eventually_of_mem (hD.mem_nhds hq) hTot) ?_
    have hi : Injective (mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) Tot (s, (v, 0))) := by
      refine (injective_iff_map_eq_zero (mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
        (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) Tot (s, (v, 0)))).2 fun w hw => ?_
      obtain ⟨r, w⟩ := w
      have h1 := congrArg Prod.fst hw
      have h2 : r = 0 := by
        have h3 : HasMFDerivAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
            (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) Tot (s, (v, 0))
            ((ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 2) × ℝ)).prod
              (mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ((𝓡 2).prod 𝓘(ℝ, ℝ)) S (s, (v, 0)))) :=
          HasMFDerivAt.prodMk (hasMFDerivAt_fst _)
            ((hSd _ hq).mdifferentiableAt (by simp)).hasMFDerivAt
        rw [h3.mfderiv] at h1
        exact h1
      subst h2
      rw [hslice _ hq w] at hw
      have h4 : w = 0 := hinjD s hs v ((congrArg Prod.snd hw).trans (map_zero _).symm)
      rw [h4]
      rfl
    exact ⟨hi, (LinearMap.injective_iff_surjective (f :=
      (show ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) →L[ℝ] ℝ × (EuclideanSpace ℝ (Fin 2) × ℝ) from
        mfderiv (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
          Tot (s, (v, 0))).toLinearMap)).1 hi⟩
  set K₀ : Set (ℝ × (S2 × ℝ)) := Icc (0 : ℝ) 1 ×ˢ ((univ : Set S2) ×ˢ ({0} : Set ℝ))
  have hK₀ : IsCompact K₀ := isCompact_Icc.prod (isCompact_univ.prod isCompact_singleton)
  have hK₀e : ∀ q ∈ K₀, q = (q.1, (q.2.1, 0)) := fun q hq =>
    Prod.ext rfl (Prod.ext rfl hq.2.2)
  obtain ⟨U, hU, hUinj⟩ := InjOn.exists_mem_nhdsSet (f := Tot) (s := K₀)
    (fun a ha b hb hab => by
      rw [hK₀e a ha, hK₀e b hb] at hab ⊢
      simp only [Tot, hS0, Prod.mk.injEq] at hab
      rw [hab.1, e.injective hab.2.1]) hK₀
    (fun q hq => by rw [hK₀e q hq]; exact (hTotd _ hq.1 _).contMDiffAt.continuousAt)
    (fun q hq => by
      obtain ⟨Φ, hΦ, hΦe⟩ := hTotd q.1 hq.1 q.2.1
      rw [hK₀e q hq]
      exact ⟨Φ.source, Φ.open_source.mem_nhds hΦ,
        fun a ha b hb hab => Φ.injOn ha hb (by rwa [← hΦe ha, ← hΦe hb])⟩)
  set Dl : Set (ℝ × (S2 × ℝ)) := {q | IsLocalDiffeomorphAt (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ)))
    (𝓘(ℝ).prod ((𝓡 2).prod 𝓘(ℝ, ℝ))) ∞ Tot q}
  have hDl : IsOpen Dl := isOpen_iff_mem_nhds.2 fun q hq => by
    obtain ⟨Φ, hx, hΦ⟩ := hq
    exact mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨us, xs, -, hxs, hus, hxs0, huxs⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1))
    ((isCompact_univ (X := S2)).prod (isCompact_singleton (x := (0 : ℝ))))
    ((isOpen_interior (s := U)).inter (hDl.inter hD))
      (fun q hq => ⟨subset_interior_iff_mem_nhdsSet.2
      hU hq, by rw [hK₀e q hq]; exact hTotd _ hq.1 _, hsub ⟨hq.1, by
        rw [show q.2 = (q.2.1, 0) from Prod.ext rfl hq.2.2]; exact hO0 _⟩⟩)
  obtain ⟨u₂, w₂, -, hw₂, hu₂, hw₂0, huw₂⟩ := generalized_tube_lemma (isCompact_univ (X := S2))
    (isCompact_singleton (x := (0 : ℝ))) (hxs.inter hO) (by
      rintro ⟨v, t⟩ ⟨-, rfl : t = 0⟩
      exact ⟨hxs0 ⟨mem_univ v, rfl⟩, hO0 v⟩)
  obtain ⟨δ₂, hδ₂, hδw₂⟩ := nhds_basis_closedBall.mem_iff.1 (hw₂.mem_nhds (hw₂0 rfl))
  have hKin : ∀ x ∈ (univ : Set S2) ×ˢ Icc (-δ₂) δ₂, x ∈ xs ∩ O := fun x hx =>
    huw₂ ⟨hu₂ (mem_univ x.1), hδw₂ (by
      rw [mem_closedBall, Real.dist_eq, sub_zero]
      exact abs_le.2 hx.2)⟩
  obtain ⟨h₂, hh₂, hh₂e⟩ := hc.exists_isIsotopicToIdIn_family (G := S) hO
    (fun q hq => (hSd q (hsub hq)).contMDiffWithinAt)
    (isCompact_univ.prod (isCompact_Icc (a := -δ₂) (b := δ₂))) (fun x hx => (hKin x hx).2)
    (fun s hs x hx y hy hxy => (Prod.mk.inj (hUinj
      (interior_subset (huxs ⟨hus hs, (hKin x hx).1⟩).1)
      (interior_subset (huxs ⟨hus hs, (hKin y hy).1⟩).1)
      (show Tot (s, x) = Tot (s, y) from Prod.ext rfl hxy))).2)
    (fun s hs x hx => by
      obtain ⟨-, hl, hxD⟩ := huxs (show ((s, x) : ℝ × (S2 × ℝ)) ∈ us ×ˢ xs from
        ⟨hus hs, (hKin x hx).1⟩)
      refine ⟨((hSd _ hxD).comp x (contMDiffAt_const.prodMk contMDiffAt_id)).mdifferentiableAt
        (by simp), fun a b hab => ?_⟩
      have h := (hl.mfderivToContinuousLinearEquiv (by simp)).injective
        ((hslice (s, x) hxD a).trans ((congrArg (Prod.mk (0 : ℝ)) hab).trans
          (hslice (s, x) hxD b).symm))
      exact congrArg Prod.snd h)
  refine ⟨h₂ ∘ h₁, e, σ, δ₂, hh₂.comp hh₁, he, hσ, hδ₂, fun v t ht => ?_⟩
  have hv := hKin (v, t) ⟨mem_univ v, abs_le.1 ht⟩
  have h := hh₂e (v, t) ⟨mem_univ v, abs_le.1 ht⟩
  have hS1 : S (1, (v, t)) = (e v, σ * t) := by
    simp only [S, W, sub_self, zero_smul, add_zero, zero_mul, one_mul, zero_add]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [Canon.Manifold.RadialCollar.coe_direction (ne_zero_of_mem_unit_sphere (e v)),
      norm_eq_of_mem_sphere, inv_one, one_smul]
  have hS0' : S (0, (v, t)) = T (v, t) := by
    simp only [S, W, L, sub_zero, one_smul, zero_mul, add_zero, one_mul, add_sub_cancel]
    refine Prod.ext (Subtype.ext ?_) rfl
    rw [Canon.Manifold.RadialCollar.coe_direction (ne_zero_of_mem_unit_sphere _),
      norm_eq_of_mem_sphere, inv_one, one_smul]
  rw [hS1, hS0', hT _ hv.2.1] at h
  change h₂ (h₁ (g (c (v, t)))) = _
  rw [← hH₁]
  exact h

end HandleCalculus
