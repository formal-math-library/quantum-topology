/-
The rim of a planar handlebody of genus zero.
-/
import Canon.Lemmas.Jordan.CircleArcs
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.DiscRegion
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.Proofs.PlanarRim
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimArc
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.RimParam
import Canon.Lemmas.FurtherTheorems.GraphLikeBasis.WideInterval

/-!
# The rim of a ball

The surface of a planar handlebody of genus zero is a closed disc.  Its rim is a circle, on which
two of at most three coloured points lie on an arc without the third.

## Main results

* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_rimCurve`: the rim and the disc.
* `FurtherTheorems.GraphLikeBasis.IsFlatPresentation.exists_isWideInterval`: the arc.
-/

open scoped Manifold ContDiff Topology
open BordismB Function Manifold Metric Set Skein WRT Jordan

noncomputable section

namespace FurtherTheorems.GraphLikeBasis

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] [T2Space F] {nV nE : ℕ} {G : StripGraph F nV nE}
  {o : Manifold.Orientation (𝓡 2) F} {point : Fin nV → ℕ} {S E : ExtendedSurface}
  [IsEmpty E.surface.carrier] {P : BandedPoints S} {H : ExtendedBordismB E S}
  {κ : H.toBordismB.carrier → F × ℝ} {ρ : F → ℝ}

/-- **Two points on the rim of a disc**, with at most one more, lie on a wide interval. -/
theorem IsFlatPresentation.exists_isWideInterval (hκ : IsFlatPresentation G o point P H κ)
    (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ) (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) {d : ℝ} (hd : 0 < d)
    (hlev : ∀ q : EuclideanHalfSpace 1 × S.surface.carrier, Manifold.halfLineCoord q.1 < d →
      ((κ (H.toBordismB.outCollar q)).2 = 0 ↔ q.2 ∈ levelZero H κ)) {e : F → ℂ}
    (he : IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e) (hinj : Injective e) {J : Set ℂ}
    (hJ : IsJordanCurve J) (hsm : ∀ z ∈ J, PlaneCurve.IsCurveAt J z) (hJe : J ⊆ range e)
    (hJρ : ∀ x, ρ x = 0 ↔ e x ∈ J) {i₁ i₂ i₃ : Fin P.count} (h12 : i₁ ≠ i₂)
    (h3 : ∀ i, i = i₁ ∨ i = i₂ ∨ i = i₃) :
    ∃ γ, (IsWideInterval P i₁ i₂ γ ∨ IsWideInterval P i₂ i₁ γ) ∧
      ∀ t, γ t ∈ levelZero H κ := by
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  let f : Fin P.count → ℝ → F := fun i t =>
    (κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i t))).1
  have hf0 : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i t)) = (f i t, 0) := fun i t ht => by
    obtain ⟨h, -, -, ε, -, hi⟩ := hκ.ends i
    exact Prod.ext rfl (by rw [hi t ht])
  have hfc : ∀ i, ContinuousOn (f i) (Icc (-1) 1) := fun i =>
    (continuous_fst.comp hκ.contMDiff.continuous).comp_continuousOn
      (H.toBordismB.isOpenEmbedding_outCollar.continuous.comp_continuousOn
        (continuousOn_const.prodMk (P.contMDiffOn_interval i).continuousOn))
  have hfi : ∀ i j, ∀ s ∈ Icc (-1 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, f i s = f j t → i = j ∧ s = t :=
    fun i j s hs t ht h => P.interval_injective i j s hs t ht (congrArg Prod.snd
      (H.toBordismB.injective_outCollar (hκ.injective ((hf0 i s hs).trans
        ((congrArg (fun x => (x, (0 : ℝ))) h).trans (hf0 j t ht).symm)))))
  let A : Fin P.count → Set F := fun i => f i '' Icc (-1) 1
  have hAc : ∀ i, IsCompact (A i) := fun i => isCompact_Icc.image_of_continuousOn (hfc i)
  have hA : ∀ i, IsConnected (A i) := fun i =>
    (isConnected_Icc (by norm_num)).image _ (hfc i)
  have hA0 : ∀ i, ∀ x ∈ A i, e x ∈ J := by
    rintro i _ ⟨t, ht, rfl⟩
    refine (hJρ _).1 (eq_zero_of_mem_boundary hr hint ?_ (congrArg Prod.snd (hf0 i t ht)))
    exact (H.toBordismB.isCollarMap_outCollar.mem_boundary_iff _).2
      (halfLineCoord_mk_of_nonneg le_rfl)
  have hAd : ∀ {i j}, i ≠ j → Disjoint (A i) (A j) := fun {i j} hij => by
    rw [disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, h⟩
    exact hij (hfi j i t ht s hs h).1.symm
  have hec := he.contMDiff.continuous
  -- a connected part of the rim which the arc has to avoid
  obtain ⟨B, hB, hB', hBJ, hd', hB3⟩ : ∃ B : Set ℂ, IsConnected B ∧ IsClosed B ∧ B ⊆ J ∧
      Disjoint (e '' (A i₁ ∪ A i₂)) B ∧ (i₃ ≠ i₁ → i₃ ≠ i₂ → e '' A i₃ ⊆ B) := by
    by_cases h : i₃ ≠ i₁ ∧ i₃ ≠ i₂
    · refine ⟨e '' A i₃, (hA i₃).image e hec.continuousOn, ((hAc i₃).image hec).isClosed,
        image_subset_iff.2 (hA0 i₃), (disjoint_image_iff hinj).2 ?_, fun _ _ => Subset.rfl⟩
      exact disjoint_union_left.2 ⟨hAd h.1.symm, hAd h.2.symm⟩
    · obtain ⟨z, hzJ, hz⟩ : ∃ z ∈ J, z ∉ e '' (A i₁ ∪ A i₂) := by
        by_contra! hsub
        have hJp : IsPreconnected J := by
          obtain ⟨γ, hγ, -, rfl⟩ := hJ
          exact isPreconnected_range hγ
        rw [image_union] at hsub
        obtain ⟨z, -, ⟨x, hx, rfl⟩, y, hy, hxy⟩ := isPreconnected_closed_iff.1 hJp _ _
          ((hAc i₁).image hec).isClosed ((hAc i₂).image hec).isClosed hsub
          (by obtain ⟨x, hx⟩ := (hA i₁).nonempty; exact ⟨_, hA0 _ _ hx, mem_image_of_mem e hx⟩)
          (by obtain ⟨x, hx⟩ := (hA i₂).nonempty; exact ⟨_, hA0 _ _ hx, mem_image_of_mem e hx⟩)
        exact disjoint_left.1 (hAd h12) hx (hinj hxy ▸ hy)
      exact ⟨{z}, isConnected_singleton, isClosed_singleton, singleton_subset_iff.2 hzJ,
        disjoint_singleton_right.2 hz, fun h1 h2 => (h ⟨h1, h2⟩).elim⟩
  obtain ⟨C, p, q, hC, hAC, hCJ, hCB⟩ := hJ.exists_isArc_disjoint
    (((hAc i₁).union (hAc i₂)).image hec) (by
      refine ⟨_, ⟨_, Or.inl ⟨0, by norm_num, rfl⟩, rfl⟩, _, ⟨_, Or.inr ⟨0, by norm_num, rfl⟩, rfl⟩,
        fun h => h12 (hfi _ _ 0 (by norm_num) 0 (by norm_num) (hinj h)).1⟩)
    (image_subset_iff.2 fun x hx => hx.elim (hA0 _ x) (hA0 _ x)) hB.isPreconnected hB.nonempty hBJ
    hd'
  obtain ⟨p, rfl⟩ := hJe (hCJ hC.left_mem)
  obtain ⟨q, rfl⟩ := hJe (hCJ hC.right_mem)
  have hemb := he.isLocalHomeomorph.isOpenEmbedding_of_injective hinj
  obtain ⟨c, hc, hcC, -, -, hcN⟩ := exists_isRimArc he hinj hJ hsm hJe (fun x => (hJρ x).2)
    (hC.preimage hemb.isEmbedding (hCJ.trans hJe)) (image_preimage_subset e C |>.trans hCJ)
    (hB'.preimage hec) (hCB.preimage e)
  have hci : InjOn c (Icc (-1) 1) := hc.injOn.mono (Icc_subset_Icc (by norm_num) (by norm_num))
  have hcc := hc.contMDiff.continuous
  have hpart : ∀ i, i = i₁ ∨ i = i₂ → ∃ x y, -1 ≤ x ∧ x ≤ y ∧ y ≤ 1 ∧ A i = c '' Icc x y :=
    fun i hi => exists_eq_image_Icc hcc.continuousOn hci (hAc i).isClosed (hA i) fun x hx => by
      rw [hcC]
      exact hAC (mem_image_of_mem e (hi.elim (fun h => Or.inl (h ▸ hx)) fun h => Or.inr (h ▸ hx)))
  have himg : ∀ {i x y}, A i = c '' Icc x y →
      (fun t => κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i t))) '' Icc (-1) 1 =
        (c '' Icc x y) ×ˢ {0} := fun {i x y} h => by
    rw [← h, image_congr (hf0 i), prod_singleton, image_image]
  -- the wide interval, when the points come in this order
  have key : ∀ {j₁ j₂ : Fin P.count} {x₁ y₁ x₂ y₂ : ℝ},
      (∀ i, i ≠ j₁ → i ≠ j₂ → i = i₃ ∧ i ≠ i₁ ∧ i ≠ i₂) → -1 ≤ x₁ → x₁ ≤ y₁ → y₁ < x₂ → x₂ ≤ y₂ →
      y₂ ≤ 1 → A j₁ = c '' Icc x₁ y₁ → A j₂ = c '' Icc x₂ y₂ →
      ∃ γ, (IsWideInterval P j₁ j₂ γ ∨ IsWideInterval P j₂ j₁ γ) ∧ ∀ t, γ t ∈ levelZero H κ := by
    intro j₁ j₂ x₁ y₁ x₂ y₂ hj h1 h2 h4 h5 h6 h7 h8
    obtain ⟨γ, φ, hγ, hγd, hγi, hφ, hφd, hφI, h⟩ := hκ.exists_wideArc hρ hr h0 hd hlev hc h1 h2 h4
      h5 h6 (himg h7) (himg h8)
    have hoff : ∀ i, i ≠ j₁ → i ≠ j₂ → ∀ t ∈ Icc (-1 : ℝ) 1, ∀ u ∈ Icc (-2 : ℝ) 2,
        κ (H.toBordismB.outCollar (halfLineMk 0, P.interval i t)) ≠ (c u, 0) := by
      intro i hi₁ hi₂ t ht u hu h9
      obtain ⟨rfl, h10, h11⟩ := hj i hi₁ hi₂
      refine disjoint_left.1 hcN ⟨u, hu, rfl⟩ (hB3 h10 h11 ⟨_, ⟨t, ht, ?_⟩, rfl⟩)
      exact congrArg Prod.fst h9
    rcases h with ⟨-, -, h3, h4⟩ | ⟨-, -, h3, h4⟩
    · refine ⟨γ, Or.inl ⟨hγ, hγd, hγi, fun t ht => (h4 t ht).1, fun t ht => (h4 t ht).2, ?_⟩,
        fun t => congrArg Prod.snd (h3 t)⟩
      rintro i hi hi' t ht ⟨u, -, hu⟩
      exact hoff i hi hi' t ht _ (Ioo_subset_Icc_self (hφI u)) (hu ▸ h3 u)
    · refine ⟨γ, Or.inr ⟨hγ, hγd, hγi, fun t ht => (h4 t ht).1, fun t ht => (h4 t ht).2, ?_⟩,
        fun t => congrArg Prod.snd (h3 t)⟩
      rintro i hi hi' t ht ⟨u, -, hu⟩
      exact hoff i hi' hi t ht (-φ u) ⟨by linarith [(hφI u).2], by linarith [(hφI u).1]⟩ (hu ▸ h3 u)
  obtain ⟨x₁, y₁, h1, h2, h4, h5⟩ := hpart i₁ (Or.inl rfl)
  obtain ⟨x₂, y₂, h6, h7, h8, h9⟩ := hpart i₂ (Or.inr rfl)
  rcases lt_or_ge y₁ x₂ with h | h
  · exact key (fun i hi hi' => ⟨((h3 i).resolve_left hi).resolve_left hi', hi, hi'⟩) h1 h2 h h7 h8
      h5 h9
  · have hlt : y₂ < x₁ := by
      by_contra! h'
      have hm : max x₁ x₂ ∈ Icc x₁ y₁ ∩ Icc x₂ y₂ :=
        ⟨⟨le_max_left _ _, max_le h2 h⟩, le_max_right _ _, max_le h' h7⟩
      exact disjoint_left.1 (hAd h12) (h5 ▸ mem_image_of_mem c hm.1) (h9 ▸ mem_image_of_mem c hm.2)
    obtain ⟨γ, hγ, hγ0⟩ := key (j₁ := i₂) (j₂ := i₁)
      (fun i hi hi' => ⟨((h3 i).resolve_left hi').resolve_left hi, hi', hi⟩) h6 h7 hlt h2 h4 h9 h5
    exact ⟨γ, hγ.symm, hγ0⟩

omit [IsEmpty E.surface.carrier] in
/-- **The rim of a ball**: the surface of a planar handlebody of genus zero is a closed disc, which
a smooth Jordan curve bounds in the plane. -/
theorem IsFlatPresentation.exists_rimCurve (hκ : IsFlatPresentation G o point P H κ)
    (hF : Nonempty (F ≃ₜ interior (Manifold3.discWithHoles 0)))
    [ConnectedSpace H.toBordismB.carrier] (hρ : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ ρ)
    (hr : range κ = {q | q.2 ^ 2 ≤ ρ q.1}) (hc : IsCompact {x | 0 ≤ ρ x})
    (h0 : ∀ x, ρ x ≤ 0 → mfderiv (𝓡 2) 𝓘(ℝ, ℝ) ρ x ≠ 0) (i : Fin P.count) :
    ∃ (e : F → ℂ) (J : Set ℂ), IsLocalDiffeomorph (𝓡 2) 𝓘(ℝ, ℂ) ∞ e ∧ Injective e ∧
      IsJordanCurve J ∧ (∀ z ∈ J, PlaneCurve.IsCurveAt J z) ∧ J ⊆ range e ∧
      (∀ x, ρ x = 0 ↔ e x ∈ J) ∧ ∃ φ : {x | 0 ≤ ρ x} ≃ₜ closedBall (0 : ℂ) 1,
        ∀ x : {x | 0 ≤ ρ x}, ρ x = 0 → ‖(φ x : ℂ)‖ = 1 := by
  have hint := isInteriorPoint_iff_sq_lt hκ.contMDiff hκ.injective hκ.bijective_mfderiv hρ hr h0
  obtain ⟨e, 𝒞, he, hed, hsm⟩ := exists_isPlanarRim hF o hρ hc h0
  have hs := he.surjective hF
  have hconn : IsPreconnected {x | 0 ≤ ρ x} := by
    convert isPreconnected_range (continuous_fst.comp hκ.contMDiff.continuous) using 1
    rw [range_comp, hr]
    ext x
    constructor
    · exact fun hx => ⟨(x, 0), by simpa using hx, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact (sq_nonneg q.2).trans hq
  obtain ⟨J, hJ, hρJ⟩ := he.exists_nonneg_iff hs hconn
    ⟨_, eq_zero_of_mem_boundary hr hint ((H.toBordismB.isCollarMap_outCollar.mem_boundary_iff
      (halfLineMk 0, P.interval i 0)).2 (halfLineCoord_mk_of_nonneg le_rfl)) (by
        obtain ⟨h, -, -, ε, -, hi⟩ := hκ.ends i
        rw [hi 0 (by norm_num)])⟩
  exact ⟨e, J, hed, he.isOpenEmbedding.injective, he.isJordanCurve J hJ, hsm J hJ,
    fun z _ => hs z, fun x => (hρJ x).2, he.exists_homeomorph_closedBall hs hJ hρJ⟩

end FurtherTheorems.GraphLikeBasis
