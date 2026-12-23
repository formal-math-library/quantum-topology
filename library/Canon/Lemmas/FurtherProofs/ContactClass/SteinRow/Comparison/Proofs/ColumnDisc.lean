/-
The columns over discs in one part of a page are isotopic.
-/
import Canon.Lemmas.Manifold.BallNormalise
import Canon.Lemmas.FurtherProofs.ContactClass.OneClass.PageHomogeneity
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.BindingColumn
import Canon.Lemmas.FurtherProofs.ContactClass.SteinRow.Comparison.Proofs.PagePlane

/-!
# Columns over discs in one part of a page

The turn of the pages sweeps a column over a disc in the page of angle `π / 2`.  An isotopy that
fixes a closed set carries the lower half with one column to the lower half with another if the
discs lie in one part of the page whose points miss the set while they turn through the upper half.

## Main definitions

* `FurtherProofs.ContactClass.IsMovedFixing K A B`: an isotopy that fixes `K` carries `A` to `B`.

## Main results

* `FurtherProofs.ContactClass.IsSmoothTurn.isMovedFixing_of_isPreconnected`: the columns are
  isotopic.
* `FurtherProofs.ContactClass.IsSmoothTurn.exists_isBendOff_columnSide`: a column comes from a
  bend.
-/

open Set Function Filter Metric OpenPartialHomeomorph
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.ContactClass

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}

/-- An isotopy with compact support that fixes the points of `K` carries `A` to `B`. -/
def IsMovedFixing (K A B : Set M) : Prop :=
  ∃ ψ : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M, Manifold.IsCompactlySupportedIsotopy (𝓡 3) ψ ∧
    (∀ t, ∀ x ∈ K, ψ t x = x) ∧ ψ 1 '' A = B

namespace IsMovedFixing

variable {K A B C : Set M}

/-- Nothing moves. -/
theorem refl (K A : Set M) : IsMovedFixing K A A :=
  ⟨fun _ => Diffeomorph.refl _ M ∞, ⟨contMDiff_snd, rfl, ∅, isCompact_empty, fun _ _ _ => rfl⟩,
    fun _ _ _ => rfl, image_id A⟩

/-- The isotopy is run backwards. -/
theorem symm (h : IsMovedFixing K A B) : IsMovedFixing K B A := by
  obtain ⟨ψ, ⟨hψ, hψ0, S, hS, hSψ⟩, hK, rfl⟩ := h
  have hfix : ∀ x, ψ 1 x = x → (ψ 1).symm x = x := fun x hx =>
    (ψ 1).toEquiv.symm_apply_eq.2 hx.symm
  refine ⟨fun t => (ψ 1).symm.trans (ψ (1 - t)), ⟨?_, ?_, S, hS, fun t x hx => ?_⟩,
    fun t x hx => ?_, ?_⟩
  · exact hψ.comp (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
      ((ψ 1).symm.contMDiff.comp contMDiff_snd))
  · show (ψ 1).symm.trans (ψ (1 - 0)) = _
    rw [sub_zero]
    exact (ψ 1).symm_trans_self
  · show ψ (1 - t) ((ψ 1).symm x) = x
    rw [hfix x (hSψ 1 x hx), hSψ _ x hx]
  · show ψ (1 - t) ((ψ 1).symm x) = x
    rw [hfix x (hK 1 x hx), hK _ x hx]
  · show (ψ 1).symm.trans (ψ (1 - 1)) '' (ψ 1 '' A) = A
    rw [sub_self, hψ0]
    exact (ψ 1).toEquiv.symm_image_image A

/-- One isotopy follows another. -/
theorem trans (h : IsMovedFixing K A B) (h' : IsMovedFixing K B C) : IsMovedFixing K A C := by
  obtain ⟨ψ, ⟨hψ, hψ0, S, hS, hSψ⟩, hK, rfl⟩ := h
  obtain ⟨φ, ⟨hφ, hφ0, R, hR, hRφ⟩, hK', rfl⟩ := h'
  refine ⟨fun t => (ψ t).trans (φ t), ⟨hφ.comp (contMDiff_fst.prodMk hψ), ?_, S ∪ R, hS.union hR,
    fun t x hx => ?_⟩, fun t x hx => ?_, image_comp (φ 1) (ψ 1) A⟩
  · show (ψ 0).trans (φ 0) = _
    rw [hψ0, hφ0]
    rfl
  · show φ t (ψ t x) = x
    rw [hSψ t x fun h => hx (.inl h), hRφ t x fun h => hx (.inr h)]
  · show φ t (ψ t x) = x
    rw [hK t x hx, hK' t x hx]

end IsMovedFixing

variable {L : Knot.Link (𝓡 3) M n} {π : M → ℂ} {T : Knot.Tube L} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {K : Set M} {G G' : ℂ → M}

/-- The column stands over the open unit disc only. -/
theorem columnSide_congr (h : ∀ z, ‖z‖ < 1 → G z = G' z) :
    columnSide L π H G = columnSide L π H G' := by
  refine congrArg (_ ∪ ·) (Set.ext fun x => exists₂_congr fun z s => ?_)
  refine and_congr_right fun hs => and_congr_right fun hz => ?_
  rw [h z (norm_lt_one_of_cos_lt hs hz)]

/-- The column does not change when the disc is reflected. -/
theorem columnSide_comp_conj : columnSide L π H (G ∘ starRingEnd ℂ) = columnSide L π H G := by
  have h : ∀ z, columnHeight (starRingEnd ℂ z) = columnHeight z := fun z => by
    rw [columnHeight, columnHeight, RCLike.norm_conj]
  refine congrArg ({x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0} ∪ ·) (Set.ext fun x => ⟨?_, ?_⟩)
  · rintro ⟨z, s, hs, hz, rfl⟩
    exact ⟨_, s, hs, (h z).symm ▸ hz, rfl⟩
  · rintro ⟨z, s, hs, hz, rfl⟩
    exact ⟨_, s, hs, (h z).symm ▸ hz, congrArg (H s ∘ G) (Complex.conj_conj z)⟩

namespace IsPagePlane

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

/-- **Two discs in one plane.**  The column over the unit disc of a plane in the page is isotopic to
the column over any other disc in it. -/
theorem isMovedFixing_comp (hG : IsPagePlane L π G) (h : IsSmoothTurn π T H) (hK : IsClosed K)
    (hGK : ∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K) {g : ℂ → ℂ} {W : Set ℂ} (hW : IsOpen W)
    (hDW : closedBall 0 1 ⊆ W) (hg : ContDiffOn ℝ ∞ g W) (hinj : InjOn g W)
    (hbij : ∀ z ∈ W, Bijective (fderiv ℝ g z)) :
    IsMovedFixing K (columnSide L π H G) (columnSide L π H (G ∘ g)) := by
  -- a disc with positive determinant
  have key : ∀ {g : ℂ → ℂ} {W : Set ℂ}, IsOpen W → closedBall 0 1 ⊆ W → ContDiffOn ℝ ∞ g W →
      InjOn g W → (∀ z ∈ W, Bijective (fderiv ℝ g z)) → 0 < (fderiv ℝ g 0).det →
        IsMovedFixing K (columnSide L π H G) (columnSide L π H (G ∘ g)) := by
    intro g W hW hDW hg hinj hbij hdet
    obtain ⟨Θ, hΘ, hΘg⟩ := Manifold.exists_supportedFamily_eqOn_ball hW hDW hg hinj hbij hdet
    obtain ⟨Ψ, hΨ, hΨK, hΨG, hΨU⟩ := hG.exists_isotopy h hK hGK hΘ
    have hz1 : ∀ {z s}, |s| ≤ Real.pi / 2 → Real.cos s < columnHeight z →
        Ψ 1 (H s (G z)) = H s ((G ∘ g) z) := fun {z s} hs hz => by
      rw [hΨG z s hs, hΘg.self_of_nhdsSet z (mem_closedBall_zero_iff.2
        (norm_lt_one_of_cos_lt hs hz).le)]
      rfl
    refine ⟨Ψ, hΨ, hΨK, Subset.antisymm ?_ ?_⟩
    · rintro _ ⟨x, hx | ⟨z, s, hs, hz, rfl⟩, rfl⟩
      · exact .inl ((hΨU x).2 hx)
      · exact .inr ⟨z, s, hs, hz, (hz1 hs hz).symm⟩
    · rintro x (hx | ⟨z, s, hs, hz, rfl⟩)
      · obtain ⟨y, rfl⟩ := (Ψ 1).surjective x
        exact ⟨y, .inl ((hΨU y).1 hx), rfl⟩
      · exact ⟨_, .inr ⟨z, s, hs, hz, rfl⟩, hz1 hs hz⟩
  have h0 : (0 : ℂ) ∈ W := hDW (mem_closedBall_self zero_le_one)
  have hdet : (fderiv ℝ g 0).det ≠ 0 := by
    have h2 : IsUnit ((fderiv ℝ g 0 : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) :=
      (Module.End.isUnit_iff _).2 (hbij 0 h0)
    exact ((LinearMap.isUnit_iff_isUnit_det _).1 h2).ne_zero
  rcases hdet.lt_or_gt with hneg | hpos
  · have hW' : IsOpen (Complex.conjCLE ⁻¹' W) := hW.preimage Complex.conjCLE.continuous
    rw [← columnSide_comp_conj (G := G ∘ g)]
    refine key hW' (fun z hz => hDW ?_) (hg.comp Complex.conjCLE.contDiff.contDiffOn fun z hz => hz)
      (hinj.comp Complex.conjCLE.injective.injOn fun z hz => hz) (fun z hz => ?_) ?_
    · rw [mem_closedBall_zero_iff] at hz ⊢
      exact (RCLike.norm_conj z).le.trans hz
    · have h1 := Complex.conjCLE.comp_right_fderiv (f := g) (x := z)
      exact h1 ▸ (hbij _ hz).comp Complex.conjCLE.bijective
    · have h1 := Complex.conjCLE.comp_right_fderiv (f := g) (x := 0)
      have h2 : (Complex.conjCLE : ℂ →L[ℝ] ℂ).det = -1 := Complex.det_conjAe
      have h3 : ∀ A B : ℂ →L[ℝ] ℂ, (A.comp B).det = A.det * B.det := fun A B => by
        simp [ContinuousLinearMap.det, LinearMap.det_comp]
      rw [map_zero] at h1
      show 0 < (fderiv ℝ (g ∘ Complex.conjCLE) 0).det
      rw [h1, h3, h2]
      linarith
  · exact key hW hDW hg hinj hbij hpos

/-- **Two planes with a common point.**  The columns over their unit discs are isotopic. -/
theorem isMovedFixing_of_eq (hG : IsPagePlane L π G) (hG' : IsPagePlane L π G')
    (h : IsSmoothTurn π T H) (hK : IsClosed K) (hGK : ∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K)
    (hGK' : ∀ z s, |s| ≤ Real.pi / 2 → H s (G' z) ∉ K) {a a' : ℂ} (ha : G a = G' a') :
    IsMovedFixing K (columnSide L π H G) (columnSide L π H G') := by
  have ho := hG.isOpenEmbedding_turnBox h
  have hd := hG.isLocalDiffeomorph_turnBox h
  have h0 : ∀ z, turnBox H G (0, z) = G z := fun z => by simp [turnBox, h.turn_zero]
  -- the change of coordinates
  let g : ℂ → ℂ := fun z => (invFun (turnBox H G) (G' z)).2
  have hU : IsOpen (G' ⁻¹' range (turnBox H G)) := ho.isOpen_range.preimage hG'.contMDiff.continuous
  have : Nonempty M := ⟨G 0⟩
  have hgG : ∀ z ∈ G' ⁻¹' range (turnBox H G), G (g z) = G' z := by
    rintro z ⟨p, hp⟩
    have h1 : g z = p.2 := congrArg Prod.snd (hp ▸ leftInverse_invFun ho.injective p)
    rw [h1, ← hp, hG.turnBox_eq h (hp ▸ (hG'.mem_page z).2)]
  have hg : ContDiffOn ℝ ∞ g (G' ⁻¹' range (turnBox H G)) :=
    contMDiffOn_iff_contDiffOn.1 <| contDiff_snd.contMDiff.comp_contMDiffOn <|
      (Manifold.contMDiffOn_invFun_of_isOpenEmbedding ho hd.contMDiff fun p =>
        ((hd p).mfderivToContinuousLinearEquiv (by simp)).bijective).comp
          hG'.contMDiff.contMDiffOn fun z hz => hz
  -- a small disc about the common point
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 hU a' ⟨(0, a), (h0 a).trans ha⟩
  have hr2 : r / 2 ≠ 0 := by positivity
  let e : ℂ ≃L[ℝ] ℂ := ContinuousLinearEquiv.smulLeft (Units.mk0 (r / 2) hr2)
  let d : ℂ → ℂ := fun z => a' + e z
  have hdU : ∀ z ∈ ball (0 : ℂ) 2, d z ∈ G' ⁻¹' range (turnBox H G) := fun z hz => hrU <| by
    have h1 : ‖(r / 2 : ℝ) • z‖ < r := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith [mem_ball_zero_iff.1 hz]
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left]
    exact h1
  have hdd : ∀ z, fderiv ℝ d z = e := fun z => (e.hasFDerivAt.const_add a').fderiv
  have hds : ContDiff ℝ ∞ d := contDiff_const.add e.contDiff
  have hdi : Injective d := fun z w hzw => e.injective (add_left_cancel hzw)
  have hgd : ∀ z ∈ ball (0 : ℂ) 2, G (g (d z)) = G' (d z) := fun z hz => hgG _ (hdU z hz)
  have h2 : closedBall (0 : ℂ) 1 ⊆ ball 0 2 := closedBall_subset_ball one_lt_two
  refine (hG.isMovedFixing_comp h hK hGK isOpen_ball h2 (g := g ∘ d)
    (hg.comp hds.contDiffOn hdU) (fun z hz w hw e => ?_) fun z hz => ?_).trans ?_
  · exact hdi (hG'.injective ((hgd z hz).symm.trans ((congrArg G e).trans (hgd w hw))))
  · have hk : DifferentiableAt ℝ (g ∘ d) z := ((hg.comp hds.contDiffOn hdU).contDiffAt
      (isOpen_ball.mem_nhds hz)).differentiableAt (by simp)
    suffices hinj : Injective (fderiv ℝ (g ∘ d) z) from
      ⟨hinj, LinearMap.surjective_of_injective (f := (fderiv ℝ (g ∘ d) z).toLinearMap) hinj⟩
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have h3 := mfderiv_comp_apply (g := G) (f := g ∘ d) z (hG.contMDiff.mdifferentiableAt (by simp))
      hk.mdifferentiableAt v
    have h4 : G ∘ g ∘ d =ᶠ[𝓝 z] G' ∘ d := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using hgd w hw
    have h5 := mfderiv_comp_apply (g := G') (f := d) z
      (hG'.contMDiff.mdifferentiableAt (by simp))
      (hds.differentiable (by simp) z).mdifferentiableAt v
    rw [h4.mfderiv_eq] at h3
    have h6 : mfderiv 𝓘(ℝ, ℂ) (𝓡 3) G' (d z) (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) d z v) = 0 :=
      h5.symm.trans (h3.trans ((congrArg _ (by rw [mfderiv_eq_fderiv]; exact hv)).trans
        (map_zero _)))
    have h7 := (injective_iff_map_eq_zero _).1 (hG'.injective_mfderiv _) _ h6
    rw [mfderiv_eq_fderiv, hdd] at h7
    exact e.injective (h7.trans (map_zero e).symm)
  · rw [columnSide_congr (G := G ∘ g ∘ d) (G' := G' ∘ d) fun z hz =>
      hgd z (h2 (mem_closedBall_zero_iff.2 hz.le))]
    exact (hG'.isMovedFixing_comp h hK hGK' isOpen_ball h2 hds.contDiffOn hdi.injOn
      fun z _ => (hdd z).symm ▸ e.bijective).symm

end IsPagePlane

/-- A disc in the page, opened to a plane. -/
theorem isPagePlane_comp_univBall {f : ℂ → M} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ f (ball c r))
    (hf' : ∀ z ∈ ball c r, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) f z)) (hi : InjOn f (ball c r))
    (hp : ∀ z ∈ ball c r, f z ∉ (⋃ i, range (L i)) ∧ π (f z) = Complex.I) :
    IsPagePlane L π (f ∘ univBall c r) := by
  have hb : ∀ z, univBall c r z ∈ ball c r := fun z =>
    (univBall_target c hr).le ((univBall c r).map_source (by simp))
  refine ⟨hf.comp_contMDiff contDiff_univBall.contMDiff hb, fun z => ?_, fun z w e => ?_,
    fun z => hp _ (hb z)⟩
  · have h1 := (Manifold.partialDiffeomorphUnivBall c hr).isLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞
      (x := z) (by simp [Manifold.partialDiffeomorphUnivBall])
    rw [mfderiv_comp z ((hf.contMDiffAt (isOpen_ball.mem_nhds (hb z))).mdifferentiableAt (by simp))
      ((contDiff_univBall (n := ⊤)).contMDiff.mdifferentiableAt (by simp))]
    exact (hf' _ (hb z)).comp (h1.mfderivToContinuousLinearEquiv (by simp)).injective
  · exact (univBall c r).injOn (by simp) (by simp) (hi (hb z) (hb w) e)

variable [IsManifold (𝓡 3) ∞ M] [T2Space M]

namespace IsSmoothTurn

/-- Each point of the page lies in a small plane. -/
theorem exists_isPagePlane (h : IsSmoothTurn π T H) {x : M} (hx : x ∉ ⋃ i, range (L i))
    (hπ : π x = Complex.I) {N : Set M} (hN : N ∈ 𝓝 x) :
    ∃ G, IsPagePlane L π G ∧ range G ⊆ N ∧ G 0 = x := by
  obtain ⟨f, R, hR, -, hf, hf', hi, hp, hRN, ⟨p, hpR, rfl⟩, -⟩ :=
    exists_pagePatch (π := fun y => Complex.I * π y) L.isClosed_carrier (fun y hy => by
      obtain ⟨h1, h2, h3⟩ := h.angle y hy
      refine ⟨(ContinuousLinearMap.mul ℝ ℂ Complex.I).contDiff.contMDiff.contMDiffAt.comp y h1,
        by rw [norm_mul, Complex.norm_I, h2, one_mul],
        fun h0 => h3 (ContinuousLinearMap.ext fun v => ?_)⟩
      have h4 := mfderiv_comp_apply y (ContinuousLinearMap.mul ℝ ℂ Complex.I).mdifferentiableAt
        (h1.mdifferentiableAt (by simp)) v
      rw [(ContinuousLinearMap.mul ℝ ℂ Complex.I).mfderiv_eq] at h4
      exact (mul_eq_zero.1 (h4.symm.trans (congrArg (· v) h0))).resolve_left Complex.I_ne_zero) hx
      (by rw [hπ, Complex.I_mul_I]) hN
  obtain ⟨r, hr, hrR⟩ := Metric.isOpen_iff.1
    (hR.preimage Complex.equivRealProdCLM.continuous) (Complex.equivRealProdCLM.symm p)
    (by simpa using hpR)
  have he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ × ℝ) ∞ Complex.equivRealProdCLM :=
    Complex.equivRealProdCLM.contDiff.contMDiff
  refine ⟨_, isPagePlane_comp_univBall (f := f ∘ Complex.equivRealProdCLM) hr
    (hf.comp he.contMDiffOn hrR) (fun z hz => ?_) (fun z hz w hw e => ?_) (fun z hz => ?_), ?_, ?_⟩
  · rw [mfderiv_comp z ((hf.contMDiffAt (hR.mem_nhds (hrR hz))).mdifferentiableAt (by simp))
      (he.mdifferentiableAt (by simp)), mfderiv_eq_fderiv, Complex.equivRealProdCLM.fderiv]
    exact (hf' _ (hrR hz)).comp Complex.equivRealProdCLM.injective
  · exact Complex.equivRealProdCLM.injective (hi (hrR hz) (hrR hw) e)
  · obtain ⟨h1, h2⟩ := hp _ (hrR hz)
    refine ⟨h2, mul_left_cancel₀ Complex.I_ne_zero ?_⟩
    rw [comp_apply, h1, Complex.I_mul_I]
  · rintro _ ⟨z, rfl⟩
    exact hRN ⟨_, hrR ((univBall_target _ hr).le ((univBall _ r).map_source (by simp))), rfl⟩
  · simp

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Missing a closed set through the upper half is an open condition. -/
theorem eventually_turn_notMem (h : IsSmoothTurn π T H) (hK : IsClosed K) {x : M}
    (hx : ∀ s, |s| ≤ Real.pi / 2 → H s x ∉ K) :
    ∀ᶠ y in 𝓝 x, ∀ s, |s| ≤ Real.pi / 2 → H s y ∉ K := by
  have h1 := IsCompact.eventually_forall_of_forall_eventually
    (isCompact_Icc (a := -(Real.pi / 2)) (b := Real.pi / 2)) (x₀ := x)
    (P := fun y s => H s y ∉ K) fun s hs =>
      ((h.contMDiff.continuous.comp continuous_swap).continuousAt (x := (x, s))).eventually_mem
        (hK.isOpen_compl.mem_nhds (hx s (abs_le.2 hs)))
  exact h1.mono fun y hy s hs => hy s (abs_le.1 hs)

/-- **Planes in one part of the page.**  The columns over the unit discs of two planes in the page
are isotopic if the planes meet a connected part of the page. -/
theorem isMovedFixing_of_isPreconnected (h : IsSmoothTurn π T H) (hK : IsClosed K) {S : Set M}
    (hS : IsPreconnected S) (hSp : ∀ x ∈ S, x ∉ (⋃ i, range (L i)) ∧ π x = Complex.I ∧
      ∀ s, |s| ≤ Real.pi / 2 → H s x ∉ K) (hG : IsPagePlane L π G) (hG' : IsPagePlane L π G')
    (hGK : ∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K)
    (hGK' : ∀ z s, |s| ≤ Real.pi / 2 → H s (G' z) ∉ K) {z z' : ℂ} (hz : G z ∈ S) (hz' : G' z' ∈ S) :
    IsMovedFixing K (columnSide L π H G) (columnSide L π H G') := by
  refine hS.induction₂' (fun x y => ∀ G G', IsPagePlane L π G → IsPagePlane L π G' →
    (∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K) → (∀ z s, |s| ≤ Real.pi / 2 → H s (G' z) ∉ K) →
      x ∈ range G → y ∈ range G' → IsMovedFixing K (columnSide L π H G) (columnSide L π H G'))
    (fun x hx => ?_) (fun x y w _ hy _ hxy hyw G G' hG hG' hGK hGK' hxG hwG' => ?_) hz hz' G G' hG
    hG' hGK hGK' (mem_range_self z) (mem_range_self z')
  · obtain ⟨h1, h2, h3⟩ := hSp x hx
    obtain ⟨F, hF, hFN, hFx⟩ := h.exists_isPagePlane h1 h2 (h.eventually_turn_notMem hK h3)
    have hFK : ∀ z s, |s| ≤ Real.pi / 2 → H s (F z) ∉ K := fun z => hFN (mem_range_self z)
    have hxF : x ∈ range (turnBox H F) := ⟨(0, 0), by simp [turnBox, h.turn_zero, hFx]⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds ((hF.isOpenEmbedding_turnBox h).isOpen_range.mem_nhds
      hxF), self_mem_nhdsWithin] with y hy hyS
    obtain ⟨p, rfl⟩ := hy
    have hp := hF.turnBox_eq h (hSp _ hyS).2.1
    constructor
    · rintro G G' hG hG' hGK hGK' ⟨a, ha⟩ ⟨b, hb⟩
      exact (hG.isMovedFixing_of_eq hF h hK hGK hFK (ha.trans hFx.symm)).trans
        (hF.isMovedFixing_of_eq hG' h hK hFK hGK' (hp.symm.trans hb.symm))
    · rintro G G' hG hG' hGK hGK' ⟨a, ha⟩ ⟨b, hb⟩
      exact (hG.isMovedFixing_of_eq hF h hK hGK hFK (ha.trans hp)).trans
        (hF.isMovedFixing_of_eq hG' h hK hFK hGK' (hFx.trans hb.symm))
  · obtain ⟨h1, h2, h3⟩ := hSp y hy
    obtain ⟨F, hF, hFN, hFx⟩ := h.exists_isPagePlane h1 h2 (h.eventually_turn_notMem hK h3)
    exact (hxy G F hG hF hGK (fun z => hFN (mem_range_self z)) hxG ⟨0, hFx⟩).trans
      (hyw F G' hF hG' (fun z => hFN (mem_range_self z)) hGK' ⟨0, hFx⟩ hwG')

/-- A disc in the page and the plane it is opened to have isotopic columns. -/
theorem isMovedFixing_comp_univBall (h : IsSmoothTurn π T H) (hK : IsClosed K) {f : ℂ → M} {r : ℝ}
    (hr : 1 < r) (hG : IsPagePlane L π (f ∘ univBall 0 r))
    (hfK : ∀ z ∈ ball (0 : ℂ) r, ∀ s, |s| ≤ Real.pi / 2 → H s (f z) ∉ K) :
    IsMovedFixing K (columnSide L π H (f ∘ univBall 0 r)) (columnSide L π H f) := by
  have hr0 : 0 < r := one_pos.trans hr
  have ht : (univBall (0 : ℂ) r).target = ball 0 r := univBall_target 0 hr0
  have h1 := hG.isMovedFixing_comp h hK
    (fun z => hfK _ (ht.le ((univBall 0 r).map_source (by simp))))
    isOpen_ball (closedBall_subset_ball hr) (g := (univBall (0 : ℂ) r).symm)
    contDiffOn_univBall_symm (ht ▸ (univBall (0 : ℂ) r).symm.injOn) fun z hz => by
      have h2 := (Manifold.partialDiffeomorphUnivBall (0 : ℂ) hr0).symm.isLocalDiffeomorphAt
        𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (x := z) (ht.ge hz)
      rw [← mfderiv_eq_fderiv]
      exact (h2.mfderivToContinuousLinearEquiv (by simp)).bijective
  have h2 : columnSide L π H ((f ∘ univBall 0 r) ∘ (univBall (0 : ℂ) r).symm) =
      columnSide L π H f := columnSide_congr fun z hz => congrArg f ((univBall 0 r).right_inv
        (ht.ge (mem_ball_zero_iff.2 (hz.trans hr))))
  rwa [h2] at h1

/-- **A column over a disc comes from a bend.**  Let a plane in the page of angle `π / 2` meet a
connected part of the page that comes near a point of the binding, and let the turn carry both
through the upper half off the closed set `K`.  Then the lower half with the column over the unit
disc comes from the lower half by a bend and an isotopy that fix `K`. -/
theorem exists_isBendOff_columnSide (h : IsSmoothTurn π T H) (hK : IsClosed K)
    (hG : IsPagePlane L π G) (hGK : ∀ z s, |s| ≤ Real.pi / 2 → H s (G z) ∉ K) {S : Set M}
    (hS : IsPreconnected S) (hSp : ∀ x ∈ S, x ∉ (⋃ i, range (L i)) ∧ π x = Complex.I ∧
      ∀ s, |s| ≤ Real.pi / 2 → H s x ∉ K) {z₀ : ℂ} (hzS : G z₀ ∈ S) {i : Fin n} {t₀ : ℝ}
    (hiS : T i (t₀, 0) ∈ closure S) (hiK : T i (t₀, 0) ∉ K) :
    ∃ V, HandleCalculus.IsBendOff K {x | x ∉ (⋃ i, range (L i)) ∧ (π x).im < 0} V ∧
      IsMovedFixing K V (columnSide L π H G) := by
  -- near the point of the binding
  have hb : T i (t₀, 0) ∈ ⋃ i, range (L i) := mem_iUnion.2 ⟨i, t₀, (T.core i t₀).symm⟩
  obtain ⟨O, hO, hOo, hbO⟩ := mem_nhds_iff.1 <| h.eventually_turn_notMem hK (x := T i (t₀, 0))
    fun s _ => (h.turn_binding s hb).symm ▸ hiK
  have hKO : K ⊆ Oᶜ := fun x hx hxO => hO hxO 0 (by simp; positivity) ((h.turn_zero x).symm ▸ hx)
  obtain ⟨R, g, hR, hbR, hRp, hg, hg', hgi, hgR, V, ψ, ⟨e, he, heO, het, heV, heU⟩, hψ, hψO, hψV⟩ :=
    h.exists_isBendOff_binding i t₀ hOo hbO
  refine ⟨V, ⟨e, he, heO.mono_right hKO, het, heV, heU⟩, IsMovedFixing.trans
    ⟨ψ, hψ, fun t x hx => hψO t x (hKO hx), hψV⟩ ?_⟩
  -- the two discs meet one connected part of the page
  obtain ⟨x, hxS, hx⟩ := ((mem_closure_iff_frequently.1 hiS).and_eventually hbR).exists
  have hxR : x ∈ R := hx (hSp x hxS).1 (hSp x hxS).2.1
  have hgp := isPagePlane_comp_univBall (L := L) (π := π) two_pos hg hg' hgi
    fun z hz => (hRp _ (hgR z hz)).2
  have hgK : ∀ z ∈ ball (0 : ℂ) 2, ∀ s, |s| ≤ Real.pi / 2 → H s (g z) ∉ K := fun z hz =>
    hO (hRp _ (hgR z hz)).1
  have hball : ∀ z, univBall (0 : ℂ) 2 z ∈ ball (0 : ℂ) 2 := fun z =>
    (univBall_target 0 two_pos).le ((univBall 0 2).map_source (by simp))
  exact (h.isMovedFixing_comp_univBall hK one_lt_two hgp hgK).symm.trans <|
    h.isMovedFixing_of_isPreconnected hK (hS.union x hxS hxR hR) (fun y hy => hy.elim (hSp y)
      fun hy => ⟨(hRp y hy).2.1, (hRp y hy).2.2, hO (hRp y hy).1⟩) hgp hG
      (fun z => hgK _ (hball z)) hGK (z := 0) (.inr (hgR _ (hball 0))) (.inl hzS)

end IsSmoothTurn

end FurtherProofs.ContactClass

end
