/-
Bands of an oriented surface that are attached to squares.
-/
import Canon.Lemmas.Links2.Proofs.BandGraph.SquareMaps

/-!
# Bands that are attached to squares

A smooth band of an oriented surface whose two ends lie inside sides of smooth squares becomes,
after a diffeomorphism of the squares and a change of the band outside its rectangle, a straight
strip of the squares near both ends.

## Main results

* `Published2.Links.BandGraph.exists_transition`: the change of coordinates between two patches.
* `Published2.Links.BandGraph.exists_attached`: one end of a band.
* `Published2.Links.BandGraph.exists_band`: both ends of a band.
-/

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.BandGraph

open Canon.Skein.BandModel _root_.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {o : Canon.ManifoldOrientation I F}

/-- A map of the plane is positive where its Jacobian determinant is. -/
theorem preservesOrientationAt_plane {g : Plane → Plane} {p : Plane} :
    Canon.PreservesOrientationAt (Canon.standardOrientation 2) (Canon.standardOrientation 2) g p ↔
      0 < (fderiv ℝ g p).det := by
  rw [← mfderiv_eq_fderiv]
  exact Canon.preservesOrientation_self_iff_det_pos _ _

/-- A positive patch in other coordinates of the plane. -/
theorem patch_comp {f : Plane → F} {s t : Set Plane} (hf : IsPositivePatch o t f) (ht : IsOpen t)
    {g : Plane → Plane} (hs : IsOpen s) (hg : ContDiffOn ℝ ∞ g s) (hmaps : MapsTo g s t)
    (hinj : InjOn g s) (hdet : ∀ p ∈ s, 0 < (fderiv ℝ g p).det) :
    IsPositivePatch o s fun p => f (g p) where
  smooth := hf.smooth.comp hg.contMDiffOn hmaps
  injOn p hp q hq h := hinj hp hq (hf.injOn (hmaps hp) (hmaps hq) h)
  mapsTo p hp := hf.mapsTo (hmaps hp)
  positive p hp := (hf.positive (g p) (hmaps hp)).comp
    (preservesOrientationAt_plane.2 (hdet p hp))
    ((hf.smooth.contMDiffAt (ht.mem_nhds (hmaps hp))).mdifferentiableAt (by simp))
    ((hg.contDiffAt (hs.mem_nhds hp)).differentiableAt (by simp)).mdifferentiableAt

/-- A positive patch is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_patch {U : Set Plane} (hU : IsOpen U) {D : Plane → F}
    (hD : IsPositivePatch o U D) {p : Plane} (hp : p ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, Plane) I ∞ D p := by
  have hb : Bijective (Canon.differential (𝓡 2) I D p) :=
    Canon.PreservesOrientation.bijective (hD.positive p hp)
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
    ?_ hb
  filter_upwards [hU.mem_nhds hp] with q hq using hD.smooth.contMDiffAt (hU.mem_nhds hq)

/-- **The change of coordinates between two patches** is smooth and preserves the orientation. -/
theorem exists_transition {U W : Set Plane} (hU : IsOpen U) (hW : IsOpen W) {D β : Plane → F}
    (hD : IsPositivePatch o U D) (hβ : IsPositivePatch o W β) :
    IsOpen (W ∩ β ⁻¹' (D '' U)) ∧ ∃ T : Plane → Plane, ContDiffOn ℝ ∞ T (W ∩ β ⁻¹' (D '' U)) ∧
      ∀ p ∈ W ∩ β ⁻¹' (D '' U), T p ∈ U ∧ D (T p) = β p ∧ 0 < (fderiv ℝ T p).det := by
  have hl := fun z hz => isLocalDiffeomorphAt_patch hU hD (p := z) hz
  have hopen : IsOpen (W ∩ β ⁻¹' (D '' U)) :=
    hβ.smooth.continuousOn.isOpen_inter_preimage hW (isOpen_image_of_isLocalDiffeomorphAt hU hl)
  have hs {p : Plane} (hp : p ∈ W ∩ β ⁻¹' (D '' U)) :
      ContMDiffAt 𝓘(ℝ, Plane) 𝓘(ℝ, Plane) ∞ (invFunOn D U ∘ β) p := by
    obtain ⟨hpW, q, hq, hqp⟩ := hp
    have h := (isLocalDiffeomorphAt_invFunOn hU hD.injOn hq (hl q hq)).contMDiffAt
    rw [hqp] at h
    exact h.comp p (hβ.smooth.contMDiffAt (hW.mem_nhds hpW))
  refine ⟨hopen, invFunOn D U ∘ β, fun p hp => (hs hp).contDiffAt.contDiffWithinAt, fun p hp => ?_⟩
  have h1 : invFunOn D U (β p) ∈ U := invFunOn_mem hp.2
  refine ⟨h1, invFunOn_eq hp.2, preservesOrientationAt_plane.1 ?_⟩
  refine Canon.PreservesOrientationAt.of_comp_left (o' := Canon.standardOrientation 2)
    (hD.positive _ h1) ((hβ.positive p hp.1).congr ?_)
    ((hD.smooth.contMDiffAt (hU.mem_nhds h1)).mdifferentiableAt (by simp))
    ((hs hp).mdifferentiableAt (by simp))
  filter_upwards [hopen.mem_nhds hp] with q hq using invFunOn_eq hq.2

/-- **One end of a band.** Let the left end of the smooth band `β` lie inside the right side of the
smooth square `D`, and let the band not meet the square between its ends.  Then the band, changed
outside its rectangle, is near this end the square in other coordinates `T`, which map the end into
the line of the side and increase in both directions. -/
theorem exists_attached {U W : Set Plane} (hU : IsOpen U) (hW : IsOpen W) {D β : Plane → F}
    (hD : IsPositivePatch o U D) (hβ : IsPositivePatch o W β) (hUQ : vertexSquare ⊆ U)
    (hWR : rect 0 0 ⊆ W)
    (hend : ∀ t, |t| ≤ 1 → ∃ y, |y| < 1 ∧ β !₂[0, t] = D !₂[1, y])
    (hout : ∀ s t, 0 < s → s < 1 → |t| ≤ 1 → β !₂[s, t] ∉ D '' vertexSquare) :
    ∃ T σ : Plane → Plane, ∃ δ > 0, ContDiffOn ℝ ∞ T (openRect 0 0 δ) ∧
      ContDiffOn ℝ ∞ σ (openRect 0 0 δ) ∧
      (∀ p ∈ openRect 0 0 δ, T p ∈ U ∧ σ p ∈ W ∧ β (σ p) = D (T p) ∧ (|p 1| ≤ 1 → σ p = p) ∧
        0 < fderiv ℝ T p e₀ 0) ∧
      (∀ t, |t| < 1 + δ → T !₂[0, t] 0 = 1) ∧
      ∀ t, |t| ≤ 1 → |T !₂[0, t] 1| < 1 ∧ 0 < fderiv ℝ T !₂[0, t] e₁ 1 := by
  obtain ⟨hN, T, hT, hTN⟩ := exists_transition hU hW hD hβ
  obtain ⟨hN', T', hT', hTN'⟩ := exists_transition hW hU hβ hD
  set N := W ∩ β ⁻¹' (D '' U)
  set N' := U ∩ D ⁻¹' (β '' W)
  have hside {y : ℝ} (hy : |y| < 1) : (!₂[1, y] : Plane) ∈ U := hUQ fun i => by
    fin_cases i
    · simp
    · exact hy.le
  have hR (t : ℝ) (ht : |t| ≤ 1) : (!₂[0, t] : Plane) ∈ rect 0 0 := ⟨by simp, by simpa⟩
  have hR' {p : Plane} (hp : p ∈ rect 0 0) : p = !₂[0, p 1] := by
    ext i; fin_cases i
    exacts [le_antisymm hp.1.2 hp.1.1, rfl]
  have hRN : rect 0 0 ⊆ N := by
    intro p hp
    refine ⟨hWR hp, ?_⟩
    obtain ⟨y, hy, h⟩ := hend (p 1) hp.2
    rw [mem_preimage, hR' hp, h]
    exact mem_image_of_mem D (hside hy)
  -- the end of the band in the coordinates of the square
  have hT0 {t : ℝ} (ht : |t| ≤ 1) : T !₂[0, t] 0 = 1 ∧ |T !₂[0, t] 1| < 1 := by
    obtain ⟨y, hy, h⟩ := hend t ht
    obtain ⟨h1, h2, -⟩ := hTN _ (hRN (hR t ht))
    rw [hD.injOn h1 (hside hy) (h2.trans h)]
    exact ⟨rfl, hy⟩
  have hTd {p : Plane} (hp : p ∈ N) : DifferentiableAt ℝ T p :=
    (hT.contDiffAt (hN.mem_nhds hp)).differentiableAt (by simp)
  have hpos {t : ℝ} (ht : |t| ≤ 1) :
      0 < fderiv ℝ T !₂[0, t] e₀ 0 ∧ 0 < fderiv ℝ T !₂[0, t] e₁ 1 := by
    have hmem := hRN (hR t ht)
    have hflat : fderiv ℝ T !₂[0, t] e₁ 0 = 0 := by
      refine (uniqueDiffOn_Icc (show (-1 : ℝ) < 1 by norm_num) t (abs_le.1 ht)).eq_deriv _
        (hasDerivAt_comp_snd (hTd hmem) 0).hasDerivWithinAt
        ((hasDerivWithinAt_const t _ (1 : ℝ)).congr (fun s hs => ?_) ?_)
      · exact (hT0 (abs_le.2 hs)).1
      · exact (hT0 ht).1
    have hnonneg : 0 ≤ fderiv ℝ T !₂[0, t] e₀ 0 := by
      have h : Tendsto (slope (fun s : ℝ => T !₂[s, t] 0) 0) (𝓝[>] (0 : ℝ)) (𝓝 _) :=
        (hasDerivAt_iff_tendsto_slope.1 (hasDerivAt_comp_fst (hTd hmem) 0)).mono_left
          (nhdsWithin_mono _ fun s (hs : s ∈ Ioi 0) => (mem_Ioi.1 hs).ne')
      refine ge_of_tendsto h ?_
      have h0 := (hasDerivAt_comp_fst (hTd hmem) 0).continuousAt
      have h1 := (hasDerivAt_comp_fst (hTd hmem) 1).continuousAt
      have hN0 : ∀ᶠ s : ℝ in 𝓝 0, !₂[s, t] ∈ N :=
        (hasDerivAt_fst 0 t).continuousAt.preimage_mem_nhds (hN.mem_nhds hmem)
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hN0,
        mem_nhdsWithin_of_mem_nhds (h0.eventually (lt_mem_nhds
          (show (-1 : ℝ) < T !₂[0, t] 0 by rw [(hT0 ht).1]; norm_num))),
        mem_nhdsWithin_of_mem_nhds (h1.abs.eventually (gt_mem_nhds (hT0 ht).2)),
        mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with s hs hsN hs0 hs1 hs2
      have hs : (0 : ℝ) < s := hs
      rw [slope_def_field, (hT0 ht).1, sub_zero]
      refine div_nonneg (sub_nonneg.2 (le_of_not_gt fun hlt => hout s t hs hs2 ht ?_)) hs.le
      refine ⟨T !₂[s, t], fun i => ?_, (hTN _ hsN).2.1⟩
      fin_cases i
      exacts [abs_le.2 ⟨hs0.le, hlt.le⟩, hs1.le]
    have hdet := (hTN _ hmem).2.2
    rw [det_eq, hflat, zero_mul, sub_zero] at hdet
    exact (pos_and_pos_or_neg_and_neg_of_mul_pos hdet).resolve_right fun h => h.1.not_ge hnonneg
  -- the corrected change of coordinates
  set C : Plane → Plane := fun p => !₂[T p 0 - T !₂[0, p 1] 0 + 1, T p 1]
  set N₁ := N ∩ (fun p : Plane => (!₂[0, p 1] : Plane)) ⁻¹' N
  have hc : Continuous fun p : Plane => (!₂[0, p 1] : Plane) := by fun_prop
  have hN₁ : IsOpen N₁ := hN.inter (hN.preimage hc)
  have hcs : ContDiff ℝ ∞ fun p : Plane => (!₂[0, p 1] : Plane) :=
    contDiff_euclidean.2 (Fin.forall_fin_two.2 ⟨contDiff_const, by
      show ContDiff ℝ ∞ fun p : Plane => p 1
      fun_prop⟩)
  have hC : ContDiffOn ℝ ∞ C N₁ := by
    have h1 := contDiffOn_euclidean.1 (hT.mono inter_subset_left : ContDiffOn ℝ ∞ T N₁)
    have h2 := contDiffOn_euclidean.1 (hT.comp hcs.contDiffOn fun p (hp : p ∈ N₁) => hp.2)
    exact contDiffOn_euclidean.2 (Fin.forall_fin_two.2
      ⟨((h1 0).sub (h2 0)).add contDiffOn_const, h1 1⟩)
  have hCT {p : Plane} (hp : |p 1| ≤ 1) : C p = T p := by
    ext i; fin_cases i
    · simp [C, (hT0 hp).1]
    · rfl
  have hCd {p : Plane} (hp : p ∈ N₁) : DifferentiableAt ℝ C p :=
    (hC.contDiffAt (hN₁.mem_nhds hp)).differentiableAt (by simp)
  have hRN₁ : rect 0 0 ⊆ N₁ := fun p hp => ⟨hRN hp, by
    rw [mem_preimage, ← hR' hp]
    exact hRN hp⟩
  set N₂ := N₁ ∩ C ⁻¹' N'
  have hN₂ : IsOpen N₂ := hC.continuousOn.isOpen_inter_preimage hN₁ hN'
  have hRN₂ : rect 0 0 ⊆ N₂ := by
    intro p hp
    obtain ⟨h1, h2, -⟩ := hTN _ (hRN hp)
    refine ⟨hRN₁ hp, ?_⟩
    rw [mem_preimage, hCT hp.2]
    exact ⟨h1, by rw [mem_preimage, h2]; exact mem_image_of_mem β (hWR hp)⟩
  have hder {t : ℝ} (ht : |t| ≤ 1) :
      0 < fderiv ℝ C !₂[0, t] e₀ 0 ∧ 0 < fderiv ℝ C !₂[0, t] e₁ 1 := by
    have hmem := hRN₁ (hR t ht)
    have h0 := hasDerivAt_comp_fst (hCd hmem) 0
    have h1 := hasDerivAt_comp_snd (hCd hmem) 1
    have h0' := ((hasDerivAt_comp_fst (hTd hmem.1) 0).sub_const (T !₂[0, t] 0)).add_const 1
    rw [h0.unique h0', h1.unique (hasDerivAt_comp_snd (hTd hmem.1) 1)]
    exact hpos ht
  set N₃ := N₁ ∩ (fun p => fderiv ℝ C p e₀ 0) ⁻¹' Ioi 0
  have hN₃ : IsOpen N₃ := by
    have h := hC.continuousOn_fderiv_of_isOpen hN₁ (by simp)
    exact ContinuousOn.isOpen_inter_preimage (by fun_prop) hN₁ isOpen_Ioi
  have hRN₃ : rect 0 0 ⊆ N₃ := fun p hp => ⟨hRN₁ hp, by
    rw [hR' hp]
    exact (hder hp.2).1⟩
  obtain ⟨δ, hδ, hδ0⟩ := ((eventually_openRect_subset le_rfl ((hN₂.inter hN₃).mem_nhdsSet.2
    (subset_inter hRN₂ hRN₃))).and self_mem_nhdsWithin).exists
  refine ⟨C, T' ∘ C, δ, hδ0, hC.mono fun p hp => (hδ hp).1.1, hT'.comp (hC.mono fun p hp =>
    (hδ hp).1.1) fun p hp => (hδ hp).1.2, fun p hp => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨h1, h2⟩ := (hδ hp).1
    obtain ⟨h3, h4, -⟩ := hTN' _ h2
    refine ⟨h2.1, h3, h4, fun hp1 => hβ.injOn h3 h1.1.1 (h4.trans ?_), (hδ hp).2.2⟩
    rw [hCT hp1]
    exact (hTN _ h1.1).2.1
  · simp [C]
  · exact ⟨(hT0 ht).2, (hder ht).2⟩

/-- The half turn preserves the orientation. -/
theorem det_flip (b : Bool) (p : Plane) : 0 < (fderiv ℝ (flip b) p).det := by
  cases b
  · have h : HasFDerivAt (flip false) (ContinuousLinearMap.id ℝ Plane) p := hasFDerivAt_id p
    rw [h.fderiv, det_eq]
    simp
  · have h : HasFDerivAt (flip true) (-ContinuousLinearMap.id ℝ Plane) p :=
      (hasFDerivAt_id p).const_sub e₀
    rw [h.fderiv, det_eq]
    simp

/-- The half turn is injective. -/
theorem flip_injective (b : Bool) : Injective (flip b) := fun p q h => by
  rw [← flip_flip b p, h, flip_flip]

/-- The ends of the band are a segment and its image under the half turn. -/
theorem flip_mem_rect (b : Bool) {p : Plane} (hp : p ∈ rect 0 0) : flip b p ∈ rect 0 1 := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := hp
  cases b
  · exact ⟨⟨h1, h2.trans zero_le_one⟩, h3⟩
  · refine ⟨⟨?_, ?_⟩, ?_⟩
    · simp [flip]
      linarith
    · simpa [flip] using h1
    · simpa [flip] using h3

/-- **A band with straight ends.** Let both ends of the smooth band `β` lie inside the right sides
of smooth squares.  Then the band, changed outside its rectangle, is near each end a straight strip
of half width `m` in the middle of the side, up to a diffeomorphism of the plane at this side. -/
theorem exists_band {U W : Set Plane} (hU : IsOpen U) (hUQ : vertexSquare ⊆ U) (hW : IsOpen W)
    (hWR : rect 0 1 ⊆ W) {D : Bool → Plane → F} {β : Plane → F}
    (hD : ∀ b, IsPositivePatch o U (D b)) (hβ : IsPositivePatch o W β)
    (hend : ∀ b t, |t| ≤ 1 → ∃ y, |y| < 1 ∧ β (flip b !₂[0, t]) = D b !₂[1, y])
    (hout : ∀ b, ∀ p : Plane, p 0 ∈ Ioo 0 1 → |p 1| ≤ 1 → β p ∉ D b '' vertexSquare) {m ε : ℝ}
    (hm : 0 < m) (hm1 : m < 1) (hε : 0 < ε) :
    ∃ (β' : Plane → F) (Θ : Bool → ℝ → Plane → Plane), (∀ p ∈ rect 0 1, β' p = β p) ∧
      (∀ b, IsSupportedFamily (sector ε) (Θ b) ∧ ∀ p, Θ b 1 p 0 ≤ 1 ↔ p 0 ≤ 1) ∧
        ∀ᶠ η in 𝓝[>] (0 : ℝ), IsPositivePatch o (openRect 0 1 η) β' ∧
          ∀ b, ∀ p ∈ openRect 0 0 η, Θ b 1 !₂[1 + p 0, m * p 1] ∈ U ∧
            β' (flip b p) = D b (Θ b 1 !₂[1 + p 0, m * p 1]) := by
  have key (b : Bool) := exists_attached hU (hW.preimage (contDiff_flip b).continuous) (hD b)
    (patch_comp hβ hW (hW.preimage (contDiff_flip b).continuous) (contDiff_flip b).contDiffOn
      (fun p hp => hp) (flip_injective b).injOn fun p _ => det_flip b p) hUQ
    (fun p hp => hWR (flip_mem_rect b hp)) (hend b) fun s t h0 h1 ht => ?_
  · choose T σ δ hδ hT hσ hTσ hT0 hT1 using key
    choose Θ hΘ hΘside hΘT using fun b => exists_sideMap (hδ b) (hT b) (hT0 b)
      (fun t ht => (hT1 b t ht).1) (fun p hp => (hTσ b p hp).2.2.2.2) (fun t ht => (hT1 b t ht).2)
      hm hm1 hε
    obtain ⟨δ', hδ', hle⟩ : ∃ δ' > 0, ∀ b, δ' ≤ δ b :=
      ⟨min (δ false) (δ true), lt_min (hδ _) (hδ _),
        Bool.forall_bool.2 ⟨min_le_left _ _, min_le_right _ _⟩⟩
    have hsub (b : Bool) : openRect 0 0 δ' ⊆ openRect 0 0 (δ b) := fun p hp =>
      ⟨⟨by linarith [hp.1.1, hle b], by linarith [hp.1.2, hle b]⟩, by linarith [hp.2, hle b]⟩
    obtain ⟨τ, η, hη, hτ, hid, hτσ⟩ := exists_glued hδ' (fun b => (hσ b).mono (hsub b))
      fun b p hp hp1 => (hTσ b p (hsub b hp)).2.2.2.1 hp1
    have hR : rect 0 1 ⊆ openRect 0 1 η := fun p hp =>
      ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2]⟩
    have hev := eventually_positive (isOpen_openRect 0 1 η) hR hτ (fun p hp => hid p (hR hp) hp.2)
      hW hWR
    refine ⟨fun p => β (τ p), Θ, fun p hp => congrArg β (hid p (hR hp) hp.2),
      fun b => ⟨hΘ b, hΘside b⟩, ?_⟩
    · filter_upwards [hev, eventually_all.2 hΘT, Ioo_mem_nhdsGT (lt_min hδ' hη)] with κ h1 h2 h3
      have h4 : κ < δ' := h3.2.trans_le (min_le_left _ _)
      have h5 : κ < η := h3.2.trans_le (min_le_right _ _)
      refine ⟨patch_comp hβ hW (isOpen_openRect _ _ _) (hτ.mono h1.1) h1.2.1 h1.2.2.1 h1.2.2.2,
        fun b p hp => ?_⟩
      have hp' : p ∈ openRect 0 0 δ' :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2]⟩
      have hp'' : p ∈ openRect 0 0 η :=
        ⟨⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩, by linarith [hp.2]⟩
      obtain ⟨h6, -, h7, -⟩ := hTσ b p (hsub b hp')
      rw [h2 b p hp]
      exact ⟨h6, (congrArg β (hτσ b p hp'')).trans h7⟩
  · refine hout b _ ?_ ?_
    · cases b
      · exact ⟨h0, h1⟩
      · simp [flip, h0, h1]
    · cases b <;> simpa [flip]

end Published2.Links.BandGraph
