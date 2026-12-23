/-
Motions of tangles with disks that may turn the disks upside down.
-/
import Canon.Lemmas.Kirby.DiskValue.TurnedDisk
import Canon.Lemmas.Manifold.SupportedFamilyUnion

/-!
# The value of a tangle with disks under all motions

A diagram of strands with disks is carried to another one by a motion of the cube.  The motion may
turn some of the disks upside down.  With rings in place of the disks both diagrams have the same
value: a motion in the windows of these disks turns them first.

## Main results

* `Kirby.DiskValue.IsRinged.presentedVal_eq_of_motion`: the values.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB TangleB Manifold
open Kirby.KirbyTangleCat FurtherNotions FurtherNotions.KirbyPlug FurtherNotions.KirbyPlug.Enlargement
open FurtherNotions.CubeReplace FurtherNotions.KirbyValue
open scoped ContDiff Topology

universe w v u

noncomputable section

/-- A family supported in a set carries the set to itself. -/
theorem Manifold.IsSupportedFamily.image_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {O : Set E} {Θ : ℝ → E → E} (h : IsSupportedFamily O Θ) (t : ℝ) : Θ t '' O = O := by
  refine Subset.antisymm (image_subset_iff.2 (h.mapsTo t)) fun y hy => ?_
  obtain ⟨x, rfl⟩ := (h.bijective t).2 y
  exact ⟨x, (h.mem_iff t x).1 hy, rfl⟩

namespace Kirby.DiskValue

/-- A motion that carries the disk of a window to such a disk keeps its upper side or turns the disk
upside down. -/
theorem IsWindow.exists_sign {V : Type u} [Category.{v} V] {T T' : Figure V}
    {Δ O : Set (ℝ × ℝ × ℝ)} {Ω Ω' : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} {X X' : Boundary V}
    {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ} (hΩ : IsWindow T Δ Ω X) (hG : IsSupportedFamily O G)
    (hΩ' : IsWindow T' (G 1 '' Δ) Ω' X') :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ p ∈ Δ, 0 < σ * (fderiv ℝ (G 1) p (0, 0, 1)).2.2 := by
  obtain ⟨r, -, hΔ, -⟩ := id hΩ.disk
  have hne : ∀ p ∈ Δ, (fderiv ℝ (G 1) p (0, 0, 1)).2.2 ≠ 0 := fun p hp h => by
    obtain ⟨v, hv⟩ := (hG.bijective_fderiv 1 p).2 (0, 0, 1)
    have h1 := hΩ.height_fderiv hΩ' (hG.contDiff 1) hp v
    rw [hv, h, mul_zero] at h1
    exact one_ne_zero h1
  have hmem : ∀ x : ℝ × ℝ × ℝ, (x.1 - 1 / 2) ^ 2 + (x.2.1 - 1 / 2) ^ 2 ≤ r ^ 2 → x.2.2 = 1 / 2 →
      ∀ t ∈ Icc (0 : ℝ) 1, Ω (middle + t • (x - middle)) ∈ Δ := fun x hx hx2 t ht => by
    rw [hΔ]
    refine mem_image_of_mem Ω ⟨?_, by simp [middle, hx2]⟩
    have h1 : t ^ 2 ≤ 1 := pow_le_one₀ ht.1 ht.2
    simp only [middle, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, Prod.fst_sub,
      Prod.snd_sub, smul_eq_mul, add_sub_cancel_left]
    nlinarith [sq_nonneg (x.1 - 1 / 2), sq_nonneg (x.2.1 - 1 / 2)]
  refine ⟨(fderiv ℝ (G 1) (Ω middle) (0, 0, 1)).2.2, hne _ ?_, fun p hp => ?_⟩
  · simpa using hmem middle (by simp [middle, sq_nonneg]) rfl 0 ⟨le_rfl, zero_le_one⟩
  · rw [hΔ] at hp
    obtain ⟨x, ⟨hx, hx2⟩, rfl⟩ := hp
    by_contra hcon
    have hc : Continuous fun t : ℝ =>
        (fderiv ℝ (G 1) (Ω (middle + t • (x - middle))) (0, 0, 1)).2.2 :=
      height.continuous.comp ((((hG.contDiff 1).continuous_fderiv (by simp)).comp
        (hΩ.contDiff.continuous.comp (by fun_prop))).clm_apply continuous_const)
    have h0 : (0 : ℝ) ∈ uIcc ((fderiv ℝ (G 1) (Ω middle) (0, 0, 1)).2.2)
        ((fderiv ℝ (G 1) (Ω x) (0, 0, 1)).2.2) := by
      rw [mem_uIcc]
      exact (mul_nonpos_iff.1 (not_lt.1 hcon)).symm.imp id And.symm
    obtain ⟨t, ht, h⟩ := intermediate_value_uIcc (a := 0)
      (b := 1) hc.continuousOn (by simpa using h0)
    rw [uIcc_of_le zero_le_one] at ht
    exact hne _ (hmem x hx hx2 t ht) h

attribute [local instance] KirbyValue.rightRigidCategory strandPairing

variable {E : Enlargement.{w} kirbyRings} {A B Y : Boundary E.Obj}

/-- The disks of a ringed diagram have windows. -/
theorem IsRinged.exists_isWindow {D R : Diagram A B} {𝒟 : Set (Set (ℝ × ℝ × ℝ))}
    (h : IsRinged D R 𝒟) {Δ : Set (ℝ × ℝ × ℝ)} (hΔ : Δ ∈ 𝒟) :
    ∃ (Ω : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (X : Boundary E.Obj), IsWindow D.figure Δ Ω X := by
  obtain ⟨-, -, n, Δ', Ω, X, F, rfl, -, -, hF⟩ := h
  obtain ⟨i, rfl⟩ := hΔ
  exact ⟨_, _, (hF i).2.choose⟩

/-- **A disk is turned upside down or kept** together with the row of strands through it, and the
value of the ring in place of the disk stays the same. -/
theorem exists_turned_or_kept (hY : Y.IsCentred)
    (hc : ∀ p ∈ Y.pts, p.2.2.1 = (⟨strand⟩ : E.Obj)) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) (1 / 2))
    (hYr : ∀ p ∈ Y.pts, |p.1.2 - 1 / 2| < r) {σ : ℝ} (hσ : σ ≠ 0) :
    ∃ (M : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ) (S L : Diagram Y Y), IsSupportedFamily openCube M ∧
      S.figure = Y.cylinder.map (M 1) ∧ IsRinged S L {M 1 '' flatDisk (1 / 2) r} ∧
      L.presentedVal (E.isRibbon_twistIso isRibbon_twist) hY hY = E.rings.ring Y.evalObj ∧
      ∀ p ∈ flatDisk (1 / 2) r, 0 < σ * (fderiv ℝ (M 1) p (0, 0, 1)).2.2 := by
  obtain hσ | hσ := hσ.lt_or_gt
  · obtain ⟨M, S, L, hM, hS, hL, hLv, h⟩ := exists_turned_disk hY hc hr hYr
    exact ⟨M, S, L, hM, hS, hL, hLv, fun p hp => mul_pos_of_neg_of_neg hσ (h p hp)⟩
  · obtain ⟨L, hL, hLv⟩ := exists_ringed_row_above hY hc hr hYr (h := 1 / 2) ⟨le_rfl, by norm_num⟩
    refine ⟨_, _, L, .refl _, ?_, by rwa [image_id'], hLv, fun p _ => ?_⟩
    · rw [Boundary.figure_cylinderDiagram]
      exact (Figure.map_id _).symm
    · rw [fderiv_fun_id]
      simpa using hσ

/-- **The value of a ringed diagram does not change under motions** of the open cube. -/
theorem IsRinged.presentedVal_eq_of_motion (hA : A.IsCentred) (hB : B.IsCentred)
    {D R D' R' : Diagram A B} {𝒟 : Set (Set (ℝ × ℝ × ℝ))} {G : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    (h : IsRinged D R 𝒟) (h' : IsRinged D' R' ((G 1 '' ·) '' 𝒟)) (hG : IsSupportedFamily openCube G)
    (hD' : D'.figure = D.figure.map (G 1)) :
    R'.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB =
      R.presentedVal (E.isRibbon_twistIso isRibbon_twist) hA hB := by
  obtain ⟨h0, hc, n, Δ, Ω, X, F, rfl, hdisj, hout, hF⟩ := h
  choose hR hΩ hv using hF
  choose Ω' X' hΩ' using fun i => h'.exists_isWindow ⟨_, ⟨i, rfl⟩, rfl⟩
  choose σ hσ0 hσ using fun i => (hΩ i).exists_sign hG (hΩ' i)
  choose r hr hΔ hXr using fun i => (hΩ i).disk
  choose M S L hM hS hL hLv hMσ using fun i => exists_turned_or_kept (hΩ i).isCentred
    ((hΩ i).colour_eq hc) (hr i) (hXr i) (hσ0 i)
  have hΩd := fun i => (hΩ i).contDiff.differentiable (by simp)
  have hMd := fun i => ((hM i).contDiff 1).differentiable (by simp)
  -- the motion in the windows
  choose N hN hNΩ using fun i => (hM i).exists_conj isOpen_openCube' (hΩ i).contDiff.contDiffOn
    ((hΩ i).injOn.mono openCube_subset_Icc) fun x hx => by
      have h1 := injective_of_det3_pos _ ((hΩ i).det_pos x (openCube_subset_Icc hx))
      exact ⟨h1, (LinearMap.injective_iff_surjective (f := (fderiv ℝ (Ω i) x).toLinearMap)).1 h1⟩
  obtain ⟨P, hP, hPN⟩ := exists_supportedFamily_iUnion (O := fun i => Ω i '' openCube)
    (fun i j hij => (hdisj hij).mono (image_mono openCube_subset_Icc)
      (image_mono openCube_subset_Icc)) hN
  obtain ⟨C, hC, hCo, hCid⟩ := hP.2.2.2
  have hPΩ : ∀ i, ∀ x ∈ Icc (0 : ℝ × ℝ × ℝ) 1, ∀ᶠ y in 𝓝 x, P 1 (Ω i y) = Ω i (M i 1 y) := by
    intro i x hx
    by_cases hx' : x ∈ openCube
    · filter_upwards [isOpen_openCube'.mem_nhds hx'] with y hy
      rw [hPN i 1 _ (mem_image_of_mem _ hy), hNΩ i 1 y hy]
    · obtain ⟨K, hK, hKo, hid⟩ := (hM i).2.2.2
      have h1 : Ω i x ∉ C := fun h => by
        obtain ⟨j, y, hy, hyx⟩ := mem_iUnion.1 (hCo h)
        obtain rfl | hij := eq_or_ne j i
        · exact hx' ((hΩ j).injOn (openCube_subset_Icc hy) hx hyx ▸ hy)
        · exact disjoint_left.1 (hdisj hij) ⟨y, openCube_subset_Icc hy, hyx⟩ ⟨x, hx, rfl⟩
      filter_upwards [hK.isClosed.isOpen_compl.mem_nhds fun h => hx' (hKo h),
        (hΩ i).contDiff.continuous.continuousAt (hC.isClosed.isOpen_compl.mem_nhds h1)] with y hy
          hy'
      rw [hid 1 y hy, hCid 1 _ hy']
  have hsub : ⋃ i, Ω i '' openCube ⊆ ⋃ i, Ω i '' Icc 0 1 :=
    iUnion_mono fun i => image_mono openCube_subset_Icc
  have hPK := (hP.mono hsub).image_eq 1
  replace hP := hP.mono (O' := openCube) (iUnion_subset fun i => image_subset_iff.2 fun x hx =>
    (hΩ i).mem_openCube x (openCube_subset_Icc hx))
  have hPd := (hP.contDiff 1).differentiable (by simp)
  have hPi := (hP.bijective 1).1
  -- the diagram with disks that are turned where the motion turns them
  obtain ⟨D₁, hD₁0, hD₁c, hD₁⟩ := exists_moved h0 hc hP
  have hDΩ : ∀ i, MeetsIn D₁.figure (Ω i) (S i).figure := fun i => by
    have h1 := (hΩ i).meetsIn.map (hΩd i) hPd hPi
    rw [← hD₁, ← Boundary.figure_cylinderDiagram] at h1
    have h2 := h1.congr (Ψ := Ω i ∘ M i 1) (eventually_nhdsSet_iff_forall.2 (hPΩ i))
    rwa [MeetsIn, ← Figure.map_map (hMd i) (hΩd i), image_comp,
      ((hM i).mono openCube_subset_Icc).image_eq, Boundary.figure_cylinderDiagram, ← hS i] at h2
  obtain ⟨R₁, hR₁, hv₁⟩ := exists_replaced_all (E.isRibbon_twistIso isRibbon_twist)
    (fun i => (hΩ i).contDiff) (fun i => (hΩ i).injOn) (fun i => (hΩ i).mem_openCube)
    (fun i => (hΩ i).det_pos) hdisj hA hB (fun i => (hΩ i).isCentred) (fun i => (hΩ i).isCentred)
    R F L hR (fun i => upright_of_level (L i) (hΩd i) (hΩ i).level) fun i =>
      (hv i).trans (hLv i).symm
  obtain ⟨h2, h3⟩ := outside_and_meetsIn_of_figure_eq hdisj hR₁
  have hout' : outside (⋃ i, Ω i '' Icc 0 1) D₁.figure =
      outside (⋃ i, Ω i '' Icc 0 1) D.figure := by
    have h4 := outside_map (T := D.figure) hPi.injOn (subset_univ (⋃ i, Ω i '' Icc 0 1))
      ⟨fun _ _ => mem_univ _, fun _ _ _ => mem_univ _⟩
    rw [hPK, ← hD₁] at h4
    refine h4.trans ((Figure.map_congr (g := id) (fun z hz => ?_) fun w hw q => ?_).trans
      (Figure.map_id _))
    · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds fun h => hz.2 (hsub (hCo h))] with y hy
      exact hCid 1 y hy
    · exact hCid 1 _ fun h => disjoint_left.1 hw.2 ⟨q, rfl⟩ (hsub (hCo h))
  have hR₁' := isRinged_of_cubes hL hD₁0 hD₁c (fun i => (hΩ i).contDiff) (fun i => (hΩ i).injOn)
    (fun i => (hΩ i).mem_openCube) (fun i => (hΩ i).det_pos) (fun i => (hΩ i).level) hdisj hDΩ h3
    (h2.trans (hout.trans hout'.symm))
  have hΔP : ∀ i, Ω i '' (M i 1 '' flatDisk (1 / 2) (r i)) = P 1 '' Δ i := fun i => by
    rw [hΔ i, image_image, image_image]
    exact image_congr fun x hx =>
      (hPΩ i x (openCube_subset_Icc (mem_openCube_of_disk (hr i) hx.1 hx.2))).self_of_nhds.symm
  simp only [image_singleton, hΔP, iUnion_singleton_eq_range] at hR₁'
  -- the motion that is left
  obtain ⟨Q, hQ, hQP⟩ := hP.exists_inverse
  have e : (fun x => G 1 (Q 1 x)) ∘ P 1 = G 1 := funext fun x => congrArg (G 1) (hQP 1 x).1
  have hGQ := hG.comp hQ
  rw [← hv₁]
  refine hR₁'.presentedVal_eq hA hB (D' := D') ?_ hGQ ?_ ?_
  · convert h' using 1
    rw [← range_comp, ← range_comp]
    refine congrArg range (funext fun i => ?_)
    show (fun x => G 1 (Q 1 x)) '' (P 1 '' Δ i) = G 1 '' Δ i
    rw [← image_comp, e]
  · rw [hD₁, Figure.map_map hPd ((hGQ.contDiff 1).differentiable (by simp)), e, hD']
  · rintro _ ⟨i, rfl⟩ _ ⟨_, hp, rfl⟩
    obtain ⟨Ω₁, X₁, hΩ₁⟩ := hR₁'.exists_isWindow ⟨i, rfl⟩
    have h4 : IsWindow D'.figure ((fun x => G 1 (Q 1 x)) '' (P 1 '' Δ i)) (Ω' i) (X' i) := by
      rw [← image_comp, e]
      exact hΩ' i
    obtain ⟨x, hx, rfl⟩ := (hΔ i).le hp
    obtain ⟨l, r₀, hr₀, hl⟩ := (hΩ i).level
    have h5 := fderiv_height (f := P 1 ∘ Ω i) ((hPd.comp (hΩd i)) x) (hMd i x) (by
      filter_upwards [hPΩ i x (openCube_subset_Icc (mem_openCube_of_disk (hr i) hx.1 hx.2))]
        with y hy
      rw [Function.comp_apply, hy, hl]) (0, 0, 1)
    rw [fderiv_comp x (hPd _) (hΩd i x), ContinuousLinearMap.comp_apply,
      (hΩ i).height_fderiv hΩ₁ (hP.contDiff 1) hp, fderiv_height (f := Ω i) (g := id) (hΩd i x)
        differentiableAt_id (.of_forall fun p => hl p), fderiv_id] at h5
    have h6 := hσ i _ hp
    rw [← e, fderiv_comp _ ((hGQ.contDiff 1).differentiable (by simp) _) (hPd _),
      ContinuousLinearMap.comp_apply, hΩ₁.height_fderiv h4 (hGQ.contDiff 1) (mem_image_of_mem _ hp)]
      at h6
    have h7 : (fderiv ℝ (P 1) (Ω i x) (0, 0, 1)).2.2 = (fderiv ℝ (M i 1) x (0, 0, 1)).2.2 :=
      mul_left_cancel₀ hr₀.ne' (by simpa using h5)
    rw [h7, ← mul_assoc] at h6
    exact (mul_pos_iff_of_pos_left (hMσ i x hx)).1 h6

end Kirby.DiskValue

end
