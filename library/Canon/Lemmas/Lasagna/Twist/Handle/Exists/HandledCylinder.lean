/-
A handle on a straightened arc of a link.
-/
import Canon.Lemmas.Knot.Cobordism.CylinderChart
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.Lasagna.Twist.Handle.Exists.HandleModel
import Canon.Knot.Complement

/-!
# Cylinders with a handle

Let a diffeomorphism of space take the first axis, in the ball of radius `3`, onto the part of a
link `C` in the image of that ball, along a component.  Then the cylinder over `C` in which a disc
of the product of the arc and the times is replaced by the standard handle is a link cobordism.

## Main results

* `FoamCat.KirbyColour.exists_handledCylinder`: the cobordism.
* `FoamCat.KirbyColour.handleBall_inter_flat`: its ball meets the cylinder in a disc.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Knot

noncomputable section

namespace FoamCat.KirbyColour

/-- Space. -/
private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- A diffeomorphism of space with the times moved into `[1/4, 3/4]`. -/
def spaceTime (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) : E31 ≃ₘ⟮𝓘(ℝ, E31), 𝓘(ℝ, E31)⟯ E31 where
  toFun z := (h z.1, 1 / 2 + z.2 / 4)
  invFun q := (h.symm q.1, 4 * (q.2 - 1 / 2))
  left_inv z := Prod.ext (h.symm_apply_apply _)
    (show 4 * (1 / 2 + z.2 / 4 - 1 / 2) = z.2 by ring)
  right_inv q := Prod.ext (h.apply_symm_apply _)
    (show 1 / 2 + 4 * (q.2 - 1 / 2) / 4 = q.2 by ring)
  contMDiff_toFun := ((h.contMDiff.contDiff.comp contDiff_fst).prodMk
    (contDiff_const.add (contDiff_snd.div_const 4))).contMDiff
  contMDiff_invFun := ((h.symm.contMDiff.contDiff.comp contDiff_fst).prodMk
    (contDiff_const.mul (contDiff_snd.sub contDiff_const))).contMDiff

theorem spaceTime_apply (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (z : E31) :
    spaceTime h z = (h z.1, 1 / 2 + z.2 / 4) := rfl

/-- The coordinates of the model from those of the ball: the second one becomes the time, the
third one the second. -/
def ballTurn : E31 ≃ₘ⟮𝓘(ℝ, E31), 𝓘(ℝ, E31)⟯ E31 where
  toFun p := (!₂[p.1 0, p.1 2, p.2], p.1 1)
  invFun z := (!₂[z.1 0, z.2, z.1 1], z.1 2)
  left_inv p := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp
  right_inv z := by
    refine Prod.ext ?_ (by simp)
    ext i
    fin_cases i <;> simp
  contMDiff_toFun := (ContDiff.prodMk (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop) (by fun_prop)).contMDiff
  contMDiff_invFun := (ContDiff.prodMk (contDiff_euclidean.2 fun i => by
    fin_cases i <;> simp <;> fun_prop) (by fun_prop)).contMDiff

theorem ballTurn_apply (p : E31) : ballTurn p = (!₂[p.1 0, p.1 2, p.2], p.1 1) := rfl

theorem ballTurn_symm_apply (z : E31) :
    ballTurn.symm z = (!₂[z.1 0, z.2, z.1 1], z.1 2) := rfl

/-- The chart of the ball of the handle. -/
def handleBall (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) : E31 ≃ₘ⟮𝓘(ℝ, E31), 𝓘(ℝ, E31)⟯ E31 :=
  ballTurn.trans (spaceTime h)

theorem handleBall_apply (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (p : E31) :
    handleBall h p = (h !₂[p.1 0, p.1 2, p.2], 1 / 2 + p.1 1 / 4) := rfl

open HandledUnknot (modelBall distSq)
open HandleModel

/-- The ball in the coordinates of the model. -/
theorem mem_turnedBall_iff {z : E31} :
    z ∈ ballTurn '' modelBall ↔ modelRadiusSq z ≤ 1 ∧ |z.1 2| ≤ 1 := by
  constructor
  · rintro ⟨p, ⟨hp, hp'⟩, rfl⟩
    rw [← sq_le_one_iff₀ (norm_nonneg _), HandledUnknot.norm_sq_eq_distSq] at hp
    simp [modelRadiusSq, ballTurn_apply, distSq] at hp ⊢
    exact ⟨by linarith, hp'⟩
  · rintro ⟨hN, h2⟩
    refine ⟨ballTurn.symm z, ⟨?_, ?_⟩, ballTurn.apply_symm_apply z⟩
    · rw [← sq_le_one_iff₀ (norm_nonneg _), HandledUnknot.norm_sq_eq_distSq]
      simp [modelRadiusSq, distSq] at hN
      show distSq (_, _, _) ≤ 1
      simp [ballTurn_symm_apply, distSq]
      linarith
    · exact h2

/-- The standard handle in the coordinates of the model. -/
theorem image_ballTurn_standardHandle :
    ballTurn '' standardHandle = PlaneLevel.carrier modelFun ∩ ballTurn '' modelBall := by
  rw [standardHandle_eq]
  ext z
  constructor
  · rintro ⟨p, ⟨hn, ht, hq⟩, rfl⟩
    refine ⟨⟨by simp [ballTurn_apply, ht], ?_⟩, p, ⟨hn, by simp [ht]⟩, rfl⟩
    simp [modelFun, swapTime_apply, ballTurn_apply, hq]
  · rintro ⟨⟨h2, hq⟩, p, ⟨hn, -⟩, rfl⟩
    simp [modelFun, swapTime_apply, ballTurn_apply] at h2 hq
    exact ⟨p, ⟨hn, h2, hq⟩, rfl⟩

/-- The ball lies over the ball of radius `3` of space and between the times `-1` and `1`. -/
theorem turnedBall_bounds {z : E31} (hz : z ∈ ballTurn '' modelBall) :
    ‖z.1‖ < 3 ∧ |z.2| ≤ 1 := by
  obtain ⟨hN, h2⟩ := mem_turnedBall_iff.1 hz
  simp only [modelRadiusSq, distSq] at hN
  refine ⟨?_, ?_⟩
  · rw [← sq_lt_sq₀ (norm_nonneg _) (by norm_num), HandledUnknot.norm_sq_eq_distSq]
    simp only [distSq]
    nlinarith [sq_abs (z.1 2), abs_nonneg (z.1 2)]
  · rw [← sq_le_one_iff₀ (abs_nonneg _), sq_abs]
    nlinarith [sq_nonneg (z.1 0), sq_nonneg (z.1 1)]

/-- Outside the ball the model is the plane over the axis. -/
theorem carrier_iff_of_notMem {z : E31} (hz : z ∉ ballTurn '' modelBall) :
    z ∈ PlaneLevel.carrier modelFun ↔ z.1 1 = 0 ∧ z.1 2 = 0 := by
  by_cases h2 : z.1 2 = 0
  · refine carrier_iff_plane ?_
    have : 1 < modelRadiusSq z := not_le.1 fun h => hz (mem_turnedBall_iff.2 ⟨h, by simp [h2]⟩)
    linarith
  · exact iff_of_false (fun h => h2 h.1) fun h => h2 h.2

/-- The exterior product on two combinations of two vectors. -/
theorem wedge_smul_add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (c : (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)) (u w : E) (a b a' b' : ℝ) :
    wedge c (a • u + b • w) (a' • u + b' • w) = (a * b' - a' * b) * wedge c u w := by
  simp [wedge]
  ring

theorem fderiv_spaceTime (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) (z v : E31) :
    fderiv ℝ (spaceTime h) z v = (fderiv ℝ h z.1 v.1, v.2 / 4) := by
  have h1 : HasFDerivAt (fun w : E31 => h w.1)
      ((fderiv ℝ h z.1).comp (ContinuousLinearMap.fst ℝ E3 ℝ)) z :=
    (h.contMDiff.contDiff.differentiable (by simp) z.1).hasFDerivAt.comp z hasFDerivAt_fst
  have h2 : HasFDerivAt (fun w : E31 => 1 / 2 + w.2 / 4)
      ((4 : ℝ)⁻¹ • ContinuousLinearMap.snd ℝ E3 ℝ) z :=
    ((hasFDerivAt_snd.mul_const (4 : ℝ)⁻¹).const_add (1 / 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun w => by simp [div_eq_mul_inv])
  rw [show fderiv ℝ (spaceTime h) z = _ from (h1.prodMk h2).fderiv]
  simp [div_eq_inv_mul]

/-- The partial derivatives of a parametrization of the model lie, outside the ball, in the plane
over the axis. -/
theorem fderiv_chart_plane {V : Set (ℝ × ℝ)} {χ : ℝ × ℝ → E31}
    (hχ : IsPositiveChart (PlaneLevel.carrier modelFun) (PlaneLevel.coframe modelFun) V χ)
    (hW : IsClosed (ballTurn '' modelBall)) {q : ℝ × ℝ} (hq : q ∈ V)
    (hqW : χ q ∉ ballTurn '' modelBall) (v : ℝ × ℝ) :
    fderiv ℝ χ q v = (fderiv ℝ χ q v).1 0 • ((EuclideanSpace.single (0 : Fin 3) (1 : ℝ), 0) : E31) +
      (fderiv ℝ χ q v).2 • ((0, 1) : E31) := by
  have hcoord : ∀ j : Fin 3, j ≠ 0 → (fderiv ℝ χ q v).1 j = 0 := fun j hj => by
    let P : E31 →L[ℝ] ℝ := (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).comp
      (ContinuousLinearMap.fst ℝ E3 ℝ)
    have hev : (P ∘ χ) =ᶠ[𝓝 q] fun _ => (0 : ℝ) := by
      filter_upwards [(hχ.differentiableAt hq).continuousAt.preimage_mem_nhds
        (hW.isOpen_compl.mem_nhds hqW), hχ.isOpen.mem_nhds hq] with r hr hrV
      have := (carrier_iff_of_notMem hr).1 (hχ.mapsTo hrV)
      fin_cases j
      exacts [absurd rfl hj, this.1, this.2]
    have hd := hev.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_const_apply, fderiv_comp q P.differentiableAt (hχ.differentiableAt hq),
      P.fderiv] at hd
    simpa [P] using DFunLike.congr_fun hd v
  refine Prod.ext ?_ (by simp)
  ext j
  fin_cases j
  · simp
  · simpa using hcoord 1 (by decide)
  · simpa using hcoord 2 (by decide)

/-- **A handle on an arc.**  There is a cobordism from `C` to itself that is outside the ball the
cylinder and inside the standard handle. -/
theorem exists_handledCylinder {k : ℕ} (C : Knot.Link (𝓡 3) E3 k)
    (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3) {i : Fin k} {ε : ℝ} (hε : 0 < ε)
    (hC : ∀ x ∈ closedBall (0 : E3) 3, h x ∈ C.carrier ↔ x 1 = 0 ∧ x 2 = 0)
    (hline : ∀ x ∈ closedBall (0 : E3) 3, x 1 = 0 → x 2 = 0 → h x = C i (ε * x 0)) :
    ∃ S : Knot.LinkCobordism C C,
      S.carrier \ handleBall h '' modelBall =
          {q | q.1 ∈ C.carrier} \ handleBall h '' modelBall ∧
      S.carrier ∩ handleBall h '' modelBall = handleBall h '' standardHandle := by
  classical
  set ψ := spaceTime h with hψ
  have hψi : Function.Injective ψ := ψ.injective
  set W : Set E31 := ballTurn '' modelBall with hWdef
  set M : Set E31 := PlaneLevel.carrier modelFun with hMdef
  set F : Set E31 := {q | q.1 ∈ C.carrier} with hFdef
  have hφW : handleBall h '' modelBall = ψ '' W := by
    rw [hWdef, image_image]
    rfl
  have hφH : handleBall h '' standardHandle = ψ '' (M ∩ W) := by
    rw [hMdef, hWdef, ← image_ballTurn_standardHandle, image_image]
    rfl
  have hWc : IsCompact W := by
    refine IsCompact.image ?_ ballTurn.continuous
    have e : modelBall = closedBall (0 : E3) 1 ×ˢ Icc (-1 : ℝ) 1 := by
      ext q
      simp [modelBall, abs_le]
    rw [e]
    exact (isCompact_closedBall _ _).prod isCompact_Icc
  have hFc : IsClosed F := (C.isCompact_carrier.isClosed).preimage continuous_fst
  have hMc : IsClosed M :=
    (isClosed_eq (HandledUnknot.contDiff_coord 2).continuous continuous_const).inter
      (isClosed_eq (contDiff_modelFun.continuous.comp
        ((HandledUnknot.contDiff_coord 0).continuous.prodMk
          ((HandledUnknot.contDiff_coord 1).continuous.prodMk continuous_snd))) continuous_const)
  set U₁ : Set E31 := ψ '' (ball (0 : E3) 3 ×ˢ univ) with hU₁def
  have hU₁ : IsOpen U₁ := ψ.toHomeomorph.isOpenMap _ (isOpen_ball.prod isOpen_univ)
  have hU₂ : IsOpen (ψ '' W)ᶜ := (hWc.image ψ.continuous).isClosed.isOpen_compl
  set A : Set E31 := (F \ ψ '' W) ∪ ψ '' (M ∩ W) with hAdef
  have hA : ∀ z : E31, ‖z.1‖ < 3 → (ψ z ∈ A ↔ z ∈ M) := fun z hz => by
    have hinj : ∀ {s : Set E31}, ψ z ∈ ψ '' s ↔ z ∈ s := fun {s} => hψi.mem_set_image
    simp only [hAdef, mem_union, Set.mem_sdiff, hinj, mem_inter_iff]
    by_cases hw : z ∈ W
    · simp [hw]
    · simp only [hw, not_false_eq_true, and_true, and_false, or_false]
      rw [carrier_iff_of_notMem hw]
      exact hC z.1 (mem_closedBall_zero_iff.2 hz.le)
  have hA₁ : ψ '' M ∩ U₁ = A ∩ U₁ := by
    ext q
    simp only [mem_inter_iff, and_congr_left_iff]
    rintro ⟨z, hz, rfl⟩
    rw [hA z (mem_ball_zero_iff.1 hz.1), hψi.mem_set_image]
  have hA₂ : F ∩ (ψ '' W)ᶜ = A ∩ (ψ '' W)ᶜ := by
    ext q
    simp only [hAdef, mem_inter_iff, mem_union, Set.mem_sdiff, mem_compl_iff, and_congr_left_iff]
    exact fun hq => ⟨fun hf => .inl ⟨hf, hq⟩,
      fun hf => hf.elim (fun h' => h'.1) fun h' => absurd (image_mono inter_subset_right h') hq⟩
  obtain ⟨vel, hvel⟩ := C.exists_velocity_field
  let co : E31 → (E31 →L[ℝ] ℝ) × (E31 →L[ℝ] ℝ) := fun q =>
    if q ∈ ψ '' W then
      ((PlaneLevel.coframe modelFun (ψ.symm q)).1.comp (fderiv ℝ ψ.symm q),
        (PlaneLevel.coframe modelFun (ψ.symm q)).2.comp (fderiv ℝ ψ.symm q))
    else collarCoframe (vel q.1)
  have hco₁ : ∀ q ∈ ψ '' W, co q = ((PlaneLevel.coframe modelFun (ψ.symm q)).1.comp
      (fderiv ℝ ψ.symm q), (PlaneLevel.coframe modelFun (ψ.symm q)).2.comp (fderiv ℝ ψ.symm q)) :=
    fun q hq => if_pos hq
  have hco₂ : ∀ q ∉ ψ '' W, co q = collarCoframe (vel q.1) := fun q hq => if_neg hq
  have hinv : ∀ z v, fderiv ℝ ψ.symm (ψ z) (fderiv ℝ ψ z v) = v := fun z v => by
    have hc := fderiv_comp z (ψ.symm.contMDiff.contDiff.differentiable (by simp) (ψ z))
      (ψ.contMDiff.contDiff.differentiable (by simp) z)
    rw [show (ψ.symm ∘ ψ : E31 → E31) = id from funext ψ.symm_apply_apply, fderiv_id] at hc
    exact (DFunLike.congr_fun hc v).symm
  have hcollar : ∀ j s, 0 < wedge (collarCoframe (deriv (C j) s)) (deriv (C j) s, 0) (0, 1) :=
    fun j s => by
      simp [wedge, collarCoframe, C.deriv_ne_zero j s]
  have hchart : ∀ p ∈ A, ∃ V χ, IsPositiveChart A co V χ ∧ p ∈ χ '' V := by
    intro p hp
    by_cases hpW : p ∈ ψ '' W
    · obtain ⟨z, hzW, rfl⟩ := hpW
      have hz3 := (turnedBall_bounds hzW).1
      obtain ⟨V, χ, hχ, r, hr, hrz⟩ := exists_model_chart ((hA z hz3).1 hp)
      set V' := V ∩ χ ⁻¹' (ball (0 : E3) 3 ×ˢ univ) with hV'
      have hV'o : IsOpen V' := hχ.contDiffOn.continuousOn.isOpen_inter_preimage hχ.isOpen
        (isOpen_ball.prod isOpen_univ)
      have hχ' := hχ.mono (V₁ := V') inter_subset_left hV'o
      have hT : IsPositiveChart (ψ '' M) co V' (ψ ∘ χ) := by
        refine hχ'.comp_homeomorph ψ.toHomeomorph ψ.contMDiff.contDiff fun q hq => ?_
        show 0 < wedge (co (ψ (χ q))) (fderiv ℝ ψ (χ q) _) (fderiv ℝ ψ (χ q) _)
        by_cases hqW : χ q ∈ W
        · rw [hco₁ _ (mem_image_of_mem ψ hqW), ψ.symm_apply_apply]
          simpa [wedge, hinv] using hχ'.wedge_pos hq
        · rw [hco₂ _ (mt hψi.mem_set_image.1 hqW)]
          have hplane := (carrier_iff_of_notMem hqW).1 (hχ'.mapsTo hq)
          have hx3 : ‖(χ q).1‖ < 3 := mem_ball_zero_iff.1 hq.2.1
          have hN : 6 / 25 < modelRadiusSq (χ q) := by
            have : 1 < modelRadiusSq (χ q) := not_le.1 fun h' =>
              hqW (mem_turnedBall_iff.2 ⟨h', by simp [hplane.2]⟩)
            linarith
          have hm := hχ'.wedge_pos hq
          rw [fderiv_chart_plane hχ' hWc.isClosed hq hqW,
            fderiv_chart_plane hχ' hWc.isClosed hq hqW (v := (0, 1)), wedge_smul_add] at hm
          rw [fderiv_chart_plane hχ' hWc.isClosed hq hqW,
            fderiv_chart_plane hχ' hWc.isClosed hq hqW (v := (0, 1)), map_add, map_add, map_smul,
            map_smul, map_smul, map_smul, wedge_smul_add]
          refine mul_pos ((pos_iff_pos_of_mul_pos hm).2
            (wedge_coframe_plane_pos hN hplane.1 hplane.2)) ?_
          have hx : h (χ q).1 = C i (ε * (χ q).1 0) :=
            hline _ (mem_closedBall_zero_iff.2 hx3.le) hplane.1 hplane.2
          have hd : fderiv ℝ h (χ q).1 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) =
              ε • deriv (C i) (ε * (χ q).1 0) := by
            have hl : HasDerivAt (fun s : ℝ => (χ q).1 + s • EuclideanSpace.single (0 : Fin 3) 1)
                (EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) 0 := by
              simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
                (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).const_add (χ q).1
            have h1 := HasFDerivAt.comp_hasDerivAt
              (f := fun s : ℝ => (χ q).1 + s • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) (0 : ℝ)
              (by simpa using (h.contMDiff.contDiff.differentiable (by simp) (χ q).1).hasFDerivAt)
              hl
            have h2 : HasDerivAt (fun s : ℝ => C i (ε * ((χ q).1 0 + s)))
                (ε • deriv (C i) (ε * (χ q).1 0)) 0 :=
              HasDerivAt.scomp (g₁ := C i) (h := fun s : ℝ => ε * ((χ q).1 0 + s)) 0
                (by simpa using ((C.contDiff i).differentiable (by simp) _).hasDerivAt)
                (by simpa using ((hasDerivAt_id (0 : ℝ)).const_add ((χ q).1 0)).const_mul ε)
            refine h1.unique (h2.congr_of_eventuallyEq ?_)
            filter_upwards [hl.continuousAt.preimage_mem_nhds (isOpen_ball.mem_nhds
              (mem_ball_zero_iff.2 (by simpa using hx3)))] with s hs
            rw [Function.comp_apply, hline _ (ball_subset_closedBall hs)
              (by simp [hplane.1]) (by simp [hplane.2])]
            simp
          rw [hψ, fderiv_spaceTime, fderiv_spaceTime, spaceTime_apply, hx, hvel]
          simp [wedge, collarCoframe, hd]
          have := C.deriv_ne_zero i (ε * (χ q).1 0)
          positivity
      refine ⟨V', ψ ∘ χ, hT.of_inter_eq hU₁ hA₁ (fun q hq => mem_image_of_mem ψ hq.2)
        (fun _ _ => rfl), r, ⟨hr, ?_⟩, congrArg ψ hrz⟩
      rw [mem_preimage, hrz]
      exact ⟨mem_ball_zero_iff.2 hz3, mem_univ _⟩
    · have hpF : p ∈ F := (hA₂.ge ⟨hp, hpW⟩).1
      obtain ⟨j, s, hs⟩ := mem_iUnion.1 hpF
      have hcyl := Knot.isPositiveChart_cylinderMap C (fun q => collarCoframe (vel q.1)) j
        isOpen_univ s le_rfl fun τ _ u => by
          show 0 < wedge (collarCoframe (vel (C j u))) _ _
          rw [hvel]; exact hcollar j u
      set V := (Ioo (s - Real.pi) (s + Real.pi) ×ˢ (univ : Set ℝ)) ∩
        (fun q : ℝ × ℝ => (C j q.1, q.2)) ⁻¹' (ψ '' W)ᶜ
      have hVo : IsOpen V := hcyl.contDiffOn.continuousOn.isOpen_inter_preimage hcyl.isOpen hU₂
      refine ⟨V, _, (hcyl.mono (V₁ := V) inter_subset_left hVo).of_inter_eq hU₂ hA₂
        (fun q hq => hq.2) (fun q hq => hco₂ _ hq.2), (s, p.2), ⟨⟨?_, mem_univ _⟩, ?_⟩, ?_⟩
      · constructor <;> linarith [Real.pi_pos]
      · show (C j s, p.2) ∈ (ψ '' W)ᶜ
        rw [hs]
        exact hpW
      · exact Prod.ext hs rfl
  have htime : ∀ {x : E3} {t : ℝ}, (x, t) ∈ ψ '' W → 1 / 4 ≤ t ∧ t ≤ 3 / 4 := by
    rintro x t ⟨z, hz, he⟩
    obtain ⟨h1, h2⟩ := abs_le.1 (turnedBall_bounds hz).2
    rw [← show (ψ z).2 = t from congrArg Prod.snd he]
    show 1 / 4 ≤ 1 / 2 + z.2 / 4 ∧ 1 / 2 + z.2 / 4 ≤ 3 / 4
    constructor <;> linarith
  have hAc : IsClosed A := by
    rw [← isOpen_compl_iff]
    convert (hU₂.inter hFc.isOpen_compl).union (hU₁.inter
      ((ψ.toHomeomorph.isClosedMap M hMc).isOpen_compl)) using 1
    ext q
    constructor
    · intro hq
      by_cases hqW : q ∈ ψ '' W
      · have hq₁ : q ∈ U₁ := by
          obtain ⟨z, hz, rfl⟩ := hqW
          exact mem_image_of_mem ψ ⟨mem_ball_zero_iff.2 (turnedBall_bounds hz).1, mem_univ _⟩
        exact .inr ⟨hq₁, fun hm => hq (hA₁.le ⟨hm, hq₁⟩).1⟩
      · exact .inl ⟨hqW, fun hf => hq (hA₂.le ⟨hf, hqW⟩).1⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) hq
      · exact h2 (hA₂.ge ⟨hq, h1⟩).1
      · exact h2 (hA₁.ge ⟨hq, h1⟩).1
  refine ⟨{
    carrier := A
    coframe := co
    exists_chart' := hchart
    isCompact' := ?_
    bottom' := ⟨1 / 4, by norm_num, fun t ht => ?_⟩
    top' := ⟨1 / 4, by norm_num, fun t ht => ?_⟩ }, ?_, ?_⟩
  · refine ((C.isCompact_carrier.prod (isCompact_Icc (a := (0 : ℝ)) (b := 1))).union
      (hWc.image ψ.continuous)).of_isClosed_subset ?_ ?_
    · exact hAc.inter ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le continuous_snd continuous_const))
    · rintro q ⟨hq | hq, ht⟩
      exacts [.inl ⟨hq.1, ht⟩, .inr (image_mono inter_subset_right hq)]
  · have hn : ∀ x : E3, (x, t) ∉ ψ '' W := fun x hm => by linarith [(htime hm).1]
    exact ⟨fun x => ⟨fun hm => (hA₂.ge ⟨hm, hn x⟩).1, fun hm => (hA₂.le ⟨hm, hn x⟩).1⟩,
      fun j s => (hco₂ _ (hn _)).trans (congrArg collarCoframe (hvel j s))⟩
  · have hn : ∀ x : E3, (x, t) ∉ ψ '' W := fun x hm => by linarith [(htime hm).2]
    exact ⟨fun x => ⟨fun hm => (hA₂.ge ⟨hm, hn x⟩).1, fun hm => (hA₂.le ⟨hm, hn x⟩).1⟩,
      fun j s => (hco₂ _ (hn _)).trans (congrArg collarCoframe (hvel j s))⟩
  · rw [hφW]
    ext q
    exact ⟨fun hq => ⟨(hA₂.ge hq).1, hq.2⟩, fun hq => ⟨(hA₂.le hq).1, hq.2⟩⟩
  · rw [hφW, hφH]
    show ((F \ ψ '' W) ∪ ψ '' (M ∩ W)) ∩ ψ '' W = _
    rw [union_inter_distrib_right, sdiff_inter_self, empty_union,
      inter_eq_left.2 (image_mono inter_subset_right)]

/-- **The ball meets the cylinder in a disc**, whose space coordinates run through the arc, and
lies between the times `0` and `1`. -/
theorem handleBall_inter_flat {k : ℕ} (C : Knot.Link (𝓡 3) E3 k)
    (h : E3 ≃ₘ⟮𝓘(ℝ, E3), 𝓘(ℝ, E3)⟯ E3)
    (hC : ∀ x ∈ closedBall (0 : E3) 3, h x ∈ C.carrier ↔ x 1 = 0 ∧ x 2 = 0) :
    (∀ p ∈ modelBall, 0 < (handleBall h p).2 ∧ (handleBall h p).2 < 1) ∧
    handleBall h '' modelBall ∩ {q | q.1 ∈ C.carrier} =
      handleBall h '' {p : E31 | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0} ∧
    ∀ p ∈ {p : E31 | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0}, ∃ x ∈ closedBall (0 : E3) 3,
      x 1 = 0 ∧ x 2 = 0 ∧ (handleBall h p).1 = h x := by
  have hb : ∀ p ∈ modelBall, (!₂[p.1 0, p.1 2, p.2] : E3) ∈ closedBall (0 : E3) 3 := fun p hp =>
    mem_closedBall_zero_iff.2 (turnedBall_bounds (mem_image_of_mem ballTurn hp)).1.le
  have hd : ∀ p ∈ {p : E31 | ‖p.1‖ ≤ 1 ∧ p.1 2 = 0 ∧ p.2 = 0}, p ∈ modelBall := fun p hp =>
    ⟨hp.1, by simp [hp.2.2]⟩
  refine ⟨fun p hp => ?_, ?_, fun p hp => ⟨_, hb p (hd p hp), by simp [hp.2.1],
    by simp [hp.2.2], rfl⟩⟩
  · have := abs_le.1 ((PiLp.norm_apply_le p.1 1).trans hp.1)
    rw [handleBall_apply]
    constructor <;> linarith [this.1, this.2]
  · ext q
    constructor
    · rintro ⟨⟨p, hp, rfl⟩, hq⟩
      have := (hC _ (hb p hp)).1 hq
      exact ⟨p, ⟨hp.1, by simpa using this.1, by simpa using this.2⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hd p hp, rfl⟩,
        (hC _ (hb p (hd p hp))).2 ⟨by simp [hp.2.1], by simp [hp.2.2]⟩⟩

end FoamCat.KirbyColour

end
