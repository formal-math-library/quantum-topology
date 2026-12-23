/-
Existence of sheet charts.
-/
import Canon.Lemmas.Lasagna.DotSlide.Chart
import Canon.Lemmas.Manifold.AdaptedChart
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Sheet charts exist

At an interior point of a framed surface of `ℝ⁴` the coordinates are a chart of the surface, the
multiple of the framing and the multiple of one further vector.

## Main results

* `Lasagna.DotSlide.exists_sheetChart`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module Metric

noncomputable section

namespace Lasagna.DotSlide

/-- The coordinate plane. -/
private abbrev Plane : Type := EuclideanSpace ℝ (Fin 2)

/-- The first two coordinates, the second times `ε`. -/
private def toPlane (ε : ℝ) : Space →L[ℝ] Plane :=
  (EuclideanSpace.proj (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (ε • EuclideanSpace.proj (1 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

private theorem toPlane_zero_one (ε : ℝ) (x : Space) :
    toPlane ε x 0 = x 0 ∧ toPlane ε x 1 = ε * x 1 := by
  simp [toPlane]

/-- A point of the plane, with the second coordinate times `ε`, as a point of the space. -/
private def ofPlane (ε : ℝ) (u : Plane) : Space := !₂[u 0, ε * u 1, 0, 0]

private theorem ofPlane_mem (ε : ℝ) (u : Plane) : ofPlane ε u ∈ flatPlane := by
  simp [mem_flatPlane, ofPlane]

private theorem toPlane_ofPlane {ε : ℝ} (hε : ε * ε = 1) (u : Plane) :
    toPlane ε (ofPlane ε u) = u := by
  ext i
  fin_cases i <;> simp [toPlane, ofPlane, ← mul_assoc, hε]

/-- The sign change of the last coordinate has determinant `-1`. -/
private theorem det_flipLast :
    LinearMap.det ((ContinuousLinearMap.id ℝ Space -
      (2 : ℝ) • (EuclideanSpace.proj (3 : Fin 4)).smulRight
        (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)) : Space →L[ℝ] Space) : Space →ₗ[ℝ] Space) =
      -1 := by
  set R : Space →L[ℝ] Space := ContinuousLinearMap.id ℝ Space -
    (2 : ℝ) • (EuclideanSpace.proj (3 : Fin 4)).smulRight
      (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
  set b := (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
  have hM : LinearMap.toMatrix b b (R : Space →ₗ[ℝ] Space) =
      Matrix.diagonal ![1, 1, 1, -1] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [LinearMap.toMatrix_apply, b, R]; norm_num
  rw [← LinearMap.det_toMatrix b, hM, Matrix.det_diagonal]
  simp [Fin.prod_univ_four]

/-- The linear coordinates at a point: positive for one choice of the last vector. -/
private theorem exists_lastVector {ε : ℝ} (hε0 : ε ≠ 0) {A : Plane →L[ℝ] Space} {nv : Space}
    (hHinj : Function.Injective A) (hn0 : nv ∉ range A) :
    ∃ w : Space, Function.Injective (A.comp (toPlane ε) +
        (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight nv +
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight w) ∧
      0 < (A.comp (toPlane ε) + (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).smulRight nv +
        (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).smulRight w).det := by
  -- the further vector
  set P₂ := toPlane ε
  let L₀ : Space → Space →L[ℝ] Space := fun w => (A).comp P₂ +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight (nv) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight w
  obtain ⟨w₀, -, hw₀⟩ := SetLike.exists_of_lt (lt_top_iff_ne_top.2
    (show LinearMap.range (A : Plane →ₗ[ℝ] Space) ⊔ Submodule.span ℝ {nv} ≠ ⊤ from by
      intro h
      have h1 := Submodule.finrank_add_le_finrank_add_finrank
        (LinearMap.range (A : Plane →ₗ[ℝ] Space)) (Submodule.span ℝ {nv})
      have h2 := LinearMap.finrank_range_le (A : Plane →ₗ[ℝ] Space)
      have h3 := finrank_span_le_card (R := ℝ) ({nv} : Set Space)
      rw [h, finrank_top, finrank_euclideanSpace_fin] at h1
      simp only [finrank_euclideanSpace_fin, Set.toFinset_singleton, Finset.card_singleton] at h2 h3
      omega))
  have hP₂0 : ∀ v : Space, v 2 = 0 → v 3 = 0 → P₂ v = 0 → v = 0 := by
    intro v v2 v3 h
    have h0 := congrArg (fun z : Plane => z 0) h
    have h1 := congrArg (fun z : Plane => z 1) h
    simp [P₂, toPlane, hε0] at h0 h1
    ext i
    fin_cases i <;> simp [h0, h1, v2, v3]
  have hinjL : ∀ w, (w = w₀ ∨ w = -w₀) → Function.Injective (L₀ w) := by
    intro w hw
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    simp only [L₀, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.smulRight_apply,
      PiLp.proj_apply] at hv
    set K := LinearMap.range (A : Plane →ₗ[ℝ] Space) ⊔ Submodule.span ℝ {nv}
    have hA : A (P₂ v) ∈ K := Submodule.mem_sup_left (LinearMap.mem_range_self _ _)
    have hN : v 2 • nv ∈ K :=
      Submodule.mem_sup_right (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
    have h3 : v 3 = 0 := by
      by_contra h3
      refine hw₀ ?_
      have hmem : v 3 • w ∈ K := by
        rw [eq_neg_of_add_eq_zero_right hv]
        exact K.neg_mem (K.add_mem hA hN)
      have := (K.smul_mem_iff h3).1 hmem
      rcases hw with rfl | rfl
      · exact this
      · simpa using K.neg_mem this
    rw [h3, zero_smul, add_zero] at hv
    have h2 : v 2 = 0 := by
      by_contra h2
      refine hn0 ⟨-(v 2)⁻¹ • P₂ v, ?_⟩
      rw [map_smul, eq_neg_of_add_eq_zero_left hv, smul_neg, neg_smul, neg_neg,
        inv_smul_smul₀ h2]
    rw [h2, zero_smul, add_zero] at hv
    exact hP₂0 v h2 h3 (hHinj (by rw [hv, map_zero]))
  show ∃ w, Function.Injective (L₀ w) ∧ 0 < (L₀ w).det
  have hne : ∀ w, Function.Injective (L₀ w) → (L₀ w).det ≠ 0 := fun w hw h0 =>
    (LinearEquiv.isUnit_det' (LinearEquiv.ofBijective (L₀ w : Space →ₗ[ℝ] Space)
      ⟨hw, LinearMap.injective_iff_surjective.1 hw⟩)).ne_zero h0
  rcases (hne w₀ (hinjL w₀ (Or.inl rfl))).lt_or_gt with h | h
  · refine ⟨-w₀, hinjL _ (Or.inr rfl), ?_⟩
    have e : L₀ (-w₀) = (L₀ w₀).comp (ContinuousLinearMap.id ℝ Space -
        (2 : ℝ) • (EuclideanSpace.proj (3 : Fin 4)).smulRight
          (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))) := by
      refine ContinuousLinearMap.ext fun v => ?_
      simp [L₀, P₂, toPlane]
      module
    show 0 < LinearMap.det (L₀ (-w₀) : Space →ₗ[ℝ] Space)
    rw [e, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_flipLast, mul_neg_one]
    exact neg_pos.2 h
  · exact ⟨w₀, hinjL _ (Or.inl rfl), h⟩

/-- The plane, a multiple of the field and a multiple of a further vector as positive
coordinates near a point of the plane. -/
private theorem exists_graphMap {ε : ℝ} (hε0 : ε ≠ 0) {U : Set Plane} (hUo : IsOpen U)
    {H n : Plane → Space} {a : Plane} (haU : a ∈ U) (hH : ContDiffOn ℝ ∞ H U)
    (hn : ContDiffOn ℝ ∞ n U) (hHinj : Function.Injective (fderiv ℝ H a))
    (hn0 : n a ∉ range (fderiv ℝ H a)) :
    ∃ (F : Space → Space) (W : Set Space), IsOpen W ∧ (0 : Space) ∈ W ∧ ContDiffOn ℝ ∞ F W ∧
      InjOn F W ∧ (∀ x ∈ W, 0 < (fderiv ℝ F x).det ∧ a + toPlane ε x ∈ U) ∧
      ∀ x ∈ W, x ∈ flatPlane → F x = H (a + toPlane ε x) ∧
        fderiv ℝ F x planeNormal = n (a + toPlane ε x) ∧
        ∀ v ∈ flatPlane, fderiv ℝ F x v = fderiv ℝ H (a + toPlane ε x) (toPlane ε v) := by
  have hHd : ∀ u ∈ U, HasFDerivAt H (fderiv ℝ H u) u := fun u hu =>
    ((hH.contDiffAt (hUo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hnd : ∀ u ∈ U, HasFDerivAt n (fderiv ℝ n u) u := fun u hu =>
    ((hn.contDiffAt (hUo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  obtain ⟨w, hw, hdetw⟩ := exists_lastVector hε0 hHinj hn0
  set P₂ := toPlane ε
  set L₁ : Space →L[ℝ] Space := (fderiv ℝ H a).comp P₂ +
    (EuclideanSpace.proj (2 : Fin 4)).smulRight (n a) +
    (EuclideanSpace.proj (3 : Fin 4)).smulRight w
  -- the map
  set p : Space → Plane := fun x => a + P₂ x
  set F : Space → Space := fun x => H (p x) + x 2 • n (p x) + x 3 • w
  set V : Set Space := p ⁻¹' U
  have hpd : ∀ x, HasFDerivAt p P₂ x := fun x => P₂.hasFDerivAt.const_add a
  have hV : IsOpen V := hUo.preimage (P₂.continuous.const_add a)
  have h0V : (0 : Space) ∈ V := by simpa [V, p] using haU
  have hF : ContDiffOn ℝ ∞ F V := by
    have hp : ContDiff ℝ ∞ p := (contDiff_const (c := a)).add (P₂.contDiff (n := ∞))
    have h1 : ContDiffOn ℝ ∞ (fun x => H (p x)) V := hH.comp hp.contDiffOn fun x hx => hx
    have h2 : ContDiffOn ℝ ∞ (fun x => n (p x)) V := hn.comp hp.contDiffOn fun x hx => hx
    have h3 : ContDiffOn ℝ ∞ (fun x : Space => x 2) V :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.contDiffOn
    have h4 : ContDiffOn ℝ ∞ (fun x : Space => x 3) V :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.contDiffOn
    exact (h1.add (h3.smul h2)).add (h4.smul contDiffOn_const)
  have hFd : ∀ x ∈ V, ∃ D : Space →L[ℝ] Space, HasFDerivAt F D x ∧ ∀ v, D v =
      fderiv ℝ H (p x) (P₂ v) + (x 2 • fderiv ℝ n (p x) (P₂ v) + v 2 • n (p x)) + v 3 • w := by
    intro x hx
    have h1 : HasFDerivAt (fun y => H (p y)) ((fderiv ℝ H (p x)).comp P₂) x :=
      (hHd _ hx).comp x (hpd x)
    have h2 : HasFDerivAt (fun y => n (p y)) ((fderiv ℝ n (p x)).comp P₂) x :=
      (hnd _ hx).comp x (hpd x)
    have h3 : HasFDerivAt (fun y : Space => y 2) (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt
    have h4 : HasFDerivAt (fun y : Space => y 3) (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt
    exact ⟨_, (h1.add (h3.smul h2)).add (h4.smul_const w), fun v => by simp⟩
  have hFP : ∀ x ∈ V, x ∈ flatPlane → ∀ v, fderiv ℝ F x v =
      fderiv ℝ H (p x) (P₂ v) + v 2 • n (p x) + v 3 • w := by
    intro x hx hxP v
    obtain ⟨D, hD, hDv⟩ := hFd x hx
    rw [hD.fderiv, hDv, hxP.1]
    simp
  have hF0 : fderiv ℝ F 0 = L₁ := ContinuousLinearMap.ext fun v => by
    rw [hFP 0 h0V flatPlane.zero_mem]
    simp [L₁, p]
  obtain ⟨Γ, h0Γ, hΓV, hΓF, -, -⟩ := Manifold.exists_openPartialHomeomorph_contDiffOn hV h0V hF
    (A := (LinearEquiv.ofBijective (L₁ : Space →ₗ[ℝ] Space)
      ⟨hw, LinearMap.injective_iff_surjective.1 hw⟩).toContinuousLinearEquiv) (by
        obtain ⟨D, hD, -⟩ := hFd 0 h0V
        have := hD.differentiableAt.hasFDerivAt
        rwa [hF0] at this)
  refine ⟨F, Γ.source ∩ (V ∩ (fun x => (fderiv ℝ F x).det) ⁻¹' Ioi 0),
    Γ.open_source.inter ((ContinuousLinearMap.continuous_det.comp_continuousOn
      (hF.continuousOn_fderiv_of_isOpen hV (by simp))).isOpen_inter_preimage hV isOpen_Ioi),
    ⟨h0Γ, h0V, by rw [mem_preimage, hF0]; exact hdetw⟩, hF.mono fun x hx => hx.2.1,
    fun x hx x' hx' h => Γ.injOn hx.1 hx'.1 (by rw [hΓF, hΓF]; exact h),
    fun x hx => ⟨hx.2.2, hx.2.1⟩, fun x hx hxP => ⟨?_, ?_, fun v hv => ?_⟩⟩
  · show H (p x) + x 2 • n (p x) + x 3 • w = H (p x)
    simp [hxP.1, hxP.2]
  · rw [hFP x hx.2.1 hxP]
    simp [planeNormal, P₂, toPlane, p]
  · rw [hFP x hx.2.1 hxP]
    simp [hv.1, hv.2, P₂, p]

/-- **Sheet charts exist** at the interior points of a surface, with the framing as the image
of `e₂`. -/
theorem exists_sheetChart (S : SurfaceInSpace) {O : Set Space} (hO : IsOpen O) {y : Space}
    (hyS : y ∈ S.carrier) (hyO : y ∈ O) (hyb : y ∉ S.boundary) :
    ∃ (Ψ : Space → Space) (W : Set Space), IsSheetChart S O Ψ W ∧ (0 : Space) ∈ W ∧ Ψ 0 = y ∧
      ∀ x ∈ W, x ∈ flatPlane →
        (⟨Ψ x, fderiv ℝ Ψ x planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal := by
  classical
  obtain ⟨X, _, _, _, _, _, oX, j, ν, hj, hjinj, hjd, hν, hνp, hνn, hcar, hbd, hfr, hnor⟩ :=
    S.exists_parametrization'
  rw [hcar] at hyS
  obtain ⟨s₀, rfl⟩ := hyS
  set e := extChartAt (𝓡∂ 2) s₀ with he
  set a := e s₀ with ha
  have hs₀ : (𝓡∂ 2).IsInteriorPoint s₀ := by
    rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
    exact fun h => hyb (hbd ▸ mem_image_of_mem j h)
  set U : Set Plane := interior e.target
  have haU : a ∈ U := by
    obtain ⟨V, hV, haV, hVt⟩ :=
      mem_nhdsWithin.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) s₀)
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset ((hV.inter isOpen_interior).mem_nhds
      ⟨haV, hs₀⟩) fun z hz => hVt ⟨hz.1, interior_subset hz.2⟩)
  have hUt : U ⊆ e.target := interior_subset
  set H : Plane → Space := j ∘ e.symm
  set n : Plane → Space := fun u => (ν (e.symm u)).2
  have hH : ContDiffOn ℝ ∞ H U :=
    (contMDiffOn_iff_contDiffOn.1
      (hj.comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀))).mono hUt
  have hn : ContDiffOn ℝ ∞ n U :=
    (contMDiffOn_iff_contDiffOn.1 (((contMDiff_snd_tangentBundle_modelSpace Space (𝓡 4)).comp
      hν).comp_contMDiffOn (contMDiffOn_extChartAt_symm s₀))).mono hUt
  have hUo : IsOpen U := isOpen_interior
  have hHd : ∀ u ∈ U, HasFDerivAt H (fderiv ℝ H u) u := fun u hu =>
    ((hH.contDiffAt (hUo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hnd : ∀ u ∈ U, HasFDerivAt n (fderiv ℝ n u) u := fun u hu =>
    ((hn.contDiffAt (hUo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  have hes : IsOpen (e.source ∩ e ⁻¹' U) :=
    (continuousOn_extChartAt s₀).isOpen_inter_preimage (isOpen_extChartAt_source s₀) hUo
  have hes₀ : s₀ ∈ e.source ∩ e ⁻¹' U := ⟨mem_extChartAt_source s₀, haU⟩
  -- the chain rule
  have hder : ∀ s ∈ e.source ∩ e ⁻¹' U, ∀ v, (mfderiv (𝓡∂ 2) (𝓡 4) j s v : Space) =
      fderiv ℝ H (e s) (mfderiv (𝓡∂ 2) (𝓡 2) e s v) := by
    intro s hs v
    have hev : j =ᶠ[𝓝 s] H ∘ e := eventually_of_mem (hes.mem_nhds hs) fun t ht =>
      (congrArg j (e.left_inv ht.1)).symm
    have hed : MDifferentiableAt (𝓡∂ 2) (𝓡 2) e s :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source (𝓡∂ 2)]; exact hs.1)
    refine (congrArg (fun L => L v) (hev.mfderiv_eq (I := 𝓡∂ 2) (I' := 𝓡 4))).trans ?_
    rw [mfderiv_comp s (hHd _ hs.2).differentiableAt.mdifferentiableAt hed, ← mfderiv_eq_fderiv]
    rfl
  have hebij : ∀ s ∈ e.source, Bijective (mfderiv (𝓡∂ 2) (𝓡 2) e s) := fun s hs =>
    (isInvertible_mfderiv_extChartAt (I := 𝓡∂ 2) hs).bijective
  have hHinj : Function.Injective (fderiv ℝ H a) := by
    intro u u' h
    obtain ⟨v, hv⟩ := (hebij s₀ hes₀.1).2 u
    obtain ⟨v', hv'⟩ := (hebij s₀ hes₀.1).2 u'
    have hjv : (mfderiv (𝓡∂ 2) (𝓡 4) j s₀ v : Space) = mfderiv (𝓡∂ 2) (𝓡 4) j s₀ v' := by
      rw [hder s₀ hes₀, hder s₀ hes₀, hv, hv']
      exact h
    rw [← hv, ← hv', hjd s₀ hjv]
  have hnotmem : ∀ s ∈ e.source ∩ e ⁻¹' U, n (e s) ∉ range (fderiv ℝ H (e s)) := by
    rintro s hs ⟨u, hu⟩
    obtain ⟨v, hv⟩ := (hebij s hs.1).2 u
    refine hνn s v (Bundle.TotalSpace.ext (hνp s) (heq_of_eq ?_))
    show ((ν s).2 : Space) = (mfderiv (𝓡∂ 2) (𝓡 4) j s v : Space)
    rw [hder s hs, hv, hu]
    show ((ν s).2 : Space) = (ν (e.symm (e s))).2
    rw [e.left_inv hs.1]
  obtain ⟨ε, hε, hsign⟩ := GlTwo.exists_chartSign oX s₀
  have hε0 : ε ≠ 0 := fun h => by simp [h] at hε
  obtain ⟨F, W₀, hW₀, h0W₀, hF, hFinj, hFU, hFP⟩ := exists_graphMap hε0 hUo haU hH hn hHinj
    (hnotmem s₀ hes₀)
  set P₂ := toPlane ε
  set p : Space → Plane := fun x => a + P₂ x
  -- the part of the surface
  set q : X → Space := fun s => ofPlane ε (e s - a)
  have hpq : ∀ s, p (q s) = e s := fun s => by
    show a + P₂ (ofPlane ε (e s - a)) = e s
    rw [toPlane_ofPlane hε, add_sub_cancel]
  have hqc : ContinuousAt q s₀ := by
    have hc : Continuous fun u : Plane => ofPlane ε (u - a) := by
      unfold ofPlane
      fun_prop
    exact hc.continuousAt.comp (continuousAt_extChartAt s₀)
  set sgn : Set X := {s | ∀ b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s),
      b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s) →
      0 < ε * ((show Plane from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 0)) 0 *
            (show Plane from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 1)) 1 -
          (show Plane from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 0)) 1 *
            (show Plane from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 1)) 0)}
  set Ws : Set X := (e.source ∩ e ⁻¹' U) ∩ sgn ∩ q ⁻¹' W₀
  have hWs : Ws ∈ 𝓝 s₀ := by
    refine inter_mem (inter_mem (hes.mem_nhds hes₀) hsign)
      (hqc.preimage_mem_nhds (hW₀.mem_nhds ?_))
    have : q s₀ = 0 := by
      ext i
      fin_cases i <;> simp [q, ofPlane, ← ha]
    rwa [this]
  obtain ⟨B, hB, hs₀B, hBW⟩ : ∃ B : Set Space, IsOpen B ∧ j s₀ ∈ B ∧ j ⁻¹' B ⊆ Ws := by
    obtain ⟨W', hW'W, hW', hs₀'⟩ := mem_nhds_iff.1 hWs
    obtain ⟨B, hB, rfl⟩ :=
      (hj.continuous.isClosedEmbedding hjinj).isEmbedding.isInducing.isOpen_iff.1 hW'
    exact ⟨B, hB, hs₀', hW'W⟩
  set W : Set Space := W₀ ∩ F ⁻¹' (B ∩ O)
  have hW : IsOpen W := hF.continuousOn.isOpen_inter_preimage hW₀ (hB.inter hO)
  have hF00 : F 0 = j s₀ := by
    rw [(hFP 0 h0W₀ flatPlane.zero_mem).1, map_zero, add_zero]
    exact congrArg j (e.left_inv hes₀.1)
  have h0W : (0 : Space) ∈ W := ⟨h0W₀, by rw [mem_preimage, hF00]; exact ⟨hs₀B, hyO⟩⟩
  -- points of the plane
  have hsurf : ∀ x ∈ W, x ∈ flatPlane → j (e.symm (p x)) = F x ∧ e.symm (p x) ∈ Ws ∧
      e (e.symm (p x)) = p x := by
    intro x hx hxP
    have h1 : j (e.symm (p x)) = F x := (hFP x hx.1 hxP).1.symm
    refine ⟨h1, hBW ?_, e.right_inv (hUt (hFU x hx.1).2)⟩
    show j (e.symm (p x)) ∈ B
    exact h1 ▸ hx.2.1
  have hnormal : ∀ x ∈ W, x ∈ flatPlane →
      (⟨F x, fderiv ℝ F x planeNormal⟩ : TangentBundle (𝓡 4) Space) ∈ S.normal := fun x hx hxP => by
    obtain ⟨hj', hsW, -⟩ := hsurf x hx hxP
    rw [hnor]
    refine ⟨e.symm (p x), Bundle.TotalSpace.ext ((hνp _).trans hj') (heq_of_eq ?_)⟩
    show ((ν (e.symm (p x))).2 : Space) = fderiv ℝ F x planeNormal
    rw [(hFP x hx.1 hxP).2.1]
  refine ⟨F, W, ⟨hW, hF.mono inter_subset_left, hFinj.mono inter_subset_left, fun x hx => ?_,
    fun x hx => (hFU x hx.1).1, fun x hx => hx.2.2, fun x hx => ⟨fun h => ?_, fun hxP => ?_⟩,
    fun x hx hxP v v' => ⟨fun h => ?_, fun h => ?_⟩,
    fun x hx hxP => ⟨planeNormal, by simp [planeNormal], by simp [planeNormal],
      hnormal x hx hxP⟩⟩, h0W, hF00, hnormal⟩
  · have hinj : Function.Injective (fderiv ℝ F x) :=
      (LinearMap.equivOfDetNeZero (fderiv ℝ F x : Space →ₗ[ℝ] Space) (hFU x hx.1).1.ne').injective
    exact ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
  · rw [hcar] at h
    obtain ⟨s, hs⟩ := h
    have hsW : s ∈ Ws := hBW (show j s ∈ B from hs ▸ hx.2.1)
    have hqF : F (q s) = j s := by
      rw [(hFP _ hsW.2 (ofPlane_mem ε _)).1]
      show H (p (q s)) = j s
      rw [hpq]
      exact congrArg j (e.left_inv hsW.1.1.1)
    have he' : q s = x := hFinj hsW.2 hx.1 (hqF.trans hs)
    exact he' ▸ ofPlane_mem ε _
  · exact hcar ▸ ⟨_, (hsurf x hx hxP).1⟩
  · obtain ⟨hj', hsW, hee⟩ := hsurf x hx hxP
    rw [hfr] at h
    obtain ⟨s, b, hb, heq⟩ := h
    have hs : j s = F x :=
      (congrArg (fun r : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space => r.1.proj) heq).symm
    obtain rfl : s = e.symm (p x) := hjinj (hs.trans hj'.symm)
    have key : ∀ k, fderiv ℝ F x (ofPlane ε (mfderiv (𝓡∂ 2) (𝓡 2) e _ (b k))) =
        (mfderiv (𝓡∂ 2) (𝓡 4) j (e.symm (p x)) (b k) : Space) := fun k => by
      refine ((hFP x hx.1 hxP).2.2 _ (ofPlane_mem ε _)).trans ?_
      rw [hder _ hsW.1.1, hee]
      exact congrArg _ (toPlane_ofPlane hε _)
    refine ⟨_, ofPlane_mem ε _, _, ofPlane_mem ε _, (key 0).trans ?_, (key 1).trans ?_, ?_⟩
    · exact (congrArg (fun r : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space =>
        (r.1.2 : Space)) heq).symm
    · exact (congrArg (fun r : TangentBundle (𝓡 4) Space × TangentBundle (𝓡 4) Space =>
        (r.2.2 : Space)) heq).symm
    · have hd := hsW.1.2 b hb
      simp only [planeDet, ofPlane]
      simp
      linear_combination hd
  · obtain ⟨a', ha', b', hb', rfl, rfl, hab⟩ := h
    obtain ⟨hj', hsW, hee⟩ := hsurf x hx hxP
    set s := e.symm (p x)
    set D : TangentSpace (𝓡∂ 2) s ≃ₗ[ℝ] Plane :=
      LinearEquiv.ofBijective (mfderiv (𝓡∂ 2) (𝓡 2) e s).toLinearMap (hebij s hsW.1.1.1)
    have hli : LinearIndependent ℝ ![P₂ a', P₂ b'] := by
      rw [LinearIndependent.pair_iff]
      intro c d hcd
      have h0 : c * a' 0 + d * b' 0 = 0 := by
        simpa [P₂, toPlane] using congrArg (fun z : Plane => z 0) hcd
      have h1 : c * (ε * a' 1) + d * (ε * b' 1) = 0 := by
        simpa [P₂, toPlane] using congrArg (fun z : Plane => z 1) hcd
      have h1' : c * a' 1 + d * b' 1 = 0 :=
        (mul_eq_zero.1 (by linear_combination h1 : ε * (c * a' 1 + d * b' 1) = 0)).resolve_left hε0
      constructor
      · refine (mul_eq_zero.1 (?_ : planeDet a' b' * c = 0)).resolve_left hab.ne'
        simp only [planeDet]
        linear_combination (b' 1) * h0 - (b' 0) * h1'
      · refine (mul_eq_zero.1 (?_ : planeDet a' b' * d = 0)).resolve_left hab.ne'
        simp only [planeDet]
        linear_combination (a' 0) * h1' - (a' 1) * h0
    let b : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) :=
      (basisOfLinearIndependentOfCardEqFinrank hli (by simp)).map D.symm
    have hbD : ∀ k, D (b k) = ![P₂ a', P₂ b'] k := fun k => by simp [b]
    have hbo : b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
        (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s) := by
      by_contra hne
      set bs : Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) s) := b.reindex (Equiv.swap 0 1)
      have : FiniteDimensional ℝ (TangentSpace (𝓡∂ 2) s) :=
        inferInstanceAs (FiniteDimensional ℝ Plane)
      have hfin : Fintype.card (Fin 2) = finrank ℝ (TangentSpace (𝓡∂ 2) s) :=
        (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm
      have hsw : b.orientation ≠ bs.orientation := fun h => by
        have := (Basis.orientation_eq_iff_det_pos b bs).1 h
        simp [bs, Basis.det_apply, Matrix.det_fin_two, Basis.toMatrix_apply] at this
        exact this.not_ge zero_le_one
      have hbs : bs.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s) := by
        rcases _root_.Orientation.eq_or_eq_neg bs.orientation b.orientation hfin with h | h
        · exact absurd h.symm hsw
        · rcases _root_.Orientation.eq_or_eq_neg b.orientation
            (_root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) s)
              (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2))) (oX.toFun s)) hfin
            with h' | h'
          · exact absurd h' hne
          · rw [h, h']
            exact @neg_neg (_root_.Orientation ℝ (TangentSpace (𝓡∂ 2) s) (Fin 2)) _ _
      have hd := hsW.1.2 bs hbs
      rw [show bs 0 = b 1 by simp [bs], show bs 1 = b 0 by simp [bs],
        show (show Plane from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 1)) = P₂ b' from hbD 1,
        show (show Plane from mfderiv (𝓡∂ 2) (𝓡 2) e s (b 0)) = P₂ a' from hbD 0,
        (toPlane_zero_one ε a').1, (toPlane_zero_one ε a').2, (toPlane_zero_one ε b').1,
        (toPlane_zero_one ε b').2] at hd
      simp only [planeDet] at hab
      nlinarith
    have key : ∀ (k : Fin 2) (c : Space), c ∈ flatPlane → D (b k) = P₂ c →
        (mfderiv (𝓡∂ 2) (𝓡 4) j s (b k) : Space) = fderiv ℝ F x c := fun k c hc hck => by
      rw [hder _ hsW.1.1, (hFP x hx.1 hxP).2.2 c hc, hee]
      exact congrArg _ hck
    rw [hfr]
    exact ⟨s, b, hbo, Prod.ext (Bundle.TotalSpace.ext hj'.symm (heq_of_eq (key 0 a' ha' (hbD 0)).symm))
      (Bundle.TotalSpace.ext hj'.symm (heq_of_eq (key 1 b' hb' (hbD 1)).symm))⟩

end Lasagna.DotSlide

end
