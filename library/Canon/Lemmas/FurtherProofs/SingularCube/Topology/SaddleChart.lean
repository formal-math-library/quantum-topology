/-
Parametrisations of the smooth saddle and forms that orient it.
-/
import Canon.Lemmas.InstantonFloer.CubeExample.Saddle
import Canon.Lemmas.Knot.Cobordism.Charts
import Canon.Lemmas.FurtherProofs.SingularCube.Topology.SaddleForm

/-!
# Parametrisations of the saddle

The form `crossingForm` orients the smooth saddle: it does not vanish on the tangent planes.

## Main results

* `FurtherProofs.SingularCube.exists_param_of_surjective`: parametrisations of regular levels.
* `FurtherProofs.SingularCube.exists_saddleCoframe`: the oriented saddle.
-/

open Set Filter Topology Module
open scoped ContDiff
open InstantonFloer.CubeExample Manifold.ConeTube

noncomputable section

namespace FurtherProofs.SingularCube

/-- **Parametrisations of a regular level.** -/
theorem exists_param_of_surjective {F : EuclideanSpace ℝ (Fin 3) × ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hs : ∀ x, F x = 0 → Function.Surjective (fderiv ℝ F x)) {x : EuclideanSpace ℝ (Fin 3) × ℝ}
    (hx : F x = 0) :
    ∃ (V : Set (ℝ × ℝ)) (ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ), IsOpen V ∧ x ∈ ψ '' V ∧
      ContDiffOn ℝ ∞ ψ V ∧ InjOn ψ V ∧
        (∀ V' ⊆ V, IsOpen V' → ∃ U, IsOpen U ∧ ψ '' V' = {y | F y = 0} ∩ U) ∧
          ∀ q ∈ V, Function.Injective (fderiv ℝ ψ q) := by
  set p := slabCoords.symm x
  have hS : IsRegularZeroSet {z | F (slabCoords z) = 0} := fun z hz =>
    ⟨univ, F ∘ slabCoords, isOpen_univ, mem_univ _,
      (hF.comp slabCoords.contDiff).contDiffOn, fun _ _ => Iff.rfl, by
        rw [slabCoords.comp_right_fderiv]
        exact (hs _ hz).comp slabCoords.surjective⟩
  have hk : finrank ℝ (WithLp 2 (ℝ × EuclideanSpace ℝ (Fin 3))) = 2 + 2 := by
    rw [(WithLp.linearEquiv 2 ℝ (ℝ × EuclideanSpace ℝ (Fin 3))).finrank_eq]
    simp
  obtain ⟨W, σ, L, U, hW, hW0, hσ0, hσ, hU, hpU, hWU, hUW⟩ :=
    hS.exists_parametrisation hk (p := p) (by simpa [p] using hx)
  let ι : (ℝ × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.trans (EuclideanSpace.equiv (Fin 2) ℝ).symm
  let ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ := fun q => slabCoords (σ (ι q))
  have hWo : IsOpen (ι ⁻¹' W) := hW.preimage ι.continuous
  have hψ : ContDiffOn ℝ ∞ ψ (ι ⁻¹' W) :=
    slabCoords.contDiff.comp_contDiffOn (hσ.comp ι.contDiff.contDiffOn (mapsTo_preimage _ _))
  let M : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] ℝ × ℝ :=
    (ι.symm : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ × ℝ).comp
      (L.comp (slabCoords.symm : EuclideanSpace ℝ (Fin 3) × ℝ →L[ℝ] _))
  have hM : ∀ z, M (slabCoords z - x) = ι.symm (L (z - p)) := fun z => by
    show ι.symm (L (slabCoords.symm (slabCoords z - x))) = _
    rw [map_sub, slabCoords.symm_apply_apply]
  have hleft : ∀ q ∈ ι ⁻¹' W, M (ψ q - x) = q := fun q hq => by
    rw [hM, (hWU _ hq).2, ι.symm_apply_apply]
  refine ⟨ι ⁻¹' W, ψ, hWo, ⟨0, by simpa using hW0, by simp [ψ, hσ0, p]⟩, hψ,
    fun a ha b hb e => by rw [← hleft a ha, e, hleft b hb], fun V' hV' ho => ?_, fun q hq => ?_⟩
  · refine ⟨slabCoords '' U ∩ (fun y => M (y - x)) ⁻¹' V',
      (slabCoords.toHomeomorph.isOpenMap _ hU).inter (ho.preimage (by fun_prop)), ?_⟩
    ext y
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨(hWU _ (hV' hq)).1.2, mem_image_of_mem _ (hWU _ (hV' hq)).1.1, by
        rwa [mem_preimage, hleft q (hV' hq)]⟩
    · rintro ⟨hy, ⟨z, hz, rfl⟩, hzV⟩
      refine ⟨_, hzV, ?_⟩
      show ψ (M (slabCoords z - x)) = _
      rw [hM]
      show slabCoords (σ (ι (ι.symm _))) = _
      rw [ι.apply_symm_apply, (hUW z ⟨hz, hy⟩).2]
  · have hd : DifferentiableAt ℝ ψ q := (hψ.contDiffAt (hWo.mem_nhds hq)).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun q => M (ψ q - x)) (M.comp (fderiv ℝ ψ q)) q :=
      M.hasFDerivAt.comp q (hd.hasFDerivAt.sub_const x)
    have h2 := h1.unique ((hasFDerivAt_id q).congr_of_eventuallyEq
      (by filter_upwards [hWo.mem_nhds hq] with y hy using hleft y hy))
    exact Function.LeftInverse.injective (g := M) fun v => congrArg (fun A => A v) h2

/-- The equation of the saddle is smooth. -/
theorem contDiff_saddleMap : ContDiff ℝ ∞ saddleMap :=
  (contDiff_turnEquation 1).comp (contDiff_snd.prodMk contDiff_fst)

/-- The equation of the saddle is regular. -/
theorem surjective_fderiv_saddleMap {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : saddleMap x = 0) :
    Function.Surjective (fderiv ℝ saddleMap x) := by
  have h1 := (ContinuousLinearEquiv.prodComm ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).comp_right_fderiv
    (f := turnEquation 1) (x := x)
  rw [show saddleMap = turnEquation 1 ∘ ContinuousLinearEquiv.prodComm ℝ _ ℝ from rfl, h1]
  exact (surjective_fderiv_turnEquation 1 hx).comp (ContinuousLinearEquiv.surjective _)

/-- The form on a tangent plane of the saddle is the exterior product of two linear forms. -/
private theorem exists_forms {x : EuclideanSpace ℝ (Fin 3) × ℝ} (hx : saddleMap x = 0) (κ : ℝ) :
    ∃ ab : ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) × ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ),
      ∀ u w, fderiv ℝ saddleMap x u = 0 → fderiv ℝ saddleMap x w = 0 →
        Knot.wedge ab u w = κ * crossingForm u w := by
  set T := LinearMap.ker (fderiv ℝ saddleMap x).toLinearMap
  have hT : finrank ℝ T = 2 := by
    have h1 : finrank ℝ (LinearMap.range (fderiv ℝ saddleMap x).toLinearMap) + finrank ℝ T =
        finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) := LinearMap.finrank_range_add_finrank_ker _
    rw [LinearMap.range_eq_top.2 (surjective_fderiv_saddleMap hx), finrank_top,
      Complex.finrank_real_complex] at h1
    have h2 : finrank ℝ (EuclideanSpace ℝ (Fin 3) × ℝ) = 4 := by simp
    omega
  let b := finBasisOfFinrankEq ℝ T hT
  obtain ⟨f, hf⟩ := ((κ * crossingForm (b 0) (b 1)) • b.coord 0).exists_extend
  obtain ⟨g, hg⟩ := (b.coord 1).exists_extend
  refine ⟨(f.toContinuousLinearMap, g.toContinuousLinearMap), fun u w hu hw => ?_⟩
  have hf' : ∀ u (hu : u ∈ T), f u = κ * crossingForm (b 0) (b 1) * b.repr ⟨u, hu⟩ 0 :=
    fun u hu => LinearMap.congr_fun hf ⟨u, hu⟩
  have hg' : ∀ u (hu : u ∈ T), g u = b.repr ⟨u, hu⟩ 1 := fun u hu => LinearMap.congr_fun hg ⟨u, hu⟩
  have hb : ∀ u (hu : u ∈ T), u = b.repr ⟨u, hu⟩ 0 • (b 0 : EuclideanSpace ℝ (Fin 3) × ℝ) +
      b.repr ⟨u, hu⟩ 1 • (b 1 : EuclideanSpace ℝ (Fin 3) × ℝ) := fun u hu => by
    have h1 := congrArg Subtype.val (b.sum_repr ⟨u, hu⟩)
    rw [Fin.sum_univ_two] at h1
    exact h1.symm
  show f u * g w - f w * g u = _
  rw [hf' u hu, hf' w hw, hg' u hu, hg' w hw]
  conv_rhs => rw [hb u hu, hb w hw]
  unfold crossingForm
  simp
  ring

/-- The velocities of a map into the saddle are tangent to it. -/
theorem fderiv_saddleMap_eq_zero {V : Set (ℝ × ℝ)}
    {ψ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) × ℝ} (hV : IsOpen V) (hψ : ContDiffOn ℝ ∞ ψ V)
    (hS : ∀ q ∈ V, saddleMap (ψ q) = 0) {q : ℝ × ℝ} (hq : q ∈ V) (v : ℝ × ℝ) :
    fderiv ℝ saddleMap (ψ q) (fderiv ℝ ψ q v) = 0 := by
  have h1 := ((contDiff_saddleMap.differentiable (by simp) (ψ q)).hasFDerivAt.comp q
    ((hψ.contDiffAt (hV.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt).unique
      ((hasFDerivAt_const (0 : ℂ) q).congr_of_eventuallyEq
        (by filter_upwards [hV.mem_nhds hq] with y hy using hS y hy))
  exact congrArg (fun A => A v) h1

/-- **The orientation of the saddle by the form.**  A multiple of the form is on the tangent planes
the exterior product of two fields of linear forms, and every point lies in a parametrisation on
which it is positive. -/
theorem exists_saddleCoframe {κ : ℝ} (hκ : κ ≠ 0) :
    ∃ c : EuclideanSpace ℝ (Fin 3) × ℝ → ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ) ×
      ((EuclideanSpace ℝ (Fin 3) × ℝ) →L[ℝ] ℝ),
      (∀ x, saddleMap x = 0 →
        ∃ V ψ, Knot.IsPositiveChart {y | saddleMap y = 0} c V ψ ∧ x ∈ ψ '' V) ∧
      ∀ x u w, saddleMap x = 0 → fderiv ℝ saddleMap x u = 0 → fderiv ℝ saddleMap x w = 0 →
        Knot.wedge (c x) u w = κ * crossingForm u w := by
  choose! c hc using fun x (hx : saddleMap x = 0) => exists_forms hx κ
  refine ⟨c, fun x hx => ?_, fun x u w hx => hc x hx u w⟩
  obtain ⟨V, ψ, hV, ⟨r, hr, rfl⟩, hψ, hinj, himg, hd⟩ :=
    exists_param_of_surjective contDiff_saddleMap (fun _ => surjective_fderiv_saddleMap) hx
  have hS : ∀ q ∈ V, saddleMap (ψ q) = 0 := fun q hq => by
    obtain ⟨U, -, hU⟩ := himg V subset_rfl hV
    exact ((Set.ext_iff.1 hU (ψ q)).1 ⟨q, hq, rfl⟩).1
  have hker := fun q (hq : q ∈ V) => fderiv_saddleMap_eq_zero hV hψ hS hq
  have hw : ∀ q ∈ V, Knot.wedge (c (ψ q)) (fderiv ℝ ψ q (1, 0)) (fderiv ℝ ψ q (0, 1)) =
      κ * crossingForm (fderiv ℝ ψ q (1, 0)) (fderiv ℝ ψ q (0, 1)) := fun q hq =>
    hc _ (hS q hq) _ _ (hker q hq _) (hker q hq _)
  have hne : κ * crossingForm (fderiv ℝ ψ r (1, 0)) (fderiv ℝ ψ r (0, 1)) ≠ 0 := by
    refine mul_ne_zero hκ (crossingForm_ne_zero hx (hker r hr _) (hker r hr _) ?_)
    rw [LinearIndependent.pair_iff]
    intro a b hab
    have h1 : fderiv ℝ ψ r (a, b) = fderiv ℝ ψ r 0 := by
      rw [map_zero, ← hab, ← map_smul, ← map_smul, ← map_add]
      simp
    simpa using hd r hr h1
  have hcont : ContinuousOn (fun q => κ * crossingForm (fderiv ℝ ψ q (1, 0))
      (fderiv ℝ ψ q (0, 1))) V := by
    have h1 : Continuous fun p : (EuclideanSpace ℝ (Fin 3) × ℝ) × EuclideanSpace ℝ (Fin 3) × ℝ =>
        κ * crossingForm p.1 p.2 := by
      unfold crossingForm
      fun_prop
    have h2 : ∀ v, ContinuousOn (fun q => fderiv ℝ ψ q v) V := fun v =>
      (hψ.continuousOn_fderiv_of_isOpen hV (by simp)).clm_apply continuousOn_const
    exact (h1.comp_continuousOn ((h2 (1, 0)).prodMk (h2 (0, 1)))).congr fun q _ => rfl
  rcases hne.lt_or_gt with h0 | h0
  · refine ⟨_, _, Knot.isPositiveChart_comp_swap (hcont.isOpen_inter_preimage hV isOpen_Iio)
      (hψ.mono inter_subset_left) (hinj.mono inter_subset_left)
      (fun V' hV' => himg V' (hV'.trans inter_subset_left)) fun q hq => ?_, r.swap, ⟨hr, h0⟩, rfl⟩
    rw [Knot.wedge_swap, hw q hq.1, neg_pos]
    exact hq.2
  · refine ⟨_, ψ, ⟨hcont.isOpen_inter_preimage hV isOpen_Ioi, hψ.mono inter_subset_left,
      hinj.mono inter_subset_left, fun V' hV' => himg V' (hV'.trans inter_subset_left),
      fun q hq => ?_⟩, r, ⟨hr, h0⟩, rfl⟩
    rw [hw q hq.1]
    exact hq.2

end FurtherProofs.SingularCube
