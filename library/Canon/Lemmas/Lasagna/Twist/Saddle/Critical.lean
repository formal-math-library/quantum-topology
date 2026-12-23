/-
The time on a cobordism whose shell has one saddle of the radius.
-/
import Canon.Knot.RibbonConcordance
import Canon.Lasagna.KhovanovTheory
import Canon.Lemmas.Knot.Cobordism.TimeCritical
import Canon.Lemmas.Lasagna.Twist.Saddle.RadiusSaddle
import Canon.Lemmas.Lasagna.Twist.Shells.Collar
import Canon.Lemmas.Lasagna.Twist.Shells.Motion
import Canon.Lemmas.Port.Manifold.Morse
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# The time of a shell with one saddle of the radius

The radius of the shell over a cobordism is an affine function of the time.  So if the surface of
the shell has one saddle of the radius, the time on the cobordism has one critical point, at which
its second derivative is non-degenerate and takes both signs; in particular it has a ribbon height,
and as the time has no minimum inside the slab every component meets the bottom.

## Main results

* `Lasagna.Diagram.IsShellOf.hasRibbonHeight`;
* `Lasagna.Diagram.IsShellOf.exists_saddle_chart`;
* `Lasagna.Diagram.IsShellOf.exists_mem_connectedComponentIn_bottom`, from
  `Lasagna.Diagram.IsShellOf.exists_mem_connectedComponentIn_bottom_of_neg`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Metric Function

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Space times time. -/
private abbrev E31 : Type := EuclideanSpace ℝ (Fin 3) × ℝ

/-- The point of the mirrored shell is that of the plain one over the mirror image. -/
theorem shellPoint_eq_comp :
    shellPoint = radialPoint ∘ fun q : E31 => (Knot.mirrorMap q.1, q.2) := rfl

/-- `shellPoint` is smooth. -/
theorem contDiff_shellPoint : ContDiff ℝ ∞ shellPoint := by
  rw [shellPoint_eq_comp]
  exact contDiff_radialPoint.comp
    ((Knot.mirrorMap.contDiff.comp contDiff_fst).prodMk contDiff_snd)

/-- The radius of a point of the mirrored shell. -/
theorem norm_shellPoint {q : E31} (hq : -1 ≤ q.2) : ‖shellPoint q‖ = (1 + q.2) / 2 :=
  norm_radialPoint (q := (Knot.mirrorMap q.1, q.2)) hq

/-- `shellPoint` is injective above the time `-1`. -/
theorem injOn_shellPoint : InjOn shellPoint {q : E31 | -1 < q.2} := fun p hp q hq h => by
  have e := injOn_radialPoint (x₁ := (Knot.mirrorMap p.1, p.2)) hp
    (x₂ := (Knot.mirrorMap q.1, q.2)) hq h
  simp only [Prod.mk.injEq] at e
  exact Prod.ext (Knot.mirrorMap.injective e.1) e.2

/-- `shellPoint` is an immersion above the time `-1`. -/
theorem injective_fderiv_shellPoint {q : E31} (hq : -1 < q.2) :
    Injective (fderiv ℝ shellPoint q) := by
  have hm : HasFDerivAt (fun q : E31 => (Knot.mirrorMap q.1, q.2))
      (((Knot.mirrorMap : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)).comp
        (ContinuousLinearMap.fst ℝ _ ℝ)).prod (ContinuousLinearMap.snd ℝ _ ℝ)) q :=
    (Knot.mirrorMap.hasFDerivAt.comp q hasFDerivAt_fst).prodMk hasFDerivAt_snd
  rw [shellPoint_eq_comp, fderiv_comp q (contDiff_radialPoint.differentiable (by simp) _)
    hm.differentiableAt, hm.fderiv]
  refine (injective_fderiv_radialPoint (q := (Knot.mirrorMap q.1, q.2)) hq).comp fun v w h => ?_
  exact Prod.ext (Knot.mirrorMap.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :)

/-- A symmetric form on the plane that takes both signs is non-degenerate. -/
theorem injective_of_symm_of_signs {B : ℂ →L[ℝ] ℂ →L[ℝ] ℝ} (hB : ∀ a b, B a b = B b a) {u v : ℂ}
    (hu : B u u < 0) (hv : 0 < B v v) : Injective B := by
  refine (injective_iff_map_eq_zero _).2 fun z hz => ?_
  have hz0 : ∀ a, B z a = 0 := fun a => by rw [hz]; rfl
  have hz0' : ∀ a, B a z = 0 := fun a => (hB a z).trans (hz0 a)
  by_contra hne
  set d := z.re * u.im - z.im * u.re with hd
  set c₁ := v.re * u.im - v.im * u.re with hc₁
  set c₂ := z.re * v.im - z.im * v.re with hc₂
  have key : d • v = c₁ • z + c₂ • u := by
    apply Complex.ext <;> simp [hd, hc₁, hc₂] <;> ring
  have hmain : d ^ 2 * B v v = c₂ ^ 2 * B u u := by
    have h := congrArg (fun a => B a a) key
    simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hz0, hz0'] at h
    linear_combination h
  rcases eq_or_ne d 0 with h0 | h0
  · have e₁ : z.re • u = u.re • z := by
      apply Complex.ext <;> simp <;> linarith [h0]
    have e₂ : z.im • u = u.im • z := by
      apply Complex.ext <;> simp <;> linarith [h0]
    have f₁ := congrArg (fun a => B a u) e₁
    have f₂ := congrArg (fun a => B a u) e₂
    simp only [map_smul, smul_apply, smul_eq_mul, hz0, mul_zero] at f₁ f₂
    exact hne (Complex.ext ((mul_eq_zero.1 f₁).resolve_right hu.ne)
      ((mul_eq_zero.1 f₂).resolve_right hu.ne))
  · nlinarith [mul_pos (sq_pos_of_ne_zero h0) hv, mul_nonpos_of_nonneg_of_nonpos (sq_nonneg c₂)
      hu.le]

namespace Diagram.IsShellOf

variable {K K' : SphereLink} {m m' : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m}
  {L' : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m'} {S : Knot.LinkCobordism L L'}
  {E : Diagram (fun _ : Unit => K) K'} {y₀ : E4} (hE : E.IsShellOf S)
  (h : E.surface.IsRadiusSaddle y₀) {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E31}
  (hφ : Knot.IsPositiveChart S.carrier S.coframe V φ) {q : ℝ × ℝ} (hq : q ∈ V)

include hφ hq in
/-- A critical point of the time in a parametrization lies strictly inside the slab. -/
theorem snd_mem_Ioo_of_fderiv_eq_zero (hc : fderiv ℝ (fun r => (φ r).2) q = 0) :
    (φ q).2 ∈ Ioo (0 : ℝ) 1 := by
  by_contra hout
  have hcol : (S.coframe (φ q)).2 =
      (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).coprod (ContinuousLinearMap.id ℝ ℝ) := by
    rcases not_and_or.1 hout with h0 | h0
    · obtain ⟨ε, hε, hb⟩ := S.bottom'
      obtain ⟨hmem, hco⟩ := hb (φ q).2 (by linarith [not_lt.1 h0])
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hmem (φ q).1).1 (hφ.mapsTo hq))
      rw [← Prod.mk.eta (p := φ q), ← hs, hco i s]
      rfl
    · obtain ⟨ε, hε, hb⟩ := S.top'
      obtain ⟨hmem, hco⟩ := hb (φ q).2 (by linarith [not_lt.1 h0])
      obtain ⟨i, s, hs⟩ := mem_iUnion.1 ((hmem (φ q).1).1 (hφ.mapsTo hq))
      rw [← Prod.mk.eta (p := φ q), ← hs, hco i s]
      rfl
  have hz : ∀ v, (fderiv ℝ φ q v).2 = 0 := fun v => by
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v)
      ((((ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 3)) ℝ).hasFDerivAt.comp q
        (hφ.differentiableAt hq).hasFDerivAt).fderiv).symm.trans hc)
    simpa using this
  have hw := hφ.wedge_pos hq
  simp [Knot.wedge, hcol, hz] at hw

include hφ hq in
/-- Near a parameter of an inner point the parametrization stays in the surface. -/
theorem eventually_mem_surface (ht : (φ q).2 ∈ Ioo (0 : ℝ) 1) :
    ∀ᶠ r in 𝓝 q, r ∈ V ∧ φ r ∈ S.surface ∧ (φ r).2 ∈ Ioo (0 : ℝ) 1 := by
  filter_upwards [hφ.isOpen.mem_nhds hq,
    (hφ.differentiableAt hq).continuousAt.snd.preimage_mem_nhds (isOpen_Ioo.mem_nhds ht)]
    with r hr hr'
  exact ⟨hr, ⟨hφ.mapsTo hr, hr'.1.le, hr'.2.le⟩, hr'⟩

include hE h hφ hq in
/-- A critical point of the time is the saddle of the radius. -/
theorem shellPoint_eq_of_fderiv_eq_zero (hc : fderiv ℝ (fun r => (φ r).2) q = 0) :
    shellPoint (φ q) = y₀ := by
  have ht := snd_mem_Ioo_of_fderiv_eq_zero hφ hq hc
  by_contra hne
  set ψ := fun r => shellPoint (φ r)
  have hev := eventually_mem_surface hφ hq ht
  have hψd : HasFDerivAt ψ ((fderiv ℝ shellPoint (φ q)).comp (fderiv ℝ φ q)) q :=
    (contDiff_shellPoint.differentiable (by simp) _).hasFDerivAt.comp q
      (hφ.differentiableAt hq).hasFDerivAt
  set Dψ := (fderiv ℝ shellPoint (φ q)).comp (fderiv ℝ φ q)
  have hperp : ∀ v, ⟪ψ q, Dψ v⟫ = 0 := by
    have hT : HasFDerivAt (fun r => ((1 + (φ r).2) / 2) ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
      have hd : HasFDerivAt (fun r => (φ r).2) (0 : ℝ × ℝ →L[ℝ] ℝ) q :=
        hc ▸ ((hφ.differentiableAt hq).snd).hasFDerivAt
      simpa [div_eq_mul_inv] using (((hd.const_add 1).mul_const ((2 : ℝ)⁻¹)).pow 2)
    have he : (fun r => ‖ψ r‖ ^ 2) =ᶠ[𝓝 q] fun r => ((1 + (φ r).2) / 2) ^ 2 :=
      hev.mono fun r hr => by
        show ‖shellPoint (φ r)‖ ^ 2 = _
        rw [norm_shellPoint (by linarith [hr.2.2.1])]
    intro v
    simpa using congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v)
      (hψd.norm_sq.unique (hT.congr_of_eventuallyEq he))
  have hy : ψ q ∈ E.surface.carrier := hE.2.symm ▸ mem_image_of_mem _ hev.self_of_nhds.2.1
  have hnorm : ‖ψ q‖ ∈ Ioo (1 / 2 : ℝ) 1 := by
    rw [show ψ q = shellPoint (φ q) from rfl, norm_shellPoint (by linarith [ht.1])]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  obtain ⟨f, hf, hproj, hrad⟩ := h.regular (ψ q) hy hnorm hne
  set P := Submodule.span ℝ ({f.1.snd, f.2.snd} : Set E4)
  have hle : LinearMap.range Dψ.toLinearMap ≤ P := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨O, hO, hOo, h0⟩ := _root_.eventually_nhds_iff.1
      ((Continuous.tendsto' (f := fun s : ℝ => q + s • v) (by fun_prop) 0 q (by simp)).eventually
        hev)
    refine Surface.mem_span_frames_of_hasDerivWithinAt E.surface (hOo.uniqueDiffWithinAt h0) h0
      (γ := fun s : ℝ => ψ (q + s • v)) ?_ (fun s hs => ?_) hf (by simpa using hproj)
    · refine (hψd.comp_hasDerivAt_of_eq (f := fun s : ℝ => q + s • v) (0 : ℝ) ?_
        (by simp)).hasDerivWithinAt
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add q
    · rw [hE.2]
      exact mem_image_of_mem _ (hO s hs).2.1
  have hinj : Injective Dψ := (injective_fderiv_shellPoint (by linarith [ht.1])).comp
    (hφ.injective_fderiv hq)
  have hPle : Module.finrank ℝ P ≤ 2 := by
    have hset : ({fibreVec f.1, fibreVec f.2} : Set E4) = range ![fibreVec f.1, fibreVec f.2] := by
      simp [Set.pair_comm]
    show Set.finrank ℝ ({fibreVec f.1, fibreVec f.2} : Set E4) ≤ 2
    rw [hset]
    exact (finrank_range_le_card _).trans_eq (Fintype.card_fin 2)
  have heq : LinearMap.range Dψ.toLinearMap = P := Submodule.eq_of_le_of_finrank_le hle (by
    rw [LinearMap.finrank_range_of_inj (show Injective Dψ.toLinearMap from hinj)]
    simpa using hPle)
  have hall : ∀ a ∈ P, ⟪a, ψ q⟫ = 0 := fun a ha => by
    obtain ⟨v, rfl⟩ := (heq ▸ ha : a ∈ LinearMap.range Dψ.toLinearMap)
    rw [real_inner_comm]
    exact hperp v
  rcases hrad with hr | hr
  · exact hr (hall _ (Submodule.subset_span (Set.mem_insert _ _)))
  · exact hr (hall _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))

include hE h hφ hq in
/-- The time over the saddle of the radius is critical, with a second derivative that is
non-degenerate and takes both signs. -/
theorem hessian_of_shellPoint_eq (ht : (φ q).2 ∈ Ioo (0 : ℝ) 1) (hy : shellPoint (φ q) = y₀) :
    fderiv ℝ (fun r => (φ r).2) q = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q) ∧
      (∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v) ∧
      ∃ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0 := by
  obtain ⟨U, w, g, F, hU, hy₀U, hw, hg, hF, hlevel, hker, ha, hFz, u₁, u₂, hu₁, hu₂⟩ := h.level
  set ψ := fun r => shellPoint (φ r)
  set T := fun r => (φ r).2
  have hat : ContDiffAt ℝ ∞ φ q := hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hq)
  have hψ : ContDiffAt ℝ ∞ ψ q := contDiff_shellPoint.contDiffAt.comp q hat
  have hT : ContDiffAt ℝ ∞ T q := contDiff_snd.contDiffAt.comp q hat
  have hψq : ψ q ∈ U := by rw [show ψ q = y₀ from hy]; exact hy₀U
  have hev : ∀ᶠ r in 𝓝 q, F ((1 + T r) / 2, w (ψ r)) = 0 ∧ g (ψ r) = 0 := by
    filter_upwards [eventually_mem_surface hφ hq ht,
      hψ.continuousAt.preimage_mem_nhds (hU.mem_nhds hψq)] with r hr hrU
    have := hlevel (ψ r) ⟨hE.2.symm ▸ mem_image_of_mem _ hr.2.1, hrU⟩
    rwa [show ‖ψ r‖ = (1 + T r) / 2 from norm_shellPoint (by linarith [hr.2.2.1])] at this
  set ρ₀ := ‖y₀‖
  have hρ₀ : (1 + T q) / 2 = ρ₀ :=
    ((norm_shellPoint (q := φ q) (by linarith [ht.1])).symm.trans (congrArg norm hy) :)
  set z₀ := w y₀
  set W := fun r => w (ψ r)
  have hW : ContDiffAt ℝ ∞ W q := (hw.contDiffAt (hU.mem_nhds hψq)).comp q hψ
  set P : ℝ × ℝ → ℝ × ℂ := fun r => ((1 + T r) / 2, W r)
  have hP : ContDiffAt ℝ ∞ P q := ((contDiffAt_const.add hT).div_const 2).prodMk hW
  have hPq : P q = (ρ₀, z₀) := by simp [P, W, z₀, hρ₀, show ψ q = y₀ from hy]
  set a := fderiv ℝ F (ρ₀, z₀) (1, 0)
  set T' := fderiv ℝ T q
  set W' := fderiv ℝ W q
  have hP' : ∀ v, fderiv ℝ P q v = (T' v / 2, W' v) := fun v => by
    have hd : HasFDerivAt P _ q :=
      (((hT.differentiableAt (by simp)).hasFDerivAt.const_add 1).mul_const
        ((2 : ℝ)⁻¹)).prodMk (hW.differentiableAt (by simp)).hasFDerivAt
    rw [hd.fderiv]
    simp [T', W', div_eq_inv_mul]
  have hj : HasFDerivAt (fun z : ℂ => (ρ₀, z)) (ContinuousLinearMap.inr ℝ ℝ ℂ) z₀ :=
    (hasFDerivAt_const ρ₀ z₀).prodMk (hasFDerivAt_id z₀)
  have hFd : Differentiable ℝ F := hF.differentiable (by simp)
  have hDF : fderiv ℝ F (ρ₀, z₀) = a • ContinuousLinearMap.fst ℝ ℝ ℂ := by
    refine ContinuousLinearMap.ext fun p => ?_
    have hz : fderiv ℝ F (ρ₀, z₀) (0, p.2) = 0 := by
      have := congrArg (fun M : ℂ →L[ℝ] ℝ => M p.2)
        (((hFd _).hasFDerivAt.comp z₀ hj).fderiv.symm.trans hFz)
      simpa using this
    conv_lhs => rw [show p = p.1 • (1, 0) + (0, p.2) by ext <;> simp]
    rw [map_add, map_smul, hz]
    simp [a, mul_comm]
  -- the derivative of the time
  have hT0 : T' = 0 := by
    refine ContinuousLinearMap.ext fun v => ?_
    have h0 : fderiv ℝ (F ∘ P) q = 0 := by
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := F ∘ P) (f := fun _ => (0 : ℝ))
        (hev.mono fun r hr => hr.1),
        fderiv_fun_const]
      rfl
    rw [fderiv_comp q (hFd _) (hP.differentiableAt (by simp)), hPq, hDF] at h0
    have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) h0
    simpa [hP', ha] using this
  have hW' : Injective W' := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hψd := (hψ.differentiableAt (by simp)).hasFDerivAt
    have hwy : DifferentiableAt ℝ w (ψ q) :=
      (hw.contDiffAt (hU.mem_nhds hψq)).differentiableAt (by simp)
    have hgy : DifferentiableAt ℝ g (ψ q) :=
      (hg.contDiffAt (hU.mem_nhds hψq)).differentiableAt (by simp)
    have hv0 : fderiv ℝ ψ q v = 0 := by
      refine hker _ ?_ ?_ ?_
      · rw [← (show ψ q = y₀ from hy)]
        exact ((congrArg (fun M : ℝ × ℝ →L[ℝ] ℂ => M v)
          (hwy.hasFDerivAt.comp q hψd).fderiv).symm).trans hv
      · rw [← (show ψ q = y₀ from hy)]
        have h0 : fderiv ℝ (g ∘ ψ) q = 0 := by
          rw [Filter.EventuallyEq.fderiv_eq (f₁ := g ∘ ψ) (f := fun _ => (0 : ℝ))
            (hev.mono fun r hr => hr.2),
            fderiv_fun_const]
          rfl
        rw [fderiv_comp q hgy hψd.differentiableAt] at h0
        exact congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v) h0
      · have hsq : HasFDerivAt (fun r => ((1 + T r) / 2) ^ 2) (0 : ℝ × ℝ →L[ℝ] ℝ) q := by
          have hd : HasFDerivAt T (0 : ℝ × ℝ →L[ℝ] ℝ) q :=
            hT0 ▸ (hT.differentiableAt (by simp)).hasFDerivAt
          simpa [div_eq_mul_inv] using (((hd.const_add 1).mul_const ((2 : ℝ)⁻¹)).pow 2)
        have he : (fun r => ‖ψ r‖ ^ 2) =ᶠ[𝓝 q] fun r => ((1 + T r) / 2) ^ 2 :=
          (eventually_mem_surface hφ hq ht).mono fun r hr => by
            show ‖shellPoint (φ r)‖ ^ 2 = _
            rw [norm_shellPoint (by linarith [hr.2.2.1])]
        have := congrArg (fun M : ℝ × ℝ →L[ℝ] ℝ => M v)
          (hψd.norm_sq.unique (hsq.congr_of_eventuallyEq he))
        rw [real_inner_comm, ← (show ψ q = y₀ from hy)]
        simpa using this
    have hφd := (hat.differentiableAt (by simp))
    replace hv0 : fderiv ℝ (shellPoint ∘ φ) q v = 0 := hv0
    rw [fderiv_comp (g := shellPoint) (f := φ) q
      (contDiff_shellPoint.differentiable (by simp) _) hφd] at hv0
    exact hφ.injective_fderiv hq
      ((injective_fderiv_shellPoint (by linarith [ht.1]) (hv0.trans (map_zero _).symm)).trans
        (map_zero _).symm)
  -- the second derivative of the time is a multiple of that of the level
  set F₁ : ℝ × ℂ → ℝ := fun p => F p - a * p.1
  have hF₁ : ContDiff ℝ 2 F₁ :=
    (hF.of_le (by norm_cast)).sub (contDiff_const.mul contDiff_fst)
  have hF₁0 : fderiv ℝ F₁ (ρ₀, z₀) = 0 := by
    rw [((hFd _).hasFDerivAt.fun_sub (hasFDerivAt_fst.const_mul a)).fderiv, hDF, sub_self]
  set B := fderiv ℝ (fderiv ℝ fun z : ℂ => F (ρ₀, z)) z₀
  have hB : ∀ z z', fderiv ℝ (fderiv ℝ F₁) (ρ₀, z₀) (0, z) (0, z') = B z z' := fun z z' => by
    have e := Port.fderiv_fderiv_comp_apply (g := F₁) (φ := fun z : ℂ => (ρ₀, z)) (p := z₀)
      hF₁.contDiffAt (contDiffAt_const.prodMk contDiffAt_id) hF₁0 z z'
    rw [hj.fderiv] at e
    simp only [ContinuousLinearMap.inr_apply] at e
    rw [← e, show (fderiv ℝ (F₁ ∘ fun z : ℂ => (ρ₀, z))) =
      fderiv ℝ fun z : ℂ => F (ρ₀, z) from funext fun x => fderiv_sub_const (a * ρ₀)]
  have hH : ∀ v v', -(a / 2) * fderiv ℝ (fderiv ℝ T) q v v' = B (W' v) (W' v') := fun v v' => by
    rw [← hB]
    have e := Port.fderiv_fderiv_comp_apply (g := F₁) (φ := P) (p := q) hF₁.contDiffAt
      (hP.of_le (by norm_cast)) (hPq.symm ▸ hF₁0) v v'
    simp only [hPq, hP', hT0, zero_apply, zero_div] at e
    rw [← e]
    have hd : ∀ᶠ r in 𝓝 q, DifferentiableAt ℝ T r :=
      ((hT.of_le (m := 1) (by simp)).eventually (by simp)).mono fun r hr =>
        hr.differentiableAt (by simp)
    have e₁ : fderiv ℝ (F₁ ∘ P) =ᶠ[𝓝 q] fun r => (-(a / 2)) • fderiv ℝ T r := by
      filter_upwards [hd, hev.eventually_nhds] with r hr hr'
      rw [Filter.EventuallyEq.fderiv_eq (f₁ := F₁ ∘ P) (f := fun x => -(a / 2) * T x - a / 2)
        (hr'.mono fun x hx => by simp only [Function.comp_apply, F₁, P, W, hx.1]; ring),
        fderiv_sub_const, fderiv_const_mul hr]
    rw [e₁.fderiv_eq,
      fderiv_fun_const_smul ((hT.fderiv_right (m := 1) (by norm_cast)).differentiableAt (by simp))]
    simp
  have hW'surj : Surjective W' :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := W'.toLinearMap)
      (by simp)).1 hW'
  have hsym : ∀ z z', B z z' = B z' z := fun z z' =>
    (((hF.of_le (m := 2) (by norm_cast)).comp
      (contDiff_const.prodMk contDiff_id)).contDiffAt (x := z₀)).isSymmSndFDerivAt (by simp) z z'
  refine ⟨hT0, (injective_iff_map_eq_zero _).2 fun v hv => ?_, ?_⟩
  · refine hW' ((map_zero W').symm ▸ ?_)
    refine injective_of_symm_of_signs hsym hu₁ hu₂ (ContinuousLinearMap.ext fun z => ?_)
    obtain ⟨v', rfl⟩ := hW'surj z
    rw [← hH, hv, map_zero]
    simp
  · obtain ⟨v₁, rfl⟩ := hW'surj u₁
    obtain ⟨v₂, rfl⟩ := hW'surj u₂
    rw [← hH] at hu₁ hu₂
    rcases lt_or_gt_of_ne ha with ha' | ha'
    · exact ⟨⟨v₂, by nlinarith⟩, ⟨v₁, by nlinarith⟩⟩
    · exact ⟨⟨v₁, by nlinarith⟩, ⟨v₂, by nlinarith⟩⟩

/-- If at every critical point the time decreases in some direction, each component of the
cobordism meets the bottom. -/
theorem exists_mem_connectedComponentIn_bottom_of_neg
    (hS : ∀ V φ, Knot.IsPositiveChart S.carrier S.coframe V φ → ∀ q ∈ V,
      fderiv ℝ (fun r => (φ r).2) q = 0 →
        ∃ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0)
    {p : E31} (hp : p ∈ S.surface) :
    ∃ q ∈ connectedComponentIn S.surface p, q.2 = 0 := by
  set C := connectedComponentIn S.surface p
  have hC : IsCompact C := by
    have : CompactSpace S.surface := isCompact_iff_compactSpace.1 S.isCompact'
    rw [show C = Subtype.val '' connectedComponent (⟨p, hp⟩ : S.surface) from
      connectedComponentIn_eq_image hp]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  obtain ⟨x, hx, hmin⟩ :=
    hC.exists_isMinOn ⟨p, mem_connectedComponentIn hp⟩ continuous_snd.continuousOn
  have hxS : x ∈ S.surface := connectedComponentIn_subset _ _ hx
  have hsub : ∀ A : Set E31, A ⊆ S.surface → IsPreconnected A → x ∈ A → ∀ y ∈ A, x.2 ≤ y.2 :=
    fun A hA hpre hxA y hy => hmin <| by
      rw [show C = connectedComponentIn S.surface x from connectedComponentIn_eq hx]
      exact hpre.subset_connectedComponentIn hxA hA hy
  refine ⟨x, hx, by_contra fun hne => ?_⟩
  have h0 : 0 < x.2 := lt_of_le_of_ne hxS.2.1 (Ne.symm hne)
  rcases hxS.2.2.lt_or_eq with h1 | h1
  · obtain ⟨V, φ, hφ, r, hr, rfl⟩ := S.exists_chart' x hxS.1
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1
      (eventually_mem_surface hφ hr ⟨h0, h1⟩)
    have hloc : IsLocalMin (fun y => (φ y).2) r := by
      refine eventually_of_mem (ball_mem_nhds r hδ) fun y hy => hsub (φ '' Metric.ball r δ) ?_ ?_
        (mem_image_of_mem _ (mem_ball_self hδ)) _ (mem_image_of_mem _ hy)
      · rintro _ ⟨z, hz, rfl⟩
        exact (hball z hz).2.1
      · exact (convex_ball r δ).isPreconnected.image _
          (hφ.contDiffOn.continuousOn.mono fun z hz => (hball z hz).1)
    have hc := hloc.fderiv_eq_zero
    obtain ⟨v, hv⟩ := hS V φ hφ r hr hc
    have hT : ContDiffAt ℝ 2 (fun y => (φ y).2) r := (contDiff_snd.contDiffAt.comp r
      (hφ.contDiffOn.contDiffAt (hφ.isOpen.mem_nhds hr))).of_le (by norm_cast)
    exact hv.not_ge (hloc.fderiv_fderiv_nonneg hT v)
  · obtain ⟨ε, hε, htop⟩ := S.top'
    set δ := min (ε / 2) (1 / 2)
    have hδ : 0 < δ := lt_min (half_pos hε) one_half_pos
    have hδ' : δ ≤ 1 / 2 := min_le_right _ _
    have hxL : x.1 ∈ L'.carrier :=
      ((htop 1 (by linarith)).1 x.1).1 (by rw [← h1, Prod.mk.eta]; exact hxS.1)
    have := hsub ((fun t => (x.1, t)) '' Icc (1 - δ) 1) ?_
      ((convex_Icc _ _).isPreconnected.image _ (by fun_prop))
      ⟨1, ⟨by linarith, le_rfl⟩, by rw [← h1]⟩ (x.1, 1 - δ)
      ⟨1 - δ, ⟨le_rfl, by linarith⟩, rfl⟩
    · simp only [h1] at this
      linarith
    · rintro _ ⟨t, ⟨ht, ht'⟩, rfl⟩
      exact ⟨((htop t (by linarith [min_le_left (ε / 2) (1 / 2)])).1 x.1).2 hxL,
        show 0 ≤ t by linarith, ht'⟩

include hE h

/-- **Such a cobordism has a ribbon height.** -/
theorem hasRibbonHeight : S.HasRibbonHeight := fun V φ hφ q hq hc => by
  obtain ⟨-, hi, hp, -⟩ := hessian_of_shellPoint_eq hE h hφ hq
    (snd_mem_Ioo_of_fderiv_eq_zero hφ hq hc) (shellPoint_eq_of_fderiv_eq_zero hE h hφ hq hc)
  exact ⟨hi, hp⟩

/-- **The time has one saddle**: in a parametrization it has a critical point inside the slab,
non-degenerate and of both signs, and every other critical point is this one. -/
theorem exists_saddle_chart :
    ∃ (V : Set (ℝ × ℝ)) (φ : ℝ × ℝ → E31) (q : ℝ × ℝ),
      Knot.IsPositiveChart S.carrier S.coframe V φ ∧ q ∈ V ∧ (φ q).2 ∈ Ioo (0 : ℝ) 1 ∧
      fderiv ℝ (fun r => (φ r).2) q = 0 ∧
      Injective (fderiv ℝ (fderiv ℝ fun r => (φ r).2) q) ∧
      (∃ v, 0 < fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v) ∧
      (∃ v, fderiv ℝ (fderiv ℝ fun r => (φ r).2) q v v < 0) ∧
      ∀ V' ψ, Knot.IsPositiveChart S.carrier S.coframe V' ψ → ∀ r ∈ V', ψ r ∈ S.surface →
        fderiv ℝ (fun x => (ψ x).2) r = 0 → ψ r = φ q := by
  obtain ⟨p, hp, hpy⟩ := (hE.2 ▸ h.mem_carrier : y₀ ∈ shellPoint '' S.surface)
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := S.exists_chart' p hp.1
  have ht : (φ q).2 ∈ Ioo (0 : ℝ) 1 := by
    have := h.norm_mem
    rw [← hpy, norm_shellPoint (by linarith [hp.2.1])] at this
    exact ⟨by linarith [this.1], by linarith [this.2]⟩
  obtain ⟨hc, hi, hpos, hneg⟩ := hessian_of_shellPoint_eq hE h hφ hq ht hpy
  exact ⟨V, φ, q, hφ, hq, ht, hc, hi, hpos, hneg, fun V' ψ hψ r hr _ hc' => injOn_shellPoint
    (show -1 < (ψ r).2 by linarith [(snd_mem_Ioo_of_fderiv_eq_zero hψ hr hc').1])
    (show -1 < (φ q).2 by linarith [ht.1])
    ((shellPoint_eq_of_fderiv_eq_zero hE h hψ hr hc').trans hpy.symm)⟩

/-- **Each component meets the bottom.** -/
theorem exists_mem_connectedComponentIn_bottom {p : E31} (hp : p ∈ S.surface) :
    ∃ q ∈ connectedComponentIn S.surface p, q.2 = 0 :=
  exists_mem_connectedComponentIn_bottom_of_neg (fun _ _ hφ _ hq hc =>
    (hessian_of_shellPoint_eq hE h hφ hq (snd_mem_Ioo_of_fderiv_eq_zero hφ hq hc)
      (shellPoint_eq_of_fderiv_eq_zero hE h hφ hq hc)).2.2.2) hp

end Diagram.IsShellOf

end Lasagna

end
