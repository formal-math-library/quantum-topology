/-
The blow-up coordinates near a face.
-/
import Canon.Lemmas.Jacobi.Invariance.FaceDefs

/-!
# The blow-up coordinates near a face

The blow-up coordinates of the configuration at a scale extend smoothly to the scale zero, where
they are limits of configurations.

## Main results

* `Jacobi.Invariance.Face.contDiffOn_point`
* `Jacobi.Invariance.Face.point_mem`
* `Jacobi.Invariance.Face.point_scale`
* `Jacobi.Invariance.Face.det_config_pos`

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open scoped ContDiff Topology Classical

noncomputable section

namespace Jacobi.Invariance

open Convergence (Space Config configBasis)
open Compactification (Ambient BlowupSpace contDiff_stereoInv exists_dividedDifference direction)

variable {t s : ℕ}

namespace Face

theorem sphereIncr_sub (x y : Space) :
    sphereIncr (x, y) (x - y) = (Knot.stereoInv x : Ambient) - Knot.stereoInv y :=
  (exists_dividedDifference contDiff_stereoInv).choose_spec.2.1 x y

theorem contDiff_sphereIncr : ContDiff ℝ ∞ sphereIncr :=
  (exists_dividedDifference contDiff_stereoInv).choose_spec.1

theorem sphereIncr_self (x : Space) :
    sphereIncr (x, x) = fderiv ℝ (fun x : Space => (Knot.stereoInv x : Ambient)) x :=
  (exists_dividedDifference contDiff_stereoInv).choose_spec.2.2 x

/-- The differential of the map into the sphere is injective. -/
theorem injective_sphereIncr_self (x : Space) : Function.Injective (sphereIncr (x, x)) := by
  have h3 : (Knot.stereoInv x : Ambient) 3 ≠ 1 := Knot.stereoInv_apply_three_ne_one _
  have hg : DifferentiableAt ℝ Knot.stereoProj (Knot.stereoInv x : Ambient) :=
    (Compactification.contDiffOn_stereoProj.contDiffAt
      ((isOpen_ne_fun (EuclideanSpace.proj (3 : Fin 4)).continuous continuous_const).mem_nhds
        h3)).differentiableAt (by simp)
  have h := hg.hasFDerivAt.comp x (contDiff_stereoInv.differentiable (by simp) x).hasFDerivAt
  have he : Knot.stereoProj ∘ (fun x : Space => (Knot.stereoInv x : Ambient)) = id :=
    funext Knot.stereoProj_stereoInv
  rw [he] at h
  intro a b hab
  have := DFunLike.congr_fun (h.unique (hasFDerivAt_id x)) (a - b)
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← sphereIncr_self,
    map_sub, hab, sub_self] at this
  exact sub_eq_zero.1 this.symm

variable {Γ : CurveFamily} {u₀ : ℝ}

theorem curveIncr_sub (x y : ℝ) :
    curveIncr Γ u₀ (x, y) (x - y) = Γ.curve u₀ x - Γ.curve u₀ y :=
  (exists_dividedDifference (Γ.contDiff_curve u₀)).choose_spec.2.1 x y

theorem contDiff_curveIncr : ContDiff ℝ ∞ (curveIncr Γ u₀) :=
  (exists_dividedDifference (Γ.contDiff_curve u₀)).choose_spec.1

theorem curveIncr_self (x r : ℝ) : curveIncr Γ u₀ (x, x) r = r • deriv (Γ.curve u₀) x := by
  rw [show curveIncr Γ u₀ (x, x) = fderiv ℝ (Γ.curve u₀) x from
    (exists_dividedDifference (Γ.contDiff_curve u₀)).choose_spec.2.2 x]
  exact fderiv_eq_smul_deriv r

variable (F : Face t s)

theorem mem_moving {v : Fin t ⊕ Fin s} : v ∈ F.moving ↔ v ∈ F.A ∧ v ≠ F.a := by
  simp [moving, and_comm]

theorem anchor_not_moving : F.a ∉ F.moving := fun h => ((F.mem_moving).1 h).2 rfl

theorem scale_scale (μ ν : ℝ) (c : Config t s) :
    F.scale μ (F.scale ν c) = F.scale (μ * ν) c := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;> simp [scale, h, mul_assoc]
  · by_cases h : Sum.inl i ∈ F.moving <;> simp [scale, h, mul_smul]

theorem scale_one (c : Config t s) : F.scale 1 c = c := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_) <;> simp [scale]

theorem baseParam_scale (μ : ℝ) (c : Config t s) :
    F.baseParam (F.scale μ c) = F.baseParam c := by
  rcases ha : F.a with i | l
  · simp [baseParam, ha]
  · have := F.anchor_not_moving
    rw [ha] at this
    simp [baseParam, ha, scale, this]

theorem basePoint_scale (γ : ℝ → Space) (μ : ℝ) (c : Config t s) :
    F.basePoint γ (F.scale μ c) = F.basePoint γ c := by
  have := F.anchor_not_moving
  rcases ha : F.a with i | l <;> rw [ha] at this <;>
    simp [basePoint, Diagram.knotPosition, ha, scale, this]

theorem config_scale (γ : ℝ → Space) (r μ : ℝ) (c : Config t s) :
    F.config γ r (F.scale μ c) = F.config γ (r * μ) c := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;>
      simp only [config, baseParam_scale] <;> simp [scale, h, mul_assoc]
  · by_cases h : Sum.inl i ∈ F.moving <;>
      simp only [config, basePoint_scale] <;> simp [scale, h, mul_smul]

theorem config_eq_one (γ : ℝ → Space) (r : ℝ) (c : Config t s) :
    F.config γ r c = F.config γ 1 (F.scale r c) := by
  rw [config_scale, one_mul]

theorem screen_scale (γ : ℝ → Space) (μ : ℝ) (c : Config t s) (v : Fin t ⊕ Fin s) :
    F.screen γ (F.scale μ c) v = μ • F.screen γ c v := by
  by_cases h : v ∈ F.moving
  · rcases v with i | l <;> simp only [screen, if_pos h, baseParam_scale] <;>
      simp [scale, h, mul_smul]
  · simp [screen, h]

theorem position_scale (γ : ℝ → Space) (μ : ℝ) (c : Config t s) {v : Fin t ⊕ Fin s}
    (h : v ∉ F.moving) :
    Diagram.knotPosition γ (F.scale μ c) v = Diagram.knotPosition γ c v := by
  rcases v with i | l <;> simp [Diagram.knotPosition, scale, h]

theorem collapsed_scale (γ : ℝ → Space) (μ : ℝ) (c : Config t s) (v : Fin t ⊕ Fin s) :
    F.collapsed γ (F.scale μ c) v = F.collapsed γ c v := by
  by_cases h : v ∈ F.A
  · simp [collapsed, h, basePoint_scale]
  · simp only [collapsed, if_neg h]
    exact F.position_scale γ μ c fun h' => h ((F.mem_moving).1 h').1

theorem scale_mem_domain {γ : ℝ → Space} {μ : ℝ} (hμ : μ ≠ 0) {c : Config t s}
    (hc : c ∈ F.domain γ) : F.scale μ c ∈ F.domain γ := by
  refine ⟨fun v hv w hw h => hc.1 hv hw ?_, fun v w h => hc.2 v w ?_⟩
  · simp only [screen_scale] at h
    exact smul_right_injective _ hμ h
  · simpa only [collapsed_scale] using h

/-- The scaling of the screen as a linear map. -/
def scaleMap (r : ℝ) : Config t s →L[ℝ] Config t s :=
  LinearMap.toContinuousLinearMap
    { toFun := F.scale r
      map_add' := fun c d => by
        refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
        · by_cases h : Sum.inr l ∈ F.moving <;> simp [scale, h, mul_add]
        · by_cases h : Sum.inl i ∈ F.moving <;> simp [scale, h]
      map_smul' := fun a c => by
        refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
        · by_cases h : Sum.inr l ∈ F.moving <;> simp [scale, h, mul_left_comm]
        · by_cases h : Sum.inl i ∈ F.moving <;> simp [scale, h, smul_comm r a] }

theorem scaleMap_apply (r : ℝ) (c : Config t s) : F.scaleMap r c = F.scale r c := rfl

theorem contDiff_scale : ContDiff ℝ ∞ fun q : ℝ × Config t s => F.scale q.1 q.2 := by
  refine (contDiff_pi.2 fun l => ?_).prodMk (contDiff_pi.2 fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;> simp only [h, if_true, if_false] <;> fun_prop
  · by_cases h : Sum.inl i ∈ F.moving <;> simp only [h, if_true, if_false] <;> fun_prop

theorem contDiff_baseParam : ContDiff ℝ ∞ F.baseParam := by
  rcases ha : F.a with i | l <;> unfold baseParam <;> simp only [ha, Sum.elim_inl, Sum.elim_inr] <;>
    fun_prop

variable (Γ u₀)

theorem contDiff_position (v : Fin t ⊕ Fin s) :
    ContDiff ℝ ∞ fun c : Config t s => Diagram.knotPosition (Γ.curve u₀) c v := by
  rcases v with i | l
  · exact (contDiff_apply ℝ Space i).comp contDiff_snd
  · exact (Γ.contDiff_curve u₀).comp ((contDiff_apply ℝ ℝ l).comp contDiff_fst)

theorem contDiff_basePoint : ContDiff ℝ ∞ (F.basePoint (Γ.curve u₀)) :=
  contDiff_position Γ u₀ F.a

theorem contDiff_collapsed (v : Fin t ⊕ Fin s) :
    ContDiff ℝ ∞ fun c => F.collapsed (Γ.curve u₀) c v := by
  by_cases h : v ∈ F.A
  · simp only [collapsed, if_pos h]
    exact F.contDiff_basePoint Γ u₀
  · simp only [collapsed, if_neg h]
    exact contDiff_position Γ u₀ v

theorem contDiff_screen (v : Fin t ⊕ Fin s) :
    ContDiff ℝ ∞ fun c => F.screen (Γ.curve u₀) c v := by
  by_cases h : v ∈ F.moving
  · simp only [screen, if_pos h]
    rcases v with i | l
    · exact (contDiff_apply ℝ Space i).comp contDiff_snd
    · exact ((contDiff_apply ℝ ℝ l).comp contDiff_fst).smul
        ((((contDiff_infty_iff_deriv.1 (Γ.contDiff_curve u₀))).2).comp F.contDiff_baseParam)
  · simp only [screen, if_neg h]
    exact contDiff_const

theorem contDiff_config :
    ContDiff ℝ ∞ fun q : ℝ × Config t s => F.config (Γ.curve u₀) q.1 q.2 := by
  have hp := (F.contDiff_baseParam).comp (contDiff_snd (E := ℝ) (F := Config t s) (n := ∞))
  have hx := (F.contDiff_basePoint Γ u₀).comp (contDiff_snd (E := ℝ) (F := Config t s) (n := ∞))
  refine (contDiff_pi.2 fun l => ?_).prodMk (contDiff_pi.2 fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;> simp only [h, if_true, if_false]
    · exact hp.add (contDiff_fst.mul ((contDiff_apply ℝ ℝ l).comp contDiff_snd.fst))
    · exact (contDiff_apply ℝ ℝ l).comp contDiff_snd.fst
  · by_cases h : Sum.inl i ∈ F.moving <;> simp only [h, if_true, if_false]
    · exact hx.add (contDiff_fst.smul ((contDiff_apply ℝ Space i).comp contDiff_snd.snd))
    · exact (contDiff_apply ℝ Space i).comp contDiff_snd.snd

theorem isOpen_domain : IsOpen (F.domain (Γ.curve u₀)) := by
  have he : F.domain (Γ.curve u₀) = (⋂ v ∈ F.A, ⋂ w ∈ F.A.erase v,
      {c | F.screen (Γ.curve u₀) c v ≠ F.screen (Γ.curve u₀) c w}) ∩
      ⋂ v, ⋂ w, ⋂ _ : ¬(v = w ∨ (v ∈ F.A ∧ w ∈ F.A)),
        {c | F.collapsed (Γ.curve u₀) c v ≠ F.collapsed (Γ.curve u₀) c w} := by
    ext c
    simp only [domain, mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_erase]
    refine ⟨fun h => ⟨fun v hv w hw e => hw.1 (h.1 hv hw.2 e).symm,
        fun v w hn e => hn (h.2 v w e)⟩,
      fun h => ⟨fun v hv w hw e => ?_, fun v w e => by_contra fun hn => h.2 v w hn e⟩⟩
    by_contra hne
    exact h.1 v hv w ⟨Ne.symm hne, hw⟩ e
  rw [he]
  exact (isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ => isOpen_ne_fun
        (F.contDiff_screen Γ u₀ v).continuous (F.contDiff_screen Γ u₀ w).continuous).inter
    (isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w =>
      isOpen_iInter_of_finite fun _ => isOpen_ne_fun
        (F.contDiff_collapsed Γ u₀ v).continuous (F.contDiff_collapsed Γ u₀ w).continuous)

theorem quotient_zero (c : Config t s) (v : Fin t ⊕ Fin s) :
    F.quotient Γ u₀ (0, c) v = F.screen (Γ.curve u₀) c v := by
  by_cases h : v ∈ F.moving
  · simp only [quotient, screen, if_pos h]
    rcases v with i | l
    · rfl
    · simp [curveIncr_self]
  · simp [quotient, screen, h]

theorem smul_quotient (r : ℝ) (c : Config t s) {v : Fin t ⊕ Fin s} (hv : v ∈ F.A) :
    r • F.quotient Γ u₀ (r, c) v =
      Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) r c) v -
        F.basePoint (Γ.curve u₀) c := by
  by_cases h : v ∈ F.moving
  · simp only [quotient, if_pos h]
    rcases v with i | l
    · simp [Diagram.knotPosition, config, h]
    · obtain ⟨l', hl'⟩ := F.anchor_leg l hv
      simp only [Sum.elim_inr, ← map_smul, smul_eq_mul]
      have h1 := curveIncr_sub (Γ := Γ) (u₀ := u₀) (F.baseParam c + r * c.1 l) (F.baseParam c)
      rw [add_sub_cancel_left] at h1
      rw [h1]
      simp [Diagram.knotPosition, config, h, basePoint, baseParam, hl']
  · obtain rfl : v = F.a := by_contra fun hne => h ((F.mem_moving).2 ⟨hv, hne⟩)
    rcases ha : F.a with i | l <;> rw [ha] at h <;>
      simp [quotient, Diagram.knotPosition, config, basePoint, ha, h]

theorem position_config {r : ℝ} {c : Config t s} {v : Fin t ⊕ Fin s} (hv : v ∉ F.moving) :
    Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) r c) v =
      Diagram.knotPosition (Γ.curve u₀) c v := by
  rcases v with i | l <;> simp [Diagram.knotPosition, config, hv]

theorem position_config_zero (c : Config t s) (v : Fin t ⊕ Fin s) :
    Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) 0 c) v =
      F.collapsed (Γ.curve u₀) c v := by
  by_cases hv : v ∈ F.A
  · have h := F.smul_quotient Γ u₀ 0 c hv
    rw [zero_smul] at h
    simp only [collapsed, if_pos hv]
    exact sub_eq_zero.1 h.symm
  · simp only [collapsed, if_neg hv]
    exact F.position_config Γ u₀ fun h => hv ((F.mem_moving).1 h).1

theorem smul_sphereQuotient (r : ℝ) (c : Config t s) {v : Fin t ⊕ Fin s} (hv : v ∈ F.A) :
    r • F.sphereQuotient Γ u₀ (r, c) (some v) =
      spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) r c) (some v) -
        (Knot.stereoInv (F.basePoint (Γ.curve u₀) c) : Ambient) := by
  simp only [sphereQuotient, ← map_smul, F.smul_quotient Γ u₀ r c hv, sphereIncr_sub]
  rfl

theorem sphereQuotient_zero (c : Config t s) {v : Fin t ⊕ Fin s} (hv : v ∈ F.A) :
    F.sphereQuotient Γ u₀ (0, c) (some v) =
      sphereIncr (F.basePoint (Γ.curve u₀) c, F.basePoint (Γ.curve u₀) c)
        (F.screen (Γ.curve u₀) c v) := by
  simp only [sphereQuotient, position_config_zero, quotient_zero, collapsed, if_pos hv]

theorem contDiff_quotient (v : Fin t ⊕ Fin s) :
    ContDiff ℝ ∞ fun q => F.quotient Γ u₀ q v := by
  by_cases h : v ∈ F.moving
  · simp only [quotient, if_pos h]
    rcases v with i | l
    · exact (contDiff_apply ℝ Space i).comp contDiff_snd.snd
    · have hp := (F.contDiff_baseParam).comp
        (contDiff_snd (E := ℝ) (F := Config t s) (n := ∞))
      have hl : ContDiff ℝ ∞ fun q : ℝ × Config t s => q.2.1 l :=
        (contDiff_apply ℝ ℝ l).comp contDiff_snd.fst
      exact (contDiff_curveIncr.comp ((hp.add (contDiff_fst.mul hl)).prodMk hp)).clm_apply hl
  · simp only [quotient, if_neg h]
    exact contDiff_const

theorem contDiff_sphereQuotient (o : Option (Fin t ⊕ Fin s)) :
    ContDiff ℝ ∞ fun q => F.sphereQuotient Γ u₀ q o := by
  rcases o with _ | v
  · exact contDiff_const
  simp only [sphereQuotient]
  refine (contDiff_sphereIncr.comp (((contDiff_position Γ u₀ v).comp
    (F.contDiff_config Γ u₀)).prodMk ((F.contDiff_basePoint Γ u₀).comp contDiff_snd))).clm_apply ?_
  exact F.contDiff_quotient Γ u₀ v

/-- The scales and points of faces where the blow-up coordinates are read. -/
def regular : Set (ℝ × Config t s) :=
  {q | (∀ v w, ¬(v = w ∨ (v ∈ F.A ∧ w ∈ F.A)) →
      Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) v ≠
        Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) w) ∧
    ∀ v ∈ F.A, ∀ w ∈ F.A.erase v,
      F.sphereQuotient Γ u₀ q (some v) ≠ F.sphereQuotient Γ u₀ q (some w)}

theorem isOpen_regular : IsOpen (F.regular Γ u₀) := by
  simp only [regular, ofPred_and, ofPred_forall]
  refine IsOpen.inter ?_ ?_
  · refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun w =>
      isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_ne_fun ((contDiff_position Γ u₀ v).comp (F.contDiff_config Γ u₀)).continuous
      ((contDiff_position Γ u₀ w).comp (F.contDiff_config Γ u₀)).continuous
  · refine isOpen_iInter_of_finite fun v => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun w => isOpen_iInter_of_finite fun _ => ?_
    exact isOpen_ne_fun (F.contDiff_sphereQuotient Γ u₀ (some v)).continuous
      (F.contDiff_sphereQuotient Γ u₀ (some w)).continuous

theorem mem_regular {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) :
    ((0 : ℝ), c) ∈ F.regular Γ u₀ := by
  refine ⟨fun v w hn h => hn (hc.2 v w ?_), fun v hv w hw h => ?_⟩
  · simpa only [position_config_zero] using h
  · obtain ⟨hne, hwA⟩ := Finset.mem_erase.1 hw
    rw [F.sphereQuotient_zero Γ u₀ c hv, F.sphereQuotient_zero Γ u₀ c hwA] at h
    exact hne (hc.1 hv hwA (injective_sphereIncr_self _ h)).symm

/-- **Smoothness up to the scale zero.** -/
theorem contDiffOn_point : ContDiffOn ℝ ∞ (F.point Γ u₀) (F.regular Γ u₀) := by
  have hP : ContDiff ℝ ∞ fun q : ℝ × Config t s =>
      spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) :=
    contDiff_pi.2 fun o => (Compactification.contDiff_spherePosition (Γ.contDiff_curve u₀) o).comp
      (F.contDiff_config Γ u₀)
  refine hP.contDiffOn.prodMk (contDiffOn_pi.2 fun C => ?_)
  by_cases h2 : C.card ≤ 1
  · simp only [Compactification.direction_of_card_le_one h2, ite_self]
    exact contDiffOn_const
  obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < C.card)
  intro q hq
  by_cases hC : C ⊆ F.A.image some
  · simp only [if_pos hC]
    refine ((Compactification.contDiffAt_direction ⟨i, hi, j, hj, ?_⟩).comp q
      (contDiff_pi.2 fun o => F.contDiff_sphereQuotient Γ u₀ o).contDiffAt).contDiffWithinAt
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hC hi)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hC hj)
    exact hq.2 v hv w (Finset.mem_erase.2 ⟨fun e => hij (congrArg some e).symm, hw⟩)
  · simp only [if_neg hC]
    refine ((Compactification.contDiffAt_direction ?_).comp q hP.contDiffAt).contDiffWithinAt
    obtain ⟨o, ho, hoA⟩ := Finset.not_subset.1 hC
    obtain ⟨o', ho', hne⟩ : ∃ o' ∈ C, o' ≠ o := by
      by_cases h : i = o
      · exact ⟨j, hj, fun e => hij (h.trans e.symm)⟩
      · exact ⟨i, hi, h⟩
    refine ⟨o, ho, o', ho', fun e => ?_⟩
    rcases o with _ | v <;> rcases o' with _ | w
    · exact hne rfl
    · exact Knot.stereoInv_ne_pole _ e.symm
    · exact Knot.stereoInv_ne_pole _ e
    · refine hq.1 v w (not_or.2 ⟨fun h => hne (congrArg some h).symm, fun h => hoA ?_⟩)
        (Knot.stereoInv_injective (Subtype.ext e))
      exact Finset.mem_image_of_mem _ h.1

/-- At positive scales these are configurations. -/
theorem point_eq_blow {q : ℝ × Config t s} (hq : q ∈ F.regular Γ u₀) (h0 : 0 < q.1) :
    Function.Injective (Diagram.knotPosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2)) ∧
      F.point Γ u₀ q = blow Γ u₀ (F.config (Γ.curve u₀) q.1 q.2) := by
  have hsub : ∀ v ∈ F.A, ∀ w ∈ F.A,
      spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) (some v) -
          spherePosition (Γ.curve u₀) (F.config (Γ.curve u₀) q.1 q.2) (some w) =
        q.1 • (F.sphereQuotient Γ u₀ q (some v) - F.sphereQuotient Γ u₀ q (some w)) := by
    intro v hv w hw
    rw [smul_sub, F.smul_sphereQuotient Γ u₀ q.1 q.2 hv, F.smul_sphereQuotient Γ u₀ q.1 q.2 hw,
      sub_sub_sub_cancel_right]
  refine ⟨fun v w h => ?_, ?_⟩
  · by_contra hne
    by_cases hA : v ∈ F.A ∧ w ∈ F.A
    · refine hq.2 v hA.1 w (Finset.mem_erase.2 ⟨Ne.symm hne, hA.2⟩) (sub_eq_zero.1 ?_)
      refine (smul_eq_zero.1 ((hsub v hA.1 w hA.2).symm.trans ?_)).resolve_left h0.ne'
      simp [spherePosition, h]
    · exact hq.1 v w (not_or.2 ⟨hne, hA⟩) h
  · rw [blow, Compactification.knotBlowupMap_eq]
    refine Prod.ext rfl (funext fun C => ?_)
    simp only [point]
    split
    · rename_i hC
      refine (Compactification.direction_eq_of_sub h0 fun a ha b hb => ?_).symm
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hC ha)
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hC hb)
      exact hsub v hv w hw
    · rfl

/-- The scales and points near a point of a face. -/
theorem eventually_regular {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r ∧ (r, c) ∈ F.regular Γ u₀ :=
  (eventually_mem_nhdsWithin (a := (0 : ℝ))).and (Filter.Eventually.filter_mono nhdsWithin_le_nhds
    ((continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      ((F.isOpen_regular Γ u₀).mem_nhds (F.mem_regular Γ u₀ hc))))

/-- A point of a face is a limit of configurations. -/
theorem point_mem {c : Config t s} (hc : c ∈ F.domain (Γ.curve u₀)) :
    F.point Γ u₀ (0, c) ∈ compactified Γ u₀ t s := by
  have hcl : IsClosed (compactified Γ u₀ t s) := isClosed_closure
  refine hcl.mem_of_tendsto
    (((F.contDiffOn_point Γ u₀).continuousOn.continuousAt
      ((F.isOpen_regular Γ u₀).mem_nhds (F.mem_regular Γ u₀ hc))).tendsto.comp
        ((tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left
          (nhdsWithin_le_nhds (a := (0 : ℝ)) (s := Ioi 0)))) ?_
  filter_upwards [F.eventually_regular Γ u₀ hc] with r hr
  obtain ⟨hinj, he⟩ := F.point_eq_blow Γ u₀ hr.2 hr.1
  exact (congrArg (· ∈ compactified Γ u₀ t s) he).mpr (blow_mem hinj)

/-- A point of a face does not depend on the scale of the screen. -/
theorem point_scale {μ : ℝ} (hμ : 0 < μ) (c : Config t s) :
    F.point Γ u₀ (0, F.scale μ c) = F.point Γ u₀ (0, c) := by
  have hpos : F.config (Γ.curve u₀) 0 (F.scale μ c) = F.config (Γ.curve u₀) 0 c := by
    rw [config_scale, zero_mul]
  refine Prod.ext (congrArg (spherePosition _) hpos) (funext fun C => ?_)
  simp only [point, hpos]
  split
  · rename_i hC
    refine Compactification.direction_eq_of_sub hμ fun a ha b hb => ?_
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 (hC ha)
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.1 (hC hb)
    rw [F.sphereQuotient_zero Γ u₀ _ hv, F.sphereQuotient_zero Γ u₀ _ hw,
      F.sphereQuotient_zero Γ u₀ _ hv, F.sphereQuotient_zero Γ u₀ _ hw]
    simp only [screen_scale, basePoint_scale, map_smul, smul_sub]
  · rfl

theorem det_pos_of_invertible {f : ℝ → Config t s →L[ℝ] Config t s} {S : Set ℝ}
    (hS : IsPreconnected S) (hf : ContinuousOn f S) (h : ∀ r ∈ S, Function.Injective (f r))
    {r₀ : ℝ} (hr₀ : r₀ ∈ S) (h₀ : f r₀ = ContinuousLinearMap.id ℝ _) {r : ℝ} (hr : r ∈ S) :
    0 < (f r).det := by
  have hne : ∀ r ∈ S, (f r).det ≠ 0 := fun r hr h0 =>
    LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0 (LinearMap.ker_eq_bot.2 (h r hr))
  have hd : ContinuousOn (fun r => (f r).det) S :=
    ContinuousLinearMap.continuous_det.comp_continuousOn hf
  by_contra hle
  have h1 : (f r₀).det = 1 := by rw [h₀]; exact LinearMap.det_id
  obtain ⟨z, hz, hz0⟩ := hS.intermediate_value hr hr₀ hd
    (show (0 : ℝ) ∈ Icc ((f r).det) ((f r₀).det) by
      rw [h1]; exact ⟨not_lt.1 hle, zero_le_one⟩)
  exact hne z hz hz0

/-- Scaling the screen keeps the orientation. -/
theorem det_scaleMap_pos {r : ℝ} (hr : 0 < r) : 0 < (F.scaleMap r).det := by
  refine det_pos_of_invertible (f := F.scaleMap) isPreconnected_Ioi ?_ (fun r hr => ?_)
    (show (1 : ℝ) ∈ Ioi (0 : ℝ) from mem_Ioi.2 one_pos) (ContinuousLinearMap.ext F.scale_one) hr
  · exact (continuous_clm_apply.2 fun c => ((F.contDiff_scale).continuous.comp
      (continuous_id.prodMk continuous_const))).continuousOn
  · intro a b hab
    have := congrArg (F.scale r⁻¹) hab
    simpa only [scaleMap_apply, scale_scale, inv_mul_cancel₀ (ne_of_gt (mem_Ioi.1 hr)), scale_one] using this

/-- The part of the configuration that carries the screen along with the anchor. -/
def carry (c : Config t s) : Config t s :=
  (fun l => if Sum.inr l ∈ F.moving then F.baseParam c else 0,
    fun i => if Sum.inl i ∈ F.moving then F.basePoint (Γ.curve u₀) c else 0)

theorem config_one_eq (c : Config t s) :
    F.config (Γ.curve u₀) 1 c = c + F.carry Γ u₀ c := by
  refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;> simp [config, carry, h, add_comm]
  · by_cases h : Sum.inl i ∈ F.moving <;> simp [config, carry, h, add_comm]

theorem contDiff_carry : ContDiff ℝ ∞ (F.carry Γ u₀) := by
  refine (contDiff_pi.2 fun l => ?_).prodMk (contDiff_pi.2 fun i => ?_)
  · by_cases h : Sum.inr l ∈ F.moving <;> simp only [h, if_true, if_false]
    · exact F.contDiff_baseParam
    · exact contDiff_const
  · by_cases h : Sum.inl i ∈ F.moving <;> simp only [h, if_true, if_false]
    · exact F.contDiff_basePoint Γ u₀
    · exact contDiff_const

/-- Forget the screen. -/
theorem carry_scale (μ : ℝ) (c : Config t s) :
    F.carry Γ u₀ (F.scale μ c) = F.carry Γ u₀ c := by
  simp only [carry, baseParam_scale, basePoint_scale]

/-- **The configuration at the scale one keeps the orientation.** -/
theorem det_config_pos (c : Config t s) :
    0 < (fderiv ℝ (F.config (Γ.curve u₀) 1) c).det := by
  set N := fderiv ℝ (F.carry Γ u₀) c
  have hN : HasFDerivAt (F.carry Γ u₀) N c :=
    ((F.contDiff_carry Γ u₀).differentiable (by simp) c).hasFDerivAt
  -- the image of `N` has only screen entries, and `N` does not see them
  have hscreen : ∀ v, F.scale 0 (N v) = 0 := by
    intro v
    have h0 : (fun c => F.scaleMap 0 (F.carry Γ u₀ c)) = fun _ => 0 := funext fun c => by
      refine Prod.ext (funext fun l => ?_) (funext fun i => ?_)
      · by_cases h : Sum.inr l ∈ F.moving <;> simp [scaleMap_apply, scale, carry, h]
      · by_cases h : Sum.inl i ∈ F.moving <;> simp [scaleMap_apply, scale, carry, h]
    have := ((F.scaleMap 0).hasFDerivAt.comp c hN)
    rw [show (F.scaleMap 0) ∘ F.carry Γ u₀ = fun _ => 0 from h0] at this
    exact (DFunLike.congr_fun (this.unique (hasFDerivAt_const 0 c)) v :)
  have hsee : ∀ v, N v = N (F.scale 0 v) := by
    intro v
    have h1 : HasFDerivAt (F.carry Γ u₀) (N.comp (F.scaleMap 0)) c := by
      have hN' : HasFDerivAt (F.carry Γ u₀)
          (fderiv ℝ (F.carry Γ u₀) (F.scale 0 c)) (F.scale 0 c) :=
        ((F.contDiff_carry Γ u₀).differentiable (by simp) _).hasFDerivAt
      have he : F.carry Γ u₀ ∘ F.scaleMap 0 = F.carry Γ u₀ :=
        funext fun c => F.carry_scale Γ u₀ 0 c
      have h2 : HasFDerivAt (F.carry Γ u₀ ∘ F.scaleMap 0)
          ((fderiv ℝ (F.carry Γ u₀) (F.scale 0 c)).comp (F.scaleMap 0)) c :=
        hN'.comp c (F.scaleMap 0).hasFDerivAt
      rw [he] at h2
      rw [show N = _ from h2.fderiv]
      refine h2.congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
      simp [scaleMap_apply, scale_scale]
    exact (DFunLike.congr_fun (hN.unique h1) v :)
  have hNN : ∀ v, N (N v) = 0 := fun v => by rw [hsee, hscreen, map_zero]
  have hd : fderiv ℝ (F.config (Γ.curve u₀) 1) c = ContinuousLinearMap.id ℝ _ + N := by
    rw [funext (F.config_one_eq Γ u₀)]
    exact ((hasFDerivAt_id c).add hN).fderiv
  rw [hd]
  have := det_pos_of_invertible (f := fun r : ℝ => ContinuousLinearMap.id ℝ _ + r • N)
    isPreconnected_univ (by fun_prop) (fun r _ => (injective_iff_map_eq_zero _).2 fun v hv => ?_)
    (mem_univ (0 : ℝ)) (add_eq_left.2 (zero_smul ℝ N)) (mem_univ (1 : ℝ))
  · simpa using this
  · simp only [_root_.add_apply, ContinuousLinearMap.id_apply, _root_.smul_apply] at hv
    have h2 : N v = 0 := by
      have := congrArg N hv
      simpa [map_add, map_smul, hNN] using this
    simpa [h2] using hv

end Face

end Jacobi.Invariance
