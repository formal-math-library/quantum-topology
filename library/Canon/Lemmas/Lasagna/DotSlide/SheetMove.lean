/-
Supported families of four-space which keep a plane and a direction normal to it.
-/
import Canon.Lemmas.Manifold.GermExtension
import Canon.Lemmas.Manifold.SupportedPerturbation
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Motions of a framed plane

The model of a framed sheet is the plane `x₂ = x₃ = 0` of `ℝ⁴` with the field `e₂`.  A sheet
family is a supported family of diffeomorphisms which keeps the plane and carries the field into
the hyperplane `x₃ = 0`; then it keeps the orientation of the plane and carries the field to a
positive multiple of itself modulo the plane.  Near a point of the plane every map with these
properties is the last stage of such a family, with support as small as we like.

## Main definitions and results

* `Lasagna.DotSlide.IsSheetFamily O Θ`: a sheet family supported in `O`.
* `Lasagna.DotSlide.IsSheetLinear A`: its linear stages.
* `Lasagna.DotSlide.exists_sheetFamily_affine`: contractions and translations along the plane.
* `Lasagna.DotSlide.exists_sheetFamily_linear`: linear maps.
* `Lasagna.DotSlide.exists_sheetFamily_germ`: germs with the identity as differential.
-/

open scoped ContDiff Topology
open Set Function Filter Metric

noncomputable section

namespace Lasagna.DotSlide

/-- The space `ℝ⁴`. -/
abbrev Space : Type := EuclideanSpace ℝ (Fin 4)

/-- The plane `x₂ = x₃ = 0`. -/
def flatPlane : Submodule ℝ Space where
  carrier := {x | x 2 = 0 ∧ x 3 = 0}
  add_mem' := by
    intro x y hx hy
    simp [hx.1, hx.2, hy.1, hy.2]
  zero_mem' := by simp
  smul_mem' := by
    intro c x hx
    simp [hx.1, hx.2]

theorem mem_flatPlane {x : Space} : x ∈ flatPlane ↔ x 2 = 0 ∧ x 3 = 0 := Iff.rfl

/-- The hyperplane `x₃ = 0`. -/
def flatHyperplane : Submodule ℝ Space where
  carrier := {x | x 3 = 0}
  add_mem' := by
    intro x y (hx : x 3 = 0) (hy : y 3 = 0)
    show (x + y) 3 = 0
    simp [hx, hy]
  zero_mem' := by simp
  smul_mem' := by
    intro c x (hx : x 3 = 0)
    show (c • x) 3 = 0
    simp [hx]

theorem mem_flatHyperplane {x : Space} : x ∈ flatHyperplane ↔ x 3 = 0 := Iff.rfl

/-- The field normal to the plane. -/
def planeNormal : Space := EuclideanSpace.single 2 1

theorem planeNormal_mem : planeNormal ∈ flatHyperplane := by
  simp [mem_flatHyperplane, planeNormal]

/-- The determinant of the first two coordinates of two vectors. -/
def planeDet (a b : Space) : ℝ := a 0 * b 1 - a 1 * b 0

/-- A vector of the plane is the combination of the first two unit vectors. -/
theorem eq_combination_of_mem {x : Space} (hx : x ∈ flatPlane) :
    x = x 0 • EuclideanSpace.single 0 (1 : ℝ) + x 1 • EuclideanSpace.single 1 1 := by
  ext i
  fin_cases i <;> simp [hx.1, hx.2]

/-- The plane determinant after a linear map. -/
theorem planeDet_map (L : Space →ₗ[ℝ] Space) {a b : Space} (ha : a ∈ flatPlane)
    (hb : b ∈ flatPlane) :
    planeDet (L a) (L b) = planeDet (L (EuclideanSpace.single 0 1))
      (L (EuclideanSpace.single 1 1)) * planeDet a b := by
  rw [eq_combination_of_mem ha, eq_combination_of_mem hb]
  simp [planeDet]
  ring

/-- A linear map which maps a submodule into itself injectively maps it onto itself. -/
theorem exists_preimage_mem {A : Submodule ℝ Space} {L : Space →ₗ[ℝ] Space} (hinj : Injective L)
    (h : ∀ a ∈ A, L a ∈ A) {v : Space} (hv : v ∈ A) : ∃ a ∈ A, L a = v := by
  obtain ⟨a, ha⟩ := (LinearMap.injective_iff_surjective (f := L.restrict h)).1
    (fun x y e => Subtype.ext (hinj (congrArg Subtype.val e))) ⟨v, hv⟩
  exact ⟨a, a.2, congrArg Subtype.val ha⟩

/-- The differential of a map which carries a subspace into itself does so as well. -/
theorem fderiv_mem_of_mapsTo {A : Submodule ℝ Space} {f : Space → Space} {x : Space}
    (hf : DifferentiableAt ℝ f x) (hx : x ∈ A) (h : ∀ᶠ y in 𝓝 x, y ∈ A → f y ∈ A)
    {a : Space} (ha : a ∈ A) : fderiv ℝ f x a ∈ A := by
  have hc : Tendsto (fun s : ℝ => x + s • a) (𝓝 0) (𝓝 x) := by
    have h' : Continuous fun s : ℝ => x + s • a := by fun_prop
    simpa using h'.tendsto 0
  have hd : HasDerivAt (fun s : ℝ => f (x + s • a)) (fderiv ℝ f x a) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • a) a 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const a).const_add x
    exact HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hf.hasFDerivAt h1 (by simp)
  have hmem : ∀ᶠ s in 𝓝[≠] (0 : ℝ), slope (fun s : ℝ => f (x + s • a)) 0 s ∈ A := by
    filter_upwards [(hc.eventually h).filter_mono nhdsWithin_le_nhds] with s hs
    rw [slope_def_module]
    simp only [zero_smul, add_zero, sub_zero]
    exact A.smul_mem _ (A.sub_mem (hs (A.add_mem hx (A.smul_mem s ha)))
      (h.self_of_nhds hx))
  exact (Submodule.closed_of_finiteDimensional A).mem_of_tendsto
    (hasDerivAt_iff_tendsto_slope.1 hd) hmem

/-- A linear map which keeps the plane, its orientation and the field modulo the plane up to a
positive factor, and has positive determinant. -/
structure IsSheetLinear (A : Space →L[ℝ] Space) : Prop where
  /-- The plane is kept. -/
  mem : ∀ a ∈ flatPlane, A a ∈ flatPlane
  /-- The field stays in the hyperplane. -/
  normal : A planeNormal 3 = 0
  /-- The orientation of the plane is kept. -/
  planeDet_pos : 0 < planeDet (A (EuclideanSpace.single 0 1)) (A (EuclideanSpace.single 1 1))
  /-- The field is turned to the same side. -/
  normal_pos : 0 < A planeNormal 2
  /-- The last diagonal entry is positive. -/
  last_pos : 0 < A (EuclideanSpace.single 3 1) 3

/-- A **sheet family**: a supported family which keeps the plane and carries the field into the
hyperplane `x₃ = 0`. -/
structure IsSheetFamily (O : Set Space) (Θ : ℝ → Space → Space) : Prop where
  /-- The family is supported in `O`. -/
  supported : Manifold.IsSupportedFamily O Θ
  /-- The plane is kept. -/
  mem_iff : ∀ t x, Θ t x ∈ flatPlane ↔ x ∈ flatPlane
  /-- The field stays in the hyperplane. -/
  normal : ∀ t, ∀ x ∈ flatPlane, fderiv ℝ (Θ t) x planeNormal 3 = 0

namespace IsSheetFamily

variable {O O' : Set Space} {Θ Θ' : ℝ → Space → Space}

/-- Every stage is differentiable. -/
theorem differentiableAt (h : IsSheetFamily O Θ) (t : ℝ) (x : Space) :
    DifferentiableAt ℝ (Θ t) x :=
  ((h.supported.contDiff t).differentiable (by simp)).differentiableAt

/-- The differentials keep the plane. -/
theorem fderiv_mem (h : IsSheetFamily O Θ) (t : ℝ) {x a : Space} (hx : x ∈ flatPlane)
    (ha : a ∈ flatPlane) : fderiv ℝ (Θ t) x a ∈ flatPlane :=
  fderiv_mem_of_mapsTo (h.differentiableAt t x) hx
    (Eventually.of_forall fun y => (h.mem_iff t y).2) ha

/-- The identity. -/
theorem refl (O : Set Space) : IsSheetFamily O fun _ x => x :=
  ⟨Manifold.IsSupportedFamily.refl O, fun _ _ => Iff.rfl, fun t x _ => by
    simpa [fderiv_fun_id] using mem_flatHyperplane.1 planeNormal_mem⟩

/-- A family supported in a set is supported in every larger set. -/
theorem mono (h : IsSheetFamily O Θ) (hO : O ⊆ O') : IsSheetFamily O' Θ :=
  ⟨h.supported.mono hO, h.mem_iff, h.normal⟩

/-- A positive function at time zero which never vanishes is positive. -/
private theorem pos_of_ne_zero {u : ℝ → ℝ} (hc : Continuous u) (h0 : 0 < u 0)
    (hne : ∀ s, u s ≠ 0) (t : ℝ) : 0 < u t := by
  by_contra hle
  have hle := not_lt.1 hle
  rcases le_total 0 t with ht | ht
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc' ht hc.continuousOn ⟨hle, h0.le⟩
    exact hne s hs
  · obtain ⟨s, -, hs⟩ := intermediate_value_Icc ht hc.continuousOn ⟨hle, h0.le⟩
    exact hne s hs

/-- The differential at a point depends continuously on the time. -/
theorem continuous_fderiv (h : IsSheetFamily O Θ) (x : Space) :
    Continuous fun t => fderiv ℝ (Θ t) x :=
  (ContDiff.fderiv (f := Θ) (g := fun _ : ℝ => x) (n := 0) (m := 1)
    (h.supported.1.of_le (by simp)) contDiff_const (by norm_num)).continuous

/-- The field is turned to the same side. -/
theorem normal_pos (h : IsSheetFamily O Θ) (t : ℝ) {x : Space} (hx : x ∈ flatPlane) :
    0 < fderiv ℝ (Θ t) x planeNormal 2 := by
  refine pos_of_ne_zero (u := fun s => fderiv ℝ (Θ s) x planeNormal 2) ?_ ?_ (fun s e => ?_) t
  · exact (EuclideanSpace.proj (2 : Fin 4)).continuous.comp
      ((h.continuous_fderiv x).clm_apply continuous_const)
  · rw [show Θ 0 = id from funext h.supported.2.1, fderiv_id]
    simp [planeNormal]
  · obtain ⟨a, ha, he⟩ := exists_preimage_mem (L := (fderiv ℝ (Θ s) x : Space →ₗ[ℝ] Space))
      (h.supported.bijective_fderiv s x).1 (fun a ha => h.fderiv_mem s hx ha)
      (v := fderiv ℝ (Θ s) x planeNormal) ⟨e, h.normal s x hx⟩
    have := (h.supported.bijective_fderiv s x).1 he
    rw [this] at ha
    simp [mem_flatPlane, planeNormal] at ha

/-- The orientation of the plane is kept. -/
theorem planeDet_pos (h : IsSheetFamily O Θ) (t : ℝ) {x a b : Space} (hx : x ∈ flatPlane)
    (ha : a ∈ flatPlane) (hb : b ∈ flatPlane) (hab : 0 < planeDet a b) :
    0 < planeDet (fderiv ℝ (Θ t) x a) (fderiv ℝ (Θ t) x b) := by
  refine pos_of_ne_zero (u := fun s => planeDet (fderiv ℝ (Θ s) x a) (fderiv ℝ (Θ s) x b)) ?_ ?_
    (fun s e => ?_) t
  · have hp : ∀ (i : Fin 4) (v : Space), Continuous fun s => fderiv ℝ (Θ s) x v i := fun i v =>
      (EuclideanSpace.proj i).continuous.comp ((h.continuous_fderiv x).clm_apply continuous_const)
    exact ((hp 0 a).mul (hp 1 b)).sub ((hp 1 a).mul (hp 0 b))
  · rwa [show Θ 0 = id from funext h.supported.2.1, fderiv_id]
  · set L : Space →ₗ[ℝ] Space := ↑(fderiv ℝ (Θ s) x)
    have e' : planeDet (L (EuclideanSpace.single 0 1)) (L (EuclideanSpace.single 1 1)) *
        planeDet a b = 0 := (planeDet_map L ha hb).symm.trans e
    have h0 : EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
    have h1 : EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane := by simp [mem_flatPlane]
    have hinj : Injective L := (h.supported.bijective_fderiv s x).1
    obtain ⟨p, hp, hpe⟩ := exists_preimage_mem hinj (fun y hy => h.fderiv_mem s hx hy) h0
    obtain ⟨q, hq, hqe⟩ := exists_preimage_mem hinj (fun y hy => h.fderiv_mem s hx hy) h1
    have e2 := planeDet_map L hp hq
    rw [hpe, hqe, show planeDet (EuclideanSpace.single (0 : Fin 4) (1 : ℝ))
      (EuclideanSpace.single 1 1) = 1 by simp [planeDet]] at e2
    rcases mul_eq_zero.1 e' with h' | h'
    · rw [h', zero_mul] at e2
      exact one_ne_zero e2
    · exact hab.ne' h'

/-- Sheet families compose. -/
theorem comp (h' : IsSheetFamily O Θ') (h : IsSheetFamily O Θ) :
    IsSheetFamily O fun t x => Θ' t (Θ t x) := by
  refine ⟨h'.supported.comp h.supported, fun t x => (h'.mem_iff t _).trans (h.mem_iff t x),
    fun t x hx => ?_⟩
  have hd : fderiv ℝ (fun x => Θ' t (Θ t x)) x =
      (fderiv ℝ (Θ' t) (Θ t x)).comp (fderiv ℝ (Θ t) x) :=
    fderiv_comp x (h'.differentiableAt t _) (h.differentiableAt t x)
  have hy := (h.mem_iff t x).2 hx
  set v := fderiv ℝ (Θ t) x planeNormal
  have hv : v - v 2 • planeNormal ∈ flatPlane := by
    simp [mem_flatPlane, planeNormal, show v 3 = 0 from h.normal t x hx]
  have hw := h'.fderiv_mem t hy hv
  rw [hd, ContinuousLinearMap.comp_apply]
  have h3 : (fderiv ℝ (Θ' t) (Θ t x) (v - v 2 • planeNormal)) 3 = 0 := hw.2
  rw [map_sub, map_smul] at h3
  simpa [h'.normal t _ hy] using h3

end IsSheetFamily

/-- A family which keeps the plane and the hyperplane is a sheet family. -/
theorem isSheetFamily_of_keeps {O : Set Space} {Θ : ℝ → Space → Space}
    (h : Manifold.IsSupportedFamily O Θ) (hp : ∀ t x, Θ t x ∈ flatPlane ↔ x ∈ flatPlane)
    (hh : ∀ t x, Θ t x ∈ flatHyperplane ↔ x ∈ flatHyperplane) : IsSheetFamily O Θ :=
  ⟨h, hp, fun t _ hx => fderiv_mem_of_mapsTo
    ((h.contDiff t).differentiable (by simp)).differentiableAt (mem_flatHyperplane.2 hx.2)
    (Eventually.of_forall fun y => (hh t y).2) planeNormal_mem⟩

/-- **Affine motions.**  A path of linear maps which keep the plane and the hyperplane, with
shifts along the plane, that starts at the identity and moves a compact set inside an open set, is
followed near the compact set by a sheet family supported in the open set. -/
theorem exists_sheetFamily_affine {K O : Set Space} (hK : IsCompact K) (hO : IsOpen O)
    (A : ℝ → Space →ₗ[ℝ] Space) (w : ℝ → Space)
    (hsm : ContDiff ℝ ∞ fun q : ℝ × Space => A q.1 q.2 + w q.1)
    (h0 : ∀ x, A 0 x + w 0 = x) (hinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective (A s))
    (hP : ∀ s, ∀ a ∈ flatPlane, A s a ∈ flatPlane)
    (hH : ∀ s, ∀ a ∈ flatHyperplane, A s a ∈ flatHyperplane)
    (hw : ∀ s, w s ∈ flatPlane) (hKO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, A s y + w s ∈ O) :
    ∃ Θ : ℝ → Space → Space, IsSheetFamily O Θ ∧ ∀ᶠ y in 𝓝ˢ K, Θ 1 y = A 1 y + w 1 := by
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Bijective (fderiv ℝ (fun y => A s y + w s) y) := fun s hs y _ => by
    have hd : HasFDerivAt (fun y => A s y + w s) (LinearMap.toContinuousLinearMap (A s)) y :=
      ((LinearMap.toContinuousLinearMap (A s)).hasFDerivAt (x := y)).add_const (w s)
    rw [hd.fderiv]
    exact ⟨hinj s hs, LinearMap.injective_iff_surjective.1 (hinj s hs)⟩
  obtain ⟨Θ, τ, hΘ, -, hkeep, -, -, hτ1, -, hag⟩ :=
    Manifold.exists_supportedFamily_extending_keeping (V := ∅) hK isOpen_univ (subset_univ K)
      (f := fun s y => A s y + w s) (hsm.contDiffOn) (fun y _ => h0 y) hO isOpen_empty
      (fun s y hy => hy.1.elim) (fun s hs y _ y' _ e => hinj s hs (add_right_cancel e)) hder
      fun s hs y hy => Or.inl (hKO s hs y hy)
  have hiff : ∀ (B : Submodule ℝ Space), (∀ s, ∀ a ∈ B, A s a ∈ B) → (∀ s, w s ∈ B) →
      ∀ r ∈ Icc (0 : ℝ) 1, ∀ y ∈ (univ : Set Space), A r y + w r ∈ B ↔ y ∈ B := by
    refine fun B hB hwB r hr y _ => ⟨fun hy => ?_, fun hy => B.add_mem (hB r y hy) (hwB r)⟩
    obtain ⟨a, ha, he⟩ := exists_preimage_mem (hinj r hr) (hB r)
      ((B.add_mem_iff_left (hwB r)).1 hy)
    exact hinj r hr he ▸ ha
  refine ⟨Θ, isSheetFamily_of_keeps hΘ (hkeep _ (hiff _ hP hw))
    (hkeep _ (hiff _ hH fun s => mem_flatHyperplane.2 (hw s).2)), ?_⟩
  filter_upwards [hag] with y hy
  rw [hy 1, hτ1]

/-- The rotation of the plane by an angle, as a linear map of the space. -/
def planeTurn (φ : ℝ) : Space →ₗ[ℝ] Space where
  toFun x := !₂[Real.cos φ * x 0 - Real.sin φ * x 1, Real.sin φ * x 0 + Real.cos φ * x 1, x 2, x 3]
  map_add' x y := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp <;> ring

theorem planeTurn_planeTurn (φ ψ : ℝ) (x : Space) :
    planeTurn φ (planeTurn ψ x) = planeTurn (φ + ψ) x := by
  ext i
  fin_cases i <;> simp [planeTurn, Real.cos_add, Real.sin_add] <;> ring

theorem planeTurn_zero (x : Space) : planeTurn 0 x = x := by
  ext i
  fin_cases i <;> simp [planeTurn]

theorem injective_planeTurn (φ : ℝ) : Injective (planeTurn φ) :=
  LeftInverse.injective (g := planeTurn (-φ)) fun x => by
    rw [planeTurn_planeTurn, neg_add_cancel, planeTurn_zero]

theorem planeTurn_mem (φ : ℝ) {a : Space} (ha : a ∈ flatPlane) : planeTurn φ a ∈ flatPlane := by
  simp [mem_flatPlane, planeTurn, ha.1, ha.2]

/-- **Linear motions.**  A linear map of the sheet group is the last stage, near the origin, of a
sheet family supported in any neighbourhood of the origin. -/
theorem exists_sheetFamily_linear {A : Space →L[ℝ] Space} (hA : IsSheetLinear A) {O : Set Space}
    (hO : IsOpen O) (h0 : (0 : Space) ∈ O) :
    ∃ Θ : ℝ → Space → Space, IsSheetFamily O Θ ∧ ∀ᶠ y in 𝓝 (0 : Space), Θ 1 y = A y := by
  obtain ⟨hmem, hn, hdet, hn2, hl⟩ := hA
  set z : ℂ := ⟨A (EuclideanSpace.single 0 1) 0, A (EuclideanSpace.single 0 1) 1⟩ with hz
  have hm0 := hmem _ (show EuclideanSpace.single (0 : Fin 4) (1 : ℝ) ∈ flatPlane by
    simp [mem_flatPlane])
  have hm1 := hmem _ (show EuclideanSpace.single (1 : Fin 4) (1 : ℝ) ∈ flatPlane by
    simp [mem_flatPlane])
  have hz0 : z ≠ 0 := fun e => by
    have e0 := congrArg Complex.re e
    have e1 := congrArg Complex.im e
    simp [hz] at e0 e1
    simp [planeDet, e0, e1] at hdet
  have hr : 0 < ‖z‖ := norm_pos_iff.2 hz0
  set φ := z.arg
  set T : Space →ₗ[ℝ] Space := (planeTurn (-φ)).comp (A : Space →ₗ[ℝ] Space)
  have hT : ∀ x i, T x i = planeTurn (-φ) (A x) i := fun _ _ => rfl
  -- the entries of `T`
  have hcos : Real.cos φ * ‖z‖ = A (EuclideanSpace.single 0 1) 0 := by
    rw [Complex.cos_arg hz0, div_mul_cancel₀ _ hr.ne', hz]
  have hsin : Real.sin φ * ‖z‖ = A (EuclideanSpace.single 0 1) 1 := by
    rw [Complex.sin_arg, div_mul_cancel₀ _ hr.ne', hz]
  have hcs := Real.cos_sq_add_sin_sq φ
  set e : Fin 4 → Space := fun j => EuclideanSpace.single j 1
  have t00 : T (e 0) 0 = ‖z‖ := by
    rw [hT]
    simp [planeTurn, e, ← hcos, ← hsin]
    linear_combination ‖z‖ * hcs
  have t10 : T (e 0) 1 = 0 := by
    rw [hT]
    simp [planeTurn, e, ← hcos, ← hsin]
    ring
  have t11 : 0 < T (e 1) 1 := by
    have e1 : planeDet (A (e 0)) (A (e 1)) = ‖z‖ * T (e 1) 1 := by
      rw [hT]
      simp [planeTurn, planeDet, e, ← hcos, ← hsin]
      ring
    exact pos_of_mul_pos_right (e1 ▸ hdet) hr.le
  have hsum : ∀ x : Space, x = x 0 • e 0 + x 1 • e 1 + x 2 • e 2 + x 3 • e 3 := fun x => by
    ext i
    fin_cases i <;> simp [e]
  have hTi : ∀ x i, T x i =
      x 0 * T (e 0) i + x 1 * T (e 1) i + x 2 * T (e 2) i + x 3 * T (e 3) i := fun x i => by
    conv_lhs => rw [hsum x]
    simp
  have t2 : ∀ x, T x 2 = x 2 * A planeNormal 2 + x 3 * T (e 3) 2 := fun x => by
    rw [hTi]
    simp [hT, planeTurn, e, hm0.1, hm1.1, planeNormal]
  have t3 : ∀ x, T x 3 = x 3 * A (e 3) 3 := fun x => by
    rw [hTi]
    simp [hT, planeTurn, e, hm0.2, hm1.2, show A (EuclideanSpace.single 2 1) 3 = 0 from hn]
  -- the path
  let B : ℝ → Space →ₗ[ℝ] Space := fun s =>
    (planeTurn (s * φ)).comp ((1 - s) • LinearMap.id + s • T)
  have hB : ∀ s x, B s x = planeTurn (s * φ) ((1 - s) • x + s • T x) := fun _ _ => rfl
  obtain ⟨r, hr0, hrO⟩ := Metric.nhds_basis_ball.mem_iff.1 (hO.mem_nhds h0)
  have hpos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ c : ℝ, 0 < c → 0 < 1 - s + s * c := fun s hs c hc => by
    rcases eq_or_lt_of_le hs.1 with rfl | h
    · simp
    · exact add_pos_of_nonneg_of_pos (sub_nonneg.2 hs.2) (mul_pos h hc)
  have hsm : ContDiff ℝ ∞ fun q : ℝ × Space => B q.1 q.2 + (fun _ : ℝ => (0 : Space)) q.1 := by
    refine ContDiff.add ?_ (contDiff_const (c := (0 : Space)))
    have hTc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => T q.2 i := fun i =>
      ((EuclideanSpace.proj i).comp (LinearMap.toContinuousLinearMap T)).contDiff.comp contDiff_snd
    have hxc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => q.2 i := fun i =>
      (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp contDiff_snd
    have hzc : ∀ i, ContDiff ℝ ∞ fun q : ℝ × Space => (1 - q.1) * q.2 i + q.1 * T q.2 i :=
      fun i => ((contDiff_const.sub contDiff_fst).mul (hxc i)).add (contDiff_fst.mul (hTc i))
    have hcsc : ContDiff ℝ ∞ fun q : ℝ × Space => Real.cos (q.1 * φ) :=
      Real.contDiff_cos.comp (contDiff_fst.mul contDiff_const)
    have hsnc : ContDiff ℝ ∞ fun q : ℝ × Space => Real.sin (q.1 * φ) :=
      Real.contDiff_sin.comp (contDiff_fst.mul contDiff_const)
    refine contDiff_euclidean.2 fun i => ?_
    fin_cases i
    · simpa [hB, planeTurn] using (hcsc.mul (hzc 0)).sub (hsnc.mul (hzc 1))
    · simpa [hB, planeTurn] using (hsnc.mul (hzc 0)).add (hcsc.mul (hzc 1))
    · simpa [hB, planeTurn] using hzc 2
    · simpa [hB, planeTurn] using hzc 3
  have hinjB : ∀ s ∈ Icc (0 : ℝ) 1, Injective (B s) := by
    intro s hs
    refine (injective_planeTurn _).comp ((injective_iff_map_eq_zero _).2 fun x hx => ?_)
    have hi : ∀ i, (1 - s) * x i + s * T x i = 0 := fun i => by
      have := congrArg (fun y : Space => y i) hx
      simpa using this
    have x3 : x 3 = 0 := by
      have h3 := hi 3
      rw [t3] at h3
      exact (mul_eq_zero.1 (by linear_combination h3 :
        (1 - s + s * A (e 3) 3) * x 3 = 0)).resolve_left (hpos s hs _ hl).ne'
    have x2 : x 2 = 0 := by
      have h2 := hi 2
      rw [t2, x3] at h2
      exact (mul_eq_zero.1 (by linear_combination h2 :
        (1 - s + s * A planeNormal 2) * x 2 = 0)).resolve_left (hpos s hs _ hn2).ne'
    have x1 : x 1 = 0 := by
      have h1 := hi 1
      rw [hTi, x2, x3, t10] at h1
      exact (mul_eq_zero.1 (by linear_combination h1 :
        (1 - s + s * T (e 1) 1) * x 1 = 0)).resolve_left (hpos s hs _ t11).ne'
    have x0 : x 0 = 0 := by
      have h0' := hi 0
      rw [hTi, x1, x2, x3, t00] at h0'
      exact (mul_eq_zero.1 (by linear_combination h0' :
        (1 - s + s * ‖z‖) * x 0 = 0)).resolve_left (hpos s hs _ hr).ne'
    ext i
    fin_cases i <;> simp [x0, x1, x2, x3]
  have hPB : ∀ s, ∀ a ∈ flatPlane, B s a ∈ flatPlane := by
    intro s a ha
    have hTa : T a ∈ flatPlane := by
      constructor
      · rw [t2, ha.1, ha.2]; simp
      · rw [t3, ha.2]; simp
    rw [hB]
    exact planeTurn_mem _ (flatPlane.add_mem (flatPlane.smul_mem _ ha) (flatPlane.smul_mem _ hTa))
  have hHB : ∀ s, ∀ a ∈ flatHyperplane, B s a ∈ flatHyperplane := by
    intro s a ha
    have ha3 : a 3 = 0 := ha
    rw [mem_flatHyperplane, hB]
    simp [planeTurn, t3, ha3]
  obtain ⟨Θ, hΘ, hag⟩ := exists_sheetFamily_affine (K := {(0 : Space)}) (O := ball 0 r)
    isCompact_singleton isOpen_ball B (fun _ => 0) hsm
    (fun x => by simp [hB, planeTurn_zero]) hinjB hPB hHB
    (fun _ => flatPlane.zero_mem) (fun s _ y hy => by
      rw [mem_singleton_iff.1 hy]; simpa using hr0)
  refine ⟨Θ, hΘ.mono hrO, ?_⟩
  rw [nhdsSet_singleton] at hag
  filter_upwards [hag] with y hy
  rw [hy, add_zero, hB, one_mul, sub_self, zero_smul, zero_add, one_smul]
  show planeTurn φ (planeTurn (-φ) (A y)) = A y
  rw [planeTurn_planeTurn, add_neg_cancel, planeTurn_zero]

/-- The point of the plane under a point. -/
def planeFoot (x : Space) : Space := !₂[x 0, x 1, 0, 0]

/-- **Straightening a germ.**  A map with the identity as differential at the origin which keeps
the plane and carries the field into the hyperplane is, near the origin, the last stage of a
sheet family supported in any neighbourhood. -/
theorem exists_sheetFamily_germ {G : Space → Space} {W : Set Space} (hW : IsOpen W)
    (h0W : (0 : Space) ∈ W) (hG : ContDiffOn ℝ ∞ G W) (hG0 : G 0 = 0)
    (hd0 : fderiv ℝ G 0 = ContinuousLinearMap.id ℝ Space)
    (hP : ∀ x ∈ W, x ∈ flatPlane → G x ∈ flatPlane)
    (hn : ∀ x ∈ W, x ∈ flatPlane → fderiv ℝ G x planeNormal 3 = 0) {O : Set Space}
    (hO : IsOpen O) (h0 : (0 : Space) ∈ O) :
    ∃ Θ : ℝ → Space → Space, IsSheetFamily O Θ ∧ ∀ᶠ y in 𝓝 (0 : Space), Θ 1 y = G y := by
  classical
  let χ : ContDiffBump (0 : Space) := ⟨1, 2, one_pos, one_lt_two⟩
  obtain ⟨C₀, hC₀⟩ := (χ.contDiff (n := ⊤)).continuous_fderiv (by simp)
    |>.bounded_above_of_compact_support (χ.hasCompactSupport.fderiv ℝ)
  have hC0 : 0 ≤ C₀ := (norm_nonneg _).trans (hC₀ 0)
  set η : ℝ := 1 / (2 * (2 * C₀ + 1))
  have hη : 0 < η := by positivity
  set E : Space → Space := fun x => G x - x with hE
  have hEd : ∀ x ∈ W, HasFDerivAt E (fderiv ℝ G x - ContinuousLinearMap.id ℝ Space) x := fun x hx =>
    (((hG.contDiffAt (hW.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt).sub (hasFDerivAt_id x)
  have hsmall : ∀ᶠ x in 𝓝 (0 : Space),
      x ∈ W ∧ x ∈ O ∧ ‖fderiv ℝ G x - ContinuousLinearMap.id ℝ Space‖ < η := by
    refine (hW.eventually_mem h0W).and ((hO.eventually_mem h0).and ?_)
    have hc : ContinuousAt (fun x => ‖fderiv ℝ G x - ContinuousLinearMap.id ℝ Space‖) 0 :=
      (((hG.continuousOn_fderiv_of_isOpen hW (by simp)).continuousAt (hW.mem_nhds h0W)).sub
        continuousAt_const).norm
    exact hc.eventually_lt continuousAt_const (by simpa [hd0] using hη)
  obtain ⟨R, hR, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hsmall
  set r : ℝ := R / 2
  have hr : 0 < r := half_pos hR
  let ψ : Space → ℝ := fun x => χ (r⁻¹ • x)
  have hψsm : ContDiff ℝ ∞ ψ := χ.contDiff.comp (contDiff_id.const_smul r⁻¹)
  have hψ0 : ∀ x ∉ closedBall (0 : Space) R, ψ x = 0 := fun x hx => by
    refine χ.zero_of_le_dist ?_
    rw [mem_closedBall_zero_iff, not_le] at hx
    rw [dist_zero_right, norm_smul, norm_inv, Real.norm_of_nonneg hr.le, inv_mul_eq_div,
      le_div_iff₀ hr]
    show (2 : ℝ) * (R / 2) ≤ ‖x‖
    linarith
  let g : Space → Space := fun x => if x ∈ W then ψ x • E x else 0
  have hgW : ∀ x ∈ W, g x = ψ x • E x := fun x hx => if_pos hx
  have hg0 : ∀ x ∉ closedBall (0 : Space) R, g x = 0 := fun x hx => by
    simp only [g, hψ0 x hx, zero_smul, ite_self]
  have hRW : closedBall (0 : Space) R ⊆ W := fun x hx => (hball hx).1
  have hgsm : ContDiff ℝ ∞ g := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ W
    · refine ((hψsm.contDiffAt).smul ((hG.contDiffAt (hW.mem_nhds hx)).sub contDiffAt_id))
        |>.congr_of_eventuallyEq ?_
      filter_upwards [hW.mem_nhds hx] with y hy using hgW y hy
    · refine contDiffAt_const (c := (0 : Space)) |>.congr_of_eventuallyEq ?_
      filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hx (hRW h)] with y hy
      exact hg0 y hy
  have hgd : ∀ x ∈ W, ∀ v, fderiv ℝ g x v =
      ψ x • (fderiv ℝ G x v - v) + fderiv ℝ ψ x v • E x := fun x hx v => by
    have e : g =ᶠ[𝓝 x] fun y => ψ y • E y := by
      filter_upwards [hW.mem_nhds hx] with y hy using hgW y hy
    rw [e.fderiv_eq, show (fun y => ψ y • E y) = ψ • E from rfl,
      ((hψsm.differentiable (by simp) x).hasFDerivAt.smul (hEd x hx)).fderiv]
    simp
  have hψd : ∀ x, ‖fderiv ℝ ψ x‖ ≤ C₀ / r := fun x => by
    have h1 : HasFDerivAt ψ ((fderiv ℝ χ (r⁻¹ • x)).comp (r⁻¹ • ContinuousLinearMap.id ℝ Space))
        x :=
      ((χ.contDiff (n := ⊤)).differentiable (by simp) _).hasFDerivAt.comp x
        ((hasFDerivAt_id x).const_smul r⁻¹)
    rw [h1.fderiv, div_eq_mul_inv]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul (hC₀ _) ?_ (norm_nonneg _) hC0)
    rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right (by positivity) ContinuousLinearMap.norm_id_le
  have hbound : ∀ x, ‖fderiv ℝ g x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ closedBall (0 : Space) R
    · have hEx : ‖E x‖ ≤ η * R := by
        have hm := (convex_closedBall (0 : Space) R).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (f := E) (f' := fun y => fderiv ℝ G y - ContinuousLinearMap.id ℝ Space)
          (fun y hy => (hEd y (hball hy).1).hasFDerivWithinAt) (fun y hy => (hball hy).2.2.le)
          (mem_closedBall_self hR.le) hx
        simp only [hE, hG0, sub_zero] at hm
        exact hm.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hx) hη.le)
      refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun v => ?_
      rw [hgd x (hball hx).1]
      refine (norm_add_le _ _).trans ?_
      have h1 : ‖ψ x • (fderiv ℝ G x v - v)‖ ≤ η * ‖v‖ := by
        rw [norm_smul, Real.norm_of_nonneg χ.nonneg]
        have h1' : ‖fderiv ℝ G x v - v‖ ≤ η * ‖v‖ := by
          refine le_trans ?_ (mul_le_mul_of_nonneg_right (hball hx).2.2.le (norm_nonneg v))
          exact ((fderiv ℝ G x - ContinuousLinearMap.id ℝ Space).le_opNorm v)
        exact le_trans (mul_le_of_le_one_left (norm_nonneg _) χ.le_one) h1'
      have h2 : ‖fderiv ℝ ψ x v • E x‖ ≤ 2 * C₀ * η * ‖v‖ := by
        rw [norm_smul]
        refine (mul_le_mul ((fderiv ℝ ψ x).le_of_opNorm_le (hψd x) v) hEx (norm_nonneg _)
          (by positivity)).trans_eq ?_
        have hR' : R = 2 * r := by simp only [r]; ring
        rw [hR']
        field_simp
      have hηe : η * (2 * C₀ + 1) = 1 / 2 := by
        simp only [η]; field_simp
      calc ‖ψ x • (fderiv ℝ G x v - v)‖ + ‖fderiv ℝ ψ x v • E x‖
          ≤ η * ‖v‖ + 2 * C₀ * η * ‖v‖ := add_le_add h1 h2
        _ = η * (2 * C₀ + 1) * ‖v‖ := by ring
        _ = 1 / 2 * ‖v‖ := by rw [hηe]
    · have e : g =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hx] with y hy using hg0 y hy
      rw [e.fderiv_eq, fderiv_fun_const]
      simp
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ t, σ t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hdt : ∀ t x, fderiv ℝ (fun y => σ t • g y) x = σ t • fderiv ℝ g x := fun t x =>
    fderiv_fun_const_smul (hgsm.differentiable (by simp) x) (σ t)
  have hbt : ∀ t x, ‖fderiv ℝ (fun y => σ t • g y) x‖₊ ≤ 1 / 2 := fun t x => by
    rw [← NNReal.coe_le_coe, coe_nnnorm, hdt, norm_smul, Real.norm_of_nonneg (hσ t).1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hσ t).2).trans (by simpa using hbound x)
  have hfam := Manifold.isSupportedFamily_add (O := O) (g := fun t x => σ t • g x)
    ((Real.smoothTransition.contDiff.comp contDiff_fst).smul (hgsm.comp contDiff_snd))
    (fun x => by simp [σ]) (isCompact_closedBall 0 R) (fun x hx => (hball hx).2.1)
    (fun t x hx => by simp [hg0 x hx]) hbt
  have hgP : ∀ x ∈ flatPlane, g x ∈ flatPlane := fun x hx => by
    simp only [g]
    split_ifs with hxW
    · exact flatPlane.smul_mem _ (flatPlane.sub_mem (hP x hxW hx) hx)
    · exact flatPlane.zero_mem
  refine ⟨_, ⟨hfam, fun t x => ⟨fun hx => ?_,
    fun hx => flatPlane.add_mem hx (flatPlane.smul_mem _ (hgP x hx))⟩, fun t x hx => ?_⟩, ?_⟩
  · have hf : planeFoot x ∈ flatPlane := by simp [mem_flatPlane, planeFoot]
    have hfx := hgP _ hf
    have hlip : ‖g x - g (planeFoot x)‖ ≤ 1 / 2 * ‖x - planeFoot x‖ :=
      convex_univ.norm_image_sub_le_of_norm_fderiv_le (fun y _ => hgsm.differentiable (by simp) y)
        (fun y _ => hbound y) (mem_univ _) (mem_univ _)
    have key : ‖x - planeFoot x‖ ≤ ‖g x - g (planeFoot x)‖ := by
      refine le_trans ?_ (mul_le_of_le_one_left (norm_nonneg _) (hσ t).2)
      rw [show σ t * ‖g x - g (planeFoot x)‖ = ‖σ t • (g x - g (planeFoot x))‖ by
        rw [norm_smul, Real.norm_of_nonneg (hσ t).1]]
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt ?_
      have e2 : σ t * g x 2 = -x 2 := by
        have := hx.1
        simp at this
        linarith
      have e3 : σ t * g x 3 = -x 3 := by
        have := hx.2
        simp at this
        linarith
      have h2 : (σ t • (g x - g (planeFoot x))) 2 = -x 2 := by
        simpa [hfx.1] using e2
      have h3 : (σ t • (g x - g (planeFoot x))) 3 = -x 3 := by
        simpa [hfx.2] using e3
      simp only [Fin.sum_univ_four, h2, h3, norm_neg]
      simp [planeFoot]
      positivity
    have h0 : ‖x - planeFoot x‖ ≤ 0 := by linarith [norm_nonneg (x - planeFoot x)]
    rw [sub_eq_zero.1 (norm_le_zero_iff.1 h0)]
    exact hf
  · have hd : fderiv ℝ (fun y => y + σ t • g y) x planeNormal =
        planeNormal + σ t • fderiv ℝ g x planeNormal := by
      rw [fderiv_fun_add (f := fun y => y) differentiableAt_fun_id
        ((hgsm.differentiable (by simp) x).fun_const_smul (σ t)), fderiv_fun_id, hdt]
      rfl
    rw [hd]
    have hg3 : fderiv ℝ g x planeNormal 3 = 0 := by
      by_cases hxW : x ∈ W
      · rw [hgd x hxW]
        simp [hn x hxW hx, mem_flatHyperplane.1 planeNormal_mem, hE, hx.2, (hP x hxW hx).2]
      · have e : g =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds fun h => hxW (hRW h)] with y hy
          exact hg0 y hy
        rw [e.fderiv_eq, fderiv_fun_const]
        simp
    simp [hg3, mem_flatHyperplane.1 planeNormal_mem]
  · filter_upwards [hW.mem_nhds h0W, Metric.closedBall_mem_nhds 0 hr] with y hyW hy
    have hψ1 : ψ y = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hr.le,
        inv_mul_eq_div, div_le_iff₀ hr]
      simpa [χ] using mem_closedBall_zero_iff.1 hy)
    show y + σ 1 • g y = G y
    rw [show σ 1 = 1 from Real.smoothTransition.one_of_one_le le_rfl, one_smul, hgW y hyW, hψ1,
      one_smul, hE, add_sub_cancel]

end Lasagna.DotSlide

end
