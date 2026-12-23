/-
Bundles of quaternion algebras which are quotients of trivial ones.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.BundleMapCurvature
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.FrameBundle

/-!
# Quotients of trivial bundles

Let a finite group act freely on a framed manifold `N`, and on the quaternions by conjugation with
unit quaternions which multiply up to sign.  The sections of the quotient of the trivial bundle over
`N` are the functions on `N` which the group carries along.

## Main definitions

* `FurtherProofs.InstantonKnot.TwistedCover F he q`: the bundle `F` is such a quotient.
* `FurtherProofs.InstantonKnot.TwistedCover.pull C φ`,
  `FurtherProofs.InstantonKnot.TwistedCover.pullForm C a`: sections and one-forms as functions on
  the covering.

## Main results

* `FurtherProofs.InstantonKnot.TwistedCover.contMDiffAt_pull_iff`: smooth sections.
* `FurtherProofs.InstantonKnot.TwistedCover.isConnection_pullForm_iff`: connections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Function Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I M n} {G : Type*} [Group G] [MulAction G N]
  {e : Fin n → (x : N) → TangentSpace I' x}

/-- The bundle `F` is the quotient of the trivial bundle over the framed manifold `N` by the group
`G`, which acts on the fibres by conjugation with the quaternions `q`. -/
structure TwistedCover (F : QuaternionBundle T) (he : IsLocalFrameOn I' E' ∞ e univ)
    (q : G → ℍ[ℝ]) where
  /-- The covering. -/
  toFun : N → M
  /-- The identifications of the fibres. -/
  fibre : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]
  /-- The rotations between the frames. -/
  turn : N → Matrix (Fin n) (Fin n) ℝ
  isTwist : PropertyP.IsTwist e q
  surjective : Surjective toFun
  eq_iff (x y : N) : toFun x = toFun y ↔ ∃ g : G, g • x = y
  turn_mem (x : N) : turn x ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ
  exists_isBundleMap (x : N) : ∃ j : OpenPartialHomeomorph N M, x ∈ j.source ∧ j = toFun ∧
    (QuaternionBundle.trivial (MetricFrame.ofFrame he)).IsBundleMap F j fibre turn 0
  symm_smul (g : G) (x : N) (v : ℍ[ℝ]) :
    (fibre (g • x)).symm v = q g * (fibre x).symm v * (q g)⁻¹

namespace TwistedCover

variable {F : QuaternionBundle T} {he : IsLocalFrameOn I' E' ∞ e univ} {q : G → ℍ[ℝ]}
  (C : TwistedCover F he q) {φ : M → ℍ[ℝ]} {a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {x : N}

/-- A section as a function on the covering. -/
def pull (φ : M → ℍ[ℝ]) (x : N) : ℍ[ℝ] := (C.fibre x).symm (φ (C.toFun x))

/-- A one-form on the covering: its components along the frame. -/
def pullForm (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) (x : N) : ℍ[ℝ] :=
  formMap (C.turn x) (C.fibre x).symm (a (C.toFun x)) i

theorem toFun_smul (g : G) (x : N) : C.toFun (g • x) = C.toFun x :=
  ((C.eq_iff x (g • x)).2 ⟨g, rfl⟩).symm

/-- Sections are functions which the group carries along. -/
theorem isTwisted_pull (φ : M → ℍ[ℝ]) : PropertyP.IsTwisted q (C.pull φ) := fun g x => by
  rw [pull, C.symm_smul, C.toFun_smul]
  rfl

/-- The frames correspond. -/
theorem mfderiv_toFun (x : N) (i : Fin n) :
    mfderiv I' I C.toFun x (e i x) = ∑ l, C.turn x i l • T.frame l (C.toFun x) := by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  have h1 := h.mfderiv_frame i hx
  rw [hj] at h1
  exact h1

/-- The covering is a local diffeomorphism. -/
theorem isPositive {j : OpenPartialHomeomorph N M}
    (h : (QuaternionBundle.trivial (MetricFrame.ofFrame he)).IsBundleMap F j C.fibre C.turn 0) :
    (MetricFrame.ofFrame he).IsPositive T j :=
  ⟨h.contMDiffOn, h.contMDiffOn_symm, fun x hx => ⟨C.turn x, by
    rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (C.turn_mem x)).2]
    exact one_pos, fun i => h.mfderiv_frame i hx⟩⟩

theorem contMDiff_toFun : ContMDiff I' I ∞ C.toFun := fun x => by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  exact hj ▸ h.contMDiffAt hx

/-- The rotations between the frames do not change under the group. -/
theorem turn_smul (g : G) (x : N) : C.turn (g • x) = C.turn x := by
  refine T.eq_of_sum_smul_frame_eq (x := C.toFun x) fun i => ?_
  have h1 := mfderiv_comp_apply (I := I') (I' := I') (I'' := I) x
    (C.contMDiff_toFun.mdifferentiableAt (x := g • x) (by simp))
    ((C.isTwist.contMDiff_smul g).mdifferentiableAt (x := x) (by simp)) (e i x)
  rw [C.isTwist.mfderiv_smul, C.mfderiv_toFun] at h1
  have h2 : C.toFun ∘ (fun x : N => g • x) = C.toFun := funext (C.toFun_smul g)
  have h3 (f : N → M) (hf : f = C.toFun) : (mfderiv I' I f x (e i x) : E) =
      (∑ l, C.turn x i l • T.frame l (C.toFun x) : TangentSpace I (C.toFun x)) := by
    subst hf
    exact C.mfderiv_toFun x i
  have h4 (y : M) (hy : y = C.toFun x) (c : Fin n → ℝ) :
      ((∑ l, c l • T.frame l y : TangentSpace I y) : E) =
        (∑ l, c l • T.frame l (C.toFun x) : TangentSpace I (C.toFun x)) := by
    subst hy
    rfl
  exact (h4 _ (C.toFun_smul g x) _).symm.trans (h1.symm.trans (h3 _ h2))

theorem pullForm_apply (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) (x : N) :
    C.pullForm a i x = (C.fibre x).symm (∑ l, C.turn x i l • a (C.toFun x) l) :=
  formMap_apply_eq _ _ _ _

theorem pullForm_add (a b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    C.pullForm (a + b) = C.pullForm a + C.pullForm b := funext fun i => funext fun x => by
  show formMap _ _ (a (C.toFun x) + b (C.toFun x)) i = _
  rw [map_add]
  rfl

theorem pullForm_smul (c : ℝ) (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) :
    C.pullForm (c • a) = c • C.pullForm a := funext fun i => funext fun x => by
  show formMap _ _ (c • a (C.toFun x)) i = _
  rw [map_smul]
  rfl

theorem isTwisted_pullForm (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (i : Fin n) :
    PropertyP.IsTwisted q (C.pullForm a i) := fun g x => by
  rw [pullForm_apply, pullForm_apply, C.turn_smul, C.toFun_smul, C.symm_smul]

theorem fibre_mul (x : N) (u v : ℍ[ℝ]) : C.fibre x (u * v) = C.fibre x u * C.fibre x v := by
  obtain ⟨j, -, -, h⟩ := C.exists_isBundleMap x
  exact h.map_mul x u v

theorem fibre_symm_mul (x : N) (u v : ℍ[ℝ]) :
    (C.fibre x).symm (u * v) = (C.fibre x).symm u * (C.fibre x).symm v :=
  (C.fibre x).injective (by simp [fibre_mul])

theorem re_fibre (x : N) (u : ℍ[ℝ]) : (C.fibre x u).re = u.re :=
  re_apply_of_map_mul (C.fibre_mul x) u

theorem re_fibre_symm (x : N) (u : ℍ[ℝ]) : ((C.fibre x).symm u).re = u.re := by
  rw [← C.re_fibre x, LinearIsometryEquiv.apply_symm_apply]

/-- A one-form in terms of its components on the covering. -/
theorem fibre_sum_pullForm (a : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (x : N) (i : Fin n) :
    C.fibre x (∑ l, C.turn x l i • C.pullForm a l x) = a (C.toFun x) i := by
  have h : (C.turn x).transpose * C.turn x = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (C.turn_mem x)).1
  simp only [pullForm_apply, map_sum, map_smul, LinearIsometryEquiv.apply_symm_apply,
    Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul]
  refine (Finset.sum_eq_single i (fun l _ hl => ?_)
    fun hi => (hi (Finset.mem_univ i)).elim).trans ?_
  · rw [show ∑ k, C.turn x k i * C.turn x k l = 0 from ?_, zero_smul]
    exact (congrFun (congrFun h i) l).trans (Matrix.one_apply_ne hl.symm)
  · rw [show ∑ k, C.turn x k i * C.turn x k i = 1 from ?_, one_smul]
    exact (congrFun (congrFun h i) i).trans (Matrix.one_apply_eq i)

/-- The section of a function which the group carries along. -/
def push (f : N → ℍ[ℝ]) (y : M) : ℍ[ℝ] :=
  C.fibre (surjInv C.surjective y) (f (surjInv C.surjective y))

/-- The one-form of functions which the group carries along. -/
def pushForm (b : Fin n → N → ℍ[ℝ]) (y : M) : PiLp 2 fun _ : Fin n => ℍ[ℝ] :=
  WithLp.toLp 2 fun i => C.fibre (surjInv C.surjective y)
    (∑ l, C.turn (surjInv C.surjective y) l i • b l (surjInv C.surjective y))

/-- The identifications of a fibre at two points. -/
theorem fibre_symm_eq {f : N → ℍ[ℝ]} (hf : PropertyP.IsTwisted q f) {x y : N}
    (hxy : C.toFun y = C.toFun x) : (C.fibre x).symm (C.fibre y (f y)) = f x := by
  obtain ⟨g, rfl⟩ := (C.eq_iff y x).1 hxy
  rw [C.symm_smul, LinearIsometryEquiv.symm_apply_apply, hf]

/-- **Functions which the group carries along are sections.** -/
theorem pull_push {f : N → ℍ[ℝ]} (hf : PropertyP.IsTwisted q f) : C.pull (C.push f) = f :=
  funext fun _ => C.fibre_symm_eq hf (surjInv_eq C.surjective _)

/-- **Twisted one-forms are one-forms of the bundle.** -/
theorem pullForm_pushForm {b : Fin n → N → ℍ[ℝ]} (hb : ∀ i, PropertyP.IsTwisted q (b i)) :
    C.pullForm (C.pushForm b) = b := by
  funext i x
  set y := surjInv C.surjective (C.toFun x)
  have hy : C.toFun y = C.toFun x := surjInv_eq C.surjective _
  have ht : C.turn x = C.turn y := by
    obtain ⟨g, hg⟩ := (C.eq_iff y x).1 hy
    rw [← hg, C.turn_smul]
  have h : C.turn y * (C.turn y).transpose = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).1
    (Matrix.mem_specialOrthogonalGroup_iff.1 (C.turn_mem y)).1
  have h1 : ∑ l, C.turn x i l • C.pushForm b (C.toFun x) l = C.fibre y (b i y) := by
    show ∑ l, C.turn x i l • C.fibre y (∑ m, C.turn y m l • b m y) = _
    simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, ht]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]
    refine (Finset.sum_eq_single i (fun l _ hl => ?_)
      fun hi => (hi (Finset.mem_univ i)).elim).trans ?_
    · rw [show ∑ k, C.turn y i k * C.turn y l k = 0 from ?_, zero_smul]
      exact (congrFun (congrFun h i) l).trans (Matrix.one_apply_ne hl.symm)
    · rw [show ∑ k, C.turn y i k * C.turn y i k = 1 from ?_, one_smul]
      exact (congrFun (congrFun h i) i).trans (Matrix.one_apply_eq i)
  rw [pullForm_apply, h1, C.fibre_symm_eq (hb i) hy]

theorem pull_injective : Injective C.pull := fun φ ψ h => funext fun y => by
  obtain ⟨x, rfl⟩ := C.surjective y
  exact (C.fibre x).symm.injective (congrFun h x)

theorem pullForm_injective : Injective C.pullForm := fun a b h => funext fun y => by
  obtain ⟨x, rfl⟩ := C.surjective y
  ext1 i
  rw [← C.fibre_sum_pullForm, ← C.fibre_sum_pullForm, h]

/-- **Smooth sections.** -/
theorem contMDiffAt_pull_iff :
    ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ]) ∞ (C.pull φ) x ↔ F.IsSmoothAt φ (C.toFun x) := by
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  rw [← hj]
  constructor
  · intro hφ
    have h1 := (h.symm (C.isPositive h)).isSmoothAt_comp (φ := C.pull φ) (j.map_source hx)
      (MetricBundle.isSmoothAt_trivial.2 (by rwa [j.left_inv hx]))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
    have h2 : C.toFun (j.symm y) = y := by rw [← hj, j.right_inv hy]
    rw [pull, h2]
    exact ((C.fibre (j.symm y)).apply_symm_apply (φ y)).symm
  · intro hφ
    have h1 := MetricBundle.isSmoothAt_trivial.1 (h.isSmoothAt_comp hx hφ)
    rwa [hj] at h1

theorem contMDiff_pull_iff : ContMDiff I' 𝓘(ℝ, ℍ[ℝ]) ∞ (C.pull φ) ↔ F.IsSmooth φ := by
  rw [MetricBundle.isSmooth_iff, C.surjective.forall]
  exact forall_congr' fun x => C.contMDiffAt_pull_iff

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E']

/-- **Smooth one-forms.** -/
theorem contMDiffAt_pullForm_iff :
    (∀ i, ContMDiffAt I' 𝓘(ℝ, ℍ[ℝ]) ∞ (C.pullForm a i) x) ↔ F.forms.IsSmoothAt a (C.toFun x) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  have : CompleteSpace E' := FiniteDimensional.complete ℝ E'
  obtain ⟨j, hx, hj, h⟩ := C.exists_isBundleMap x
  rw [← hj]
  constructor
  · intro ha
    have h1 := (h.symm (C.isPositive h)).isSmoothAt_form (j.map_source hx)
      (a := fun y => WithLp.toLp 2 fun i => C.pullForm a i y)
      ((isSmoothAt_forms_ofFrame he).2 (by rwa [j.left_inv hx]))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [j.open_target.mem_nhds (j.map_source hx)] with y hy
    have h2 : C.toFun (j.symm y) = y := by rw [← hj, j.right_inv hy]
    have h3 : (WithLp.toLp 2 fun i => C.pullForm a i (j.symm y)) =
        formMap (C.turn (j.symm y)) (C.fibre (j.symm y)).symm (a y) := by
      ext1 i
      exact congrArg (fun z => formMap (C.turn (j.symm y)) ((C.fibre (j.symm y)).symm :
        ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (a z) i) h2
    have h4 : IsUnit (C.turn (j.symm y)).det := by
      rw [(Matrix.mem_specialOrthogonalGroup_iff.1 (C.turn_mem _)).2]
      exact isUnit_one
    rw [h3, formMap_formMap, Matrix.nonsing_inv_mul _ h4]
    simp
  · intro ha i
    have h1 := (isSmoothAt_forms_ofFrame he).1 (h.isSmoothAt_form hx ha) i
    rwa [hj] at h1

/-- **Connections.** -/
theorem isConnection_pullForm_iff :
    PropertyP.IsConnection I' q (C.pullForm a) ↔ F.IsConnection a := by
  have h1 : F.forms.IsSmooth a ↔ ∀ i, ContMDiff I' 𝓘(ℝ, ℍ[ℝ]) ∞ (C.pullForm a i) := by
    rw [MetricBundle.isSmooth_iff, C.surjective.forall]
    exact (forall_congr' fun x => C.contMDiffAt_pullForm_iff.symm).trans forall_comm
  have h2 : (∀ x i, (a x i).re = 0) ↔ ∀ i x, (C.pullForm a i x).re = 0 := by
    rw [C.surjective.forall]
    refine ⟨fun h i x => ?_, fun h x i => ?_⟩
    · rw [pullForm_apply, re_fibre_symm]
      exact QuaternionBundle.re_sum_eq_zero fun l => by rw [Quaternion.re_smul, h, smul_zero]
    · rw [← C.fibre_sum_pullForm, re_fibre]
      exact QuaternionBundle.re_sum_eq_zero fun l => by rw [Quaternion.re_smul, h, smul_zero]
  rw [QuaternionBundle.IsConnection, h1, h2]
  exact ⟨fun h => ⟨fun i => (h i).1, fun i => (h i).2.1⟩,
    fun h i => ⟨h.1 i, h.2 i, C.isTwisted_pullForm a i⟩⟩

end TwistedCover

end FurtherProofs.InstantonKnot
