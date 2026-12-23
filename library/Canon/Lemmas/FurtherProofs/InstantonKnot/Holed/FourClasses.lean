/-
The flat connections over a torus with a hole.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.LineTurn
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.FixedMaps
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TorusCover

/-!
# Flat connections over a torus with a hole

Let a flat connection over the product of a torus with a hole and another torus have twisted
parallel sections over the plane of the latter.  Then it is one of four representatives of all flat
connections up to gauge.  The others are its transforms by sections which change signs along the
circles of the torus with a hole.  All of them agree near the hole.

## Main definition

* `FurtherProofs.InstantonKnot.handleTurn`: the sections, over the plane.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.IsTwistedAlong.exists_representatives`
-/

open scoped Manifold ContDiff Quaternion Topology Real
open Set Manifold Filter HeegaardFloer FurtherProofs.PropertyP
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- The angle of a sign, up to the factor `π`. -/
def signAngle (s : ℤˣ) : ℝ := if s = 1 then 0 else 1

private theorem exp_signAngle (s : ℤˣ) (n : ℤ) :
    (Circle.exp (π * (signAngle s * n)) : ℂ) = ((s ^ n : ℤˣ) : ℤ) := by
  obtain rfl | rfl := Int.units_eq_one_or s
  · simp [signAngle]
  · have h1 : ((π * (1 * n) : ℝ) : ℂ) * Complex.I = n * (π * Complex.I) := by push_cast; ring
    rw [signAngle, if_neg (by decide), Circle.coe_exp, h1, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
    rcases Int.even_or_odd n with h | h <;> simp [h.neg_one_zpow]

/-- An angle which grows by the angles of the signs `s` along the periods of the torus. -/
def handleAngle (s : Fin 2 → ℤˣ) (z : ℂ) : ℝ :=
  π * (signAngle (s 0) * staircase z.im + signAngle (s 1) * staircase z.re)

/-- Complex numbers of length one which change by the signs `s` along the periods of the torus. -/
def handleTurn (s : Fin 2 → ℤˣ) (z : ℂ) : ℍ[ℝ] := ofPair (Circle.exp (handleAngle s z)) 0

theorem norm_handleTurn (s : Fin 2 → ℤˣ) (z : ℂ) : ‖handleTurn s z‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', one_pow]
  simp only [handleTurn, re_ofPair, imI_ofPair, imJ_ofPair, imK_ofPair, Complex.zero_re,
    Complex.zero_im]
  linear_combination normSq_circle _

theorem handleTurn_add (s : Fin 2 → ℤˣ) (z : ℂ) (m n : ℤ) :
    handleTurn s (z + ⟨m, n⟩) = (s 0 ^ n * s 1 ^ m) • handleTurn s z := by
  have h1 : handleAngle s (z + ⟨m, n⟩) =
      π * (signAngle (s 0) * n) + π * (signAngle (s 1) * m) + handleAngle s z := by
    rw [handleAngle, handleAngle, Complex.add_im, Complex.add_re, staircase_add_intCast,
      staircase_add_intCast]
    ring
  rw [handleTurn, h1, Circle.exp_add, Circle.exp_add, Circle.coe_mul, Circle.coe_mul, exp_signAngle,
    exp_signAngle, handleTurn, Units.smul_def, Units.val_mul]
  ext <;> simp

theorem handleTurn_eq_one (s : Fin 2 → ℤˣ) {z : ℂ} (h : ‖z‖ < 1 / 3) : handleTurn s z = 1 := by
  rw [handleTurn, handleAngle, staircase_eq_zero ((Complex.abs_im_le_norm z).trans_lt h),
    staircase_eq_zero ((Complex.abs_re_le_norm z).trans_lt h)]
  ext <;> simp

theorem handleTurn_one : handleTurn 1 = 1 := funext fun z => by
  ext <;> simp [handleTurn, handleAngle, signAngle]

namespace QuaternionBundle

variable {n : ℕ} {T : MetricFrame (𝓘(ℝ, ℂ).prod (𝓡 2)) (holedSurface originCoordinates 0 ×
  FlatTorus 2) n} {F : QuaternionBundle T} {A : holedSurface originCoordinates 0 × FlatTorus 2 →
  PiLp 2 fun _ : Fin n => ℍ[ℝ]}

private theorem surjective_coverMap :
    Function.Surjective (coverMap (Subset.rfl : piercedPlane ⊆ piercedPlane)) := fun q => by
  obtain ⟨z, hz, h, -⟩ := exists_torusMap_eq_of_mem q.1
  exact mem_range_coverMap.2 ⟨z, h, hz⟩

/-- The transforms of a connection. -/
private theorem exists_handleTransform (hI : F.IsSmooth fun _ => ofPair Complex.I 0)
    (hA : F.IsConnection A) (s : Fin 2 → ℤˣ) : ∃ (B : holedSurface originCoordinates 0 ×
      FlatTorus 2 → PiLp 2 fun _ : Fin n => ℍ[ℝ]) (hB : F.IsConnection B),
      (F.between hA hB).IsParallelAlong (coverMap Subset.rfl) fun p => handleTurn s p.1.1 := by
  refine hA.exists_transform (isLocalHomeomorph_coverMap Subset.rfl isOpen_piercedPlane).isOpenMap
    surjective_coverMap (fun x => ?_) fun x z h => ?_
  · have h1 := isLocalDiffeomorph_torusMap x.1.1
    have h2 : ContDiff ℝ ∞ (handleAngle s) := contDiff_const.mul
      ((contDiff_const.mul (contDiff_staircase.comp Complex.imCLM.contDiff)).add
        (contDiff_const.mul (contDiff_staircase.comp Complex.reCLM.contDiff)))
    have h3 (z : ℂ) : handleTurn s z =
        Real.cos (handleAngle s z) • 1 + Real.sin (handleAngle s z) • ofPair Complex.I 0 := by
      ext <;> simp [handleTurn, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
        Complex.exp_ofReal_mul_I_im]
    have h4 : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 2)) 𝓘(ℝ, ℂ) ∞
        fun y : holedSurface originCoordinates 0 × FlatTorus 2 => (y.1 : AngleTorus) :=
      contMDiff_subtype_val.comp contMDiff_fst
    refine ⟨fun y => handleTurn s (h1.localInverse y.1), ?_, ?_⟩
    · filter_upwards [h4.continuous.continuousAt.eventually
        (h1.localInverse_open_source.mem_nhds h1.localInverse_mem_source)] with y hy
      refine ⟨?_, norm_handleTurn _ _⟩
      have h5 := h2.contMDiff.contMDiffAt.comp y
        ((h1.localInverse_contMDiffOn.contMDiffAt (h1.localInverse_open_source.mem_nhds hy)).comp y
          h4.contMDiffAt)
      simp only [h3]
      exact .add (.smul (Real.contDiff_cos.contMDiff.contMDiffAt.comp y h5)
        (isSmooth_one.isSmoothAt y)) (.smul (Real.contDiff_sin.contMDiff.contMDiffAt.comp y h5)
          (hI.isSmoothAt y))
    · have h5 : Continuous fun z : Sheet piercedPlane => z.1.1 :=
        continuous_fst.comp continuous_subtype_val
      filter_upwards [h5.continuousAt.eventually h1.localInverse_eventuallyEq_left] with z hz
      exact congrArg (handleTurn s) hz.symm
  · obtain ⟨m, n, k, hk⟩ := coverMap_eq_iff.1 h
    rw [congrArg Prod.fst hk, Prod.fst_add, handleTurn_add]
    rcases Int.units_eq_one_or (s 0 ^ n * s 1 ^ m) with h | h <;> simp [h]

variable {hA : F.IsConnection A} {p q : Sheet piercedPlane → ℍ[ℝ]}
  (h : (F.recentre hA.1).IsTwistedAlong (coverMap Subset.rfl) (Sheet.torusShift 0)
    (Sheet.torusShift 1) p q)
include h

/-- Twisted sections over the whole plane give twisted sections over its parts. -/
private theorem IsTwistedAlong.isTwistedCover {W : Set ℂ} (hW : W ⊆ piercedPlane) (hWo : IsOpen W) :
    IsTwistedCover hA (coverMap hW) (Sheet.torusShift 0) (Sheet.torusShift 1) :=
  ⟨isLocalHomeomorph_coverMap hW hWo, Sheet.continuous_shift _ _, Sheet.continuous_shift _ _,
    coverMap_torusShift 0, coverMap_torusShift 1, fun _ => Subtype.ext (add_right_comm _ _ _), _, _,
      h.comp (c := inclusion fun _ hx => hW hx) (continuous_inclusion _) (fun _ => rfl)
        (fun _ => rfl) fun _ => rfl⟩

/-- **Representatives** of all flat connections over the product of a torus with a hole and another
torus. -/
theorem IsTwistedAlong.exists_representatives (hA0 : ∀ i j x, F.curvature A i j x = 0)
    (hI : F.IsSmooth fun _ => ofPair Complex.I 0) :
    ∃ B : (Fin 2 → ℤˣ) → holedSurface originCoordinates 0 × FlatTorus 2 →
        PiLp 2 fun _ : Fin n => ℍ[ℝ],
      B 1 = A ∧ (∀ s, F.IsConnection (B s)) ∧ (∀ s i j x, F.curvature (B s) i j x = 0) ∧
      (∀ s y z, torusMap z = y.1 → ‖z‖ < 1 / 3 → B s y = A y) ∧
      (∀ s t, F.IsGaugeEquivalent (B s) (B t) → s = t) ∧
      ∀ C, F.IsConnection C → (∀ i j x, F.curvature C i j x = 0) →
        ∃ s, F.IsGaugeEquivalent C (B s) := by
  choose B hB hu using exists_handleTransform hI hA
  have hB0 (s : Fin 2 → ℤˣ) : ∀ i j x, F.curvature (B s) i j x = 0 :=
    curvature_eq_zero_of_isParallelAlong (hu s) surjective_coverMap
      (fun _ => norm_ne_zero_iff.1 (by simp [norm_handleTurn])) hA0
  have hf := (isLocalHomeomorph_coverMap Subset.rfl isOpen_piercedPlane).isOpenMap
  have hS (i : Fin 2) := h.isTwistedCover (hA := hA) (annulusPlane_subset i)
    (isOpen_annulusPlane i)
  have hL (i : Fin 2) : LocallyPathConnectedSpace (Sheet (annulusPlane i)) :=
    ((isOpen_annulusPlane i).preimage continuous_fst).locallyPathConnectedSpace
  have hB1 (s : Fin 2 → ℤˣ) : IsFixedAlong hA (hB s) (coverMap Subset.rfl) (Sheet.torusShift 0)
      (Sheet.torusShift 1) fun x => handleTurn s x.1.1 :=
    ⟨hu s, fun _ => norm_handleTurn s _, fun _ => congrArg (handleTurn s) (add_zero _),
      fun _ => congrArg (handleTurn s) (add_zero _)⟩
  have hfix (s : Fin 2 → ℤˣ) (i : Fin 2) : IsFixedAlong hA (hB s)
      (coverMap (annulusPlane_subset i)) (Sheet.torusShift 0) (Sheet.torusShift 1)
      fun x => handleTurn s x.1.1 :=
    (hB1 s).comp (c := inclusion fun _ hx => annulusPlane_subset i hx) (continuous_inclusion _)
      (fun _ => rfl) (fun _ => rfl) fun _ => rfl
  have hσ (s : Fin 2 → ℤˣ) (i : Fin 2) (x : Sheet (annulusPlane i)) :
      handleTurn s (Sheet.annulusShift i x).1.1 = s i • handleTurn s x.1.1 := by
    have h1 : (⟨0, 1⟩ : ℂ) = Complex.I := rfl
    have h2 : (⟨1, 0⟩ : ℂ) = 1 := rfl
    have h3 : ∀ i : Fin 2, handleTurn s (x.1.1 + ![Complex.I, 1] i) = s i • handleTurn s x.1.1 :=
      Fin.forall_fin_two.2 ⟨by simpa [h1] using handleTurn_add s x.1.1 0 1,
        by simpa [h2] using handleTurn_add s x.1.1 1 0⟩
    exact h3 i
  refine ⟨B, funext fun y => ?_, hB, hB0, fun s y z hz hz' => ?_, fun s t hst => ?_,
    fun C hC hC0 => ?_⟩
  · obtain ⟨x, rfl⟩ := surjective_coverMap y
    exact eq_of_isParallelAlong hf (hu 1) (.of_forall fun z => congrFun handleTurn_one _)
  · obtain ⟨w, hw⟩ := FlatTorus.proj_surjective y.2
    have h1 : z ∈ piercedPlane := (hz ▸ y.1.2 : torusMap z ∈ holedSurface originCoordinates 0)
    have h2 : coverMap Subset.rfl ⟨(z, w), h1⟩ = y := Prod.ext (Subtype.ext hz) hw
    rw [← h2]
    refine eq_of_isParallelAlong hf (hu s) ?_
    have h3 : Continuous fun x : Sheet piercedPlane => ‖x.1.1‖ :=
      (continuous_fst.comp continuous_subtype_val).norm
    filter_upwards [h3.continuousAt.eventually_lt continuousAt_const hz'] with x h4
      using handleTurn_eq_one s h4
  · obtain ⟨w, hw⟩ := (isGaugeEquivalent_iff (hB s) (hB t)).1 hst
    funext i
    have h1 : IsFixedAlong (hB s) (hB t) (coverMap (annulusPlane_subset i)) (Sheet.torusShift 0)
        (Sheet.torusShift 1) fun x => w (coverMap (annulusPlane_subset i) x) :=
      ⟨fun x => ⟨w, .of_forall fun y => (hw y).1, .of_forall fun _ => rfl⟩, fun x => (hw _).2,
        fun x => congrArg w ((hS i).map_left x), fun x => congrArg w ((hS i).map_right x)⟩
    let x : Sheet (annulusPlane i) := Classical.arbitrary _
    have h2 : s i • handleTurn t x.1.1 = t i • handleTurn t x.1.1 := by
      rcases (hS i).eq_or_eq_neg hA0 hA0 (hB0 t) ((hfix s i).mul h1) (hfix t i) with h2 | h2
      · have h3 := congrFun h2 (Sheet.annulusShift i x)
        rwa [hσ, coverMap_annulusShift, smul_mul_assoc, hσ, congrFun h2 x] at h3
      · have h3 := congrFun h2 (Sheet.annulusShift i x)
        rw [Pi.neg_apply, hσ, coverMap_annulusShift, smul_mul_assoc, hσ, congrFun h2 x,
          Pi.neg_apply, smul_neg, neg_inj] at h3
        exact h3
    have := IsAddTorsionFree.of_module_rat ℍ[ℝ]
    exact Units.ext (smul_left_injective ℤ (norm_ne_zero_iff.1 (by simp [norm_handleTurn])) h2)
  · have key (i : Fin 2) : ∃ (s : ℤˣ) (u : Sheet (annulusPlane i) → ℍ[ℝ]), IsFixedAlong hC hA
        (coverMap (annulusPlane_subset i)) (Sheet.torusShift 0) (Sheet.torusShift 1) u ∧
        ∀ x, u (Sheet.annulusShift i x) = s • u x := by
      obtain ⟨u, hu⟩ := (hS i).exists_isFixedAlong hA0 hC0 (hA := hC)
      rcases (hS i).apply_eq_or hA0 hC0 hA0 (σ := Sheet.annulusShift i) (Sheet.continuous_shift _ _)
        (coverMap_annulusShift i) (fun x => Subtype.ext (add_right_comm _ _ _))
        (fun x => Subtype.ext (add_right_comm _ _ _)) hu with h1 | h1
      · exact ⟨1, u, hu, fun x => by rw [h1, one_smul]⟩
      · exact ⟨-1, u, hu, fun x => by rw [h1, Units.neg_smul, one_smul]⟩
    choose s u hu hus using key
    have hv (i : Fin 2) := (hu i).mul (hfix s i)
    have hv' (i : Fin 2) (x z : Sheet (annulusPlane i)) := Sheet.eq_of_coverMap_eq (p := x) (q := z)
      (u := fun x => u i x * handleTurn s x.1.1)
      (Fin.forall_fin_two.2 ⟨(hv i).apply_left, (hv i).apply_right⟩) fun y => by
        rw [hus, hσ, smul_mul_smul_comm, Int.units_mul_self, one_smul]
    have hP := h.isTwistedCover (hA := hA) squarePlane_subset
      ((isOpen_annulusPlane 0).inter (isOpen_annulusPlane 1))
    have hL' : LocallyPathConnectedSpace (Sheet squarePlane) :=
      (((isOpen_annulusPlane 0).inter (isOpen_annulusPlane 1)).preimage
        continuous_fst).locallyPathConnectedSpace
    exact ⟨s, hP.isGaugeEquivalent hA0 hC0 (hB0 s) (hS 0).isLocalHomeomorph.isOpenMap
      (hS 1).isLocalHomeomorph.isOpenMap (hv 0) (hv 1) (hv' 0) (hv' 1) range_coverMap_union
        range_coverMap_inter⟩

end QuaternionBundle

end FurtherProofs.InstantonKnot
