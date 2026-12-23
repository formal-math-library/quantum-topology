/-
The spin-c structure of a vector field on the cylinder over a framed three-manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderCurvature
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Engine.Official

/-!
# The spin-c structure on a cylinder

The cylinder over a framed three-manifold with a vector field without zeros has a spin-c structure.
Both bundles of spinors are pulled back from the slice.

## Main definition

* `FurtherProofs.MonopoleKnot.cylinderSpinors`: the spin-c structure.

## Main results

* `FurtherProofs.MonopoleKnot.sliceCover_connection`: the Levi-Civita connection of the slice.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot
open SeibergWitten (spinCoeff)

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (h0 : ∀ x, u x ≠ 0)

/-- The matrices of the slice, which turn the frame into the tangent frames, are trivial. -/
theorem sliceCover_turn (b : Bool) (x : Y) : (sliceCover he hu h0).turn b x = 1 := by
  set C := sliceCover he hu h0
  by_cases h : x ∈ C.source b
  · ext i j
    have hx := C.mem_source_first x
    rw [C.turn_eq_coeff h, Matrix.one_apply]
    exact (C.isLocalFrameOn (C.first x)).coeff_self hx j i
  · exact dif_neg h

/-- The tangent frames of the slice are the given one. -/
theorem sliceCover_gauge (b : Bool) : (sliceCover he hu h0).toMetricFrame.gauge b = e := by
  funext i x
  refine (Finset.sum_congr rfl fun j _ => congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ =>
    A i j • e j x) (sliceCover_turn he hu h0 b x)).trans ?_
  simp [Matrix.one_apply]

variable {b : Bool} {x : Y} (hb : x ∈ (sliceCover he hu h0).source b)
include hb

/-- The brackets of the gauges of the slice. -/
theorem sliceCover_bracket (i j m : Fin 3) :
    (sliceCover he hu h0).toMetricFrame.bracket b i j m x = structureFunction he i j m x := by
  have h {s : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x} {v : Set Y} (hx : x ∈ v)
      (hs : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ s v) (h : s = e) :
      hs.coeff m x (VectorField.mlieBracket (𝓡 3) (s i) (s j) x) =
        structureFunction he i j m x := by
    subst h
    simp only [structureFunction, IsLocalFrameOn.coeff, hx, mem_univ, dif_pos]
    rfl
  exact h hb _ (sliceCover_gauge he hu h0 b)

/-- **The Levi-Civita connection of the slice.** -/
theorem sliceCover_connection (i j m : Fin 3) :
    (sliceCover he hu h0).toMetricFrame.connection b i x j m = frameLeviCivitaCoeff he i j m x := by
  have h := fun i j m => sliceCover_bracket he hu h0 hb i j m
  refine (Finset.sum_congr rfl fun a _ => congrArg (fun A : Matrix (Fin 3) (Fin 3) ℝ =>
    A a i * (sliceCover he hu h0).toMetricFrame.leviCivita b a j m x)
      (sliceCover_turn he hu h0 b x)).trans ?_
  simp [Matrix.one_apply, MetricFrame.leviCivita, h, frameLeviCivitaCoeff]

omit hb

/-- The complex numbers act on the spinors of the slice by parallel maps. -/
theorem isParallel_sliceSpinors : IsParallel (sliceSpinors he hu h0).toMetricBundle
    (sliceSpinors he hu h0).toMetricBundle (phase Complex.I) where
  turn {b x} hb p := by
    obtain ⟨z, hz⟩ := exists_sliceSpinors_turn_eq he hu h0 hb
    rw [hz, hz, phase_comm]
  form {b x} _ i p := by
    obtain ⟨a, ha⟩ := exists_sliceSpinors_form_eq he hu h0 b i x
    rw [ha, ha, map_sub, map_smul, map_smul, phase_apply, ← mul_assoc, phase_apply _ (_ * p)]

/-- The gauges of the forms on the cylinder are trivial. -/
theorem forms_turn_cylinder (k : Bool) (q : ℝ × Y) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.turn k q a = a := by
  set T := (sliceCover he hu h0).toMetricFrame
  have h1 : T.cylinder.turn k q = 1 := by
    refine (congrArg cylinderTurn (sliceCover_turn he hu h0 k q.2)).trans ?_
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
    · rfl
    · rfl
    · rfl
    · simp [Matrix.one_apply]
  refine PiLp.ext fun i => ((MetricBundle.trivial T.cylinder ℝ).forms_turn_apply k q a i).trans ?_
  rw [h1]
  simp [Matrix.one_apply]
  rfl

private theorem forms_form_cylinder_zero {k : Bool} {q : ℝ × Y}
    (hk : q.2 ∈ (sliceCover he hu h0).source k) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    (MetricBundle.trivial (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.form k 0 q a =
      0 := by
  set T := (sliceCover he hu h0).toMetricFrame
  refine PiLp.ext fun j => ((MetricBundle.trivial T.cylinder ℝ).forms_form_apply k 0 q a j).trans ?_
  simp [T.cylinder_connection_zero (p := q) hk]
  rfl

private theorem forms_form_cylinder_succ {k : Bool} {q : ℝ × Y}
    (hk : q.2 ∈ (sliceCover he hu h0).source k) (i : Fin 3) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
    (1 / 2 : ℝ) • (spinCoeff he i q.2 * star (toQuaternion a) -
      star (toQuaternion a) * spinCoeff he i q.2) = star (toQuaternion ((MetricBundle.trivial
        (sliceCover he hu h0).toMetricFrame.cylinder ℝ).forms.form k i.succ q a)) := by
  set T := (sliceCover he hu h0).toMetricFrame
  set w := (MetricBundle.trivial T.cylinder ℝ).forms.form k i.succ q a
  have h1 (j : Fin 4) : w j = -∑ m, T.cylinder.connection k i.succ q j m * a m :=
    ((MetricBundle.trivial T.cylinder ℝ).forms_form_apply k i.succ q a j).trans (zero_sub _)
  have h2 : w 0 = 0 := by
    rw [h1]
    simp [T.cylinder_connection_left_zero (p := q) hk]
  have h3 (j : Fin 3) : w j.succ = -∑ m, frameLeviCivitaCoeff he i j m q.2 * a m.succ := by
    rw [h1, Fin.sum_univ_succ, T.cylinder_connection_right_zero hk, zero_mul, zero_add]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun m _ => congrArg (· * a m.succ)
      ((T.cylinder_connection_succ hk i j m).trans (sliceCover_connection he hu h0 hk i j m)))
  have h4 (j m : Fin 3) :
      frameLeviCivitaCoeff he i j m q.2 = -frameLeviCivitaCoeff he i m j q.2 :=
    (sliceCover_connection he hu h0 hk i j m).symm.trans ((T.connection_swap k i j m q.2).trans
      (congrArg Neg.neg (sliceCover_connection he hu h0 hk i m j)))
  have h5 (j : Fin 3) : frameLeviCivitaCoeff he i j j q.2 = 0 := by linarith [h4 j j]
  have ha (v : PiLp 2 fun _ : Fin 4 => ℝ) : (toQuaternion v).re = v 0 ∧
    (toQuaternion v).imI = v (0 : Fin 3).succ ∧ (toQuaternion v).imJ = v (1 : Fin 3).succ ∧
      (toQuaternion v).imK = v (2 : Fin 3).succ := ⟨rfl, rfl, rfl, rfl⟩
  have hs : (spinCoeff he i q.2).re = 0 ∧
    (spinCoeff he i q.2).imI = frameLeviCivitaCoeff he i 1 2 q.2 ∧
    (spinCoeff he i q.2).imJ = frameLeviCivitaCoeff he i 2 0 q.2 ∧
      (spinCoeff he i q.2).imK = frameLeviCivitaCoeff he i 0 1 q.2 := ⟨rfl, rfl, rfl, rfl⟩
  have h6 := h3 0
  have h7 := h3 1
  have h8 := h3 2
  simp [Fin.sum_univ_three, h5, h4 1 0, h4 2 1, h4 0 2] at h6 h7 h8
  ext <;> simp [ha, hs, h2, h6, h7, h8] <;> ring

/-- **The spin-c structure of the cylinder.** -/
def cylinderSpinors : SpincBundle (sliceCover he hu h0).toMetricFrame.cylinder where
  plus := (sliceSpinors he hu h0).toMetricBundle.cylinder
  minus := (sliceSpinors he hu h0).toMetricBundle.cylinder
  isParallel_plus :=
    { turn := fun hk p => (isParallel_sliceSpinors he hu h0).turn hk p
      form := fun {k q} hk i p => by
        refine Fin.cases (map_zero _).symm (fun i => ?_) i
        exact (isParallel_sliceSpinors he hu h0).form hk i p }
  isParallelPairing_clifford :=
    { turn := fun {k q} hk a p => by
        obtain ⟨z, hz⟩ := exists_sliceSpinors_turn_eq he hu h0 hk
        refine (hz _).trans ((clifford_phase a z p).symm.trans
          (congrArg₂ (fun a p => clifford a p) ?_ (hz p).symm))
        exact (forms_turn_cylinder he hu h0 k q a).symm
      form := fun {k q} hk i a p => by
        refine Fin.cases ?_ (fun i => ?_) i
        · refine Eq.symm (Eq.trans (congrArg₂ (· + ·) (congrArg (fun a => clifford a p)
            (forms_form_cylinder_zero he hu h0 hk a)) (map_zero (clifford a))) ?_)
          rw [map_zero, LinearMap.zero_apply, add_zero]
          rfl
        · obtain ⟨c, hc⟩ := exists_sliceSpinors_form_eq he hu h0 k i q.2
          refine (hc _).trans (Eq.trans ?_ (congrArg (clifford _ p + clifford a ·) (hc p).symm))
          rw [clifford_apply (MetricBundle.form _ _ _ _ a), ← forms_form_cylinder_succ he hu h0 hk,
            map_sub, map_smul, map_smul, clifford_phase, clifford_apply, clifford_apply,
            smul_mul_assoc, sub_mul, smul_sub, mul_assoc, mul_assoc]
          abel }

end FurtherProofs.MonopoleKnot
