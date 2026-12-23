/-
Paths of extended variations with exponential bounds, as paths of sections.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Trajectory.Sections

/-!
# Slow paths

The operators that orient monopoles act on the smooth paths of triples of a function, a one-form and
a spinor whose values decay exponentially late and grow less than every exponential early.  Here the
decay may also be faster than a given exponential, and the triples are sections.

## Main definitions

* `FurtherProofs.MonopoleKnot.slowPaths Y δ`: the paths which decay faster than `exp (-δ t)`.
* `FurtherProofs.MonopoleKnot.slowSections he δ`: their sections.

## Main result

* `FurtherProofs.MonopoleKnot.mem_range_slowSections_iff`: the sections of the paths.
-/

open scoped Manifold ContDiff Quaternion
open Set Manifold MonopoleFloer
open FarTopology.InstantonClosed (FrameFields)

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type*}

/-- The size of a triple at a point. -/
private def size (w : Extended Y) (y : Y) : ℝ := |w.1 y| + ‖w.2.1 y‖ + ‖w.2.2 y‖

private theorem size_add_le (w w' : Extended Y) (y : Y) :
    size (w + w') y ≤ size w y + size w' y := by
  have h1 := abs_add_le (w.1 y) (w'.1 y)
  have h2 := norm_add_le (w.2.1 y) (w'.2.1 y)
  have h3 := norm_add_le (w.2.2 y) (w'.2.2 y)
  simp only [size, Prod.fst_add, Prod.snd_add, Pi.add_apply]
  linarith

private theorem size_smul (c : ℝ) (w : Extended Y) (y : Y) : size (c • w) y = |c| * size w y := by
  simp only [size, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, abs_mul, norm_smul,
    Real.norm_eq_abs]
  ring

/-- The size is equivalent to the norm of the section. -/
private theorem exists_size_le (Y : Type*) : ∃ C > 0, ∀ (w : Extended Y) (y : Y),
    size w y ≤ C * ‖extendedSection w y‖ ∧ ‖extendedSection w y‖ ≤ C * size w y := by
  set A := extendedValue.toContinuousLinearMap
  set B := extendedValue.symm.toContinuousLinearMap
  refine ⟨‖A‖ + 3 * ‖B‖ + 1, by positivity, fun w y => ?_⟩
  set t : ℝ × (Fin 3 → ℝ) × ℍ[ℝ] := (w.1 y, w.2.1 y, w.2.2 y)
  have h1 : ‖t‖ ≤ size w y := by
    refine max_le ?_ (max_le ?_ ?_) <;> simp only [size, t, Real.norm_eq_abs] <;>
      linarith [abs_nonneg (w.1 y), norm_nonneg (w.2.1 y), norm_nonneg (w.2.2 y)]
  have h2 : size w y ≤ 3 * ‖t‖ := by
    have h3 : ‖t.2‖ ≤ ‖t‖ := norm_snd_le t
    have h4 : |w.1 y| ≤ ‖t‖ := norm_fst_le t
    have h5 : ‖w.2.1 y‖ ≤ ‖t.2‖ := norm_fst_le t.2
    have h6 : ‖w.2.2 y‖ ≤ ‖t.2‖ := norm_snd_le t.2
    unfold size
    linarith
  have h3 : ‖t‖ ≤ ‖B‖ * ‖extendedSection w y‖ := by
    simpa [extendedSection_eq, B, t] using B.le_opNorm (extendedValue t)
  have h4 : ‖extendedSection w y‖ ≤ ‖A‖ * ‖t‖ := A.le_opNorm t
  have h5 := norm_nonneg (extendedSection w y)
  have h6 : 0 ≤ size w y := (norm_nonneg t).trans h1
  constructor
  · nlinarith [norm_nonneg A, norm_nonneg B]
  · nlinarith [norm_nonneg A, norm_nonneg B, mul_le_mul_of_nonneg_left h1 (norm_nonneg A)]

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

variable (Y) in
/-- The smooth paths of extended variations which decay faster than `exp (-δ t)` as the time tends
to plus infinity and grow less than every exponential as it tends to minus infinity. -/
def slowPaths (δ : ℝ) : Submodule ℝ (ExtendedPath Y) where
  carrier := {v | ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × Y => (v p.1).1 p.2) ∧
      IsSmoothFamily (fun t => (v t).2) ∧
      (∃ r > δ, ∃ C : ℝ, ∀ t ≥ 0, ∀ y,
        |(v t).1 y| + ‖(v t).2.1 y‖ + ‖(v t).2.2 y‖ ≤ C * Real.exp (-r * t)) ∧
      ∀ η > 0, ∃ C : ℝ, ∀ t ≤ 0, ∀ y,
        |(v t).1 y| + ‖(v t).2.1 y‖ + ‖(v t).2.2 y‖ ≤ C * Real.exp (-η * t)}
  zero_mem' := ⟨contMDiff_const, ⟨contMDiff_const, contMDiff_const⟩,
    ⟨δ + 1, by simp, 0, by simp⟩, fun η _ => ⟨0, by simp⟩⟩
  add_mem' := by
    rintro v w ⟨h1, h2, ⟨r, hr, C, hC⟩, h3⟩ ⟨h1', h2', ⟨r', hr', C', hC'⟩, h3'⟩
    refine ⟨h1.add h1', ⟨h2.1.add h2'.1, h2.2.add h2'.2⟩,
      ⟨min r r', lt_min hr hr', |C| + |C'|, fun t ht y => ?_⟩, fun η hη => ?_⟩
    · refine (size_add_le (v t) (w t) y).trans ?_
      rw [add_mul]
      refine add_le_add ((hC t ht y).trans ?_) ((hC' t ht y).trans ?_)
      · refine mul_le_mul (le_abs_self C) (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (abs_nonneg C)
        nlinarith [min_le_left r r']
      · refine mul_le_mul (le_abs_self C') (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le
          (abs_nonneg C')
        nlinarith [min_le_right r r']
    · obtain ⟨C, hC⟩ := h3 η hη
      obtain ⟨C', hC'⟩ := h3' η hη
      exact ⟨C + C', fun t ht y => (size_add_le (v t) (w t) y).trans
        ((add_le_add (hC t ht y) (hC' t ht y)).trans_eq (add_mul _ _ _).symm)⟩
  smul_mem' := by
    rintro c v ⟨h1, h2, ⟨r, hr, C, hC⟩, h3⟩
    have hc (t : ℝ) (y : Y) (a : ℝ) (h : size (v t) y ≤ a) : size (c • v t) y ≤ |c| * a :=
      (size_smul c (v t) y).trans_le (mul_le_mul_of_nonneg_left h (abs_nonneg c))
    refine ⟨contMDiff_const.mul h1, ⟨(c • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h2.1,
        (c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h2.2⟩,
      ⟨r, hr, |c| * C, fun t ht y => ?_⟩, fun η hη => ?_⟩
    · exact (hc t y _ (hC t ht y)).trans_eq (mul_assoc _ _ _).symm
    · obtain ⟨C, hC⟩ := h3 η hη
      exact ⟨|c| * C, fun t ht y => (hc t y _ (hC t ht y)).trans_eq (mul_assoc _ _ _).symm⟩

/-- The paths on which the operators that orient monopoles act. -/
theorem coe_slowPaths_zero : (slowPaths Y 0 : Set (ExtendedPath Y)) = weightedPaths Y := rfl

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (δ : ℝ)

/-- The sections of a slow path. -/
def slowSections : slowPaths Y δ →ₗ[ℝ] ℝ → FrameFields he SpinorPair where
  toFun v t := .mk he (extendedSection (v.1 t)) (FarTopology.InstantonClosed.contMDiff_slice
    (isSmoothFamily_extendedSection_iff.2 ⟨v.2.1, v.2.2.1⟩) t)
  map_add' v w := funext fun t => FrameFields.ext' (map_add extendedSection (v.1 t) (w.1 t))
  map_smul' c v := funext fun t => FrameFields.ext' (map_smul extendedSection c (v.1 t))

/-- The values of the sections. -/
theorem coe_slowSections (v : slowPaths Y δ) (t : ℝ) :
    ⇑(slowSections he δ v t) = extendedSection (v.1 t) := rfl

theorem injective_slowSections : Function.Injective (slowSections he δ) := fun _ _ h =>
  Subtype.ext (funext fun t => extendedSection.injective (congrArg DFunLike.coe (congrFun h t)))

/-- **The sections of the slow paths** are the smooth paths of sections with the same bounds. -/
theorem mem_range_slowSections_iff {p : ℝ → FrameFields he SpinorPair} :
    p ∈ LinearMap.range (slowSections he δ) ↔
      FarTopology.InstantonClosed.IsSmoothFamily (fun t => ⇑(p t)) ∧
        (∃ r > δ, ∃ C : ℝ, ∀ t ≥ 0, ∀ y, ‖p t y‖ ≤ C * Real.exp (-r * t)) ∧
          ∀ η > 0, ∃ C : ℝ, ∀ t ≤ 0, ∀ y, ‖p t y‖ ≤ C * Real.exp (-η * t) := by
  obtain ⟨K, hK, h⟩ := exists_size_le Y
  have key {v : ExtendedPath Y} {I : Set ℝ} {g : ℝ → ℝ} :
      (∃ C : ℝ, ∀ t ∈ I, ∀ y, size (v t) y ≤ C * g t) ↔
        ∃ C : ℝ, ∀ t ∈ I, ∀ y, ‖extendedSection (v t) y‖ ≤ C * g t :=
    ⟨fun ⟨C, hC⟩ => ⟨K * C, fun t ht y => (h (v t) y).2.trans
      ((mul_le_mul_of_nonneg_left (hC t ht y) hK.le).trans_eq (mul_assoc _ _ _).symm)⟩,
    fun ⟨C, hC⟩ => ⟨K * C, fun t ht y => (h (v t) y).1.trans
      ((mul_le_mul_of_nonneg_left (hC t ht y) hK.le).trans_eq (mul_assoc _ _ _).symm)⟩⟩
  constructor
  · rintro ⟨⟨v, h1, h2, ⟨r, hr, h3⟩, h4⟩, rfl⟩
    exact ⟨isSmoothFamily_extendedSection_iff.2 ⟨h1, h2⟩,
      ⟨r, hr, (key (I := Ici 0) (g := fun t => Real.exp (-r * t))).1 h3⟩,
      fun η hη => (key (I := Iic 0) (g := fun t => Real.exp (-η * t))).1 (h4 η hη)⟩
  · rintro ⟨h1, ⟨r, hr, h3⟩, h4⟩
    have e (t : ℝ) : extendedSection (extendedSection.symm ⇑(p t)) = ⇑(p t) :=
      extendedSection.apply_symm_apply _
    obtain ⟨h5, h6⟩ := isSmoothFamily_extendedSection_iff
      (w := fun t => extendedSection.symm ⇑(p t)) |>.1 (by simpa only [e] using h1)
    refine ⟨⟨fun t => extendedSection.symm ⇑(p t), h5, h6, ⟨r, hr, ?_⟩, fun η hη => ?_⟩,
      funext fun t => FrameFields.ext' (e t)⟩
    · exact (key (I := Ici 0) (g := fun t => Real.exp (-r * t))).2
        (by simpa only [e, mem_Ici] using h3)
    · exact (key (I := Iic 0) (g := fun t => Real.exp (-η * t))).2
        (by simpa only [e, mem_Iic] using h4 η hη)

end FurtherProofs.MonopoleKnot
