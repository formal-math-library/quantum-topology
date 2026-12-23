/-
A contractible manifold has a spin structure.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoopValue
import Canon.Lemmas.HandleCalculus.Proofs.Wall.Frames.Lift
import Canon.Lemmas.Manifold.FrameBundleConnected
import Canon.Lemmas.FurtherNotions.SpinReduction.FrameAction
import Canon.Lemmas.SpinTQFT.Rigid.Coordinates
import Mathlib.Topology.Homotopy.Contractible

/-!
# A contractible manifold has a spin structure

The frames over one point of a contractible oriented manifold carry the fundamental group of the
whole frame bundle: a loop of frames that bounds in the bundle bounds over the point, because a
contraction of the manifold moves the disc into one fibre.  So the character of the matrices of
positive determinant that is `-1` on the turns of planes is a spin structure.

## Main results

* `FurtherNotions.SpinSurface.exists_turnCharacter`: the character of the matrices.
* `FurtherNotions.SpinSurface.homotopic_refl_of_map_frameOfMatrix`: a loop of matrices bounds when the
  loop of frames does.
* `FurtherNotions.SpinSurface.nonempty_spinStructureB_of_contractibleSpace`: the spin structure.
-/

open scoped Manifold ContDiff
open Module Manifold Set

noncomputable section

namespace FurtherNotions.SpinSurface

/-- The fundamental group of the matrices of positive determinant has a character that is `-1` on
every turn of a plane. -/
theorem exists_turnCharacter (n : ℕ) :
    ∃ χ : FundamentalGroup ↥(Matrix.DetPos (Fin n)) 1 →* ℤˣ,
      ∀ (i j : Fin n) (h : i ≠ j), χ (Matrix.rotationClass i j h) = -1 := by
  have h1 : SpinReduction.orthogonalize n 1 = 1 := SpinReduction.orthogonalize_toDetPos 1
  refine ⟨(SpinReduction.coverCharacter n).comp
    (FundamentalGroup.mapOfEq (SpinReduction.orthogonalize n) h1), fun i j h => ?_⟩
  obtain ⟨δ, hδ⟩ := SpinReduction.exists_path_planeRotation i j h
  rw [MonoidHom.comp_apply, FundamentalGroup.mapOfEq_apply]
  refine SpinReduction.coverCharacter_eq (-1) δ
    ((((FundamentalGroup.circleLoop (Matrix.rotationLoop i j h)).cast
      (Matrix.rotationLoop_one i j h).symm (Matrix.rotationLoop_one i j h).symm).map
        (map_continuous (SpinReduction.orthogonalize n))).cast h1.symm h1.symm) fun t => ?_
  have h2 : Matrix.rotationLoop i j h (Circle.exp (2 * Real.pi * t)) =
      SpinReduction.toDetPos n (SpinReduction.rotation n (δ t)) := Subtype.ext (hδ t).symm
  show SpinReduction.orthogonalize n (Matrix.rotationLoop i j h _) = _
  rw [h2, SpinReduction.orthogonalize_toDetPos]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {o : Manifold.Orientation I M}

open OrientedFrameBundle

/-- The distance of a point of the square from the boundary, cut off at a quarter and stretched to
the unit interval. -/
def squareDepth (y : unitInterval × unitInterval) : unitInterval :=
  projIcc 0 1 zero_le_one (4 * min (min (y.1 : ℝ) (1 - y.1)) (min (y.2 : ℝ) (1 - y.2)))

/-- The map of the unit interval that is constant near the ends and twice as fast between. -/
def widen (t : unitInterval) : unitInterval := projIcc 0 1 zero_le_one (2 * (t : ℝ) - 1 / 2)

/-- The depth is continuous. -/
theorem continuous_squareDepth : Continuous squareDepth := by
  unfold squareDepth
  fun_prop

/-- Widening is continuous. -/
theorem continuous_widen : Continuous widen := by
  unfold widen
  fun_prop

/-- The first quarter is widened to the start. -/
theorem widen_eq_zero {t : unitInterval} (h : (t : ℝ) ≤ 1 / 4) : widen t = 0 :=
  projIcc_of_le_left zero_le_one (by linarith)

/-- The last quarter is widened to the end. -/
theorem widen_eq_one {t : unitInterval} (h : 3 / 4 ≤ (t : ℝ)) : widen t = 1 :=
  projIcc_of_right_le zero_le_one (by linarith)

/-- A point that is not deep is carried to the boundary by widening both coordinates. -/
theorem squareDepth_eq_one_or (y : unitInterval × unitInterval) :
    squareDepth y = 1 ∨ widen y.1 = 0 ∨ widen y.1 = 1 ∨ widen y.2 = 0 ∨ widen y.2 = 1 := by
  by_contra! h
  refine h.1 (projIcc_of_right_le zero_le_one ?_)
  have h1 : (1 : ℝ) / 4 ≤ y.1 := le_of_not_ge fun h' => h.2.1 (widen_eq_zero h')
  have h2 : (y.1 : ℝ) ≤ 3 / 4 := le_of_not_ge fun h' => h.2.2.1 (widen_eq_one h')
  have h3 : (1 : ℝ) / 4 ≤ y.2 := le_of_not_ge fun h' => h.2.2.2.1 (widen_eq_zero h')
  have h4 : (y.2 : ℝ) ≤ 3 / 4 := le_of_not_ge fun h' => h.2.2.2.2 (widen_eq_one h')
  have : (1 : ℝ) / 4 ≤ min (min (y.1 : ℝ) (1 - y.1)) (min (y.2 : ℝ) (1 - y.2)) :=
    le_min (le_min h1 (by linarith)) (le_min h3 (by linarith))
  linarith

/-- A loop of matrices of positive determinant bounds when the loop of frames over one point of a
contractible manifold that it gives does. -/
theorem homotopic_refl_of_map_frameOfMatrix [ContractibleSpace M] (p₀ : OrientedFrameBundle o)
    (μ : Path (1 : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) 1)
    (h : (μ.map (frameOfMatrix p₀).continuous).Homotopic (Path.refl _)) :
    μ.Homotopic (Path.refl 1) := by
  obtain ⟨b, -⟩ := p₀.2
  have : FiniteDimensional ℝ E := Module.Finite.of_basis b
  obtain ⟨G⟩ := h
  obtain ⟨c, ⟨D⟩⟩ := id_nullhomotopic M
  obtain ⟨K, hK0, hK⟩ := HandleCalculus.exists_lift_homotopy_of_compactSpace
    (exists_isOpen_transport o)
    ⟨fun z : (unitInterval × unitInterval) × unitInterval => D (z.2, proj (G z.1)), by fun_prop⟩
    (G : C(unitInterval × unitInterval, OrientedFrameBundle o)) fun y => (D.apply_zero _).symm
  have hι : frameOfMatrix p₀ 1 = p₀ := frameOfMatrix_one p₀
  -- over the boundary of the square the frames stay over the point
  have hG : ∀ y : unitInterval × unitInterval, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1) →
      ∃ A, G y = frameOfMatrix p₀ A := by
    rintro ⟨t, s⟩ (h | h | h | h) <;> simp only at h <;> subst h
    · exact ⟨μ s, G.apply_zero s⟩
    · exact ⟨1, G.apply_one s⟩
    · exact ⟨1, G.source t⟩
    · exact ⟨1, G.target t⟩
  have hproj : ∀ y : unitInterval × unitInterval, proj (K ((0, 0), squareDepth y)) =
      proj (K ((widen y.1, widen y.2), squareDepth y)) := fun y => by
    rw [hK, hK]
    show D (squareDepth y, proj (G (0, 0))) = D (squareDepth y, proj (G (widen y.1, widen y.2)))
    rcases squareDepth_eq_one_or y with h | h
    · rw [h, D.apply_one, D.apply_one]
      rfl
    · obtain ⟨A, hA⟩ := hG (0, 0) (Or.inl rfl)
      obtain ⟨B, hB⟩ := hG (widen y.1, widen y.2) h
      rw [hA, hB, proj_frameOfMatrix, proj_frameOfMatrix]
  let Ψ : C(unitInterval × unitInterval, ↥(Matrix.DetPos (Fin (finrank ℝ E)))) :=
    ⟨fun y => coordinates
        ⟨(K ((0, 0), squareDepth y), K ((widen y.1, widen y.2), squareDepth y)), hproj y⟩,
      continuous_coordinates.comp (Continuous.subtype_mk (by
        have := continuous_squareDepth
        have := continuous_widen
        fun_prop) _)⟩
  have hΨ : ∀ y A, squareDepth y = 0 → G (widen y.1, widen y.2) = frameOfMatrix p₀ A → Ψ y = A :=
    fun y A hy hA => coordinates_eq_of_frameOfMatrix_eq (by
      show frameOfMatrix (K ((0, 0), squareDepth y)) A = K ((widen y.1, widen y.2), squareDepth y)
      rw [hy, hK0, hK0]
      refine Eq.trans ?_ hA.symm
      exact congrArg (fun q => frameOfMatrix q A) ((G.source 0).trans hι))
  have hd : ∀ y : unitInterval × unitInterval, (y.1 = 0 ∨ y.1 = 1 ∨ y.2 = 0 ∨ y.2 = 1) →
      squareDepth y = 0 := by
    rintro ⟨t, s⟩ h
    refine projIcc_of_le_left zero_le_one (mul_nonpos_of_nonneg_of_nonpos (by norm_num) ?_)
    rcases h with h | h | h | h <;> simp only at h <;> subst h
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (by simp))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (by simp))
    · exact (min_le_right _ _).trans ((min_le_left _ _).trans (by simp))
    · exact (min_le_right _ _).trans ((min_le_right _ _).trans (by simp))
  have h0 : widen 0 = 0 := widen_eq_zero (by norm_num)
  have h1 : widen 1 = 1 := widen_eq_one (by norm_num)
  have hμ : μ.Homotopic (μ.reparam widen continuous_widen h0 h1) :=
    ⟨Path.Homotopy.reparam μ widen continuous_widen h0 h1⟩
  refine hμ.trans ⟨⟨⟨Ψ, fun s => ?_, fun s => ?_⟩, fun t s hs => ?_⟩⟩
  · exact hΨ (0, s) _ (hd _ (Or.inl rfl)) (by rw [h0]; exact G.apply_zero _)
  · exact hΨ (1, s) _ (hd _ (Or.inr (Or.inl rfl))) (by rw [h1]; exact G.apply_one _)
  · rcases hs with rfl | rfl
    · refine (hΨ (t, 0) 1 (hd _ (by simp)) (by rw [h0]; exact G.source _)).trans ?_
      simp
    · refine (hΨ (t, 1) 1 (hd _ (by simp)) (by rw [h1]; exact G.target _)).trans ?_
      simp

/-- **A contractible manifold is spin.**  An oriented contractible manifold has a spin structure at
every base frame. -/
theorem nonempty_spinStructureB_of_contractibleSpace {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] [IsManifold I ∞ M] {o : Manifold.Orientation I M} [ContractibleSpace M]
    (p₀ : OrientedFrameBundle o) : Nonempty (SpinStructureB o p₀) := by
  obtain ⟨χ, hχ⟩ := exists_turnCharacter (finrank ℝ E)
  have hι : frameOfMatrix p₀ 1 = p₀ := frameOfMatrix_one p₀
  let ι := FundamentalGroup.mapOfEq (frameOfMatrix p₀) hι
  have hι' : ∀ μ : Path (1 : ↥(Matrix.DetPos (Fin (finrank ℝ E)))) 1,
      ι (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) =
        FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
          ((μ.map (frameOfMatrix p₀).continuous).cast hι.symm hι.symm)) := fun μ => by
    rw [FundamentalGroup.mapOfEq_apply]
    rfl
  have hsurj : Function.Surjective ι := fun g => by
    have hg : FundamentalGroup.map proj p₀ g = 1 := Subsingleton.elim _ _
    obtain ⟨ℓ, hℓ, rfl⟩ := FundamentalGroup.exists_path_fiber_of_map_eq_one
      proj (exists_isOpen_transport o) p₀ g hg
    obtain ⟨μ, hμ⟩ := exists_path_frameOfMatrix_eq p₀ ℓ hℓ
    refine ⟨FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ), (hι' μ).trans ?_⟩
    exact congrArg (fun ν => FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ν))
      (Path.ext (funext hμ))
  have hker : ι.ker ≤ χ.ker := fun m hm => by
    obtain ⟨μ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath m)
    have h1 : ι (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk μ)) = 1 := hm
    rw [hι'] at h1
    have h2 : ((μ.map (frameOfMatrix p₀).continuous).cast hι.symm hι.symm).Homotopic
        (Path.refl p₀) := Path.Homotopic.Quotient.eq.1 h1
    have h3 : μ.Homotopic (Path.refl 1) := homotopic_refl_of_map_frameOfMatrix p₀ μ (by
      obtain ⟨K⟩ := h2
      exact ⟨⟨⟨K.toContinuousMap, K.apply_zero, fun s => (K.apply_one s).trans hι.symm⟩,
        fun t s hs => K.prop' t s hs⟩⟩)
    exact congrArg χ (congrArg FundamentalGroup.fromPath (Path.Homotopic.Quotient.eq.2 h3)) |>.trans
      (map_one χ)
  refine ⟨ι.liftOfSurjective hsurj ⟨χ, hker⟩, fun q i j hij g hg => ?_⟩
  obtain ⟨γ⟩ := OrientedFrameBundle.joined q p₀
  have hrot : (rotationLoop q i j hij).Homotopic (rotationLoop p₀ i j hij) :=
    ⟨⟨⟨fun z => frameOfMatrix (γ z.1) (Matrix.rotationLoop i j hij z.2),
      SpinReduction.continuous_frameOfMatrix.comp (f := fun z : unitInterval × Circle =>
        (γ z.1, Matrix.rotationLoop i j hij z.2)) (by fun_prop)⟩,
      fun z => by simp [frameOfMatrix_rotationLoop], fun z => by simp [frameOfMatrix_rotationLoop]⟩⟩
  have hrep : FundamentalGroup.RepresentsLoop (ι (Matrix.rotationClass i j hij))
      (rotationLoop p₀ i j hij) := by
    rw [Matrix.rotationClass, hι']
    exact FundamentalGroup.representsLoop_fromPath _ _ fun t =>
      (frameOfMatrix_rotationLoop p₀ i j hij _).symm
  rw [FundamentalGroup.RepresentsLoop.map_eq _ (hg.of_homotopic hrot) hrep, ← hχ i j hij]
  exact MonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨χ, hker⟩ _

end FurtherNotions.SpinSurface

end
