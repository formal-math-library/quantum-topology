/-
The frame of the genus one diagram of the 3-sphere is homotopic to the quaternion frame.
-/
import Canon.Manifold.FramingHomotopy
import Canon.Lemmas.Kuperberg.CliffordFrame

/-!
# A homotopy from the quaternion frame to the turned one

The frame `Kuperberg.cliffordFrame` is the quaternion frame turned at the point `p` by the
rotation with the two parameters `(v₁, v₂)` of `p`. The parameters range over a plane, so
shrinking them to `0` is a homotopy of framings.

* `Kuperberg.framingHomotopic_quatFrame_cliffordFrame`: the two framings are homotopic.
-/

open scoped Manifold ContDiff Topology
open Set Metric Module

namespace Kuperberg

/-- The rotation with both parameters `0` is the identity. -/
theorem cliffordTurn_zero_zero :
    cliffordTurn 0 0 = LinearEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3)) := by
  ext a i
  rw [cliffordTurn_apply]
  fin_cases i <;> simp [cliffordTurnMatrix, Fin.sum_univ_three]

/-- The rotation applied to a vector is continuous in the parameters and the vector. -/
theorem continuous_cliffordTurn_apply :
    Continuous fun q : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 3) => cliffordTurn q.1.1 q.1.2 q.2 := by
  refine (PiLp.homeomorph 2 _).comp_continuous_iff.1 (continuous_pi fun i => ?_)
  have hM : ∀ k : Fin 3, Continuous fun v : ℝ × ℝ => cliffordTurnMatrix v.1 v.2 i k := by
    have hD : Continuous fun v : ℝ × ℝ => (1 + v.1 ^ 2 + v.2 ^ 2)⁻¹ :=
      Continuous.inv₀ (by fun_prop) fun v => by positivity
    intro k
    fin_cases i <;> fin_cases k <;> simp [cliffordTurnMatrix] <;> fun_prop
  refine (continuous_finsetSum Finset.univ fun k _ => ((hM k).comp continuous_fst).mul
    ((EuclideanSpace.proj (𝕜 := ℝ) k).continuous.comp continuous_snd)).congr fun q => ?_
  exact (cliffordTurn_apply _ _ _ _).symm

/-- The quaternion frame of the 3-sphere and the turned frame `Kuperberg.cliffordFrame` are
homotopic framings. -/
theorem framingHomotopic_quatFrame_cliffordFrame :
    Manifold.FramingHomotopic (Manifold.sphereOrientation 3) Manifold.quatFrame cliffordFrame := by
  have hV : Continuous fun p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 =>
      (cliffordV1 (p : EuclideanSpace ℝ (Fin 4)), cliffordV2 (p : EuclideanSpace ℝ (Fin 4))) := by
    unfold cliffordV1 cliffordV2 cliffordW1 cliffordW2
    fun_prop
  let V : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → ℝ × ℝ := fun q =>
    ((q.1 : ℝ) * cliffordV1 (q.2 : EuclideanSpace ℝ (Fin 4)),
      (q.1 : ℝ) * cliffordV2 (q.2 : EuclideanSpace ℝ (Fin 4)))
  have hVc : Continuous V :=
    ((continuous_subtype_val.comp continuous_fst).mul (hV.comp continuous_snd).fst).prodMk
      ((continuous_subtype_val.comp continuous_fst).mul (hV.comp continuous_snd).snd)
  let G : unitInterval → (p : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) →
      EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t p =>
    (cliffordTurn (V (t, p)).1 (V (t, p)).2).trans (Manifold.quatFrame p)
  have hc : Continuous fun q : (unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ×
      EuclideanSpace ℝ (Fin 3) => (⟨q.1.2, G q.1.1 q.1.2 q.2⟩ :
        TangentBundle (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    Manifold.continuous_quatFrame.comp ((continuous_snd.comp continuous_fst).prodMk
      (continuous_cliffordTurn_apply.comp ((hVc.comp continuous_fst).prodMk continuous_snd)))
  refine ⟨G, hc, fun t => ⟨hc.comp (((continuous_const.prodMk continuous_fst)).prodMk
    continuous_snd), fun p => ?_⟩, ?_, ?_⟩
  · refine (Manifold.Orientation.map_trans_apply _ (Manifold.quatFrame p) _).trans ?_
    have key : ∀ x : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 3))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))),
        _root_.Orientation.map _ (cliffordTurn (V (t, p)).1 (V (t, p)).2) x = x := fun x =>
      (_root_.Orientation.map_eq_iff_det_pos x _ (Fintype.card_fin _)).2
        (by rw [det_cliffordTurn]; exact one_pos)
    exact (congrArg _ (key _)).trans (Manifold.quatFrame_orientation p)
  · funext p
    simp [G, V, cliffordTurn_zero_zero]
  · funext p
    simp [G, V, cliffordFrame]

end Kuperberg
