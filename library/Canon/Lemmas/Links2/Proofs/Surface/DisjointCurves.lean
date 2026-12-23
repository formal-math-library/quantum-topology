import Canon.Lemmas.Links2.Proofs.Surface.MinimalPosition
import Canon.Lemmas.Manifold.BallChart
import Canon.Other.Proofs.Lemmas.Manifold.Plane.Circle
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveMap
import Canon.Surface.ConjugacyProblem.Proofs.Filled.Boundary

/-!
# Curves that can be made disjoint

## Main results

* `Published2.Links.CurvePosition.canMiss_iff`
-/

open Set Topology Metric NormalSurfaces.Conjugacy
open scoped Manifold ContDiff

namespace Published2.Links.CurvePosition

open Canon (SimpleClosedCurve)
open Published2.CurvePosition

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F]

/-- In every neighbourhood of a point there is a null-homotopic curve. -/
theorem exists_small_curve {U : Set F} (hU : IsOpen U) {x : F} (hx : x ∈ U) :
    ∃ γ : SimpleClosedCurve (𝓡 2) F, γ.range ⊆ U ∧
      Surface.LoopHomotopic γ.toFun fun _ => x := by
  obtain ⟨i, hi, hinj, h0⟩ := Manifold.exists_ballChart (E := EuclideanSpace ℝ (Fin 2)) x
  obtain ⟨r, hr, hrU⟩ := Metric.isOpen_iff.1 (hU.preimage hi.contMDiff.continuous) 0 (by
    rwa [mem_preimage, h0])
  let L : ℂ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := Complex.orthonormalBasisOneI.repr
  let c := (SimpleClosedCurve.roundCircle 0 (r / 2) (half_pos hr).ne').mapDiffeomorph
    L.toContinuousLinearEquiv.toDiffeomorph
  have hc : ∀ t, ‖c t‖ = r / 2 := fun t => by
    change ‖L (0 + ((r / 2 : ℝ) : ℂ) * SimpleClosedCurve.unitCircle t)‖ = _
    rw [L.norm_map, zero_add, norm_mul, SimpleClosedCurve.norm_unitCircle, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (half_pos hr).le]
  refine ⟨c.map hi.contMDiff hinj fun y => ((hi y).mfderivToContinuousLinearEquiv
    (by simp)).injective, ?_, fun p => i ((1 - p.1) • c p.2), ?_, fun t => ?_, fun t => ?_,
    fun u t => ?_⟩
  · rintro _ ⟨t, rfl⟩
    exact hrU (mem_ball_zero_iff.2 (by rw [hc]; linarith))
  · exact hi.contMDiff.continuous.comp ((by fun_prop : Continuous fun p : ℝ × ℝ => 1 - p.1).smul
      (c.contMDiff_toFun.continuous.comp continuous_snd))
  · simp only [sub_zero, one_smul]
    rfl
  · simp [h0]
  · exact congrArg (fun y => i ((1 - u) • y)) (c.periodic t)

variable [T2Space F] [CompactSpace F] [ConnectedSpace F]

/-- A null-homotopic curve can be made disjoint from every other one, by free homotopies and by
isotopies. -/
theorem canMiss_of_null (o : Canon.ManifoldOrientation (𝓡 2) F) (a : SimpleClosedCurve (𝓡 2) F)
    {b : SimpleClosedCurve (𝓡 2) F} (hb : ∃ z, Surface.LoopHomotopic b.toFun fun _ => z) :
    CanMiss a b ∧ Surface.geometricIntersection a.range b.range = 0 := by
  obtain ⟨z, hz⟩ := hb
  have hd := a.dense_compl_range o
  have hc : IsClosed a.range :=
    (Surface.IsSimpleClosedCurve.isCompact (Links.Surface.isSimpleClosedCurve_range a)).isClosed
  constructor
  · obtain ⟨x, hx⟩ := hd.nonempty
    obtain ⟨γ, hγ, hγx⟩ := exists_small_curve hc.isOpen_compl hx
    refine ⟨a, γ, .refl a, ⟨1, .inl rfl, ?_⟩, disjoint_compl_right.mono_right hγ⟩
    have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) F
    have := PathConnectedSpace.of_locallyPathConnectedSpace (X := F)
    let p := PathConnectedSpace.somePath x z
    simp only [one_mul]
    exact hγx.trans (.trans ⟨fun q => p.extend q.1, p.continuous_extend.comp continuous_fst,
      fun _ => p.extend_zero, fun _ => p.extend_one, fun _ _ => rfl⟩ hz.symm)
  · obtain ⟨e, he, hbe⟩ := exists_chart_of_null o b hz
    obtain ⟨B, hB, haB⟩ := exists_isotopic_disjoint e he hc hd
    rw [← hbe] at hB
    refine nonpos_iff_eq_zero.1
      ((Surface.geometricIntersection_le_encard_inter (.refl _) hB).trans ?_)
    rw [haB.inter_eq, encard_empty]

/-- **Two curves can be made disjoint by free homotopies if and only if their geometric intersection
number is zero**, for smooth simple closed curves on a closed connected oriented surface. -/
theorem canMiss_iff (o : Canon.ManifoldOrientation (𝓡 2) F) {a b : SimpleClosedCurve (𝓡 2) F} :
    CanMiss a b ↔ Surface.geometricIntersection a.range b.range = 0 := by
  by_cases hb : ∃ z, Surface.LoopHomotopic b.toFun fun _ => z
  · exact iff_of_true (canMiss_of_null o a hb).1 (canMiss_of_null o a hb).2
  by_cases ha : ∃ z, Surface.LoopHomotopic a.toFun fun _ => z
  · obtain ⟨⟨x, y, hx, hy, hxy⟩, h⟩ := canMiss_of_null o b ha
    rw [Surface.geometricIntersection_comm] at h
    exact iff_of_true ⟨y, x, hy, hx, hxy.symm⟩ h
  push Not at ha hb
  have hiso : ∀ {x y : SimpleClosedCurve (𝓡 2) F}, x.IsHomotopicTo y →
      (∀ z, ¬ Surface.LoopHomotopic y.toFun fun _ => z) →
      Surface.IsotopicWithCompactSupport y.range x.range := fun {x y} hxy hy => by
    obtain ⟨f, hf, him⟩ := Canon.exists_isCompactlyIsotopicToId_image_iUnion_eq_of_not_loopHomotopic
      o (x := fun _ : Fin 1 => y) (y := fun _ => x)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) (fun _ => hy)
      (fun k l hkl => absurd (Subsingleton.elim k l) hkl) fun _ => hxy.symm
    rw [iUnion_const, iUnion_const] at him
    exact him ▸ isotopicWithCompactSupport_image hf _
  constructor
  · rintro ⟨x, y, hx, hy, hxy⟩
    refine nonpos_iff_eq_zero.1
      ((Surface.geometricIntersection_le_encard_inter (hiso hx ha) (hiso hy hb)).trans ?_)
    rw [hxy.inter_eq, encard_empty]
  · intro h
    obtain ⟨d, hd, hdc⟩ := SimpleClosedCurve.exists_isMinimalFamily o ![a, b] (by
      intro i
      fin_cases i
      · exact ha
      · exact hb)
    have hm := inMinimalPosition_of_isMinimalWith
      (Canon.finite_inter_range o (hd.transverse (zero_ne_one (α := Fin 2))))
      (hd.minimal (zero_ne_one (α := Fin 2)))
    refine ⟨d 0, d 1, hdc 0, hdc 1, ?_⟩
    rw [disjoint_iff_inter_eq_empty, ← encard_eq_zero, hm.encard_inter,
      ← Surface.geometricIntersection_congr_left (hiso (hdc 0) ha),
      ← Surface.geometricIntersection_congr_right _ (hiso (hdc 1) hb)]
    exact h

end Published2.Links.CurvePosition
