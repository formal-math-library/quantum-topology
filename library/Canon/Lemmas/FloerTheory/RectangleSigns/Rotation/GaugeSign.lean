/-
Signs in a gauge under the rotation and along a segment of potentials.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.Sign
import Canon.Lemmas.FloerTheory.RectangleSigns.Rotation.RotationChange

/-!
# Borders in a rotated gauge, and segments of potentials

A gauge read at the rotated points turns a rotated border to the rotation of the gauged one.  Two
representatives with the same map and frames over a class for a complex family are joined by the
segment of their potentials, and the signs in one gauge are transported along it.

## Main results

* `FloerTheory.RectangleSigns.changeBorder_structureTarget`: the gauged rotated border.
* `FloerTheory.RectangleSigns.triangleGaugeSign_segment`: the signs along a segment.
-/

open Set Filter SingularInstanton HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (cornerCoord EndomorphismFamily TriangleClass)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip triangleWeight IsOverTriangle triangleOperator
  triangleSections triangleTargets triangleForms scaleBy)
open scoped Manifold ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ}

/-- **A rotated border in the rotated gauge** is the rotation of the border in the gauge. -/
theorem changeBorder_structureTarget {A G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
    (hA : ∀ p ∈ triangleStrip, Ring.inverse (G p) * A p =
      FloerAnalysis.Gauge.mulI d * Ring.inverse (G p))
    {f : StripBorder d} (hQ : ∀ i, (fun u => f.Q u i) ∈ triangleForms d) :
    changeBorder (fun p => G (cornerCoord p)) (fun p => Ring.inverse (G (cornerCoord p)))
        (f.transport (structureTarget A) (rotateChange d).back) =
      (changeBorder G (fun p => Ring.inverse (G p)) f).transport (rotateChange d).out
        (rotateChange d).back := by
  obtain ⟨n, n', ψ, Q, M⟩ := f
  refine congrArg₂ (fun a b => (⟨n, n', a, b, M⟩ : StripBorder d)) (funext fun j => funext fun p =>
    ?_) (funext fun u => funext fun i => ?_)
  · show Ring.inverse (G (cornerCoord p)) (structureTarget A (ψ j) p) =
      rotateTarget d (fieldMul (fun p => Ring.inverse (G p)) (ψ j)) p
    by_cases hp : p ∈ triangleStrip
    · rw [structureTarget_apply _ hp, rotateTarget_apply _ hp, fieldMul_apply]
      have h : ∀ w, Ring.inverse (G (cornerCoord p)) (A (cornerCoord p) w) =
          FloerAnalysis.Gauge.mulI d (Ring.inverse (G (cornerCoord p)) w) :=
        DFunLike.congr_fun (hA _ (mapsTo_cornerCoord hp))
      conv_rhs => rw [← scaleBy_mulI_apply]
      simp only [scaleBy, add_apply, smul_apply, ContinuousLinearMap.id_apply, map_add,
        map_smul, h]
    · rw [structureTarget_of_notMem _ hp, (rotate_of_notMem _ hp).2, map_zero]
  · obtain ⟨x, ℓ, hx, hl⟩ := hQ i
    have hl' : ∀ w, Q w i = ℓ (w x) := congrFun hl
    show Q (rotateSection d (rotateSection d (fieldMul _ u))) i =
      Q (fieldMul G (rotateSection d (rotateSection d u))) i
    rw [hl', hl']
    simp [rotateSection_apply _ hx, rotateSection_apply _ (mapsTo_cornerCoord hx),
      cornerCoord_iterate_three hx]

variable {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {R : ℝ → StripRep d X} {k : ℤ}
  {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} {f g : StripBorder d}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ}

omit [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] in
/-- A gauge serves every representative with the same map and frames. -/
theorem isTriangleGauge_of_eq {r r' : StripRep d X} (hG : IsTriangleGauge F r x y v k G)
    (hm : r'.map = r.map) (hf : r'.frame = r.frame) : IsTriangleGauge F r' x y v k G := by
  obtain ⟨m, a, b, B⟩ := r
  obtain ⟨m', a', b', B'⟩ := r'
  simp only [StripRep.map, StripRep.frame] at hm hf
  subst hm hf
  exact ⟨hG.contDiffOn, hG.bijective, hG.map_smul_I, hG.edge_one, hG.edge_lower, hG.edge_upper,
    hG.left, hG.corner, hG.right⟩

/-- **Along a segment of potentials** the signs in a gauge are transported. -/
theorem triangleGaugeSign_segment (hsgn : IsTriangleModelSigns sgn) (hK : IsComplexFamily K)
    (hR : ∀ u ∈ Icc (0 : ℝ) 1, IsOverTriangle (R u) K ψ)
    (hm : ∀ u, (R u).map = (R 0).map) (hfr : ∀ u, (R u).frame = (R 0).frame)
    (hcfr : ∀ u, (R u).coframe = (R 0).coframe)
    (hpot : ∀ u, ∀ p ∈ triangleStrip,
      (R u).potential p = (1 - u) • (R 0).potential p + u • (R 1).potential p)
    (hG : IsTriangleGauge F (R 0) x y v k G)
    (hf : f.IsFraming (triangleOperator (R 0) K) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hg : g.IsFraming (triangleOperator (R 1) K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) {σ : ℤ}
    (hσ : TransportSign (fun u => triangleOperator (R u) K) (triangleSections d)
      (triangleTargets d) (triangleForms d) f g σ) :
    triangleGaugeSign sgn F (R 1) x y v k G g = σ * triangleGaugeSign sgn F (R 0) x y v k G f := by
  have m0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
  have m1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) (hR 0 m0) k
  have hGu : ∀ u, IsTriangleGauge F (R u) x y v k G := fun u =>
    isTriangleGauge_of_eq hG (hm u) (hfr u)
  have hS : ∀ u ∈ Icc (0 : ℝ) 1, IsTrianglePotential (F.ab.angle x) (F.bc.angle y)
      (shiftEnd k (F.ac.angle v)) (gaugePotential (R u) G) := fun u hu =>
    (hGu u).isTrianglePotential (hR u hu) hK
  have haff : ∀ u, ∀ p ∈ triangleStrip, gaugePotential (R u) G p =
      (1 - u) • gaugePotential (R 0) G p + u • gaugePotential (R 1) G p := fun u p hp => by
    refine ContinuousLinearMap.ext fun w => ?_
    simp only [gaugePotential, hfr u, hfr 1, hcfr u, hcfr 1, hpot u p hp, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, map_add, map_smul]
    match_scalars <;> ring
  obtain ⟨C₀, hC₀⟩ := (hS 0 m0).exists_bound
  obtain ⟨C₁, hC₁⟩ := (hS 1 m1).exists_bound
  have hsup : IsTriangleSupContinuous (fun u => gaugePotential (R u) G) (Icc (0 : ℝ) 1) := by
    intro u₀ _ ε hε
    have hlim : Tendsto (fun u : ℝ => |u - u₀| * (C₀ + C₁)) (𝓝[Icc 0 1] u₀) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds
        ((show Continuous fun u : ℝ => |u - u₀| * (C₀ + C₁) by fun_prop).tendsto' u₀ 0 (by simp))
    filter_upwards [hlim.eventually (eventually_le_nhds hε)] with u hu p hp
    refine le_trans ?_ hu
    have e : triangleWeight p • (gaugePotential (R u) G p - gaugePotential (R u₀) G p) =
        (u - u₀) • (triangleWeight p • gaugePotential (R 1) G p -
          triangleWeight p • gaugePotential (R 0) G p) := by
      rw [haff u p hp, haff u₀ p hp]
      module
    rw [e, norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
    linarith [hC₀ p hp, hC₁ p hp]
  refine (hsgn _ _ _ ha hb hc).transport (fun u => gaugePotential (R u) G) _ _ σ hS hsup
    (hG.isTriangleFraming (hR 0 m0) hK hf) ((hGu 1).isTriangleFraming (hR 1 m1) hK hg) ?_
  exact (hG.change (hR 0 m0) hK).transportSign
    (D' := fun u => triangleModelOperator (gaugePotential (R u) G))
    (fun u hu => (hGu u).intertwines (hR u hu) hK) hf hg hσ

end FloerTheory.RectangleSigns

end
