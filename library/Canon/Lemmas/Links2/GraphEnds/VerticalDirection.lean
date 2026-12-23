/-
The direction and the framing of the vertical ribbons of a cylinder.
-/
import Canon.Lemmas.CGP.CylinderEndFigure
import Canon.Lemmas.CGP.CylinderGluing

/-!
# The direction and the framing of vertical ribbons

Seen by the height of the cylinder over a decorated surface, the vertical ribbon over a marked point
rises exactly when the point is positive.  So vertical ribbons traversed downwards are not vertical
ribbons of the cylinder.

## Main results

* `CGP.exists_direction_of_mem_verticalFigure`: the direction of a vertical ribbon.
* `CGP.exists_framing_of_mem_verticalFigure`: the framing of a vertical ribbon.
* `CGP.not_verticalFigure_subset_of_deriv_neg`: ribbons traversed downwards are not vertical
  ribbons of the cylinder.
-/

noncomputable section

namespace CGP

open scoped Manifold Topology ContDiff
open BordismB QuantumGroup.UnrolledSl2 Set Filter

variable {r : ℕ} (S : DecoratedSurface r)

/-- A positive multiple of a vector or of its opposite, seen by a linear form which is positive on
the vector. -/
private theorem pos_smul_iff (L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin (2 + 1))} (hv : 0 < L v) {a : ℝ} (ha : 0 < a) (b : Bool) :
    0 < L ((a * if b then 1 else -1) • v) ↔ b = true := by
  rw [map_smul, smul_eq_mul, mul_pos_iff_of_pos_right hv]
  cases b <;> simp [ha, ha.le]

/-- A vector or its opposite, seen by a linear form which is negative on the vector. -/
private theorem not_pos_smul_iff (L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] ℝ)
    {v : EuclideanSpace ℝ (Fin (2 + 1))} (hv : L v < 0) (b : Bool) :
    ¬ (0 < L (((1 : ℝ) * if b then 1 else -1) • v) ↔ b = true) := by
  rw [map_smul, smul_eq_mul]
  cases b <;> simp [hv, hv.le]

/-- A combination of two vectors, seen by a linear map which vanishes on one of them. -/
private theorem map_framing (L : EuclideanSpace ℝ (Fin (2 + 1)) →L[ℝ] EuclideanSpace ℝ (Fin 2))
    {v w : EuclideanSpace ℝ (Fin (2 + 1))} {u : EuclideanSpace ℝ (Fin 2)} (hv : L v = 0)
    (hw : L w = -u) (b c : ℝ) : L (b • w + c • v) = -b • u := by
  rw [map_add, map_smul, map_smul, hv, hw, smul_zero, add_zero, smul_neg, neg_smul]

/-- A point of the vertical ribbons of a cylinder lies over a marked point `p`, at a height strictly
between `0` and `1`, and has the colour of `p`; the height increases along the ribbon exactly when
`p` is positive. -/
theorem exists_direction_of_mem_verticalFigure
    {z : Σ x : (BordismB.cylinder S.surface).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r}
    (hz : z ∈ (verticalFigure S (cylinderPoint S.surface)).1) :
    ∃ p ∈ S.marks, CGP.cylinderProj S.surface z.1 = p.pt ∧
      cylinderHeight S.surface z.1 ∈ Ioo (0 : ℝ) 1 ∧ z.2.2.2 = p.colour ∧
      ((0 : ℝ) < mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight S.surface) z.1 z.2.1 ↔
        p.positive = true) := by
  obtain ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩ := hz
  refine ⟨p, hp, cylinderProj_cylinderPoint _ _ _, ?_, rfl, ?_⟩
  · show cylinderHeight S.surface (cylinderPoint S.surface t p.pt) ∈ Ioo (0 : ℝ) 1
    rwa [cylinderHeight_cylinderPoint S.surface (Ioo_subset_Icc_self ht)]
  · exact pos_smul_iff (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight S.surface)
      (cylinderPoint S.surface t p.pt))
      (one_pos.trans_eq (mfderiv_cylinderHeight_vertical S.surface ht p.pt).symm) ha _

/-- At a point of the vertical ribbons of a cylinder over the marked point `p` the framing vector
lies over a negative multiple of the tangent vector of `p`. -/
theorem exists_framing_of_mem_verticalFigure
    {z : Σ x : (BordismB.cylinder S.surface).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
      TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r}
    (hz : z ∈ (verticalFigure S (cylinderPoint S.surface)).1) :
    ∃ p ∈ S.marks, CGP.cylinderProj S.surface z.1 = p.pt ∧
      ∃ b > (0 : ℝ), (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (CGP.cylinderProj S.surface) z.1 z.2.2.1 :
        EuclideanSpace ℝ (Fin 2)) = -b • (p.vec : EuclideanSpace ℝ (Fin 2)) := by
  obtain ⟨p, hp, t, ht, a, ha, b, hb, c, rfl⟩ := hz
  exact ⟨p, hp, cylinderProj_cylinderPoint _ _ _, b, hb,
    map_framing (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) (CGP.cylinderProj S.surface)
      (cylinderPoint S.surface t p.pt)) (mfderiv_cylinderProj_vertical S.surface ht p.pt)
      (mfderiv_cylinderProj_horizontal S.surface ht p.pt (-p.vec)) b c⟩

/-- Over a surface with a marked point, ribbons which are traversed downwards at some height are not
vertical ribbons of the cylinder. -/
theorem not_verticalFigure_subset_of_deriv_neg {p : MarkedPoint r S.surface} (hp : p ∈ S.marks)
    {θ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (hθ : ∀ᶠ s in 𝓝 t, θ s ∈ Ioo (0 : ℝ) 1) {d : ℝ}
    (hd : d < 0) (hθd : HasDerivAt θ d t) :
    ¬ (verticalFigure S fun t x => cylinderPoint S.surface (θ t) x).1 ⊆
      (verticalFigure S (cylinderPoint S.surface)).1 := by
  intro h
  have hz : (⟨cylinderPoint S.surface (θ t) p.pt, _⟩ :
      Σ x : (BordismB.cylinder S.surface).carrier, TangentSpace (𝓡∂ (2 + 1)) x ×
        TangentSpace (𝓡∂ (2 + 1)) x × WeightModuleB r) ∈
        (verticalFigure S fun t x => cylinderPoint S.surface (θ t) x).1 :=
    ⟨p, hp, t, ht, 1, one_pos, 1, one_pos, 0, rfl⟩
  obtain ⟨p', hp', hpt, -, -, hdir⟩ := exists_direction_of_mem_verticalFigure S (h hz)
  obtain rfl : p = p' := S.injOn_pt hp hp' ((cylinderProj_cylinderPoint _ _ _).symm.trans hpt)
  have hcomp := mfderiv_comp t
    ((contMDiff_cylinderHeight S.surface).mdifferentiableAt (by simp))
    ((mdifferentiableAt_cylinderPoint_left S.surface hθ.self_of_nhds p.pt).comp t
      hθd.differentiableAt.mdifferentiableAt)
  have he : cylinderHeight S.surface ∘ (fun s => cylinderPoint S.surface s p.pt) ∘ θ =ᶠ[𝓝 t] θ := by
    filter_upwards [hθ] with s hs
    exact cylinderHeight_cylinderPoint S.surface (Ioo_subset_Icc_self hs) p.pt
  rw [he.mfderiv_eq, mfderiv_eq_fderiv] at hcomp
  have hneg : fderiv ℝ θ t 1 < 0 := by
    rwa [hθd.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  exact not_pos_smul_iff (mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) (cylinderHeight S.surface)
    (cylinderPoint S.surface (θ t) p.pt))
    ((congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) hcomp).symm.trans_lt hneg) _ hdir

end CGP
