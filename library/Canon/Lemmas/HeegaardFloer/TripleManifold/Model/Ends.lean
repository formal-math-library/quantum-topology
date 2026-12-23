/-
The ends of three open handlebodies in the product of the plane and a surface.
-/
import Canon.Lemmas.HeegaardFloer.TripleManifold.Model.Corner
import Canon.Lemmas.Manifold.IccCurve

/-!
# The ends of open handlebodies in the product of the plane and the surface

The end of an open handlebody is the product of its boundary surface `S` and the line.  By the polar
coordinates at a corner the product of this end and the interval is mapped to the product of the
large triangle and `S`.

## Main definitions

* `FloerAnalysis.TripleManifold.toPlane i`: the map to the product of the plane and the surface.
* `FloerAnalysis.TripleManifold.ofPlane i`: its inverse.
-/

open Set Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.TripleManifold

variable {S : Type} {i : Fin 3}

/-- The map of the product of the interval and the end to the product of the plane and the
surface. -/
def toPlane (i : Fin 3) (q : unitInterval × S × ℝ) : ℂ × S :=
  (polar i q.1 (Real.tanh q.2.2), q.2.1)

/-- The inverse of the map `toPlane`. -/
def ofPlane (i : Fin 3) (q : ℂ × S) : unitInterval × S × ℝ :=
  (projIcc 0 1 zero_le_one (ray i q.1), q.2, Real.artanh (coord i q.1))

/-- The barycentric coordinate depends on the time only. -/
theorem coord_toPlane (i : Fin 3) (q : unitInterval × S × ℝ) :
    coord i (toPlane i q).1 = Real.tanh q.2.2 := coord_polar ..

/-- The barycentric coordinate of a point of the end lies between minus one and one. -/
theorem coord_toPlane_mem_Ioo (i : Fin 3) (q : unitInterval × S × ℝ) :
    coord i (toPlane i q).1 ∈ Ioo (-1) 1 := coord_toPlane i q ▸ tanh_mem_Ioo _

/-- The ends lie over the large triangle. -/
theorem toPlane_mem_largeTriangle (i : Fin 3) (q : unitInterval × S × ℝ) :
    (toPlane i q).1 ∈ largeTriangle :=
  polar_mem_largeTriangle i q.1.2 (tanh_mem_Ioo _).1.le (tanh_mem_Ioo _).2.le

/-- The map `ofPlane` is a left inverse of `toPlane`. -/
theorem ofPlane_toPlane (i : Fin 3) (q : unitInterval × S × ℝ) : ofPlane i (toPlane i q) = q := by
  refine Prod.ext ?_ (Prod.ext rfl ?_)
  · show projIcc (0 : ℝ) 1 zero_le_one (ray i (polar i q.1 (Real.tanh q.2.2))) = q.1
    rw [ray_polar i _ (tanh_mem_Ioo _).1, projIcc_val]
  · show Real.artanh (coord i (toPlane i q).1) = q.2.2
    rw [coord_toPlane, Real.artanh_tanh]

/-- The map to the product of the plane and the surface is injective. -/
theorem injective_toPlane (i : Fin 3) : Injective (toPlane (S := S) i) :=
  LeftInverse.injective (ofPlane_toPlane i)

/-- The map `ofPlane` is a right inverse over the large triangle less a corner and a side. -/
theorem toPlane_ofPlane {q : ℂ × S} (h : q.1 ∈ largeTriangle) (h' : coord i q.1 ∈ Ioo (-1) 1) :
    toPlane i (ofPlane i q) = q := by
  refine Prod.ext ?_ rfl
  show polar i (projIcc (0 : ℝ) 1 zero_le_one (ray i q.1))
    (Real.tanh (Real.artanh (coord i q.1))) = q.1
  rw [projIcc_of_mem _ (ray_mem_Icc h i), Real.tanh_artanh h', polar_ray h'.1]

/-- The product of the triangle and the surface is covered by the images of the ends. -/
theorem exists_toPlane_ofPlane {q : ℂ × S} (hq : q.1 ∈ triangle) :
    ∃ i, toPlane i (ofPlane i q) = q ∧ coord i q.1 ∈ Ioo (-1) 1 := by
  obtain ⟨i, hi⟩ := exists_coord_mem_Ioo hq
  exact ⟨i, toPlane_ofPlane (triangle_subset_largeTriangle hq) hi, hi⟩

variable [TopologicalSpace S]

/-- The inverse map is continuous. -/
theorem continuousAt_ofPlane {q : ℂ × S} (h : coord i q.1 ∈ Ioo (-1) 1) :
    ContinuousAt (ofPlane i) q := by
  have h1 {g : ℂ → ℝ} (hg : ContinuousAt g q.1) : ContinuousAt (fun q : ℂ × S => g q.1) q :=
    hg.comp continuousAt_fst
  refine ContinuousAt.prodMk (continuous_projIcc.continuousAt.comp
    (h1 (contDiffAt_ray h.1).continuousAt)) (continuousAt_snd.prodMk
    (h1 (g := fun t => Real.artanh (coord i t)) ?_))
  exact (contDiffAt_artanh h).continuousAt.comp (contDiff_coord i).continuous.continuousAt

variable [ChartedSpace ℂ S]

/-- The map to the product of the plane and the surface is smooth. -/
theorem contMDiff_toPlane (i : Fin 3) :
    ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ∞
      (toPlane (S := S) i) := by
  have h1 : ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : unitInterval × S × ℝ => (q.1 : ℝ) := contMDiff_subtypeVal_Icc.comp contMDiff_fst
  have h2 : ContMDiff ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) 𝓘(ℝ, ℝ) ∞
      fun q : unitInterval × S × ℝ => Real.tanh q.2.2 :=
    contDiff_tanh.contMDiff.comp (contMDiff_snd.comp contMDiff_snd)
  exact ((contDiff_polar i).contMDiff.comp (h1.prodMk_space h2)).prodMk
    (contMDiff_fst.comp contMDiff_snd)

/-- The inverse map is smooth on the large triangle. -/
theorem contMDiffWithinAt_ofPlane {q : ℂ × S} (h : q.1 ∈ largeTriangle)
    (h' : coord i q.1 ∈ Ioo (-1) 1) :
    ContMDiffWithinAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) ∞
      (ofPlane (S := S) i) (largeTriangle ×ˢ univ) q := by
  have h1 {f : ℂ → ℝ} (hf : ContDiffAt ℝ ∞ f q.1) :
      ContMDiffWithinAt (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℝ) ∞ (fun q : ℂ × S => f q.1)
        (largeTriangle ×ˢ univ) q :=
    (hf.contMDiffAt.comp q contMDiffAt_fst).contMDiffWithinAt
  refine ContMDiffWithinAt.prodMk ?_ (contMDiffWithinAt_snd.prodMk
    (h1 (f := fun t => Real.artanh (coord i t)) ?_))
  · exact (contMDiffOn_projIcc _ (ray_mem_Icc h i)).comp q (h1 (contDiffAt_ray h'.1)) fun q hq =>
      ray_mem_Icc hq.1 i
  · exact (contDiffAt_artanh h').comp _ (contDiff_coord i).contDiffAt

/-- The change from the polar coordinates at one corner to those at another is smooth. -/
theorem contMDiffAt_ofPlane_toPlane {l : Fin 3} {q : unitInterval × S × ℝ}
    (h : coord l (toPlane i q).1 ∈ Ioo (-1) 1) :
    ContMDiffAt ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) ∞
      (ofPlane l ∘ toPlane i) q := by
  rw [← contMDiffWithinAt_univ]
  exact (contMDiffWithinAt_ofPlane (toPlane_mem_largeTriangle i q) h).comp q
    (contMDiff_toPlane i).contMDiffAt.contMDiffWithinAt
    fun q _ => ⟨toPlane_mem_largeTriangle i q, trivial⟩

/-- The differential of the map to the product of the plane and the surface is bijective, boundary
points included. -/
theorem bijective_mfderiv_toPlane (i : Fin 3) (q : unitInterval × S × ℝ) :
    Bijective (mfderiv ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ))) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ))
      (toPlane (S := S) i) q) := by
  have h := mfderivWithin_comp q ((contMDiffWithinAt_ofPlane (toPlane_mem_largeTriangle i q)
      (coord_toPlane_mem_Ioo i q)).mdifferentiableWithinAt (by simp))
    ((contMDiff_toPlane i).mdifferentiable (by simp) q).mdifferentiableWithinAt
    (fun q _ => ⟨toPlane_mem_largeTriangle i q, trivial⟩) (uniqueMDiffWithinAt_univ _)
  rw [show ofPlane i ∘ toPlane (S := S) i = id from funext (ofPlane_toPlane i), mfderivWithin_univ,
    mfderivWithin_univ, mfderiv_id] at h
  have hi : Injective (mfderiv ((𝓡∂ 1).prod (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℂ)) (toPlane (S := S) i) q) := fun v w hvw =>
    (DFunLike.congr_fun h v).trans ((congrArg _ hvw).trans (DFunLike.congr_fun h w).symm)
  refine ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (K := ℝ)
    (V := EuclideanSpace ℝ (Fin 1) × ℂ × ℝ) (V₂ := ℂ × ℂ) ?_).1 hi⟩
  simp [Complex.finrank_real_complex]

end FloerAnalysis.TripleManifold
