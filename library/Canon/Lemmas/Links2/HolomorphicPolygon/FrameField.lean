import Canon.Lemmas.FloerApplications.Signs.Triangle.Reframe
import Canon.Lemmas.Links2.HolomorphicPolygon.StripCoordinates
import Canon.Lemmas.Links2.HolomorphicPolygon.TriangleLinearization
import Canon.Lemmas.Links2.WhitneyPolygon.SmoothTriangle

/-!
# Vector fields along a triangle from its unknowns

A frame along a triangle, in the coordinates of the strip, turns a map of the strip to `ℂ^d` into a
vector field along the triangle.  If the map is smooth off the origin and real on the edges, then
the field is smooth up to the sides and tangent to the three submanifolds there.

## Main results

* `Published2.Links.HolomorphicPolygon.frameField`: the vector field.
* `Published2.Links.HolomorphicPolygon.contMDiffOn_frameField`: it is smooth off the vertices.
* `Published2.Links.HolomorphicPolygon.frameField_mem_tangentVectors`: it is tangent on the sides.
-/

open scoped Manifold ContDiff Topology
open FloerAnalysis hiding triangleStrip
open HeegaardFloer hiding halfPlanePoint
open Metric Set
open Complex (equivRealProdCLM)
open FarFloer.ContactIndependence (triangleStrip triangleSections IsOverTriangle)
open FarFloer.Signs Published2.WhitneyPolygon

noncomputable section

namespace Published2.Links.HolomorphicPolygon

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]

/-- The vector field along `u` that is `ζ` in the frame of `r`. -/
def frameField (u : ℂ → X) (r : StripRep d X) (ζ : ℝ × ℝ → Fin d → ℂ) (z : ℂ) :
    TangentSpace 𝓘(ℝ, Fin d → ℂ) (u z) :=
  r.frame (equivRealProdCLM (stripInv z)) (ζ (equivRealProdCLM (stripInv z)))

/-- The coordinates of the strip carry the closed disk without the vertices to the triangle. -/
theorem stripInv_mem_triangleStrip {z : ℂ} (hz : z ∈ puncturedTriangle) :
    equivRealProdCLM (stripInv z) ∈ triangleStrip ∧
      stripPoint (equivRealProdCLM (stripInv z)) = z := by
  simp only [puncturedTriangle, Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff,
    mem_singleton_iff, not_or] at hz
  have h := stripMap_stripInv_of_ne hz.1 hz.2.1 hz.2.2.2
  refine ⟨⟨⟨re_stripInv_mem hz.1 hz.2.1 hz.2.2.2, mem_univ _⟩, fun h0 => hz.2.2.1 ?_⟩, ?_⟩
  · have h0' : stripInv z = 0 := equivRealProdCLM.injective (h0.trans (map_zero _).symm)
    rw [← h, h0', stripMap_zero_eq]
  · rw [stripPoint_eq, ContinuousLinearEquiv.symm_apply_apply, h]

variable [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {u : ℂ → X} {r : StripRep d X} {ζ : ℝ × ℝ → Fin d → ℂ}

/-- The vector field of a smooth map is smooth on the closed disk without the vertices. -/
theorem contMDiffOn_frameField (hr : IsFramedOn r triangleStrip)
    (hmap : ∀ q ∈ triangleStrip, r.map q = u (stripPoint q)) (hζ : ContDiffOn ℝ ∞ ζ triangleStrip) :
    ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ).tangent ∞
      (fun z => (⟨u z, frameField u r ζ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X))
      (closedBall 0 1 \ range fun j => Complex.exp (triangleVertices.angle j * Complex.I)) := by
  rw [WhitneyPolygon.range_triangleVertices]
  have hg : ContDiffOn ℝ ∞ (fun z : ℂ => equivRealProdCLM (stripInv z)) puncturedTriangle :=
    HolomorphicTriangle.contDiffOn_stripInv.mono fun z hz => by
      simp only [puncturedTriangle, Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff,
        mem_singleton_iff, not_or] at hz
      exact ⟨hz.1, hz.2.1, hz.2.2.2⟩
  have hm : MapsTo (fun z : ℂ => equivRealProdCLM (stripInv z)) puncturedTriangle triangleStrip :=
    fun z hz => (stripInv_mem_triangleStrip hz).1
  have h := hr.2.comp (t := triangleStrip ×ˢ univ)
    (hg.prodMk (hζ.comp hg hm)).contMDiffOn fun z hz => ⟨hm hz, mem_univ _⟩
  refine h.congr fun z hz => ?_
  obtain ⟨h1, h2⟩ := stripInv_mem_triangleStrip hz
  have h3 := hmap _ h1
  rw [h2] at h3
  exact congrArg (fun x => (⟨x, frameField u r ζ z⟩ : TangentBundle 𝓘(ℝ, Fin d → ℂ) X)) h3.symm

/-- The vector field of a map that is real on the edges is tangent to the submanifolds on the
sides. -/
theorem frameField_mem_tangentVectors {Tα Tβ Tγ : Set X} {x y v : X}
    {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {ψ : TriangleClass Tα Tβ Tγ x y v}
    (hr : IsOverTriangle r K ψ) (hmap : ∀ q ∈ triangleStrip, r.map q = u (stripPoint q))
    (hζ : ∀ t : ℝ, ζ (0, t) ∈ realVectors d ∧ ζ (1, t) ∈ realVectors d) (j : Fin 3) {t : ℝ}
    (ht : t ∈ Ioo (triangleVertices.angle j.succ) (triangleVertices.angle j.castSucc)) :
    frameField u r ζ (Complex.exp (t * Complex.I)) ∈
      tangentVectors (![Tα, Tβ, Tγ] j) (u (Complex.exp (t * Complex.I))) := by
  have hπ := Real.pi_pos
  set z := Complex.exp (t * Complex.I) with hz
  have hn : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hre : z.re = Real.cos t := Complex.exp_ofReal_mul_I_re t
  have him : z.im = Real.sin t := Complex.exp_ofReal_mul_I_im t
  have mem {T : Set X} {q : ℝ × ℝ} {w : X} (hq : r.map q = w)
      (h : r.frame q '' realVectors d = tangentVectors T (r.map q)) {c : Fin d → ℂ}
      (hc : c ∈ realVectors d) : r.frame q c ∈ tangentVectors T w := by
    subst hq
    exact h.subset (mem_image_of_mem _ hc)
  have side (h0 : z.re ≠ 0) (h1 : z ≠ -1) : z ∈ puncturedTriangle := by
    simp only [puncturedTriangle, Set.mem_sdiff, mem_closedBall_zero_iff, mem_insert_iff,
      mem_singleton_iff, not_or]
    exact ⟨hn.le, fun h => h0 (by simp [h]), h1, fun h => h0 (by simp [h])⟩
  have hq : equivRealProdCLM (stripInv z) = ((stripInv z).re, (stripInv z).im) := rfl
  have hI (h : z.re ≠ 0) : (stripInv z).re ∈ Icc (0 : ℝ) 1 ∧ stripMap (stripInv z) = z :=
    have h1 : z ≠ -Complex.I := fun e => h (by simp [e])
    have h2 : z ≠ Complex.I := fun e => h (by simp [e])
    ⟨re_stripInv_mem hn.le h1 h2, stripMap_stripInv_of_ne hn.le h1 h2⟩
  fin_cases j
  · have h : 0 < z.re := hre ▸ Real.cos_pos_of_mem_Ioo ht
    obtain ⟨h1, h2⟩ := stripInv_mem_triangleStrip (side h.ne' fun e => by norm_num [e] at h)
    have h3 := (hmap _ h1).trans (congrArg u h2)
    rw [frameField]
    rw [hq, re_stripInv_eq_one hn h] at h3 ⊢
    exact mem h3 (hr.2.2.2.2.1 _).1 (hζ _).2
  · have ht1 : -Real.pi < t := ht.1
    have ht2 : t < -(Real.pi / 2) := ht.2
    have h : z.re < 0 := by
      rw [hre, ← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have h' : z.im < 0 := him ▸ Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) ht1
    obtain ⟨h1, h2⟩ := stripInv_mem_triangleStrip (side h.ne fun e => by norm_num [e] at h')
    have h3 := (hmap _ h1).trans (congrArg u h2)
    rw [frameField]
    rw [hq, re_stripInv_eq_zero hn h] at h3 ⊢
    refine mem h3 ((hr.2.2.2.2.1 _).2.1 ?_) (hζ _).1
    rwa [← im_stripMap_neg_iff (hI h.ne).1, (hI h.ne).2]
  · have ht1 : -(3 * Real.pi / 2) < t := ht.1
    have ht2 : t < -Real.pi := ht.2
    have h : z.re < 0 := by
      rw [hre, ← Real.cos_neg]
      exact Real.cos_neg_of_pi_div_two_lt_of_lt (by linarith) (by linarith)
    have h' : 0 < z.im := by
      rw [him, ← Real.sin_add_two_pi]
      exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    obtain ⟨h1, h2⟩ := stripInv_mem_triangleStrip (side h.ne fun e => by norm_num [e] at h')
    have h3 := (hmap _ h1).trans (congrArg u h2)
    rw [frameField]
    rw [hq, re_stripInv_eq_zero hn h] at h3 ⊢
    refine mem h3 ((hr.2.2.2.2.1 _).2.2 ?_) (hζ _).1
    rwa [← im_stripMap_pos_iff (hI h.ne).1, (hI h.ne).2]

end Published2.Links.HolomorphicPolygon

end
