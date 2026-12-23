/-
A surface in Euclidean 4-space crossing the hemisphere transversely in two interior points.
-/
import Canon.Lemmas.InstantonFloer.CylinderComplex

/-!
# A surface with two crossings

With `s = 1 - u² - v²` the surface `Σ = {(u, v, 2s, vs)}` of `ℝ⁴` contains the boundary circle of
the hemisphere `ω = {|x| = 1, x₃ = 0, x₂ ≥ 0}`, is nowhere tangent to it there, and meets the rest
of it transversely at the two points `(±√3/2, 0, 1/2, 0)`.

## Main results

* `SingularInstanton.CrossingComplex.normal` and `transverse`: the position of the two surfaces.
* `SingularInstanton.CrossingComplex.lowPlane`: a plane that misses the hemisphere.
-/

open Set Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

noncomputable section

namespace SingularInstanton.CrossingComplex

open SeifertSurface.Hemisphere HemisphereComplex

attribute [local instance] hemiChartedSpace

local instance : IsManifold (𝓡∂ 2) ∞ Hemi := hemiIsManifold

/-- The defining function `1 - u² - v²` of the circle. -/
def height (w : E2) : ℝ := 1 - w 0 ^ 2 - w 1 ^ 2

/-- The surface `w ↦ (u, v, 2s, vs)`. -/
def graph (w : E2) : E4 := plane w + (2 * height w) • e 2 + (height w * w 1) • e 3

/-- The coordinates of a point of the surface. -/
theorem graph_apply (w : E2) : graph w 0 = w 0 ∧ graph w 1 = w 1 ∧ graph w 2 = 2 * height w ∧
    graph w 3 = height w * w 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := plane_apply w
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [graph, e, h0, h1, h2, h3]

/-- The differential of the surface. -/
theorem hasFDerivAt_graph (w : E2) :
    ∃ D : E2 →L[ℝ] E4, HasFDerivAt graph D w ∧ ∀ h, D h 0 = h 0 ∧ D h 1 = h 1 ∧
      D h 2 = -4 * (w 0 * h 0 + w 1 * h 1) ∧
      D h 3 = -2 * w 1 * (w 0 * h 0 + w 1 * h 1) + height w * h 1 := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun z : E2 => z i) (EuclideanSpace.proj i : E2 →L[ℝ] ℝ) w :=
    fun i => (EuclideanSpace.proj i : E2 →L[ℝ] ℝ).hasFDerivAt
  have hs : HasFDerivAt height _ w :=
    (((hp 0).pow 2).const_sub 1).sub ((hp 1).pow 2)
  refine ⟨_, ((plane.hasFDerivAt (x := w)).add ((hs.const_mul 2).smul_const (e 2))).add
    ((hs.mul (hp 1)).smul_const (e 3)), fun h => ?_⟩
  obtain ⟨h0, h1, h2, h3⟩ := plane_apply h
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [e, h0, h1, h2, h3] <;> ring

/-- The differential of the surface as a map of manifolds, in coordinates. -/
theorem mfderiv_graph (w h : E2) :
    ∀ d : E4, d = (show E4 from mfderiv (𝓡 2) (𝓡 4) graph w h) →
      d 0 = h 0 ∧ d 1 = h 1 ∧ d 2 = -4 * (w 0 * h 0 + w 1 * h 1) ∧
        d 3 = -2 * w 1 * (w 0 * h 0 + w 1 * h 1) + height w * h 1 := by
  obtain ⟨D, hD, hD'⟩ := hasFDerivAt_graph w
  rintro d rfl
  rw [mfderiv_eq_fderiv, hD.fderiv]
  exact hD' h

/-- The surface is smoothly embedded. -/
theorem isSmoothEmbedding_graph : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ graph := by
  have hc : ContDiff ℝ ∞ graph := by
    have hs : ContDiff ℝ ∞ height := by unfold height; fun_prop
    unfold graph
    fun_prop
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hc.contMDiff fun w h k hk => ?_, ?_⟩
  · obtain ⟨a0, a1, -⟩ := mfderiv_graph w h _ rfl
    obtain ⟨b0, b1, -⟩ := mfderiv_graph w k _ rfl
    exact E2_ext (a0.symm.trans ((congrArg (fun p : E4 => p 0) hk).trans b0))
      (a1.symm.trans ((congrArg (fun p : E4 => p 1) hk).trans b1))
  · refine IsEmbedding.of_comp (g := fun p : E4 => (!₂[p 0, p 1] : E2)) hc.continuous
      (by fun_prop) ?_
    rw [show (fun p : E4 => (!₂[p 0, p 1] : E2)) ∘ graph = id from funext fun w =>
      E2_ext (by simp [(graph_apply w).1]) (by simp [(graph_apply w).2.1])]
    exact IsEmbedding.id

/-- At a common point the defining function is zero on the boundary of the hemisphere and a
quarter inside, where moreover the second coordinate is zero. -/
theorem height_eq {x : Hemi} {w : E2} (hxw : hemisphere x = graph w) :
    x.1.1 2 = 2 * height w ∧ (height w = 0 ∨ height w = 1 / 4 ∧ w 1 = 0 ∧ w 0 ^ 2 = 3 / 4) := by
  have hx : x.1.1 = graph w := hxw
  obtain ⟨h0, h1, h2, h3⟩ := graph_apply w
  refine ⟨by rw [hx, h2], ?_⟩
  rcases eq_or_ne (height w) 0 with hs | hs
  · exact Or.inl hs
  have hn := norm_sq_E4 x.1.1
  rw [norm_eq_of_mem_sphere x.1, hx, h0, h1, h2, h3] at hn
  have hv : height w * w 1 = 0 := by rw [← h3, ← hx]; exact x.2.1
  have h1' : w 1 = 0 := (mul_eq_zero.1 hv).resolve_left hs
  have hdef : height w = 1 - w 0 ^ 2 - w 1 ^ 2 := rfl
  rw [h1'] at hn hdef
  have hs4 : height w = 1 / 4 := mul_left_cancel₀ hs (by nlinarith)
  exact Or.inr ⟨hs4, h1', by nlinarith⟩

/-- The circle `∂ω` lies on the surface. -/
theorem boundary_subset : hemisphere '' (𝓡∂ 2).boundary Hemi ⊆ range graph := by
  rintro _ ⟨x, hx, rfl⟩
  rw [boundary_hemi] at hx
  have hx2 : x.1.1 2 = 0 := hx
  have hn := norm_sq_E4 x.1.1
  rw [norm_eq_of_mem_sphere x.1, x.2.1, hx2] at hn
  obtain ⟨h0, h1, h2, h3⟩ := graph_apply !₂[x.1.1 0, x.1.1 1]
  have hs : height !₂[x.1.1 0, x.1.1 1] = 0 := by
    simp [height]
    linarith
  refine ⟨!₂[x.1.1 0, x.1.1 1], E4_ext ?_ ?_ ?_ ?_⟩ <;> simp only [hemisphere]
  · rw [h0]; rfl
  · rw [h1]; rfl
  · rw [h2, hs, mul_zero, hx2]
  · rw [h3, hs, zero_mul, x.2.1]

/-- The crossing `(a, 0, 1/2, 0)`. -/
theorem crossing {a : ℝ} (ha : a ^ 2 = 3 / 4) :
    ∃ x : Hemi, hemisphere x = graph !₂[a, 0] ∧ x ∉ (𝓡∂ 2).boundary Hemi := by
  refine ⟨ofCoords !₂[a, 0, 1 / 2, 0] (by simp; linarith) (by simp) (by simp), ?_, ?_⟩
  · obtain ⟨h0, h1, h2, h3⟩ := graph_apply !₂[a, 0]
    refine E4_ext ?_ ?_ ?_ ?_ <;>
      simp [hemisphere, ofCoords, h0, h1, h2, h3, height, ha] <;> norm_num
  · rw [boundary_hemi]
    simp [ofCoords]

/-- The crossings are the two points `(±√3/2, 0, 1/2, 0)`. -/
theorem finite_crossings : (hemisphere ⁻¹' range graph \ (𝓡∂ 2).boundary Hemi).Finite := by
  refine ((finite_singleton (graph !₂[-√3 / 2, 0])).insert (graph !₂[√3 / 2, 0])).preimage
    (fun a _ b _ h => Subtype.ext (Subtype.ext h)) |>.subset ?_
  rintro x ⟨⟨w, hw⟩, hx⟩
  rw [boundary_hemi] at hx
  obtain ⟨h2, hs | ⟨-, hw1, hw0⟩⟩ := height_eq hw.symm
  · exact absurd (show x.1.1 2 = 0 by rw [h2, hs, mul_zero]) hx
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show w 0 ^ 2 = (√3 / 2) ^ 2 by rw [hw0, div_pow, h3]; norm_num)
    with h | h
  · exact Or.inl (hw.symm.trans (congrArg graph (E2_ext (by simp [h]) (by simp [hw1]))))
  · exact Or.inr (hw.symm.trans (congrArg graph (E2_ext (by simp [h, neg_div]) (by simp [hw1]))))

/-- Along the circle the hemisphere is nowhere tangent to the surface. -/
theorem normal (x : Hemi) (w : E2) (hxw : hemisphere x = graph w)
    (hx : (𝓡∂ 2).IsBoundaryPoint x) :
    ¬ range (fun v => (mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x v : E4)) ⊆
      range fun u => (mfderiv (𝓡 2) (𝓡 4) graph w u : E4) := by
  intro hsub
  have hx' : x ∈ (𝓡∂ 2).boundary Hemi := hx
  rw [boundary_hemi] at hx'
  have hx2 : x.1.1 2 = 0 := hx'
  obtain ⟨h, hh⟩ := hsub ⟨-EuclideanSpace.single (0 : Fin 2) (1 : ℝ), rfl⟩
  set d : E4 := show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x
    (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) with hd
  obtain ⟨d0, d1, d2, -⟩ := mfderiv_graph w h d hh.symm
  have hneg : d 2 < 0 := mfderiv_val_two_neg x hx2
  have hi := CylinderComplex.inner_mfderiv_hemisphere x (-EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  rw [← hd, PiLp.inner_apply, Fin.sum_univ_four] at hi
  have hw : x.1.1 = graph w := hxw
  obtain ⟨g0, g1, -⟩ := graph_apply w
  simp [x.2.1, hx2] at hi
  rw [hw, g0, g1, d0, d1] at hi
  nlinarith

/-- At the interior crossings the tangent planes span. -/
theorem transverse (x : Hemi) (w : E2) (hxw : hemisphere x = graph w)
    (hx : (𝓡∂ 2).IsInteriorPoint x) (t : E4) : ∃ v u,
      (show E4 from mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x v) +
        (show E4 from mfderiv (𝓡 2) (𝓡 4) graph w u) = t := by
  obtain ⟨hx2, hs | ⟨hs, hw1, hw0⟩⟩ := height_eq hxw
  · have : x ∈ (𝓡∂ 2).boundary Hemi := by
      rw [boundary_hemi]
      show x.1.1 2 = 0
      rw [hx2, hs, mul_zero]
    exact absurd this ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint x |>.1 hx)
  let A : E2 →L[ℝ] E4 := mfderiv (𝓡∂ 2) (𝓡 4) hemisphere x
  let B : E2 →L[ℝ] E4 := mfderiv (𝓡 2) (𝓡 4) graph w
  have hinj : Injective (A.toLinearMap.coprod B.toLinearMap) := by
    refine (injective_iff_map_eq_zero _).2 fun ⟨v, h⟩ h0 => ?_
    have hsum : A v + B h = 0 := h0
    obtain ⟨b0, b1, b2, b3⟩ := mfderiv_graph w h (B h) rfl
    have ha3 : A v 3 = 0 := mfderiv_hemisphere_three x v
    have hi : ⟪x.1.1, A v⟫ = 0 := CylinderComplex.inner_mfderiv_hemisphere x v
    have hc : ∀ i, A v i + B h i = 0 := fun i => congrArg (fun p : E4 => p i) hsum
    have e0 := hc 0
    have e1 := hc 1
    have e2 := hc 2
    have e3 := hc 3
    rw [hw1, hs] at b3
    rw [hw1] at b2
    have hh1 : h 1 = 0 := by linarith
    obtain ⟨g0, g1, g2, -⟩ := graph_apply w
    rw [PiLp.inner_apply, Fin.sum_univ_four] at hi
    simp [x.2.1] at hi
    rw [show x.1.1 = graph w from hxw, g0, g1, g2, hw1, hs] at hi
    rw [show A v 0 = -h 0 by linarith] at hi
    have hu : w 0 * h 0 = 0 := by linarith
    have hh0 : h 0 = 0 :=
      (mul_eq_zero.1 hu).resolve_left fun hz => by rw [hz] at hw0; norm_num at hw0
    have hh : h = 0 := E2_ext (by simp [hh0]) (by simp [hh1])
    subst hh
    have hA : A v = 0 := by simpa using hsum
    have h4 : A v = fderiv ℝ (psi (idx x)) (phi (idx x) x.1.1) v := by
      show mfderiv (𝓡∂ 2) 𝓘(ℝ, E4) (fun y : Hemi => (y.1 : E4)) x v = _
      rw [(hasMFDerivAt_val x).mfderiv]
      rfl
    exact Prod.ext (injective_fderiv_psi x (h4.symm.trans (hA.trans (map_zero _).symm))) rfl
  obtain ⟨⟨v, u⟩, huv⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (by simp)).1 hinj t
  exact ⟨v, u, huv⟩

/-- The plane `{(a, b, -1, 0)}`. -/
def lowPlane (w : E2) : E4 := plane w - e 2

/-- The low plane is smoothly embedded. -/
theorem isSmoothEmbedding_lowPlane : Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 4) ∞ lowPlane := by
  have hc : ContDiff ℝ ∞ lowPlane := plane.contDiff.sub contDiff_const
  refine ⟨Manifold.isImmersion_of_injective_mfderiv (by simp) hc.contMDiff fun w h k hk => ?_,
    (Homeomorph.subRight (e 2)).isEmbedding.comp isSmoothEmbedding_plane.isEmbedding⟩
  have hD : HasFDerivAt lowPlane plane w := plane.hasFDerivAt.sub_const _
  rw [mfderiv_eq_fderiv, hD.fderiv] at hk
  exact plane_injective hk

/-- The low plane misses the hemisphere. -/
theorem preimage_range_lowPlane : hemisphere ⁻¹' range lowPlane = ∅ := by
  refine eq_empty_of_forall_notMem fun x ⟨w, hw⟩ => ?_
  have h : lowPlane w 2 = x.1.1 2 := congrArg (fun p : E4 => p 2) hw
  have h' : lowPlane w 2 = -1 := by simp [lowPlane, (plane_apply w).2.2.1, e]
  linarith [x.2.2]

end SingularInstanton.CrossingComplex
