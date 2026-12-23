/-
Idealizations of continuous maps with given points at infinity.
-/
import Canon.Lemmas.FiniteTypeFoundations.BlochInvariant.ClosedLift
import Canon.Lemmas.FurtherNotions.IdealDegree.EdgeIdealization

/-!
# Idealizations of continuous maps with given points at infinity

Let the corners of glued tetrahedra have points at infinity and vectors of the closed cone of
Hermitian matrices: null vectors of their points for the parabolic fixed points of the group of a
hyperbolic manifold, and vectors of points of hyperbolic space for some of the others. If elements
of the group carry those of a triangle to those of the triangle to which it is glued, then the
combinations of the vectors lie over a continuous map of the glued space to the cusp
compactification, and form an idealization of it with the given points.

## Main results

* `FurtherNotions.IdealDegree.exists_continuous_idealizationData`
-/

noncomputable section

open Set Filter Topology Hyperbolic Hyperbolic.SiteCells Hyperbolic.CompleteStructure Complex
  ComplexConjugate
open scoped MatrixGroups OnePoint

namespace FurtherNotions.IdealDegree

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)}

/-- Points of hyperbolic space tend to a parabolic fixed point in the horoball topology when the
values of its null vector tend to zero. -/
theorem tendsto_ofCusp_of_polar {α : Type*} {l : Filter α} {s : α → UpperHalfSpace}
    {p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}}
    (h : Tendsto (fun a => polar (infinityVector p.1) (ofPoint (s a))) l (𝓝 0)) :
    Tendsto (fun a => CuspidalHalfSpace.ofPoint (Γ := Γ) (s a)) l
      (𝓝 (CuspidalHalfSpace.ofCusp p)) := by
  obtain ⟨A, hA⟩ := exists_moebiusAtInfinity_infty_eq p.1
  obtain ⟨κ, hκ, e⟩ := exists_congruence_infinityVector A ∞
  refine tendsto_nhds.2 fun U hU hp => ?_
  obtain ⟨R, hR⟩ := CuspidalHalfSpace.exists_height_subset hA hU hp
  filter_upwards [h.eventually_lt_const (show (0 : ℝ) < (|R| + 1)⁻¹ / κ by positivity)] with a ha
  have h1 := polar_congruence_infty_ofPoint A (A⁻¹ • s a)
  rw [show ((1, 0, 0) : Space) = infinityVector ∞ by simp [infinityVector, PreBloch.coord], e, hA,
    smul_inv_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, one_div] at h1
  rw [lt_div_iff₀' hκ, h1, inv_lt_inv₀ (A⁻¹ • s a).t_pos (by positivity)] at ha
  simpa using hR (A⁻¹ • s a) ((le_abs_self R).trans_lt (by linarith))

/-- A vector of the open cone, or a null vector of the parabolic fixed point `w`. -/
def IsCornerVector (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (w : OnePoint ℂ) (u : Space) :
    Prop :=
  u ∈ future ∨ IsParabolicFixedPoint Γ w ∧ ∃ c : ℝ, 0 < c ∧ u = c • infinityVector w

variable {w w' : OnePoint ℂ} {u u' : Space}

/-- These vectors lie in the closed cone. -/
theorem IsCornerVector.mem_causal (h : IsCornerVector Γ w u) : u ∈ causal := by
  rcases h with h | ⟨-, c, hc, rfl⟩
  · exact future_subset_causal h
  · exact smul_mem_causal hc.le (infinityVector_mem_causal w).1

/-- These vectors are not zero. -/
theorem IsCornerVector.ne_zero (h : IsCornerVector Γ w u) : u ≠ 0 := by
  rcases h with h | ⟨-, c, hc, rfl⟩
  · rintro rfl
    exact zero_notMem_future h
  · exact smul_ne_zero hc.ne' (infinityVector_mem_causal w).2

/-- Vectors of different points are independent. -/
theorem IsCornerVector.polar_pos (h : IsCornerVector Γ w u) (h' : IsCornerVector Γ w' u')
    (hw : w ≠ w') : 0 < polar u u' := by
  rcases h with hu | ⟨-, c, hc, rfl⟩
  · exact SiteCells.polar_pos hu h'.mem_causal h'.ne_zero
  rcases h' with hu' | ⟨-, c', hc', rfl⟩
  · rw [map_smul, LinearMap.smul_apply]
    exact smul_pos hc (polar_infinityVector_pos w hu')
  · rw [map_smul, map_smul, LinearMap.smul_apply, polar_infinityVector]
    exact smul_pos hc' (smul_pos hc (normSq_pos.2 (mt (PreBloch.det_eq_zero_iff _ _).1 hw)))

open scoped Classical in
/-- The point of the enlarged half-space on the ray of a vector of the open cone or of a null vector
of a parabolic fixed point; its values at other vectors are not used. -/
def cuspidalPoint (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)) (x : Space) :
    CuspidalHalfSpace Γ :=
  if h : quad x = 0 ∧ IsParabolicFixedPoint Γ (nullPoint x) then .ofCusp ⟨_, h.2⟩
  else .ofPoint (conePoint x)

/-- The point of a vector of the open cone. -/
theorem cuspidalPoint_of_mem_future (h : u ∈ future) :
    cuspidalPoint Γ u = .ofPoint (conePoint u) :=
  dif_neg fun h' => h.2.ne' h'.1

/-- The point of a null vector. -/
theorem cuspidalPoint_smul_infinityVector {c : ℝ} (hc : 0 < c)
    (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) :
    cuspidalPoint Γ (c • infinityVector p.1) = .ofCusp p := by
  have hq (w : OnePoint ℂ) : quad (c • infinityVector w) = 0 ∧
      nullPoint (c • infinityVector w) = w := by
    induction w using OnePoint.rec with
    | infty => simp [quad, nullPoint, infinityVector, PreBloch.coord]
    | coe z =>
      simp [quad, nullPoint, infinityVector, PreBloch.coord, hc.ne', normSq_apply]
      ring
  have h := hq p.1
  rw [cuspidalPoint, dif_pos ⟨h.1, h.2.symm ▸ p.2⟩]
  exact congrArg _ (Subtype.ext h.2)

/-- The combination of the vectors of the corners of a simplex. -/
def cornerSum {n : ℕ} (u : Fin n → Space) (x : Fin n → ℝ) : Space := ∑ i, x i • u i

/-- The combination at a vertex. -/
theorem cornerSum_vertex {n : ℕ} (u : Fin n → Space) (i : Fin n) :
    cornerSum u (stdSimplex.vertex (S := ℝ) i) = u i := by
  simp [cornerSum, Pi.single_apply]

/-- The combination is continuous. -/
theorem continuous_cornerSum {n : ℕ} (u : Fin n → Space) :
    Continuous fun x : stdSimplex ℝ (Fin n) => cornerSum u x :=
  continuous_finsetSum _ fun i _ =>
    ((continuous_apply i).comp continuous_subtype_val).smul continuous_const

variable {n : ℕ} {v : Fin n → OnePoint ℂ} {u : Fin n → Space}

/-- The combination lies in the open cone when the points are different and the point of the simplex
is not a vertex. -/
theorem cornerSum_mem_future (hv : Function.Injective v) (hu : ∀ i, IsCornerVector Γ (v i) (u i))
    {x : stdSimplex ℝ (Fin n)} (hx : ∀ i, x ≠ stdSimplex.vertex i) : cornerSum u x ∈ future := by
  obtain ⟨c, d, hcd, hc, hd⟩ := stdSimplex.exists_ne_zero_pair hx
  refine sum_mem_future (i := c) (j := d) (fun i _ => smul_mem_causal (x.2.1 i) (hu i).mem_causal)
    (Finset.mem_univ _) (Finset.mem_univ _) ?_
  rw [map_smul, map_smul, LinearMap.smul_apply]
  exact smul_pos ((x.2.1 d).lt_of_ne' hd) (smul_pos ((x.2.1 c).lt_of_ne' hc)
    ((hu c).polar_pos (hu d) (hv.ne hcd)))

/-- Near a corner at a parabolic fixed point the points of the combinations tend to it. -/
theorem tendsto_cornerSum (hv : Function.Injective v) (hu : ∀ i, IsCornerVector Γ (v i) (u i))
    {i : Fin n} (p : {p : OnePoint ℂ // IsParabolicFixedPoint Γ p}) {c : ℝ} (hc : 0 < c)
    (hi : u i = c • infinityVector p.1) :
    Tendsto (fun x : stdSimplex ℝ (Fin n) =>
        CuspidalHalfSpace.ofPoint (Γ := Γ) (conePoint (cornerSum u x)))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 (.ofCusp p)) := by
  have h0 : polar (infinityVector p.1) (infinityVector p.1) = 0 := by
    rw [polar_infinityVector, (PreBloch.det_eq_zero_iff _ _).2 rfl, map_zero]
  have hx0 : Continuous fun x : stdSimplex ℝ (Fin n) => x i :=
    (continuous_apply i).comp continuous_subtype_val
  have hlim : Tendsto (fun x : stdSimplex ℝ (Fin n) =>
      √(polar (infinityVector p.1) (cornerSum u x) / (c * x i)))
      (𝓝[≠] stdSimplex.vertex i) (𝓝 0) := by
    have h1 : ContinuousAt (fun x : stdSimplex ℝ (Fin n) =>
        √(polar (infinityVector p.1) (cornerSum u x) / (c * x i))) (stdSimplex.vertex i) :=
      (((continuous_polar _).comp (continuous_cornerSum u)).continuousAt.div
        (continuous_const.mul hx0).continuousAt (by simpa using hc.ne')).sqrt
    refine (h1.mono_left nhdsWithin_le_nhds).trans_eq ?_
    dsimp only
    rw [cornerSum_vertex, hi, map_smul, h0, smul_zero, zero_div, Real.sqrt_zero]
  refine tendsto_ofCusp_of_polar (squeeze_zero'
    (.of_forall fun x => (polar_infinityVector_pos _ (ofPoint_mem_future _)).le) ?_ hlim)
  have hpos : ∀ᶠ x : stdSimplex ℝ (Fin n) in 𝓝[≠] stdSimplex.vertex i, 0 < x i :=
    nhdsWithin_le_nhds ((isOpen_lt continuous_const hx0).mem_nhds (by simp))
  filter_upwards [stdSimplex.eventually_ne_vertex i, hpos] with x hx hxi
  have hX := cornerSum_mem_future hv hu hx
  have hP := polar_infinityVector_pos p.1 hX
  have hf := polar_infinityVector_pos p.1 (ofPoint_mem_future (conePoint (cornerSum u x)))
  have h1 : polar (infinityVector p.1) (cornerSum u x) = √(quad (cornerSum u x)) *
      polar (infinityVector p.1) (ofPoint (conePoint (cornerSum u x))) := by
    rw [← smul_eq_mul, ← map_smul, smul_ofPoint_conePoint hX]
  have h2 : x i * c * polar (infinityVector p.1) (cornerSum u x) ≤ quad (cornerSum u x) := by
    set z := ∑ j ∈ Finset.univ.erase i, x j • u j
    have hz : z ∈ causal := Finset.sum_induction _ (· ∈ causal) (fun _ _ => add_mem_causal)
      (by simp [causal, quad]) fun j _ => smul_mem_causal (x.2.1 j) (hu j).mem_causal
    have e : cornerSum u x = (x i * c) • infinityVector p.1 + z := by
      rw [cornerSum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hi, smul_smul]
    have h3 : quad (infinityVector p.1) = 0 := by
      rw [polar_self] at h0
      linarith
    rw [e, quad_add, quad_smul, h3, map_add, map_smul, h0, map_smul, LinearMap.smul_apply]
    simp only [smul_eq_mul]
    linarith [hz.2.2]
  refine (Real.le_sqrt' hf).2 ((le_div_iff₀ (by positivity)).2 (le_of_mul_le_mul_right ?_ hP))
  have h4 := Real.sq_sqrt hX.2.le
  have h5 := congrArg (· ^ 2) h1
  simp only [mul_pow, h4] at h5
  nlinarith [mul_le_mul_of_nonneg_left h2 (sq_nonneg
    (polar (infinityVector p.1) (ofPoint (conePoint (cornerSum u x)))))]

/-- **The combinations give a continuous map** to the enlarged half-space. -/
theorem continuous_cuspidalPoint (hv : Function.Injective v)
    (hu : ∀ i, IsCornerVector Γ (v i) (u i)) :
    Continuous fun x : stdSimplex ℝ (Fin n) => cuspidalPoint Γ (cornerSum u x) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  have hc := continuous_cornerSum u
  by_cases hx : cornerSum u x ∈ future
  · refine (CuspidalHalfSpace.isOpenEmbedding_ofPoint.continuous.continuousAt.comp
      (ContinuousAt.comp (f := fun x : stdSimplex ℝ (Fin n) => cornerSum u x)
        (continuousOn_conePoint.continuousAt (isOpen_future.mem_nhds hx))
        hc.continuousAt)).congr ?_
    filter_upwards [(isOpen_future.preimage hc).mem_nhds hx] with y hy
    exact (cuspidalPoint_of_mem_future hy).symm
  · obtain ⟨i, rfl⟩ : ∃ i, x = stdSimplex.vertex i := by
      by_contra! h
      exact hx (cornerSum_mem_future hv hu h)
    rw [cornerSum_vertex] at hx
    obtain ⟨hp, c, hc, e⟩ := (hu i).resolve_left hx
    refine continuousAt_iff_punctured_nhds.2 ?_
    rw [cornerSum_vertex, e, cuspidalPoint_smul_infinityVector hc ⟨v i, hp⟩]
    refine (tendsto_cornerSum hv hu ⟨v i, hp⟩ hc e).congr' ?_
    filter_upwards [stdSimplex.eventually_ne_vertex i] with y hy
    exact (cuspidalPoint_of_mem_future (cornerSum_mem_future hv hu hy)).symm

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}

/-- The group moves the points of the enlarged half-space with the vectors. -/
theorem mk_cuspidalPoint_linearAction (hΓ : S.IsOriented) (γ : S.Γ) {w : OnePoint ℂ} {u : Space}
    (h : IsCornerVector S.Γ w u) :
    CuspCompactification.mk (cuspidalPoint S.Γ (S.linearAction hΓ γ u)) =
      CuspCompactification.mk (cuspidalPoint S.Γ u) := by
  let _ := infinityAction hΓ
  rcases h with h | ⟨hw, c, hc, rfl⟩
  · have h' : S.linearAction hΓ γ u ∈ future := congruence_mem_future _ h
    rw [cuspidalPoint_of_mem_future h, cuspidalPoint_of_mem_future h',
      conePoint_linearAction hΓ γ h]
    exact (CuspCompactification.mk_ofPoint_eq_mk_ofPoint_iff _ _).2
      ⟨γ⁻¹, S.Γ.inv_mem γ.2, inv_smul_smul γ _⟩
  · obtain ⟨κ, hκ, e⟩ := exists_smul_infinityVector hΓ γ w
    have hw' : IsParabolicFixedPoint S.Γ (γ • w) :=
      CuspidalHalfSpace.isParabolicFixedPoint_moebiusAtInfinity (moebius_lift_mem hΓ γ) hw
    rw [map_smul, e, smul_smul, cuspidalPoint_smul_infinityVector hc ⟨w, hw⟩,
      cuspidalPoint_smul_infinityVector (mul_pos hc hκ) ⟨_, hw'⟩]
    exact CuspidalHalfSpace.mk_translate _ (moebius_lift_mem hΓ γ) (Sum.inr ⟨w, hw⟩)

/-- **Idealizations of continuous maps with given points at infinity.** Points at infinity and
vectors of the corners of glued tetrahedra, the points different for each tetrahedron, matched over
glued triangles by elements of the group, come from an idealization of a continuous map of the glued
space. -/
theorem exists_continuous_idealizationData (hΓ : S.IsOriented) {K : OrderedGluing}
    {v : Fin K.numTet → Fin 4 → OnePoint ℂ} (hv : ∀ t, Function.Injective (v t))
    {u : Fin K.numTet → Fin 4 → Space} (hu : ∀ t i, IsCornerVector S.Γ (v t i) (u t i)) :
    letI := infinityAction hΓ
    (∀ a : Fin K.numTet × Fin 4, ∃ γ : S.Γ, ∀ j,
      γ • v a.1 (a.2.succAbove j) = v (K.partner a).1 ((K.partner a).2.succAbove j) ∧
      S.linearAction hΓ γ (u a.1 (a.2.succAbove j)) =
        u (K.partner a).1 ((K.partner a).2.succAbove j)) →
    ∃ (φ : C(K.Space, CuspCompactification S.Γ)) (I : IdealizationData S.Γ K φ), I.point = v := by
  let _ := infinityAction hΓ
  intro hglue
  have hsum (a : Fin K.numTet × Fin 4) : ∃ γ : S.Γ, (∀ j, γ • v a.1 (a.2.succAbove j) =
      v (K.partner a).1 ((K.partner a).2.succAbove j)) ∧ ∀ x x' : stdSimplex ℝ (Fin 4), x a.2 = 0 →
        (∀ j, x' ((K.partner a).2.succAbove j) = x (a.2.succAbove j)) →
        cornerSum (u (K.partner a).1) x' = S.linearAction hΓ γ (cornerSum (u a.1) x) := by
    obtain ⟨γ, hγ⟩ := hglue a
    refine ⟨γ, fun j => (hγ j).1, fun x x' hx hxx' => ?_⟩
    rw [cornerSum, cornerSum, Fin.sum_univ_succAbove _ (K.partner a).2,
      Fin.sum_univ_succAbove _ a.2, hx, (apply_eq_apply_of_succAbove hxx').trans hx, zero_smul,
      zero_smul, zero_add, zero_add, map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [hxx', map_smul, (hγ j).2]
  have hcorner (t) (x : stdSimplex ℝ (Fin 4)) : ∃ w, IsCornerVector S.Γ w (cornerSum (u t) x) := by
    by_cases hx : ∀ i, x ≠ stdSimplex.vertex i
    · exact ⟨∞, .inl (cornerSum_mem_future (hv t) (hu t) hx)⟩
    · push Not at hx
      obtain ⟨i, rfl⟩ := hx
      exact ⟨v t i, by rw [cornerSum_vertex]; exact hu t i⟩
  let F : Fin K.numTet × stdSimplex ℝ (Fin 4) → CuspCompactification S.Γ := fun p =>
    CuspCompactification.mk (cuspidalPoint S.Γ (cornerSum (u p.1) p.2))
  have hF (a b) (h : K.GlueStep a b) : F a = F b := by
    obtain ⟨t, x⟩ := a
    obtain ⟨_, x'⟩ := b
    obtain ⟨i, hi, rfl, hj⟩ := h
    obtain ⟨γ, -, hγ⟩ := hsum (t, i)
    obtain ⟨w, hw⟩ := hcorner t x
    exact ((congrArg (CuspCompactification.mk ∘ cuspidalPoint S.Γ) (hγ x x' hi hj)).trans
      (mk_cuspidalPoint_linearAction hΓ γ hw)).symm
  have hFc : Continuous F := continuous_prod_of_discrete_left.2 fun t =>
    continuous_quot_mk.comp (continuous_cuspidalPoint (hv t) (hu t))
  have hlift (t) {x : stdSimplex ℝ (Fin 4)} (hx : ∀ i, x ≠ stdSimplex.vertex i) :=
    cornerSum_mem_future (hv t) (hu t) hx
  refine ⟨⟨Quot.lift F hF, continuous_quot_lift hF hFc⟩, {
    regime := ⟨hΓ, S.free, S.properlyDiscontinuous⟩
    lift t x := conePoint (cornerSum (u t) x)
    continuousOn_lift t := continuousOn_conePoint.comp (continuous_cornerSum _).continuousOn
      fun x hx => hlift t hx
    lift_spec t x hx := congrArg _ (cuspidalPoint_of_mem_future (hlift t hx)).symm
    point := v
    distinct := hv
    tendsto_lift t i := ?_
    exists_glue a := ?_ }, rfl⟩
  · rcases hu t i with h | ⟨hp, c, hc, e⟩
    · rw [← cornerSum_vertex (u t) i] at h
      exact .inr ⟨_, (ContinuousAt.comp (f := fun x : stdSimplex ℝ (Fin 4) => cornerSum (u t) x)
        (continuousOn_conePoint.continuousAt (isOpen_future.mem_nhds h))
        (continuous_cornerSum _).continuousAt).mono_left nhdsWithin_le_nhds⟩
    · exact .inl (CuspidalHalfSpace.tendsto_idealNhds
        (tendsto_cornerSum (hv t) (hu t) ⟨v t i, hp⟩ hc e))
  · obtain ⟨γ, hγ, hγ'⟩ := hsum a
    refine ⟨(lift hΓ).toFun γ, moebius_lift_mem hΓ γ, fun x hx => ?_, hγ⟩
    have key (i : Fin 4) (j : Fin 3) : stdSimplex.map i.succAbove x (i.succAbove j) = x j :=
      stdSimplex.map_apply_of_injOn (s := univ) Fin.succAbove_right_injective.injOn
        (subset_univ _) (mem_univ j)
    have h0 : stdSimplex.map a.2.succAbove x a.2 = 0 := by
      have h1 := stdSimplex.sum_eq_one (stdSimplex.map a.2.succAbove x)
      rw [Fin.sum_univ_succAbove _ a.2] at h1
      simpa only [key, stdSimplex.sum_eq_one, add_eq_right] using h1
    exact (DFunLike.congr_fun (moebius_lift hΓ γ) _).trans ((conePoint_linearAction hΓ γ (hlift a.1
      (stdSimplex.map_ne_vertex Fin.succAbove_right_injective hx))).symm.trans
        (congrArg conePoint (hγ' _ _ h0 fun j => (key _ j).trans (key _ j).symm).symm))

end FurtherNotions.IdealDegree

end
