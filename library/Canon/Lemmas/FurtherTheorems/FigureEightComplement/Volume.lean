/-
The volume of the orbit space of the group of the figure-eight knot.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.TetrahedronVolume
import Canon.Lemmas.FurtherTheorems.FigureEightComplement.Tetrahedra

/-!
# The volume of the complement of the figure-eight knot

The first tetrahedron and its mirror image in a side are a fundamental domain of the group of the
figure-eight knot.  So the volume of the orbit space is twice that of the regular ideal tetrahedron.

## Main results

* `FurtherTheorems.FigureEight.volume_model`
-/

noncomputable section

open Hyperbolic MeasureTheory Set

namespace FurtherTheorems.FigureEight

/-- The coordinates of a point from its place in the upper half-space. -/
theorem coord_eq (p : Hyperbolic.UpperHalfSpace) : coord p =
    ![(Complex.normSq p.z + p.t ^ 2 - 1) / (3 * p.t), (1 + 2 * p.z.re) / (3 * p.t),
      (1 - p.z.re + √3 * p.z.im) / (3 * p.t), (1 - p.z.re - √3 * p.z.im) / (3 * p.t)] := by
  have ht := p.t_pos.ne'
  have h : UpperHalfSpace.sheetVector p = ![(p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 + 1) / (2 * p.t),
      p.z.re / p.t, p.z.im / p.t, (p.z.re ^ 2 + p.z.im ^ 2 + p.t ^ 2 - 1) / (2 * p.t)] := rfl
  rw [coord, h, Complex.normSq_apply]
  ext j
  fin_cases j <;> simp [frame] <;> field_simp <;> ring

/-- The first tetrahedron. -/
def body : Set Hyperbolic.UpperHalfSpace := {p | ∀ j, 0 ≤ coord p j}

/-- The interior of the first tetrahedron. -/
def openBody : Set Hyperbolic.UpperHalfSpace := {p | ∀ j, 0 < coord p j}

theorem body_eq : body = {p | p.z ∈ convexHull ℝ {z : ℂ | z ^ 3 = 1} ∧
    1 ≤ Complex.normSq p.z + p.t ^ 2} := by
  ext p
  have ht : 0 < 3 * p.t := by have := p.t_pos; positivity
  rw [TetrahedronAux.convexHull_cubeRoots]
  constructor
  · intro h
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    have h3 := h 3
    simp only [coord_eq, Matrix.cons_val, le_div_iff₀ ht, zero_mul] at h0 h1 h2 h3
    exact ⟨⟨by linarith, by linarith, by linarith⟩, by linarith⟩
  · rintro ⟨⟨h1, h2, h3⟩, h0⟩ j
    rw [coord_eq]
    fin_cases j <;> simp only [Matrix.cons_val, le_div_iff₀ ht, zero_mul, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk] <;> linarith

theorem continuous_coord : Continuous coord :=
  (LinearMap.continuous_of_finiteDimensional frame.symm.toLinearMap).comp
    UpperHalfSpace.continuous_sheetVector

theorem isOpen_openBody : IsOpen openBody := by
  simp only [openBody, Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun j =>
    isOpen_lt continuous_const ((continuous_apply j).comp continuous_coord)

/-- A line of the plane has area zero. -/
theorem volume_line (L : ℂ →ₗ[ℝ] ℝ) {u : ℂ} (hu : L u = 1) : volume {w | L w = 1} = 0 := by
  have h : {w | L w = 1} = (fun w => w + -u) ⁻¹' (LinearMap.ker L : Set ℂ) := by
    ext w
    simp [hu, add_neg_eq_zero]
  rw [h, measure_preimage_add_right]
  refine Measure.addHaar_submodule _ _ fun h' => ?_
  rw [LinearMap.ker_eq_top] at h'
  simp [h'] at hu

/-- The sides of the tetrahedron have volume zero. -/
theorem volume_side (j : Fin 4) : volume {p : Hyperbolic.UpperHalfSpace | coord p j = 0} = 0 := by
  have ht : ∀ p : Hyperbolic.UpperHalfSpace, 3 * p.t ≠ 0 := fun p => by
    have := p.t_pos
    positivity
  have h1 : volume {p : Hyperbolic.UpperHalfSpace | coord p 1 = 0} = 0 := by
    refine measure_mono_null (fun p hp => ?_) (UpperHalfSpace.volume_setOf_z_mem_eq_zero
      (volume_line ((-2 : ℝ) • Complex.reLm) (u := -1 / 2) (by norm_num)))
    have hp' : (1 + 2 * p.z.re) / (3 * p.t) = 0 := by rw [← hp, coord_eq]; rfl
    rw [div_eq_zero_iff, or_iff_left (ht p)] at hp'
    show -2 * p.z.re = 1
    linarith
  have h2 : volume {p : Hyperbolic.UpperHalfSpace | coord p 2 = 0} = 0 := by
    refine measure_mono_null (fun p hp => ?_) (UpperHalfSpace.volume_setOf_z_mem_eq_zero
      (volume_line (Complex.reLm - √3 • Complex.imLm) (u := 1) (by simp)))
    have hp' : (1 - p.z.re + √3 * p.z.im) / (3 * p.t) = 0 := by rw [← hp, coord_eq]; rfl
    rw [div_eq_zero_iff, or_iff_left (ht p)] at hp'
    show p.z.re - √3 * p.z.im = 1
    linarith
  have h : ∀ i, volume {p : Hyperbolic.UpperHalfSpace | coord p (i + 2) = 0} = 0 →
      volume {p : Hyperbolic.UpperHalfSpace | coord p i = 0} = 0 := fun i hi => by
    obtain ⟨g, hg⟩ := exists_isometry [i + 2]
    rw [← UpperHalfSpace.volume_image_isometryEquiv g]
    refine measure_mono_null ?_ hi
    rintro _ ⟨p, hp, rfl⟩
    have hs : ∀ i : Fin 4, slide i (i + 2) = i := by decide
    rw [mem_ofPred_eq, hg, act_cons, act_nil, mul_one, cross_of_eq_zero hp, Function.comp_apply, hs]
    exact hp
  fin_cases j
  · exact h 0 h2
  · exact h1
  · exact h2
  · exact h 3 h1

theorem volume_openBody : volume openBody = volume body := by
  refine le_antisymm (measure_mono fun p hp j => (hp j).le) ?_
  have h : body ⊆ openBody ∪ ⋃ j, {p | coord p j = 0} := fun p hp => by
    by_cases h : ∃ j, coord p j = 0
    · exact Or.inr (mem_iUnion.2 h)
    · push Not at h
      exact Or.inl fun j => lt_of_le_of_ne (hp j) (h j).symm
  refine (measure_mono h).trans ((measure_union_le _ _).trans ?_)
  rw [measure_iUnion_null fun j => volume_side j, add_zero]

/-- **The volume of the orbit space** is twice the volume of the regular ideal tetrahedron. -/
theorem volume_model : model.volume = ENNReal.ofReal (6 * lobachevsky (Real.pi / 3)) := by
  obtain ⟨g, hg⟩ := exists_isometry [0]
  have h2 : ENNReal.ofReal (6 * lobachevsky (Real.pi / 3)) = volume body + volume body := by
    have hL := lobachevsky_pi_div_three_bounds.1
    rw [body_eq, TetrahedronAux.volume_tetrahedron, ← ENNReal.ofReal_add (by linarith) (by linarith)]
    congr 1
    ring
  rw [h2]
  refine le_antisymm ?_ ?_
  · have hbody : IsClosed body := by
      simp only [body, Set.ofPred_forall]
      exact isClosed_iInter fun j =>
        isClosed_le continuous_const ((continuous_apply j).comp continuous_coord)
    refine (model.volume_le_of_forall_exists_mem (F := body ∪ g '' body)
      (hbody.union (g.toHomeomorph.isClosedMap _ hbody)).measurableSet fun p => ?_).trans
      ((measure_union_le _ _).trans (by rw [UpperHalfSpace.volume_image_isometryEquiv]))
    obtain ⟨w, y, hy, h⟩ := exists_act_eq (sum_coord_pos p) (by rw [form_coord]; norm_num)
    obtain ⟨f, hf⟩ := exists_isometry (back w)
    have hfp : coord (f p) = y := by
      rw [hf, ← h, ← Module.End.mul_apply, act_back_mul, Module.End.one_apply]
    have hfb : f p ∈ body := fun j => hfp ▸ hy j
    rcases Nat.even_or_odd w.length with hw | hw
    · exact ⟨f, ⟨back w, by simpa [back] using hw, hf⟩, Or.inl hfb⟩
    · refine ⟨g * f, ⟨0 :: back w, by simpa [back, parity_simps] using hw, fun q => ?_⟩,
        Or.inr ⟨f p, hfb, rfl⟩⟩
      rw [IsometryEquiv.mul_apply, hg, hf, ← Module.End.mul_apply, ← act_append]
      rfl
  · have hB : ∀ p ∈ openBody ∪ g '' openBody, ∃ t x, (∀ j, 0 < x j) ∧
        coord p = act ℝ (start t) x := by
      rintro p (hp | ⟨q, hq, rfl⟩)
      · exact ⟨false, coord p, hp, rfl⟩
      · exact ⟨true, coord q, hq, hg q⟩
    have ho : IsOpen (g '' openBody) := g.toHomeomorph.isOpenMap _ isOpen_openBody
    refine le_trans (le_of_eq ?_) (le_iSup₂_of_le (openBody ∪ g '' openBody)
      ⟨(isOpen_openBody.union ho).measurableSet, ?_⟩ le_rfl)
    · rw [measure_union _ ho.measurableSet, UpperHalfSpace.volume_image_isometryEquiv,
        volume_openBody]
      refine disjoint_left.2 fun p hp => ?_
      rintro ⟨q, hq, rfl⟩
      have := even_length (act_eq_one_of_nonneg (w := [0]) hq fun j => (hg q ▸ hp j).le)
      simp at this
    · rintro γ ⟨w, hw, hγ⟩ hne
      refine disjoint_left.2 ?_
      rintro _ ⟨p, hp, rfl⟩ hq
      obtain ⟨t, x, hx, hpx⟩ := hB p hp
      obtain ⟨t', x', hx', hqx⟩ := hB _ hq
      have h1 := act_eq_one_of_nonneg (w := back (start t') ++ (w ++ start t)) hx fun j => by
        rw [act_append, act_append, Module.End.mul_apply, Module.End.mul_apply, ← hpx, ← hγ, hqx,
          ← Module.End.mul_apply, act_back_mul, Module.End.one_apply]
        exact (hx' j).le
      have h3 : t' = t := by
        have := even_length h1
        cases t <;> cases t' <;> simp [start, back, parity_simps, hw] at this ⊢
      have h4 := congrArg (act ℝ (start t')) (LinearMap.congr_fun (act_real_eq_one h1) x)
      rw [act_append, act_append, Module.End.mul_apply, Module.End.mul_apply, ← hpx, ← hγ,
        ← Module.End.mul_apply, act_mul_back, Module.End.one_apply, Module.End.one_apply, h3,
        ← hpx] at h4
      exact hne (eq_one_of_apply_eq ⟨w, hw, hγ⟩ (coord_injective h4))

end FurtherTheorems.FigureEight

end
