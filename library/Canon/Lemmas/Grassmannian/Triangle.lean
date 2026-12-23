/-
The triangle of lines in the projective plane and its loop.
-/
import Canon.Lemmas.Grassmannian.CoframeSection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.LinearCombination

/-!
# The triangle of lines in the projective plane

The triangle `x₀ x₁ x₂ = 0` is a closed curve in the projective plane of the lines of `ℂ^3`, the
points of `G(2, ℂ^3) × G(0, ℂ^3)`.  It maps onto the circle, winding once around the loop of the
three lines, and the map has a right inverse.

## Main definitions

* `Module.Grassmannian.triangle`.
* `Module.Grassmannian.Triangle.toCircle`, `Module.Grassmannian.Triangle.ofCircle`.

## Main results

* `Module.Grassmannian.isZariskiClosedPair_triangle`.
* `Module.Grassmannian.Triangle.toCircle_comp_ofCircle`.
* `Module.Grassmannian.Triangle.exists_lift`: a map to the triangle that locally stays in one line
  winds trivially.
-/

open Set Filter Topology ComplexConjugate

namespace Module.Grassmannian

attribute [local instance] Grassmannian.classicalTopology

/-- The pair of basis vectors of `ℂ^3` other than the `k`-th, in cyclic order. -/
def basisPair (k : Fin 3) : Fin 2 → Fin 3 → ℂ :=
  ![Pi.single (k + 1) 1, Pi.single (k + 2) 1]

/-- The triangle `x₀ x₁ x₂ = 0` in the projective plane. -/
def triangle : Set (Grassmannian ℂ (Fin 3 → ℂ) 2 × Grassmannian ℂ (Fin 3 → ℂ) 0) :=
  {W | ∀ φ, W.1.IsCoframe φ → ∏ k, pluckerCoord φ (basisPair k) = 0}

/-- The triangle is closed. -/
theorem isZariskiClosedPair_triangle : IsZariskiClosedPair triangle := by
  refine ⟨{∏ k, MvPolynomial.X (Sum.inl (basisPair k))}, fun W φ ψ hφ _ => ?_⟩
  simp only [mem_singleton_iff, forall_eq, map_prod, MvPolynomial.eval_X, pairCoord, Sum.elim_inl]
  refine ⟨fun hW => hW φ hφ, fun h χ hχ => ?_⟩
  obtain ⟨c, hc⟩ := hφ.pluckerCoord_proportional hχ
  simp [hc, Finset.prod_mul_distrib, h]

namespace Triangle

/-- The Plücker coordinates of a pair of forms on `ℂ^3` are combinations of three of them. -/
theorem pluckerCoord_eq (φ : Fin 2 → Dual ℂ (Fin 3 → ℂ)) (v : Fin 2 → Fin 3 → ℂ) :
    pluckerCoord φ v =
      (v 0 1 * v 1 2 - v 0 2 * v 1 1) * pluckerCoord φ (basisPair 0) +
        (v 0 2 * v 1 0 - v 0 0 * v 1 2) * pluckerCoord φ (basisPair 1) +
          (v 0 0 * v 1 1 - v 0 1 * v 1 0) * pluckerCoord φ (basisPair 2) := by
  have hx : ∀ (i : Fin 2) (x : Fin 3 → ℂ), φ i x = x 0 * φ i (Pi.single 0 1) +
      x 1 * φ i (Pi.single 1 1) + x 2 * φ i (Pi.single 2 1) := fun i x => by
    have h : x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 + x 2 • Pi.single 2 1 := by
      ext j
      fin_cases j <;> simp
    conv_lhs => rw [h]
    simp
  simp only [pluckerCoord, Matrix.det_fin_two, Matrix.of_apply, basisPair, hx 0 (v 0),
    hx 0 (v 1), hx 1 (v 0), hx 1 (v 1), Matrix.cons_val_zero, Matrix.cons_val_one]
  simp only [show (0 : Fin 3) + 1 = 1 by rfl, show (0 : Fin 3) + 2 = 2 by rfl,
    show (1 : Fin 3) + 1 = 2 by rfl, show (1 : Fin 3) + 2 = 0 by rfl,
    show (2 : Fin 3) + 1 = 0 by rfl, show (2 : Fin 3) + 2 = 1 by rfl]
  ring

/-- The squared size of the `k`-th coordinate of a pair of forms among the three, normalised to
sum `1`. -/
noncomputable def share (φ : Fin 2 → Dual ℂ (Fin 3 → ℂ)) (k : Fin 3) : ℝ :=
  Complex.normSq (pluckerCoord φ (basisPair k)) /
    ∑ j, Complex.normSq (pluckerCoord φ (basisPair j))

/-- The three coordinates of a coframe do not all vanish. -/
theorem sum_normSq_pos {W : Grassmannian ℂ (Fin 3 → ℂ) 2} {φ : Fin 2 → Dual ℂ (Fin 3 → ℂ)}
    (h : W.IsCoframe φ) : 0 < ∑ j, Complex.normSq (pluckerCoord φ (basisPair j)) := by
  obtain ⟨v, hv⟩ := h.exists_pluckerCoord_ne_zero
  refine Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ?_
  by_contra! h0
  have h1 : ∀ j, pluckerCoord φ (basisPair j) = 0 := fun j =>
    Complex.normSq_eq_zero.1 (le_antisymm (h0 j (Finset.mem_univ j)) (Complex.normSq_nonneg _))
  exact hv (by rw [pluckerCoord_eq, h1, h1, h1]; ring)

/-- The shares do not depend on the coframe. -/
theorem share_eq {W : Grassmannian ℂ (Fin 3 → ℂ) 2} {φ ψ : Fin 2 → Dual ℂ (Fin 3 → ℂ)}
    (hφ : W.IsCoframe φ) (hψ : W.IsCoframe ψ) (k : Fin 3) : share ψ k = share φ k := by
  obtain ⟨c, hc⟩ := hφ.pluckerCoord_proportional hψ
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨v, hv⟩ := hψ.exists_pluckerCoord_ne_zero
    exact hv (by simp [hc])
  simp only [share, hc, map_mul, ← Finset.mul_sum]
  rw [mul_div_mul_left _ _ (Complex.normSq_pos.2 hc0).ne']

/-- The shares of the three coordinates of a point. -/
noncomputable def weight (W : Grassmannian ℂ (Fin 3 → ℂ) 2) (k : Fin 3) : ℝ :=
  share (Classical.choose (exists_isCoframe W)) k

theorem weight_eq {W : Grassmannian ℂ (Fin 3 → ℂ) 2} {φ : Fin 2 → Dual ℂ (Fin 3 → ℂ)}
    (h : W.IsCoframe φ) (k : Fin 3) : weight W k = share φ k :=
  share_eq h (Classical.choose_spec (exists_isCoframe W)) k

theorem sum_weight (W : Grassmannian ℂ (Fin 3 → ℂ) 2) : ∑ k, weight W k = 1 := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe W
  simp only [weight_eq hφ, share, ← Finset.sum_div]
  exact div_self (sum_normSq_pos hφ).ne'

theorem weight_nonneg (W : Grassmannian ℂ (Fin 3 → ℂ) 2) (k : Fin 3) : 0 ≤ weight W k :=
  div_nonneg (Complex.normSq_nonneg _) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)

theorem weight_eq_zero_iff {W : Grassmannian ℂ (Fin 3 → ℂ) 2} {k : Fin 3} :
    weight W k = 0 ↔ ∀ φ, W.IsCoframe φ → pluckerCoord φ (basisPair k) = 0 := by
  refine ⟨fun h φ hφ => ?_, fun h => ?_⟩
  · rw [weight_eq hφ, share, div_eq_zero_iff, or_iff_left (sum_normSq_pos hφ).ne'] at h
    exact Complex.normSq_eq_zero.1 h
  · obtain ⟨φ, hφ⟩ := exists_isCoframe W
    simp [weight_eq hφ, share, h φ hφ]

/-- Every point of the triangle has a vanishing share. -/
theorem exists_weight_eq_zero (y : triangle) : ∃ k, weight y.1.1 k = 0 := by
  obtain ⟨φ, hφ⟩ := exists_isCoframe y.1.1
  obtain ⟨k, -, hk⟩ := Finset.prod_eq_zero_iff.1 (y.2 φ hφ)
  exact ⟨k, by simp [weight_eq hφ, share, hk]⟩

theorem continuous_weight (k : Fin 3) : Continuous fun W => weight W k := by
  refine continuous_iff_continuousAt.2 fun W₀ => ?_
  obtain ⟨N, σ, hN, h₀, hσ, hco⟩ := exists_section_coframe W₀
  have hP : ∀ j, Continuous fun W => Complex.normSq
      (pluckerCoord (rowForms (Pi.basisFun ℂ (Fin 3)) (σ W)) (basisPair j)) := by
    intro j
    simp only [pluckerCoord, Matrix.det_fin_two, Matrix.of_apply, rowForms_apply, Matrix.mulVec,
      dotProduct]
    have he : ∀ i l, Continuous fun W => σ W i l := fun i l =>
      (continuous_apply l).comp ((continuous_apply i).comp hσ)
    fun_prop
  have hc : ContinuousAt
      (fun W => share (rowForms (Pi.basisFun ℂ (Fin 3)) (σ W)) k) W₀ :=
    (hP k).continuousAt.div (continuous_finsetSum _ fun j _ => hP j).continuousAt
      (sum_normSq_pos (hco W₀ h₀)).ne'
  exact hc.congr (eventually_of_mem (hN.mem_nhds h₀) fun W hW => (weight_eq (hco W hW) k).symm)

/-- The cube roots of unity, the corners of the triangle. -/
noncomputable def corner : Fin 3 → ℂ :=
  ![1, ⟨-1 / 2, √3 / 2⟩, ⟨-1 / 2, -(√3 / 2)⟩]

/-- The centre of mass of the corners with the shares as masses. -/
noncomputable def center (W : Grassmannian ℂ (Fin 3 → ℂ) 2) : ℂ :=
  ∑ k, (weight W k : ℂ) * corner k

theorem continuous_center : Continuous center := by
  refine continuous_finsetSum _ fun k _ => ?_
  exact (Complex.continuous_ofReal.comp (continuous_weight k)).mul continuous_const

/-- A point with no `k`-th share lies opposite the `k`-th corner. -/
theorem center_mul_conj_corner {W : Grassmannian ℂ (Fin 3 → ℂ) 2} {k : Fin 3}
    (h : weight W k = 0) : (center W * conj (corner k)).re = -(1 / 2) := by
  have hs := sum_weight W
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  rw [Fin.sum_univ_three] at hs
  have hw : ∀ j, weight W j * (√3 * √3) = weight W j * 3 := fun j => by rw [h3]
  fin_cases k <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at h ⊢ <;>
    simp [center, corner, Fin.sum_univ_three, h, Complex.mul_re, Complex.mul_im] <;>
    nlinarith [hw 0, hw 1, hw 2]

/-- The centre of a point of the triangle is not the origin. -/
theorem center_ne_zero (y : triangle) : center y.1.1 ≠ 0 := by
  obtain ⟨k, hk⟩ := exists_weight_eq_zero y
  intro h
  have := center_mul_conj_corner hk
  rw [h] at this
  norm_num at this

/-- The direction of the centre of mass: the loop of the three lines goes once around the
circle. -/
noncomputable def toCircle : C(triangle, Circle) where
  toFun y := ⟨center y.1.1 / ‖center y.1.1‖, mem_sphere_zero_iff_norm.2 (by
    rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (center_ne_zero y))])⟩
  continuous_toFun := by
    have hc : Continuous fun y : triangle => center y.1.1 :=
      continuous_center.comp (continuous_fst.comp continuous_subtype_val)
    exact (hc.div (Complex.continuous_ofReal.comp hc.norm) fun y =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (center_ne_zero y))).subtype_mk _

/-- The corners on the unit circle. -/
noncomputable def cornerCircle (k : Fin 3) : Circle :=
  ⟨corner k, mem_sphere_zero_iff_norm.2 (by
    have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, Complex.sq_norm, one_pow]
    fin_cases k <;> simp [corner, Complex.normSq_apply] <;> nlinarith [h3])⟩

/-- A map to the triangle that locally stays in one line lifts to the universal cover of the
circle. -/
theorem exists_lift {X : Type*} [TopologicalSpace X] (g : C(X, triangle)) (C : Fin 3 → Set X)
    (hC : ∀ k, IsClopen (C k)) (hcover : ∀ x, ∃ k, x ∈ C k)
    (hzero : ∀ k, ∀ x ∈ C k, weight (g x).1.1 k = 0) :
    ∃ L : C(X, ℝ), ∀ x, Circle.exp (L x) = toCircle (g x) := by
  -- the angle measured from the midpoint opposite to the `k`-th corner
  let η : Fin 3 → Circle := fun k => Circle.exp (Complex.arg (-corner k))
  have hη : ∀ k, (η k : ℂ) = -corner k := fun k => by
    have h := Complex.norm_mul_exp_arg_mul_I (-corner k)
    rw [norm_neg, show ‖corner k‖ = 1 from mem_sphere_zero_iff_norm.1 (cornerCircle k).2,
      Complex.ofReal_one, one_mul] at h
    rwa [Circle.coe_exp]
  let θ : Fin 3 → X → ℝ := fun k x =>
    Complex.arg ((toCircle (g x) / η k : Circle) : ℂ) + Complex.arg (-corner k)
  have hθ : ∀ k x, Circle.exp (θ k x) = toCircle (g x) := fun k x => by
    rw [Circle.exp_add, Circle.exp_arg, div_mul_cancel]
  have hcont : ∀ k, ∀ x ∈ C k, ContinuousAt (θ k) x := by
    intro k x hx
    have hd : Continuous fun y => ((toCircle (g y) / η k : Circle) : ℂ) :=
      continuous_subtype_val.comp ((toCircle.continuous.comp g.continuous).div' continuous_const)
    refine (ContinuousAt.comp (f := fun y => ((toCircle (g y) / η k : Circle) : ℂ))
      (Complex.continuousAt_arg ?_) hd.continuousAt).add continuousAt_const
    refine Or.inl ?_
    have h := center_mul_conj_corner (hzero k x hx)
    have hn : (0 : ℝ) < ‖center (g x).1.1‖ := norm_pos_iff.2 (center_ne_zero _)
    show 0 < (((toCircle (g x) / η k : Circle) : ℂ)).re
    rw [div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj, hη, map_neg]
    show 0 < (center (g x).1.1 / (‖center (g x).1.1‖ : ℂ) * -conj (corner k)).re
    rw [mul_neg, Complex.neg_re, div_mul_eq_mul_div, Complex.div_ofReal_re, h, neg_div', neg_neg]
    positivity
  classical
  let L : X → ℝ := fun x => if x ∈ C 0 then θ 0 x else if x ∈ C 1 then θ 1 x else θ 2 x
  refine ⟨⟨L, continuous_iff_continuousAt.2 fun x => ?_⟩, fun x => ?_⟩
  · by_cases h0 : x ∈ C 0
    · exact (hcont 0 x h0).congr
        (eventually_of_mem ((hC 0).isOpen.mem_nhds h0) fun y hy => (if_pos hy).symm)
    by_cases h1 : x ∈ C 1
    · refine (hcont 1 x h1).congr (eventually_of_mem
        (((hC 0).compl.isOpen.inter (hC 1).isOpen).mem_nhds ⟨h0, h1⟩) fun y hy => ?_)
      exact ((if_neg hy.1).trans (if_pos hy.2)).symm
    · have h2 : x ∈ C 2 := by
        obtain ⟨k, hk⟩ := hcover x
        fin_cases k <;> first | exact absurd hk h0 | exact absurd hk h1 | exact hk
      refine (hcont 2 x h2).congr (eventually_of_mem
        (((hC 0).compl.isOpen.inter (hC 1).compl.isOpen).mem_nhds ⟨h0, h1⟩) fun y hy => ?_)
      exact ((if_neg hy.1).trans (if_neg hy.2)).symm
  · show Circle.exp (L x) = _
    simp only [L]
    split_ifs <;> exact hθ _ x

/-- The real parts of a point of the circle against the corners. -/
noncomputable def proj (w : Circle) (k : Fin 3) : ℝ := ((w : ℂ) * conj (corner k)).re

/-- The least of the projections. -/
noncomputable def minProj (w : Circle) : ℝ := min (proj w 0) (min (proj w 1) (proj w 2))

theorem minProj_le (w : Circle) (k : Fin 3) : minProj w ≤ proj w k := by
  fin_cases k <;> simp [minProj]

theorem sum_proj (w : Circle) : proj w 0 + proj w 1 + proj w 2 = 0 := by
  simp [proj, corner, Complex.mul_re]
  ring

theorem minProj_neg (w : Circle) : minProj w < 0 := by
  by_contra! h
  have hs := sum_proj w
  have h0 := (h.trans (minProj_le w 0))
  have h1 := (h.trans (minProj_le w 1))
  have h2 := (h.trans (minProj_le w 2))
  have hre : (w : ℂ).re = 0 := by
    have : proj w 0 = 0 := by linarith
    simpa [proj, corner] using this
  have him : (w : ℂ).im = 0 := by
    have : proj w 1 = 0 := by linarith
    simpa [proj, corner, Complex.mul_re, hre] using this
  exact Circle.coe_ne_zero w (Complex.ext hre him)

/-- The masses at the corners of the point of the triangle's boundary in the direction `w`. -/
noncomputable def mass (w : Circle) (k : Fin 3) : ℝ := (1 - proj w k / minProj w) / 3

theorem mass_nonneg (w : Circle) (k : Fin 3) : 0 ≤ mass w k := by
  have := (div_le_one_of_neg (minProj_neg w)).2 (minProj_le w k)
  rw [mass]
  linarith

theorem exists_mass_eq_zero (w : Circle) : ∃ k, mass w k = 0 := by
  obtain ⟨k, hk⟩ : ∃ k, proj w k = minProj w := by
    rcases min_choice (proj w 0) (min (proj w 1) (proj w 2)) with h | h
    · exact ⟨0, h.symm⟩
    rcases min_choice (proj w 1) (proj w 2) with h' | h'
    · exact ⟨1, by rw [minProj, h, h']⟩
    · exact ⟨2, by rw [minProj, h, h']⟩
  exact ⟨k, by rw [mass, hk, div_self (minProj_neg w).ne, sub_self, zero_div]⟩

theorem sum_mass (w : Circle) : mass w 0 + mass w 1 + mass w 2 = 1 := by
  have h : proj w 0 / minProj w + proj w 1 / minProj w + proj w 2 / minProj w = 0 := by
    rw [← add_div, ← add_div, sum_proj, zero_div]
  simp only [mass]
  linarith

/-- Homogeneous coordinates of the point. -/
noncomputable def root (w : Circle) (k : Fin 3) : ℝ := √(mass w k)

/-- Two independent vectors orthogonal to the homogeneous coordinates. -/
noncomputable def rows (w : Circle) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![(root w 1 - root w 2 : ℂ), root w 2 - root w 0, root w 0 - root w 1;
    root w 1 * (root w 0 - root w 1) - root w 2 * (root w 2 - root w 0),
    root w 2 * (root w 1 - root w 2) - root w 0 * (root w 0 - root w 1),
    root w 0 * (root w 2 - root w 0) - root w 1 * (root w 1 - root w 2)]

/-- The squared length of the first row. -/
noncomputable def scale (w : Circle) : ℝ :=
  (root w 1 - root w 2) ^ 2 + (root w 2 - root w 0) ^ 2 + (root w 0 - root w 1) ^ 2

theorem scale_pos (w : Circle) : 0 < scale w := by
  refine lt_of_le_of_ne (by rw [scale]; positivity) fun h => ?_
  rw [scale] at h
  have h12 : root w 1 = root w 2 := by
    nlinarith [sq_nonneg (root w 2 - root w 0), sq_nonneg (root w 0 - root w 1)]
  have h20 : root w 2 = root w 0 := by
    nlinarith [sq_nonneg (root w 0 - root w 1), sq_nonneg (root w 1 - root w 2)]
  have hm : ∀ k, mass w k = root w k ^ 2 := fun k => (Real.sq_sqrt (mass_nonneg w k)).symm
  obtain ⟨k, hk⟩ := exists_mass_eq_zero w
  have hs := sum_mass w
  rw [hm, hm, hm, h12, h20] at hs
  rw [hm] at hk
  fin_cases k <;> simp_all

/-- The three coordinates of the rows are proportional to the homogeneous coordinates. -/
theorem pluckerCoord_rows (w : Circle) (k : Fin 3) :
    pluckerCoord (rowForms (Pi.basisFun ℂ (Fin 3)) (rows w)) (basisPair k) =
      (scale w * root w k : ℝ) := by
  simp only [pluckerCoord, Matrix.det_fin_two, Matrix.of_apply, rowForms_apply]
  fin_cases k <;>
    simp [basisPair, rows, scale, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring

theorem linearIndependent_rows (w : Circle) :
    LinearIndependent ℂ (rowForms (Pi.basisFun ℂ (Fin 3)) (rows w)) := by
  obtain ⟨k, hk⟩ : ∃ k, root w k ≠ 0 := by
    by_contra! h
    have hs := sum_mass w
    have hm : ∀ k, mass w k = root w k ^ 2 := fun k => (Real.sq_sqrt (mass_nonneg w k)).symm
    simp [hm, h] at hs
  refine Fintype.linearIndependent_iff.2 fun c hc => congrFun (Matrix.eq_zero_of_vecMul_eq_zero
    (M := Matrix.of fun i j => rowForms (Pi.basisFun ℂ (Fin 3)) (rows w) i (basisPair k j)) ?_
    (funext fun j => ?_))
  · have := pluckerCoord_rows w k
    rw [pluckerCoord] at this
    rw [this, Complex.ofReal_ne_zero]
    exact mul_ne_zero (scale_pos w).ne' hk
  · simpa [Matrix.vecMul, dotProduct] using LinearMap.congr_fun hc (basisPair k j)

/-- The plane orthogonal to the homogeneous coordinates. -/
noncomputable def plane (w : Circle) : Grassmannian ℂ (Fin 3 → ℂ) 2 :=
  Classical.choose (exists_isCoframe_rowForms (linearIndependent_rows w))

theorem isCoframe_plane (w : Circle) :
    (plane w).IsCoframe (rowForms (Pi.basisFun ℂ (Fin 3)) (rows w)) :=
  Classical.choose_spec (exists_isCoframe_rowForms (linearIndependent_rows w))

theorem weight_plane (w : Circle) (k : Fin 3) : weight (plane w) k = mass w k := by
  have hs := sum_mass w
  have hm : ∀ k, root w k * root w k = mass w k := fun k =>
    Real.mul_self_sqrt (mass_nonneg w k)
  rw [weight_eq (isCoframe_plane w), share, Fin.sum_univ_three]
  simp only [pluckerCoord_rows, Complex.normSq_ofReal]
  have hsc := (scale_pos w).ne'
  rw [div_eq_iff (by
    have : scale w * root w 0 * (scale w * root w 0) + scale w * root w 1 * (scale w * root w 1) +
        scale w * root w 2 * (scale w * root w 2) = scale w ^ 2 := by
      linear_combination scale w ^ 2 * (hm 0 + hm 1 + hm 2 + hs)
    rw [this]; positivity)]
  linear_combination scale w ^ 2 * hm k - mass w k * scale w ^ 2 * (hm 0 + hm 1 + hm 2 + hs)

theorem plane_mem (w : Circle) (Q : Grassmannian ℂ (Fin 3 → ℂ) 0) : (plane w, Q) ∈ triangle := by
  intro φ hφ
  obtain ⟨k, hk⟩ := exists_mass_eq_zero w
  rw [← weight_plane] at hk
  exact Finset.prod_eq_zero (Finset.mem_univ k) (weight_eq_zero_iff.1 hk φ hφ)

theorem continuous_root (k : Fin 3) : Continuous fun w : Circle => root w k := by
  have hp : ∀ k, Continuous fun w : Circle => proj w k := fun k =>
    Complex.continuous_re.comp (continuous_subtype_val.mul continuous_const)
  have hm : Continuous minProj := (hp 0).min ((hp 1).min (hp 2))
  exact ((continuous_const.sub ((hp k).div hm fun w => (minProj_neg w).ne)).div_const 3).sqrt

theorem continuous_plane : Continuous plane := by
  refine continuous_of_isCoframe (A := rows) ?_ isCoframe_plane
  have h : ∀ k, Continuous fun w : Circle => (root w k : ℂ) := fun k =>
    Complex.continuous_ofReal.comp (continuous_root k)
  refine continuous_pi fun i => continuous_pi fun j => ?_
  fin_cases i <;> fin_cases j <;> simp [rows] <;> fun_prop

/-- The loop of the three lines. -/
noncomputable def ofCircle : C(Circle, triangle) where
  toFun w := ⟨(plane w, ⟨⊤, inferInstance, inferInstance, fun p => by
    rw [rankAtStalk_eq_zero_of_subsingleton]; rfl⟩), plane_mem w _⟩
  continuous_toFun := (continuous_plane.prodMk continuous_const).subtype_mk _

/-- Going around the loop winds once around the circle. -/
theorem toCircle_comp_ofCircle : toCircle.comp ofCircle = ContinuousMap.id Circle := by
  ext w : 1
  refine Circle.ext ?_
  show center (plane w) / (‖center (plane w)‖ : ℂ) = w
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hc : center (plane w) = ((-(1 / (2 * minProj w)) : ℝ) : ℂ) * w := by
    have hm := (minProj_neg w).ne
    rw [center, Fin.sum_univ_three, weight_plane, weight_plane, weight_plane]
    apply Complex.ext <;>
    · simp [mass, proj, corner, Complex.mul_re, Complex.mul_im]
      field_simp
      grind
  have hpos : 0 < -(1 / (2 * minProj w)) :=
    neg_pos.2 (div_neg_of_pos_of_neg one_pos (by linarith [minProj_neg w]))
  rw [hc, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_of_nonneg hpos.le,
    mul_div_assoc, mul_div_left_comm, div_self (Complex.ofReal_ne_zero.2 hpos.ne'), mul_one]

end Triangle

end Module.Grassmannian
