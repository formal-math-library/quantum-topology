import Canon.TangleGeneral.Values.Proofs.Hemispheres.Hypersurface

/-!
# The equations of a tangle cut out in a coordinate plane

The proofs cut out families of tangles in a coordinate plane by one equation. A member of such a
family is the set of the common zeros, in the box, of this equation and of the coordinates that
vanish on the plane. This file computes the derivative of these equations, and the planes of the
framing that the proofs give the family.

## Main definitions

* `Published2.Links.LevelTangle.levelMap f s`: the equations of the member over `s`.
* `Published2.Links.LevelTangle.turnVector H s`: the vectors that turn the gradient to the last axis
  of space.

## Main results

* `Published2.Links.LevelTangle.fderiv_levelMap_apply`: the derivative of the equations.
* `Published2.Links.LevelTangle.toSubmodule_toTang`: the planes of the framing of the proofs.
-/

open Set Function HigherBord HigherTangle TangleGeneral TangleGeneral.Values
open TangleGeneral.Values.Equation (point)
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace Published2.Links.LevelTangle

variable {j n l : ℕ} {K : Fin (j + 1 + n) → ℕ}

/-- The Euclidean space of the members of a family of tangles. -/
abbrev Space (j n : ℕ) : Type :=
  EuclideanSpace ℝ (Fin 0 ⊕ Fin (j + 1 + n))

/-- The coordinates of a vector. -/
def coords : Space j n →L[ℝ] (Fin (j + 1 + n) → ℝ) :=
  ContinuousLinearMap.pi fun i => EuclideanSpace.proj (Sum.inr i)

/-- A vector is given by its coordinates. -/
theorem planeVector_coords (v : Space j n) : planeVector (coords v) = v := by
  ext (a | i)
  exacts [a.elim0, rfl]

/-- The vector with given coordinates depends continuously on them. -/
theorem continuous_planeVector : Continuous (planeVector (j := j) (n := n)) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => i.rec (fun a => a.elim0) fun i =>
    continuous_apply i)

/-- The inner product with a vector given by its coordinates. -/
theorem inner_planeVector (w : Fin (j + 1 + n) → ℝ) (v : Space j n) :
    ⟪planeVector w, v⟫ = ∑ b, w b * coords v b := by
  simp [PiLp.inner_apply, planeVector, coords, mul_comm]

/-- A fixed axis lies in the plane that the fixed axes span. -/
theorem fixedAxis_mem_fixedPlane (a : Fin j) :
    planeVector (Pi.single (fixedAxis a) 1) ∈ fixedPlane j n := fun u hu => by
  have h : coords u (fixedAxis a) = 0 := congrFun hu a
  rw [real_inner_comm, inner_planeVector]
  simp [Pi.single_apply, h]

/-- A point of a family of tangles, read in the member over its parameter. -/
theorem mem_iff_mem_fibre {M : Set (Total 0 (j + 1 + n) l)} (x : Total 0 (j + 1 + n) l) :
    x ∈ M ↔ planeVector x.2.1 ∈ fibre M x.2.2 := by
  have h : ((fun i => planeVector x.2.1 (Sum.inl i), x.2) : Total 0 (j + 1 + n) l) = x :=
    Prod.ext (Subsingleton.elim _ _) rfl
  show _ ↔ ((fun i => planeVector x.2.1 (Sum.inl i), x.2) : Total 0 (j + 1 + n) l) ∈ M
  rw [h]

/-- The equations of a member of a family of tangles: the coordinates in the directions of space
before the last one, and the equation `f` of the family. -/
def levelMap (f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ) (s : ExtSimplex l) (v : Space j n)
    (i : Fin (0 + (j + 1))) : ℝ :=
  if h : (i : ℕ) < j then coords v (fixedAxis ⟨i, h⟩) else f (coords v, s.1)

/-- The number of the equation of the family among these equations. -/
def lastIndex (j : ℕ) : Fin (0 + (j + 1)) :=
  ⟨j, by omega⟩

/-- An index that is not one of the first ones is the last one. -/
theorem eq_lastIndex {i : Fin (0 + (j + 1))} (h : ¬ (i : ℕ) < j) : i = lastIndex j :=
  Fin.ext (by simp only [lastIndex]; omega)

/-- The common zeros of the equations of a member inside the boxes. -/
theorem isZero_iff (B : ∀ i, IntSimplex (K i) l)
    {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (s : ExtSimplex l) (v : Space j n) :
    IsZero B f (point v s) ↔ point v s ∈ boxFamily B ∧ levelMap f s v = 0 := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h3, funext fun i => ?_⟩
    unfold levelMap
    split_ifs with h
    exacts [h1 ⟨i, h⟩, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨fun a => ?_, ?_, h1⟩
    · have h3 := congrFun h2 ⟨a, by omega⟩
      rwa [levelMap, dif_pos a.2] at h3
    · have h3 := congrFun h2 (lastIndex j)
      rwa [levelMap, dif_neg (show ¬ (lastIndex j : ℕ) < j from lt_irrefl j)] at h3

section Derivative

variable {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
  (s : ExtSimplex l)

/-- The derivative of a function along the coordinates is the pairing with its gradient. -/
theorem fderiv_apply_coords (q : (Fin (j + 1 + n) → ℝ) × ExtSimplex l) (w : Fin (j + 1 + n) → ℝ) :
    fderiv ℝ f (q.1, q.2.1) (w, 0) = ∑ b, w b * gradient f q b := by
  have h1 : ((w, 0) : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ)) = ∑ b, w b • (Pi.single b 1, 0) :=
    Prod.ext (funext fun b => by simp [Prod.fst_sum, Pi.single_apply]) (by simp [Prod.snd_sum])
  simp only [h1, map_sum, map_smul, gradient, smul_eq_mul]

include hf

/-- The equations of a member are smooth. -/
theorem contDiff_levelMap : ContDiff ℝ ∞ (levelMap f s) := by
  refine contDiff_pi.2 fun i => ?_
  unfold levelMap
  split_ifs with h
  · exact contDiff_pi.1 coords.contDiff _
  · exact hf.comp (coords.contDiff.prodMk contDiff_const)

/-- The derivative of the equations of a member. -/
theorem fderiv_levelMap_apply (v w : Space j n) (i : Fin (0 + (j + 1))) :
    fderiv ℝ (levelMap f s) v w i = if h : (i : ℕ) < j then coords w (fixedAxis ⟨i, h⟩) else
      ∑ b, coords w b * gradient f (point v s) b := by
  have hd : DifferentiableAt ℝ (levelMap f s) v :=
    (contDiff_levelMap hf s).differentiable (by simp) v
  have h1 : fderiv ℝ (levelMap f s) v w i = fderiv ℝ (fun v => levelMap f s v i) v w := by
    rw [fderiv_pi (differentiableAt_pi.1 hd)]
    rfl
  rw [h1]
  unfold levelMap
  split_ifs with h
  · exact congrArg (· w) ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ)
      (fixedAxis ⟨i, h⟩)).comp coords).fderiv
  · have h2 : HasFDerivAt f (fderiv ℝ f (coords v, s.1)) (coords v, s.1) :=
      (hf.differentiable (by simp) _).hasFDerivAt
    have h3 := (h2.comp (coords v) (hasFDerivAt_prodMk_left (coords v) s.1)).comp v
      coords.hasFDerivAt
    exact (congrArg (· w) h3.fderiv).trans (fderiv_apply_coords (point v s) (coords w))

/-- A tangent vector has no component along the fixed axes and the gradient. -/
theorem coords_of_mem_ker {v u : Space j n} (hu : u ∈ (fderiv ℝ (levelMap f s) v).ker) :
    (∀ a : Fin j, coords u (fixedAxis a) = 0) ∧
      ∑ b, coords u b * gradient f (point v s) b = 0 := by
  have h1 : ∀ i, fderiv ℝ (levelMap f s) v u i = 0 := fun i => congrFun hu i
  simp only [fderiv_levelMap_apply hf] at h1
  refine ⟨fun a => ?_, ?_⟩
  · have h2 := h1 ⟨a, by omega⟩
    rwa [dif_pos a.2] at h2
  · have h2 := h1 (lastIndex j)
    rwa [dif_neg (show ¬ (lastIndex j : ℕ) < j from lt_irrefl j)] at h2

/-- The fixed axes are normal to the members. -/
theorem fixedAxis_mem_orthogonal (v : Space j n) (a : Fin j) :
    planeVector (Pi.single (fixedAxis a) 1) ∈ (fderiv ℝ (levelMap f s) v).kerᗮ := fun u hu => by
  rw [real_inner_comm, inner_planeVector]
  simpa [Pi.single_apply] using (coords_of_mem_ker hf s hu).1 a

/-- The gradient along the plane is normal to the members. -/
theorem planeGradient_mem_orthogonal (v : Space j n) :
    planeVector (planeGradient f (point v s)) ∈ (fderiv ℝ (levelMap f s) v).kerᗮ := fun u hu => by
  rw [real_inner_comm, inner_planeVector]
  refine (Finset.sum_congr rfl fun b _ => ?_).trans (coords_of_mem_ker hf s hu).2
  unfold planeGradient
  split_ifs with hb
  · exact mul_comm _ _
  · have h2 := (coords_of_mem_ker hf s hu).1 ⟨b, not_le.1 hb⟩
    rw [show fixedAxis (n := n) ⟨b, not_le.1 hb⟩ = b from Fin.ext rfl] at h2
    rw [h2, zero_mul, zero_mul]

end Derivative

section Turn

open scoped unitInterval

variable (H : Hypersurface j n l K) (s : ExtSimplex l)

/-- The turning vectors of a member of the family. -/
def turnVector (p : Space j n × I) : Space j n :=
  planeVector (H.line (point p.1 s, p.2))

/-- The turning vectors are continuous, in the parameter too. -/
theorem continuous_turnVector :
    Continuous fun p : (Space j n × ExtSimplex l) × I => turnVector H p.1.2 (p.1.1, p.2) :=
  continuous_planeVector.comp (H.continuous_line.comp (f := fun p : (Space j n × ExtSimplex l) × I
    => (point p.1.1 p.1.2, p.2)) (((coords.continuous.comp (by fun_prop)).prodMk
      (by fun_prop)).prodMk (by fun_prop)))

/-- **The planes of the framing of the proofs** are spanned by the fixed axes and the turning
vectors. -/
theorem toSubmodule_toTang (x : fibre H.toTang.M s) (t : I) :
    ((H.toTang.framing s).toFun x t).toSubmodule = fixedPlane j n ⊔ ℝ ∙ turnVector H s (x, t) :=
  toSubmodule_addLinePlane Hypersurface.finrank_normal _

end Turn

end Published2.Links.LevelTangle
