/-
The Maslov index of Whitney polygons in the plane, read from the turning of the tangent lines.
-/
import Canon.Lemmas.HeegaardFloer.MaslovTransport
import Canon.Lemmas.Links2.WhitneyPolygon.PlaneLines
import Canon.Published2.WhitneyPolygon.Index

/-!
# The index of polygons in the plane

The plane is its own first symmetric product.  The index of a Whitney polygon there is read from the
turning of the tangent lines of the curves along the sides and from the angles at the corners, in
any trivialisation.

## Main results

* `Published2.WhitneyPolygon.hasPolygonIndex_lines_iff`: the index of a polygon whose sides lie on
  lines.
* `Published2.WhitneyPolygon.hasPolygonIndex_symDisk_iff`: the index of a polygon in the first
  symmetric product of the plane is that of the polygon in the plane.
-/

noncomputable section

open Complex Metric Set

open HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel

open FloerAnalysis.TriangleModel (single planeSym pt symDisk)

open scoped Real Manifold ContDiff

namespace Published2.WhitneyPolygon

variable {m : ℕ}

/-- The index of a polygon in the plane: if along the sides the tangent lines of the curves are
spanned by unit vectors `v j t` with `v j t ^ 2 = exp (i g j t)`, for continuous functions `g j`,
and the corner angles can only be `Θ i` and `Θy`, then `2π` times the index is the sum of the
increases of the functions `g j` plus `2 (Θy - ∑ Θ i)`, whatever the trivialisation. -/
theorem two_pi_mul_eq_of_hasPolygonIndex {P : PolygonVertices m} {A : Fin (m + 1) → Set ℂ}
    {x : Fin m → Fin 1 → ℂ} {y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ}
    (h : HasPolygonIndex (fun p : Fin 1 → ℂ => p) P (fun j => single (A j)) x y (planeDisk u) μ)
    {v : Fin (m + 1) → ℝ → ℂ} {g : Fin (m + 1) → ℝ → ℝ} {Θ : Fin m → ℝ} {Θy : ℝ}
    (hg : ∀ j, ContinuousOn (g j) (Icc (P.angle j.succ) (P.angle j.castSucc)))
    (hv : ∀ j, ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc),
      (∀ τ, IsTangentVector (A j) (u (circlePt t)) τ → ∃ r : ℝ, τ = r * v j t) ∧
        v j t ^ 2 = Complex.exp (g j t * I))
    (hx : ∀ i θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (A i.castSucc))
      (single (A i.succ)) (x i) θ → θ = Θ i)
    (hy : ∀ θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (A 0))
      (single (A (Fin.last m))) y θ → θ = Θy) :
    2 * π * μ = ∑ j, (g j (P.angle j.castSucc) - g j (P.angle j.succ)) + 2 * (Θy - ∑ i, Θ i) := by
  obtain ⟨Ψ, ϑ, Θ', Θy', hΨ, hϑ, hx', hy', hμ⟩ := h
  have key := sum_sub_eq_zero (continuousOn_scalar hΨ) (fun z hz => scalar_ne_zero hΨ hz) P
    (ϑ := fun j t => ϑ j t - g j t) (fun j => (hϑ j).1.sub (hg j))
    (fun j t ht => exp_eq_of_isBoundaryAngle (hϑ j) ht (hv j t ht).1 (hv j t ht).2)
  have e : ∑ j, (ϑ j (P.angle j.castSucc) - ϑ j (P.angle j.succ)) =
      ∑ j, (g j (P.angle j.castSucc) - g j (P.angle j.succ)) := by
    rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← key]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hμ, e, hy _ hy', Finset.sum_congr rfl fun i _ => hx i _ (hx' i)]

/-- A polygon in the plane has the index `μ` when along its sides it lies on the curves, with
tangent vectors `v j t` such that `v j t ^ 2 = exp (i g j t)` for continuous functions `g j`, when
`Θ i` and `Θy` are corner angles, and `2π μ` is given by the formula. -/
theorem hasPolygonIndex_of {P : PolygonVertices m} {A : Fin (m + 1) → Set ℂ}
    {x : Fin m → Fin 1 → ℂ} {y : Fin 1 → ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ}
    {v : Fin (m + 1) → ℝ → ℂ} {g : Fin (m + 1) → ℝ → ℝ} {Θ : Fin m → ℝ} {Θy : ℝ}
    (hg : ∀ j, ContinuousOn (g j) (Icc (P.angle j.succ) (P.angle j.castSucc)))
    (hv : ∀ j, ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc), u (circlePt t) ∈ A j ∧
      IsTangentVector (A j) (u (circlePt t)) (v j t) ∧ v j t ^ 2 = Complex.exp (g j t * I))
    (hx : ∀ i, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (A i.castSucc))
      (single (A i.succ)) (x i) (Θ i))
    (hy : IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (A 0)) (single (A (Fin.last m))) y Θy)
    (hμ : 2 * π * μ =
      ∑ j, (g j (P.angle j.castSucc) - g j (P.angle j.succ)) + 2 * (Θy - ∑ i, Θ i)) :
    HasPolygonIndex (fun p : Fin 1 → ℂ => p) P (fun j => single (A j)) x y (planeDisk u) μ :=
  ⟨fun _ => ContinuousLinearMap.id ℂ (Fin 1 → ℂ), g, Θ, Θy,
    (isTrivialization_iff _ _).2 fun _ _ =>
      ⟨⟨ContinuousLinearMap.id ℂ _, ContinuousLinearMap.comp_id _⟩, continuousWithinAt_const⟩,
    fun j => isBoundaryAngle_of (hg j) (hv j), hx, hy, hμ⟩

/-- The index of a polygon in the plane whose sides lie on lines.  At the vertex between the sides
of indices `i` and `i + 1` the line turns counterclockwise by `Θ i`, between `0` and `π`, and from
the first line to the last the angle is `Θy`. -/
theorem hasPolygonIndex_lines_iff {P : PolygonVertices m} {p : Fin (m + 1) → ℂ}
    {φ : Fin (m + 1) → ℝ} {x : Fin m → ℂ} {y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)}
    (hu : IsWhitneyPolygon P (fun j => line (p j) (φ j)) x y u)
    {Θ : Fin m → ℝ} {Θy : ℝ} (hΘ : ∀ i, 0 < Θ i ∧ Θ i < π) (hΘy : 0 < Θy ∧ Θy < π)
    (hφ : ∀ i : Fin m, ∃ n : ℤ, φ i.succ - φ i.castSucc = Θ i + n * π)
    (hφy : ∃ n : ℤ, φ (Fin.last m) - φ 0 = Θy + n * π)
    {μ : ℤ} :
    HasPolygonIndex (fun p : Fin 1 → ℂ => p) P (fun j => single (line (p j) (φ j)))
      (fun i _ => x i) (fun _ => y) (planeDisk u) μ ↔ π * μ = Θy - ∑ i, Θ i := by
  have hside : ∀ j, ∀ t ∈ Icc (P.angle j.succ) (P.angle j.castSucc),
      u (circlePt t) ∈ line (p j) (φ j) := fun j t ht => hu.2.2 j t ht _ rfl
  have lt (j : Fin (m + 1)) := (P.strictAnti_angle (Fin.castSucc_lt_succ (i := j))).le
  have hx : ∀ i : Fin m, x i ∈ line (p i.castSucc) (φ i.castSucc) ∧
      x i ∈ line (p i.succ) (φ i.succ) := fun i => by
    have h : u (circlePt (P.angle i.succ.castSucc)) = x i := hu.2.1 i _ rfl
    exact ⟨h ▸ hside i.castSucc _ ⟨le_rfl, lt i.castSucc⟩, h ▸ hside i.succ _ ⟨lt i.succ, le_rfl⟩⟩
  have hy : y ∈ line (p 0) (φ 0) ∧ y ∈ line (p (Fin.last m)) (φ (Fin.last m)) := by
    refine ⟨(hu.1 (circlePt (P.angle 0)) rfl) ▸ hside 0 _ ⟨lt 0, le_rfl⟩, ?_⟩
    have e : circlePt (P.angle (Fin.last m).succ) = circlePt (P.angle 0) := Subtype.ext (by
      change Complex.exp (P.angle (Fin.last (m + 1)) * I) = Complex.exp (P.angle 0 * I)
      rw [← Circle.coe_exp, ← Circle.coe_exp, P.angle_last, Circle.exp_sub_two_pi])
    exact (hu.1 (circlePt (P.angle 0)) rfl) ▸ e ▸ hside (Fin.last m) _ ⟨le_rfl, lt _⟩
  have hcx : ∀ i θ, IsCornerAngle (fun p : Fin 1 → ℂ => p)
      (single (line (p i.castSucc) (φ i.castSucc))) (single (line (p i.succ) (φ i.succ)))
      (fun _ => x i) θ ↔ θ = Θ i := fun i θ => by
    obtain ⟨n, hn⟩ := hφ i
    exact isCornerAngle_line_iff (hx i).1 (hx i).2 (hΘ i).1 (hΘ i).2 n hn
  have hcy : ∀ θ, IsCornerAngle (fun p : Fin 1 → ℂ => p) (single (line (p 0) (φ 0)))
      (single (line (p (Fin.last m)) (φ (Fin.last m)))) (fun _ => y) θ ↔ θ = Θy := fun θ => by
    obtain ⟨n, hn⟩ := hφy
    exact isCornerAngle_line_iff hy.1 hy.2 hΘy.1 hΘy.2 n hn
  have hsq : ∀ j, Complex.exp (φ j * I) ^ 2 = Complex.exp ((2 * φ j : ℝ) * I) := fun j => by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  constructor
  · intro h
    have := two_pi_mul_eq_of_hasPolygonIndex h (g := fun j _ => 2 * φ j) (Θ := Θ) (Θy := Θy)
      (fun _ => continuousOn_const) (fun j t ht =>
        ⟨fun τ => (isTangentVector_line_iff (hside j t ht)).1, hsq j⟩)
      (fun i θ => (hcx i θ).1) (fun θ => (hcy θ).1)
    simp only [sub_self, Finset.sum_const_zero, zero_add] at this
    linarith
  · intro h
    refine hasPolygonIndex_of (v := fun j _ => Complex.exp (φ j * I)) (g := fun j _ => 2 * φ j)
      (Θ := Θ) (Θy := Θy) (fun _ => continuousOn_const) (fun j t ht => ⟨hside j t ht,
        (isTangentVector_line_iff (hside j t ht)).2 ⟨1, by simp⟩, hsq j⟩)
      (fun i => (hcx i _).2 rfl) ((hcy _).2 rfl) ?_
    simp only [sub_self, Finset.sum_const_zero, zero_add]
    linarith

/-! ### Classes in the first symmetric product -/

section Transport

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {X X' : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X] [TopologicalSpace X'] [ChartedSpace (Fin d → ℂ) X']
  [IsManifold 𝓘(ℂ, Fin d → ℂ) 1 X']

/-- A diffeomorphism of two models carries the indices of a polygon to those of its image. -/
theorem hasPolygonIndex_comp (Φ : X ≃ₘ^1⟮𝓘(ℂ, Fin d → ℂ), 𝓘(ℂ, Fin d → ℂ)⟯ X')
    {q : (Fin d → S) → X} {P : PolygonVertices m} {c : Fin (m + 1) → Fin d → Set S} {x : Fin m → X}
    {y : X} {u : C(closedBall (0 : ℂ) 1, X)} {μ : ℤ} (h : HasPolygonIndex q P c x y u μ) :
    HasPolygonIndex (Φ ∘ q) P c (Φ ∘ x) (Φ y) ((Φ.toHomeomorph : C(X, X')).comp u) μ := by
  obtain ⟨Ψ, ϑ, Θ, Θy, hΨ, hϑ, hx, hy, hμ⟩ := h
  exact ⟨_, ϑ, Θ, Θy, MaslovTransport.isTrivialization_comp Φ hΨ,
    fun j => MaslovTransport.isBoundaryAngle_comp Φ (hϑ j),
    fun i => MaslovTransport.isCornerAngle_comp Φ (hx i), MaslovTransport.isCornerAngle_comp Φ hy,
      hμ⟩

end Transport

/-- The indices of a disk of the first symmetric product are those of the disk of the plane. -/
theorem hasPolygonIndex_symDisk_iff {P : PolygonVertices m} {A : Fin (m + 1) → Set ℂ}
    {x : Fin m → ℂ}
    {y : ℂ} {u : C(closedBall (0 : ℂ) 1, ℂ)} {μ : ℤ} :
    HasPolygonIndex SymmetricProductSpace.mk P (fun j => single (A j)) (fun i => pt (x i)) (pt y)
        (symDisk u) μ ↔
      HasPolygonIndex (fun p : Fin 1 → ℂ => p) P (fun j => single (A j)) (fun i _ => x i)
        (fun _ => y) (planeDisk u) μ := by
  have hp : ∀ w : ℂ, planeSym (fun _ : Fin 1 => w) = pt w := fun w =>
    CoefficientDiffeomorph.plane_apply 1 _
  constructor
  · intro h
    have h' := hasPolygonIndex_comp planeSym.symm h
    have e1 : (planeSym.symm : _ → Fin 1 → ℂ) ∘ SymmetricProductSpace.mk =
        fun p : Fin 1 → ℂ => p := by
      rw [← FloerAnalysis.TriangleModel.planeSym_comp]
      funext p
      exact planeSym.symm_apply_apply p
    have e2 : ∀ w : ℂ, planeSym.symm (pt w) = fun _ => w := fun w => congrFun e1 _
    have e3 : (planeSym.symm.toHomeomorph : C(SymmetricProductSpace ℂ 1, Fin 1 → ℂ)).comp
        (symDisk u) = planeDisk u :=
      ContinuousMap.ext fun z => planeSym.symm_apply_apply (planeDisk u z)
    rw [e1, e2, e3, show (planeSym.symm : _ → Fin 1 → ℂ) ∘ (fun i => pt (x i)) = fun i _ => x i from
      funext fun i => e2 _] at h'
    exact h'
  · intro h
    have h' := hasPolygonIndex_comp planeSym h
    rw [FloerAnalysis.TriangleModel.planeSym_comp, hp,
      show (planeSym : (Fin 1 → ℂ) → _) ∘ (fun (i : Fin m) (_ : Fin 1) => x i) = fun i =>
        pt (x i) from
        funext fun i => hp _] at h'
    exact h'

end Published2.WhitneyPolygon
