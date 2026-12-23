/-
The torsion of the flat connection `diag (i θ / 2, -i θ / 2) dt` on the circle.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleRotation
import Canon.Lemmas.Gauge.ReidemeisterTorsion.CircleTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.DirectSum

/-!
# The torsion of a flat connection with holonomy on the circle

The `SU(2)`-connection `A = diag (i θ / 2, -i θ / 2) dt` on the circle `ℝ / ℤ`
(`Gauge.circleRotationConnection θ`) has the holonomy of angle `θ` about the first vector `E₀`
of the basis `Gauge.suTwoFrame` of the Lie algebra.  The adjoint bundle is the sum of the
trivial line spanned by `E₀` and of a plane bundle whose holonomy is the rotation of angle `θ`.
When `cos θ ≠ 1` the plane bundle has no cohomology, and the cohomology of `A` is that of the
line: the classes of the constant function `E₀` and of the form `E₀ dt`.

On the triangulation by the boundary of a triangle, with the frames
`Gauge.rotatingFrame θ (Gauge.circleCut s)`, the cochain complex is the sum of the complex of
the circle with constant coefficients of rank one and of the complex of the plane bundle.

* `Gauge.circleRotationCochains F a b`: the harmonic cocycles of the classes of `a E₀` and of
  `b E₀ dt`.
* `Gauge.isDeRhamCocycle_circleRotationConnection_circleForm`: the cochains that correspond to
  the form `b E₀ dt`.
* `Gauge.isHarmonicBasis_circleRotationCochains`: these cochains are harmonic cocycles of these
  classes.
* `Gauge.value_circleRotationCochains`: the torsion of the cochain complex is
  `(2 - 2 cos θ) |b| / |a|`.
* `Gauge.isReidemeisterTorsion_circleRotationConnection`: so `(2 - 2 cos θ) |b| / |a|` is a
  torsion of the connection in the bases of the classes of `a E₀` and of `b E₀ dt`.
-/

namespace Gauge

open scoped Manifold ContDiff Topology Matrix Matrix.Norms.L2Operator

open Manifold IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

/-- The rotation of angle `θ` about the first axis of three-space is block diagonal: the identity
on the axis and the rotation of angle `θ` of the plane. -/
theorem axisRotation_submatrix (θ : ℝ) :
    (axisRotation θ).submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) finSumFinEquiv =
      Matrix.fromBlocks 1 0 0 !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> simp [axisRotation] <;> rfl

/-- The transition matrices of the local system on the triangle whose holonomy is the rotation of
angle `θ` about the first axis are block diagonal: the trivial local system of rank one and the
local system of rank two whose holonomy is the rotation of angle `θ` of the plane. -/
theorem twistPolygonMatrix_axisRotation_submatrix (θ : ℝ) (s s' : Finset (Fin 3)) :
    (twistPolygonMatrix 0 (axisRotation θ) s s').submatrix
        (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) finSumFinEquiv =
      Matrix.fromBlocks ((fun _ _ => (1 : Matrix (Fin 1) (Fin 1) ℝ)) s s') 0 0
        (twistPolygonMatrix 0 !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] s s') := by
  unfold twistPolygonMatrix
  split_ifs
  · exact axisRotation_submatrix θ
  · rw [Matrix.submatrix_one_equiv, Matrix.fromBlocks_one]

/-- The first vector of `suTwoFrame` commutes with `diag (i θ / 2, -i θ / 2)`. -/
theorem suTwoFrame_zero_mul_rotationGenerator (θ : ℝ) :
    suTwoFrame 0 * rotationGenerator θ = rotationGenerator θ * suTwoFrame 0 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [suTwoFrame, rotationGenerator] <;> ring

section Primitive

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- For the connection `Y dt`, the covariant derivative of the function `q ↦ t • X + C`, where
`t` is the angle of `q` in `[c, c + 1)` and `X` and `C` commute with `Y`, is the form `X dt`,
off the point of angle `c`. -/
theorem covariantExtDeriv_circleConnectionOf_circleLift_smul {Y : 𝔸} (hY : Y ∈ lieAlgebra G)
    (c : ℝ) {X C : 𝔸} (hX : X * Y = Y * X) (hC : C * Y = Y * C) {q : FlatTorus 1}
    (hq : q ≠ FlatTorus.angle c) :
    (circleConnectionOf Y hY).covariantExtDeriv (fun p : FlatTorus 1 =>
      ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) p) (Fin 0)
        (circleLift c p • X + C)) q = circleForm X q := by
  ext v
  have hv : v = ![v 0] := by
    funext i
    fin_cases i
    rfl
  obtain ⟨hmd, hmf⟩ := mdifferentiableAt_circleLift_smul c X C hq
  rw [hv, Connection.covariantExtDeriv_constOfIsEmpty_apply _ _ q hmd]
  refine Eq.trans ?_ (circleForm_apply X q (v 0)).symm
  have h0 : (circleConnectionOf Y hY).toFun q ![v 0] =
      (show EuclideanSpace ℝ (Fin 1) from v 0) 0 • Y := circleConnectionOf_apply Y hY q (v 0)
  have h1 : (show EuclideanSpace ℝ (Fin 1) from v 0) 0 • Y * (circleLift c q • X + C) -
      (circleLift c q • X + C) * (show EuclideanSpace ℝ (Fin 1) from v 0) 0 • Y = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, hX, hC,
      sub_self]
  rw [h0, h1, add_zero]
  exact hmf (v 0)

end Primitive

/-- **The comparison for the form `b E₀ dt`.**  On the circle triangulated by the boundary of a
triangle, with the connection `diag (i θ / 2, -i θ / 2) dt` and its parallel frames, a cochain
`c` of degree one along the first vector of the frames corresponds to the closed form
`b E₀ dt` when `c {0, 1} + c {1, 2} - c {0, 2} = -b`: the primitives of the form over the open
stars of the vertices are the angle times `b E₀`, up to constants, since `E₀` commutes with the
connection. -/
theorem isDeRhamCocycle_circleRotationConnection_circleForm (θ b : ℝ)
    (c : Finset (Fin 3) → Fin 3 → ℝ)
    (hc : ∀ s, c s 1 = 0 ∧ c s 2 = 0) (hsum : c {0, 1} 0 + c {1, 2} 0 - c {0, 2} 0 = -b) :
    IsDeRhamCocycle (circleRotationConnection θ) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator (rotatingFrame θ (circleCut s) j))
      1 0 (fun _ => circleForm (b • suTwoFrame 0)) c := by
  have hface : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ∈ faces circleTriangulation := fun v =>
    mem_faces_circleTriangulation ⟨Finset.singleton_nonempty v,
      (by decide : ∀ v : Fin 3, ({v} : Finset (Fin 3)) ≠ Finset.univ) v⟩
  have h01 : ({0, 1} : Finset (Fin 3)) ∈ faces circleTriangulation :=
    mem_faces_circleTriangulation (by decide)
  have h12 : ({1, 2} : Finset (Fin 3)) ∈ faces circleTriangulation :=
    mem_faces_circleTriangulation (by decide)
  have h02 : ({0, 2} : Finset (Fin 3)) ∈ faces circleTriangulation :=
    mem_faces_circleTriangulation (by decide)
  have hE : suTwoFrame 0 ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
    Submodule.subset_span (suTwoFrame_mem_lieAlgebra 0)
  have hcomm : ∀ d : ℝ, (d • suTwoFrame 0) * rotationGenerator θ =
      rotationGenerator θ * (d • suTwoFrame 0) := fun d => by
    rw [smul_mul_assoc, mul_smul_comm, suTwoFrame_zero_mul_rotationGenerator]
  -- the cochain read in the frames
  have hframe : ∀ (s : Finset (Fin 3)) (x : FlatTorus 1), x ∈ openStarB circleTriangulation s →
      ∑ j, c s j • (openStarB circleTriangulation s).indicator
        (rotatingFrame θ (circleCut s) j) x = c s 0 • suTwoFrame 0 := fun s x hx => by
    simp only [Set.indicator_of_mem hx]
    rw [Fin.sum_univ_three, (hc s).1, (hc s).2, zero_smul, zero_smul, add_zero, add_zero]
    exact congrArg _ (turnedFrame_zero θ _)
  -- the angles over the open stars of the edges
  have lift01 : ∀ x ∈ openStarB circleTriangulation {0, 1},
      circleLift (circleCut {1}) x = circleLift (circleCut {0}) x := by
    intro x hx
    have a := circleLift_circleCut (hface 1) h01 (by decide) hx
    have b := circleLift_circleCut (hface 0) h01 (by decide) hx
    rw [if_neg (by decide), sub_zero] at a b
    rw [a, b]
  have lift12 : ∀ x ∈ openStarB circleTriangulation {1, 2},
      circleLift (circleCut {2}) x = circleLift (circleCut {1}) x := by
    intro x hx
    have a := circleLift_circleCut (hface 2) h12 (by decide) hx
    have b := circleLift_circleCut (hface 1) h12 (by decide) hx
    rw [if_neg (by decide), sub_zero] at a b
    rw [a, b]
  have lift02 : ∀ x ∈ openStarB circleTriangulation {0, 2},
      circleLift (circleCut {2}) x = circleLift (circleCut {0}) x + 1 := by
    intro x hx
    have a := circleLift_circleCut (hface 2) h02 (by decide) hx
    have b := circleLift_circleCut (hface 0) h02 (by decide) hx
    rw [if_neg (by decide), sub_zero] at a
    rw [if_pos (by decide)] at b
    rw [a, b]
    ring
  -- the constants of the primitives
  set D : Finset (Fin 3) → ℝ := fun s =>
    if s = {1} then c {0, 1} 0 else if s = {2} then c {0, 1} 0 + c {1, 2} 0 else 0 with hD
  have hD0 : D {0} = 0 := by simp [hD]
  have hD1 : D {1} = c {0, 1} 0 := by simp [hD]
  have hD2 : D {2} = c {0, 1} 0 + c {1, 2} 0 := by
    have h21 : ({2} : Finset (Fin 3)) ≠ {1} := by decide
    simp [hD, h21]
  refine ⟨fun s x => ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
    (circleLift (circleCut s) x • (b • suTwoFrame 0) + D s • suTwoFrame 0), fun s hs _ x hx =>
      ⟨contDiffWithinAt_formInChart_circleLift_smul _ _ _ (ne_angle_circleCut hs hx),
        fun v => Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.smul_mem _ _ hE))
          (Submodule.smul_mem _ _ hE),
        covariantExtDeriv_circleConnectionOf_circleLift_smul (rotationGenerator_mem_lieAlgebra θ)
          _ (hcomm b) (hcomm (D s)) (ne_angle_circleCut hs hx)⟩, ?_⟩
  intro s hs hcard x hx
  have hval : ∀ a₁ a₂ : Fin 3, a₁ < a₂ → s = {a₁, a₂} →
      (∑ v ∈ s, (-1 : ℝ) ^ (s.filter (· < v)).card •
        (fun (t : Finset (Fin 3)) (x : FlatTorus 1) =>
          ContinuousAlternatingMap.constOfIsEmpty ℝ (TangentSpace (𝓡 1) x) (Fin 0)
            (circleLift (circleCut t) x • (b • suTwoFrame 0) + D t • suTwoFrame 0))
          (s.erase v)) x 0 =
        (circleLift (circleCut {a₂}) x • (b • suTwoFrame 0) + D {a₂} • suTwoFrame 0) -
          (circleLift (circleCut {a₁}) x • (b • suTwoFrame 0) + D {a₁} • suTwoFrame 0) := by
    intro a₁ a₂ hab hsab
    subst hsab
    simp only [Finset.sum_apply, Pi.smul_apply, ContinuousAlternatingMap.sum_apply,
      ContinuousAlternatingMap.smul_apply]
    exact sum_erase_pair (fun t => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 1) x) (Fin 0)
        (circleLift (circleCut t) x • (b • suTwoFrame 0) + D t • suTwoFrame 0) 0) hab
  rw [hframe s x hx]
  rcases eq_of_mem_faces_circleTriangulation_of_card hs hcard with rfl | rfl | rfl
  · refine (hval 0 1 (by decide) rfl).trans ?_
    rw [lift01 x hx, hD0, hD1]
    simp only [zero_smul, add_zero, add_sub_cancel_left]
  · refine (hval 1 2 (by decide) rfl).trans ?_
    rw [lift12 x hx, hD1, hD2, add_smul]
    abel
  · refine (hval 0 2 (by decide) rfl).trans ?_
    have h : c {0, 2} 0 = b + c {0, 1} 0 + c {1, 2} 0 := by linarith
    rw [lift02 x hx, hD0, hD2, h]
    simp only [add_smul, one_smul, zero_smul]
    abel

/-- The matrices of the harmonic cochains of the triangulated circle with coefficients in the
adjoint bundle of the connection `diag (i θ / 2, -i θ / 2) dt`, in its parallel frames: along the
first vector of the frames, the constant cochain with the coefficient `a` in degree zero and, in
degree one, the cochain with the coefficient `-b / 3` on the edges `{0, 1}` and `{1, 2}` and
`b / 3` on the edge `{0, 2}`; they vanish along the other two vectors of the frames. -/
noncomputable def circleRotationCochains (F : Finset (Finset (Fin 3))) (a b : ℝ) :
    ∀ q, Matrix (Face F q × Fin 3) (Fin (circleBetti 1 q)) ℝ :=
  sumCochains (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
    (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b))

/-- The entries of the cochains of degree zero. -/
theorem circleRotationCochains_zero_apply (F : Finset (Finset (Fin 3))) (a b : ℝ)
    (p : Face F 0) (j : Fin 1) :
    circleRotationCochains F a b 0 (p, 0) j = a ∧ circleRotationCochains F a b 0 (p, 1) j = 0 ∧
      circleRotationCochains F a b 0 (p, 2) j = 0 :=
  ⟨sumCochains_apply_inl (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
      (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b)) 0 p 0 j,
    sumCochains_apply_inr (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
      (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b)) 0 p 0 j,
    sumCochains_apply_inr (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
      (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b)) 0 p 1 j⟩

/-- The entries of the cochains of degree one. -/
theorem circleRotationCochains_one_apply (F : Finset (Finset (Fin 3))) (a b : ℝ)
    (p : Face F 1) (j : Fin 1) :
    circleRotationCochains F a b 1 (p, 0) j = (if p.1 = {0, 2} then -1 else 1) * (-(1 / 3) * b) ∧
      circleRotationCochains F a b 1 (p, 1) j = 0 ∧
      circleRotationCochains F a b 1 (p, 2) j = 0 :=
  ⟨sumCochains_apply_inl (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
      (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b)) 1 p 0 j,
    sumCochains_apply_inr (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
      (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b)) 1 p 0 j,
    sumCochains_apply_inr (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3) F
      (circleCochains F (Matrix.of fun _ _ => a) (-(1 / 3 : ℝ) • Matrix.of fun _ _ => b)) 1 p 1 j⟩

/-- **The harmonic cocycles.**  On the circle triangulated by the boundary of a triangle, with
the connection `A = diag (i θ / 2, -i θ / 2) dt` and its parallel frames, let the bases of the
cohomology be the class of the constant function `a E₀` in degree zero and the class of the form
`b E₀ dt` in degree one.  Then the cochains `circleRotationCochains` are harmonic cocycles of
these classes. -/
theorem isHarmonicBasis_circleRotationCochains (θ : ℝ) {a b : ℝ}
    {h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
      ((circleRotationConnection θ).twistedCohomology q)}
    (h0 : ∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0),
      (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 0) =
          h 0 (0 : Fin 1) ∧
        ∀ x, η.1.1 x 0 = a • suTwoFrame 0)
    (h1 : ∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1),
      (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 1) =
          h 1 (0 : Fin 1) ∧
        η.1.1 = circleForm (b • suTwoFrame 0)) :
    IsHarmonicBasis (circleRotationConnection θ) circleTriangulation
      (fun s j => (openStarB circleTriangulation s).indicator (rotatingFrame θ (circleCut s) j))
      (twistPolygonMatrix 0 (axisRotation θ)) h
      (circleRotationCochains (faces circleTriangulation) a b) := by
  have hF : faces circleTriangulation = circleFaces :=
    faces_circleTriangulation.trans polygonFaces_zero
  intro q
  refine ⟨fun p => ⟨coboundary_mul_sumCochains _ _ (twistPolygonMatrix_axisRotation_submatrix θ)
      _ (coboundary_mul_circleCochains hF _ _ p q),
    transpose_coboundary_mul_sumCochains _ _ (twistPolygonMatrix_axisRotation_submatrix θ) _
      (transpose_coboundary_mul_circleCochains hF _ _ p q)⟩, ?_⟩
  match q with
  | 0 =>
    intro j
    obtain ⟨η, hηcls, hηval⟩ := h0
    refine ⟨η, hηcls.trans (congrArg (h 0) (Subsingleton.elim (0 : Fin 1) j)), ?_⟩
    intro s hs hcard x hx
    rw [hηval x]
    simp only [Set.indicator_of_mem hx, dif_pos (And.intro hs hcard)]
    obtain ⟨e0, e1, e2⟩ := circleRotationCochains_zero_apply (faces circleTriangulation) a b
      ⟨s, hs, hcard⟩ j
    rw [Fin.sum_univ_three, e0, e1, e2, zero_smul, zero_smul, add_zero, add_zero]
    exact congrArg _ (turnedFrame_zero θ _).symm
  | 1 =>
    intro j
    obtain ⟨η, hηcls, hηval⟩ := h1
    refine ⟨η, hηcls.trans (congrArg (h 1) (Subsingleton.elim (0 : Fin 1) j)), ?_⟩
    rw [hηval]
    have h01 : ({0, 1} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({0, 1} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    have h12 : ({1, 2} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({1, 2} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    have h02 : ({0, 2} : Finset (Fin 3)) ∈ faces circleTriangulation ∧
        ({0, 2} : Finset (Fin 3)).card = 1 + 1 := ⟨mem_faces_circleTriangulation (by decide), rfl⟩
    refine isDeRhamCocycle_circleRotationConnection_circleForm θ b _ (fun s => ?_) ?_
    · by_cases hs : s ∈ faces circleTriangulation ∧ s.card = 1 + 1
      · simp only [dif_pos hs]
        exact (circleRotationCochains_one_apply (faces circleTriangulation) a b ⟨s, hs⟩ j).2
      · simp only [dif_neg hs]
        exact ⟨trivial, trivial⟩
    · simp only [dif_pos h01, dif_pos h12, dif_pos h02]
      rw [(circleRotationCochains_one_apply (faces circleTriangulation) a b ⟨_, h01⟩ j).1,
        (circleRotationCochains_one_apply (faces circleTriangulation) a b ⟨_, h12⟩ j).1,
        (circleRotationCochains_one_apply (faces circleTriangulation) a b ⟨_, h02⟩ j).1,
        if_neg (by decide : ({0, 1} : Finset (Fin 3)) ≠ {0, 2}),
        if_neg (by decide : ({1, 2} : Finset (Fin 3)) ≠ {0, 2}), if_pos rfl]
      ring
  | q + 2 =>
    intro j
    exact Fin.elim0 j

/-- **The torsion of the cochain complex.**  The cochain complex of the triangulated circle with
coefficients in the adjoint bundle of the connection `diag (i θ / 2, -i θ / 2) dt` is the sum of
the complex with constant coefficients of rank one and of the complex of the plane bundle with
the holonomy of angle `θ`; in the harmonic cocycles of the classes of `a E₀` and of `b E₀ dt`
its torsion is the product `(|b| / |a|) * (2 - 2 cos θ)` of their torsions.  The set `F` of
faces is given up to equality, so that the statement applies to the faces of a
triangulation. -/
theorem value_circleRotationCochains {F : Finset (Finset (Fin 3))} (hF : F = polygonFaces 0)
    (θ : ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    value F (twistPolygonMatrix 0 (axisRotation θ)) (circleRotationCochains F a b) =
      (2 - 2 * Real.cos θ) * |b| / |a| := by
  subst hF
  have ha' : (Matrix.of fun _ _ : Fin 1 => a).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact ha
  have hc' : (-(1 / 3 : ℝ) • Matrix.of fun _ _ : Fin 1 => b).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa using hb
  unfold circleRotationCochains
  rw [value_sumCochains _ _ (twistPolygonMatrix_axisRotation_submatrix θ),
    value_circleCochains polygonFaces_zero _ _ ha' hc', value_polygonFaces_rotation 0 θ,
    Matrix.det_unique, Matrix.det_unique]
  simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, pow_one, abs_mul, abs_neg]
  rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
  ring

/-- In the harmonic cocycles `circleRotationCochains` the determinants in the torsion do not
vanish when `cos θ ≠ 1`: the cochains are independent and span the kernels of the Laplacians. -/
theorem det_circleRotationCochains_ne_zero {F : Finset (Finset (Fin 3))} (hF : F = polygonFaces 0)
    {θ : ℝ} (hθ : Real.cos θ ≠ 1) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (q : ℕ) :
    (laplacian F (twistPolygonMatrix 0 (axisRotation θ)) q +
        circleRotationCochains F a b q * (circleRotationCochains F a b q)ᵀ).det ≠ 0 ∧
      ((circleRotationCochains F a b q)ᵀ * circleRotationCochains F a b q).det ≠ 0 := by
  subst hF
  have ha' : (Matrix.of fun _ _ : Fin 1 => a).det ≠ 0 := by
    rw [Matrix.det_unique]
    exact ha
  have hc' : (-(1 / 3 : ℝ) • Matrix.of fun _ _ : Fin 1 => b).det ≠ 0 := by
    rw [Matrix.det_unique]
    simpa using hb
  have hdet : (1 - !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
      Matrix (Fin 2) (Fin 2) ℝ).det ≠ 0 := by
    have h : (1 - !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ] :
        Matrix (Fin 2) (Fin 2) ℝ).det = 2 - 2 * Real.cos θ := by
      rw [Matrix.det_fin_two]
      simp only [Matrix.sub_apply, Matrix.one_apply_eq, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, Matrix.one_apply_ne,
        ne_eq, Fin.zero_eq_one_iff, Nat.succ_ne_self, not_false_eq_true, Fin.one_eq_zero_iff]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    rw [h]
    intro h0
    exact hθ (by linarith)
  obtain ⟨h1, h2⟩ := det_circleCochains_ne_zero polygonFaces_zero _ _ ha' hc' q
  unfold circleRotationCochains
  rw [det_laplacian_add_sumCochains _ _ (twistPolygonMatrix_axisRotation_submatrix θ),
    transpose_mul_sumCochains]
  exact ⟨mul_ne_zero h1 ((det_laplacian_polygonFaces_matrix_ne_zero_iff 0 _).2 hdet q), h2⟩

/-- **The torsion of a flat connection with holonomy.**  Let `A` be the `SU(2)`-connection
`diag (i θ / 2, -i θ / 2) dt` on the circle `ℝ / ℤ`, with `cos θ ≠ 1`, and let the bases of its
cohomology be the class of the constant function `a E₀` in degree zero and the class of the form
`b E₀ dt` in degree one, where `E₀ = suTwoFrame 0` spans the axis of the holonomy and `a` and
`b` are not zero.  Then `(2 - 2 cos θ) |b| / |a|` is a torsion of `A` for the inner product
`-Re tr (X Y)` in these bases: the torsion `|b| / |a|` of the circle with coefficients in the
line of the axis, times the torsion `2 - 2 cos θ = |e ^ (i θ) - 1| ^ 2` of the circle with
coefficients in the plane that the holonomy turns by the angle `θ`. -/
theorem isReidemeisterTorsion_circleRotationConnection {θ : ℝ} (hθ : Real.cos θ ≠ 1) {a b : ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0)
    {h : ∀ q, Module.Basis (Fin (circleBetti 1 q)) ℝ
      ((circleRotationConnection θ).twistedCohomology q)}
    (h0 : ∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 0),
      (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 0) =
          h 0 (0 : Fin 1) ∧
        ∀ x, η.1.1 x 0 = a • suTwoFrame 0)
    (h1 : ∃ η : LinearMap.ker ((circleRotationConnection θ).covariantExtDerivLinear 1),
      (Submodule.Quotient.mk η : (circleRotationConnection θ).twistedCohomology 1) =
          h 1 (0 : Fin 1) ∧
        η.1.1 = circleForm (b • suTwoFrame 0)) :
    IsReidemeisterTorsion (circleRotationConnection θ) (traceForm 2) h
      ((2 - 2 * Real.cos θ) * |b| / |a|) := by
  rw [← value_circleRotationCochains faces_circleTriangulation θ ha hb]
  exact isReidemeisterTorsion_value (specialUnitaryGroup_le_unitaryGroup 2)
    (isCompact_specialUnitaryGroup 2)
    (isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2))
    (isFlat_circle _) (isFrameSystem_circleRotationConnection θ)
    (isHarmonicBasis_circleRotationCochains θ h0 h1)
    (det_circleRotationCochains_ne_zero faces_circleTriangulation hθ ha hb)

end Gauge
