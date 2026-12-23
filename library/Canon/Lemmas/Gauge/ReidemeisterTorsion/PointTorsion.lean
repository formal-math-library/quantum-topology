/-
The torsion of the trivial `SU(2)`-connection on a point.
-/
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Point
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Compact
import Canon.Lemmas.Gauge.ReidemeisterTorsion.Positivity
import Canon.Lemmas.Manifold.DifferentialForm.Constant

/-!
# The torsion of a point

On the one-point manifold the cohomology of degree zero of the trivial `SU(2)`-connection is the
Lie algebra and the other cohomology vanishes.  The torsion in bases `h` of the cohomology is
`(det Γ) ^ (-1 / 2)`, where `Γ` is the Gram matrix, for the form `-Re tr (X Y)`, of the values
of the closed functions that represent the basis `h 0`: the inverse of the volume of the basis.
Every triangulation of the point has one vertex, so this is proved for all of them.
-/

namespace Gauge

open scoped Manifold ContDiff Matrix Matrix.Norms.L2Operator

open IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}

/-- In degree zero no coboundaries are divided out: two closed functions with the same class in
the cohomology are equal. -/
theorem mk_eq_mk_zero_iff (A : Connection I M G)
    (η η' : LinearMap.ker (A.covariantExtDerivLinear 0)) :
    (Submodule.Quotient.mk η : A.twistedCohomology 0) = Submodule.Quotient.mk η' ↔ η = η' := by
  refine ⟨fun h => ?_, fun h => by rw [h]⟩
  have h1 : (fun x => η.1.1 x ![]) = fun x => η'.1.1 x ![] :=
    congrArg (fun c => (A.twistedCohomologyZeroEquiv c).1) h
  refine Subtype.ext (Subtype.ext (funext fun x => ContinuousAlternatingMap.ext fun v => ?_))
  rw [Subsingleton.elim v ![]]
  exact congrFun h1 x

end General

section PointTorsion

/-- The trivial `SU(2)`-connection on the one-point manifold `Fin 0 → ℝ`. -/
noncomputable abbrev pointConnection :
    Connection 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ) :=
  Connection.trivial 𝓘(ℝ, Fin 0 → ℝ) (Fin 0 → ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ)

/-- A connection on the one-point manifold is flat. -/
theorem isFlat_pointConnection : pointConnection.IsFlat := fun x =>
  ContinuousAlternatingMap.eq_zero_of_finrank_lt (E := Fin 0 → ℝ) (by simp)
    (pointConnection.curvature x)

variable {k : ℕ → ℕ} {h : ∀ q, Module.Basis (Fin (k q)) ℝ (pointConnection.twistedCohomology q)}

/-- On the one-point manifold the cohomology vanishes in positive degrees, and its bases there
are empty. -/
theorem isEmpty_fin_pointConnection
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (pointConnection.twistedCohomology q)) {q : ℕ}
    (hq : 0 < q) : IsEmpty (Fin (k q)) := by
  have hsub : Subsingleton (pointConnection.twistedCohomology q) :=
    subsingleton_twistedCohomology_of_forall_eq_zero _ q fun η _ =>
      Manifold.eq_zero_of_finrank_lt (by simpa using hq) η
  exact ⟨fun j => (h q).ne_zero j (Subsingleton.elim _ _)⟩

/-- **The harmonic cocycles on a triangulation of the point.**  For every triangulation of the
point, every system of frames and the harmonic cocycles `Z` of bases `h` of the cohomology, the
Gram matrix `Z₀ᵀ Z₀` of the cocycles of degree zero is the Gram matrix, for `-Re tr (X Y)`, of
the values of the closed functions `η j` that represent the basis `h 0`, and the matrices
`Z₀ Z₀ᵀ` and `Z₀ᵀ Z₀` are invertible. -/
theorem gram_of_isHarmonicBasis_pointConnection
    {η : Fin (k 0) → LinearMap.ker (pointConnection.covariantExtDerivLinear 0)}
    (hη : ∀ j, (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) = h 0 j)
    {r : ℕ} {T : TriangulationB (Fin 0 → ℝ)}
    {e : Finset (Fin T.numVertices) → Fin r → (Fin 0 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}
    {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
    {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ}
    (hFS : IsFrameSystem pointConnection (traceForm 2) T e g)
    (hZ : IsHarmonicBasis pointConnection T e g h Z) :
    (Z 0)ᵀ * Z 0 = Matrix.of (fun i j => traceForm 2 ((η i).1.1 0 0) ((η j).1.1 0 0)) ∧
      (Z 0 * (Z 0)ᵀ).det ≠ 0 ∧ ((Z 0)ᵀ * Z 0).det ≠ 0 := by
  classical
  have hN := numVertices_eq_one T
  have hsubV : Subsingleton (Fin T.numVertices) := by
    rw [hN]
    infer_instance
  obtain ⟨v, hv⟩ := exists_mem_openStar_singleton T (0 : Fin 0 → ℝ)
  have hs : ({v} : Finset (Fin T.numVertices)) ∈ faces T :=
    mem_faces.2 (T.complex.singleton_mem v)
  have hc1 : ({v} : Finset (Fin T.numVertices)).card = 0 + 1 := Finset.card_singleton v
  have huniq : ∀ a : Face (faces T) 0, a = ⟨{v}, hs, hc1⟩ := by
    intro a
    apply Subtype.ext
    obtain ⟨w, hw⟩ := Finset.card_eq_one.1 a.2.2
    rw [hw, Subsingleton.elim w v]
  have hon : ∀ i i', traceForm 2 (e {v} i 0) (e {v} i' 0) = if i = i' then 1 else 0 :=
    (hFS.1 {v} hs).2.2 0 hv
  -- the values of the closed functions, in the frame
  have hXu : ∀ j, (η j).1.1 0 0 = ∑ i, Z 0 (⟨{v}, hs, hc1⟩, i) j • e {v} i 0 := by
    intro j
    obtain ⟨η', h1, h2⟩ := (hZ 0).2 j
    have h3 : η' = η j := (mk_eq_mk_zero_iff _ _ _).1 (h1.trans (hη j).symm)
    have h4 := isDeRhamCocycle_zero_iff.1 h2 {v} hs hc1 0 hv
    rw [h3] at h4
    simp only [dif_pos (show ({v} : Finset (Fin T.numVertices)) ∈ faces T ∧
      ({v} : Finset (Fin T.numVertices)).card = 0 + 1 from ⟨hs, hc1⟩)] at h4
    exact h4
  have hgram : (Z 0)ᵀ * Z 0 =
      Matrix.of (fun i j => traceForm 2 ((η i).1.1 0 0) ((η j).1.1 0 0)) := by
    ext j j'
    rw [Matrix.of_apply, hXu j, hXu j', bilin_sum_smul_sum_smul hon, Matrix.mul_apply,
      Fintype.sum_prod_type, Fintype.sum_eq_single _ (fun a ha => absurd (huniq a) ha)]
    simp only [Matrix.transpose_apply]
  -- the frame in terms of the values of the closed functions
  have hW : ∀ i, ∃ w : Fin (k 0) → ℝ, e {v} i 0 = ∑ j, w j • (η j).1.1 0 0 := by
    intro i
    have hmem : e {v} i 0 ∈
        Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) :=
      ((hFS.mem_parallelSections hs i 0).2 hv).1
    have hpf : (fun _ : Fin 0 → ℝ => e {v} i 0) ∈ pointConnection.parallelFunctions :=
      Connection.const_mem_parallelFunctions _ hmem (fun x w => by
        have : pointConnection x = 0 := rfl
        simp [this])
    obtain ⟨ζ, hζ⟩ := LinearMap.mem_range.1 hpf
    refine ⟨fun j => (h 0).repr (Submodule.Quotient.mk ζ) j, ?_⟩
    have h1 : (Submodule.Quotient.mk ζ : pointConnection.twistedCohomology 0) =
        Submodule.Quotient.mk (∑ j, (h 0).repr (Submodule.Quotient.mk ζ) j • η j) := by
      have h2 : (Submodule.Quotient.mk (∑ j, (h 0).repr (Submodule.Quotient.mk ζ) j • η j) :
          pointConnection.twistedCohomology 0) =
          ∑ j, (h 0).repr (Submodule.Quotient.mk ζ) j •
            (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) :=
        map_sum (Submodule.mkQ _) _ _
      rw [h2]
      simp only [hη]
      exact ((h 0).sum_repr _).symm
    have h3 := (mk_eq_mk_zero_iff _ _ _).1 h1
    have h4 := congrFun hζ 0
    rw [h3, map_sum] at h4
    simp only [map_smul, Finset.sum_apply, Pi.smul_apply] at h4
    rw [← h4]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact congrArg (fun Y => (h 0).repr (Submodule.Quotient.mk ζ) j • Y)
      (congrArg ((η j).1.1 0) (Subsingleton.elim _ _))
  choose W hWu using hW
  -- the values of the closed functions are linearly independent
  have hXind : LinearIndependent ℝ (fun j => (η j).1.1 (0 : Fin 0 → ℝ) 0) := by
    let Ψ : pointConnection.twistedCohomology 0 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      (LinearMap.proj (0 : Fin 0 → ℝ)) ∘ₗ (Submodule.subtype _) ∘ₗ
        pointConnection.twistedCohomologyZeroEquiv.toLinearMap
    have hΨ : Function.Injective Ψ := by
      intro a b hab
      apply pointConnection.twistedCohomologyZeroEquiv.injective
      apply Subtype.ext
      funext x
      rw [Subsingleton.elim x 0]
      exact hab
    have hΨX : Ψ ∘ (h 0) = fun j => (η j).1.1 (0 : Fin 0 → ℝ) 0 := by
      funext j
      rw [Function.comp_apply, ← hη j]
      exact congrArg ((η j).1.1 0) (Subsingleton.elim _ _)
    rw [← hΨX]
    exact (h 0).linearIndependent.map' Ψ (LinearMap.ker_eq_bot.2 hΨ)
  -- the two matrices are inverse to each other
  have h1 : Z 0 * (Matrix.of fun (j : Fin (k 0)) (a : Face (faces T) 0 × Fin r) => W a.2 j) =
      1 := by
    ext ⟨a, i⟩ ⟨a', i'⟩
    have e1 : e {v} i' 0 =
        ∑ l, (∑ j, W i' j * Z 0 (⟨{v}, hs, hc1⟩, l) j) • e {v} l 0 := by
      rw [hWu i']
      simp only [hXu, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have e2 := bilin_sum_smul hon (fun l => ∑ j, W i' j * Z 0 (⟨{v}, hs, hc1⟩, l) j) i
    rw [← e1, hon] at e2
    rw [Matrix.mul_apply, Matrix.one_apply, huniq a, huniq a']
    simp only [Matrix.of_apply]
    have e3 : ∑ j, Z 0 (⟨{v}, hs, hc1⟩, i) j * W i' j = if i = i' then 1 else 0 := by
      rw [e2]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [e3]
    by_cases hii : i = i'
    · rw [if_pos hii, if_pos (by rw [hii])]
    · rw [if_neg hii, if_neg (fun hp => hii (Prod.ext_iff.1 hp).2)]
  have h2 : (Matrix.of fun (j : Fin (k 0)) (a : Face (faces T) 0 × Fin r) => W a.2 j) * Z 0 =
      1 := by
    ext j j'
    have e1 : (η j').1.1 (0 : Fin 0 → ℝ) 0 =
        ∑ l, (∑ i, Z 0 (⟨{v}, hs, hc1⟩, i) j' * W i l) • (η l).1.1 (0 : Fin 0 → ℝ) 0 := by
      conv_lhs => rw [hXu j']
      simp only [hWu, Finset.smul_sum, smul_smul, Finset.sum_smul]
      rw [Finset.sum_comm]
    have e2 : ∑ l, ((∑ i, Z 0 (⟨{v}, hs, hc1⟩, i) j' * W i l) - if l = j' then 1 else 0) •
        (η l).1.1 (0 : Fin 0 → ℝ) 0 = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← e1, ite_smul, one_smul, zero_smul,
        Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have e3 := Fintype.linearIndependent_iff.1 hXind _ e2 j
    rw [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type,
      Fintype.sum_eq_single _ (fun a ha => absurd (huniq a) ha)]
    simp only [Matrix.of_apply]
    rw [← sub_eq_zero.1 e3]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  exact ⟨hgram, det_ne_zero_of_mul_eq_one h1 h2⟩

/-- The matrices of cocycles on the one-vertex triangulation of the point with the given
coordinates in degree zero; there are no cocycles in the other degrees. -/
def pointCocycles (c : Fin (k 0) → Fin 3 → ℝ) :
    ∀ q, Matrix (Face (faces pointTriangulation) q × Fin 3) (Fin (k q)) ℝ
  | 0 => fun a j => c j a.2
  | _ + 1 => 0

/-- On the one-vertex triangulation of the point with the constant frame `suTwoFrame`, the
harmonic cocycles of bases of the cohomology are the coordinates, in the frame, of the values of
the closed functions that represent the basis of degree zero. -/
theorem isHarmonicBasis_pointCocycles
    {η : Fin (k 0) → LinearMap.ker (pointConnection.covariantExtDerivLinear 0)}
    (hη : ∀ j, (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) = h 0 j)
    {c : Fin (k 0) → Fin 3 → ℝ} (hc : ∀ j, (η j).1.1 0 0 = ∑ i, c j i • suTwoFrame i) :
    IsHarmonicBasis pointConnection pointTriangulation (fun _ i _ => suTwoFrame i)
      (fun _ _ => 1) h (pointCocycles c) := by
  have hN : pointTriangulation.numVertices ≤ 1 := (numVertices_eq_one _).le
  intro q
  refine ⟨fun p => ⟨?_, ?_⟩, fun j => ?_⟩
  · rw [coboundary_eq_zero_of_le_one hN, Matrix.zero_mul]
  · rw [coboundary_eq_zero_of_le_one hN, Matrix.transpose_zero, Matrix.zero_mul]
  · cases q with
    | zero =>
      refine ⟨η j, hη j, isDeRhamCocycle_zero_iff.2 fun s hs hcard x _ => ?_⟩
      simp only [dif_pos (show s ∈ faces pointTriangulation ∧ s.card = 0 + 1 from ⟨hs, hcard⟩)]
      rw [Subsingleton.elim x 0]
      exact hc j
    | succ q => exact (isEmpty_fin_pointConnection h (Nat.succ_pos q)).elim j

/-- **The torsion of a point.**  On the one-point manifold, let `h` be bases of the cohomology
of the trivial `SU(2)`-connection and let the closed functions `η j` represent the basis `h 0` of
the cohomology of degree zero.  Then the connection has a torsion in the bases `h` for the
inner product `-Re tr (X Y)`, and only one: `(det Γ) ^ (-1 / 2)` for the Gram matrix `Γ` of the
values of the `η j` for this form, the inverse of the volume of the basis `h 0`.  It is the same
on every
triangulation of the point, with every system of frames. -/
theorem isReidemeisterTorsion_pointConnection_iff
    (h : ∀ q, Module.Basis (Fin (k q)) ℝ (pointConnection.twistedCohomology q))
    (η : Fin (k 0) → LinearMap.ker (pointConnection.covariantExtDerivLinear 0))
    (hη : ∀ j, (Submodule.Quotient.mk (η j) : pointConnection.twistedCohomology 0) = h 0 j)
    (t : ℝ) :
    IsReidemeisterTorsion pointConnection (traceForm 2) h t ↔
      t = (Matrix.of fun i j => traceForm 2 ((η i).1.1 0 0) ((η j).1.1 0 0)).det ^
        (-(1 / 2) : ℝ) := by
  have hcoord : ∀ j, ∃ c : Fin 3 → ℝ, (η j).1.1 0 0 = ∑ i, c i • suTwoFrame i := fun j => by
    obtain ⟨h1, h2⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra ((η j).1.2.2 0 0)
    exact exists_coordinates_suTwoFrame h1 h2
  choose c hc using hcoord
  have hFS₀ := isFrameSystem_pointTriangulation
  have hZ₀ := isHarmonicBasis_pointCocycles hη hc
  have hval : ∀ {r : ℕ} {T : TriangulationB (Fin 0 → ℝ)}
      {e : Finset (Fin T.numVertices) → Fin r → (Fin 0 → ℝ) → Matrix (Fin 2) (Fin 2) ℂ}
      {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin r) (Fin r) ℝ}
      {Z : ∀ q, Matrix (Face (faces T) q × Fin r) (Fin (k q)) ℝ},
      IsFrameSystem pointConnection (traceForm 2) T e g →
      IsHarmonicBasis pointConnection T e g h Z →
      (∀ q, (laplacian (faces T) g q + Z q * (Z q)ᵀ).det ≠ 0 ∧ ((Z q)ᵀ * Z q).det ≠ 0) ∧
        value (faces T) g Z =
          (Matrix.of fun i j => traceForm 2 ((η i).1.1 0 0) ((η j).1.1 0 0)).det ^
            (-(1 / 2) : ℝ) := by
    intro r T e g Z hFS hZ
    have hN := numVertices_eq_one T
    obtain ⟨hg, hd1, hd2⟩ := gram_of_isHarmonicBasis_pointConnection hη hFS hZ
    refine ⟨fun q => ?_, ?_⟩
    · rcases Nat.eq_zero_or_pos q with rfl | hq
      · rw [laplacian_eq_zero_of_le_one hN.le, zero_add]
        exact ⟨hd1, hd2⟩
      · have := isEmpty_face_of_le (faces T) (show T.numVertices ≤ q by omega)
        have := isEmpty_fin_pointConnection h hq
        refine ⟨?_, ?_⟩
        · rw [Matrix.det_isEmpty]
          exact one_ne_zero
        · rw [Matrix.det_isEmpty]
          exact one_ne_zero
    · rw [value_of_isEmpty_face (by omega) (faces T) g Z
        (fun q hq => isEmpty_face_of_le (faces T) (by omega))
        (fun q hq => isEmpty_fin_pointConnection h hq), hg]
  constructor
  · rintro ⟨-, -, -, -, r, T, e, g, Z, hFS, hZ, -, rfl⟩
    exact (hval hFS hZ).2
  · rintro rfl
    rw [← (hval hFS₀ hZ₀).2]
    exact isReidemeisterTorsion_value (specialUnitaryGroup_le_unitaryGroup 2)
      (isCompact_specialUnitaryGroup 2)
      (isInvariantInnerProduct_traceForm (specialUnitaryGroup_le_unitaryGroup 2))
      isFlat_pointConnection hFS₀ hZ₀ (hval hFS₀ hZ₀).1

/-- The Gram determinant, for the form `-Re tr (X Y)`, of multiples `c j • u j` of an orthonormal
family is the square of the product of the `c j`. -/
theorem det_traceForm_smul_of_orthonormal {n m : ℕ} {u : Fin m → Matrix (Fin n) (Fin n) ℂ}
    (hu : ∀ i j, traceForm n (u i) (u j) = if i = j then 1 else 0) (c : Fin m → ℝ) :
    (Matrix.of fun i j => traceForm n (c i • u i) (c j • u j)).det = (∏ j, c j) ^ 2 := by
  have h1 : (Matrix.of fun i j => traceForm n (c i • u i) (c j • u j)) =
      Matrix.diagonal fun i => c i ^ 2 := by
    ext i j
    rw [Matrix.of_apply]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hu, Matrix.diagonal_apply]
    by_cases hij : i = j
    · rw [if_pos hij, if_pos hij, hij]
      ring
    · rw [if_neg hij, if_neg hij]
      ring
  rw [h1, Matrix.det_diagonal, Finset.prod_pow]

/-- The value at the point of the closed function of a class of degree zero, as a linear map on
the cohomology of degree zero. -/
noncomputable def pointEval :
    pointConnection.twistedCohomology 0 →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (LinearMap.proj (0 : Fin 0 → ℝ)) ∘ₗ (Submodule.subtype _) ∘ₗ
    pointConnection.twistedCohomologyZeroEquiv.toLinearMap

/-- The value at the point of the class of a closed function. -/
theorem pointEval_mk (η : LinearMap.ker (pointConnection.covariantExtDerivLinear 0)) :
    pointEval (Submodule.Quotient.mk η) = η.1.1 0 0 :=
  congrArg (η.1.1 0) (Subsingleton.elim _ _)

/-- A class of degree zero is determined by the value of its closed function. -/
theorem pointEval_injective : Function.Injective pointEval := by
  intro a b hab
  apply pointConnection.twistedCohomologyZeroEquiv.injective
  apply Subtype.ext
  funext x
  rw [Subsingleton.elim x 0]
  exact hab

/-- Every element of the Lie algebra of `SU(2)` is the value of a closed function on the
point. -/
theorem exists_pointEval_mk_eq {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ))) :
    ∃ η : LinearMap.ker (pointConnection.covariantExtDerivLinear 0), η.1.1 0 0 = Y := by
  have hpf : (fun _ : Fin 0 → ℝ => Y) ∈ pointConnection.parallelFunctions :=
    Connection.const_mem_parallelFunctions _ hY (fun x w => by
      have : pointConnection x = 0 := rfl
      simp [this])
  obtain ⟨ζ, hζ⟩ := LinearMap.mem_range.1 hpf
  exact ⟨ζ, (congrArg (ζ.1.1 0) (Subsingleton.elim _ _)).trans (congrFun hζ 0)⟩

/-- Bases of the cohomology of the point: a basis of three classes in degree zero and the empty
bases in the other degrees, where the cohomology vanishes. -/
noncomputable def pointBasisOf
    (b : Module.Basis (Fin 3) ℝ (pointConnection.twistedCohomology 0)) :
    ∀ q, Module.Basis (Fin (if q = 0 then 3 else 0)) ℝ (pointConnection.twistedCohomology q)
  | 0 => b
  | q + 1 =>
    @Module.Basis.empty _ _ _ _ _ _
      (subsingleton_twistedCohomology_of_forall_eq_zero _ (q + 1) fun η _ =>
        Manifold.eq_zero_of_finrank_lt (by simp) η) Fin.isEmpty

/-- **A basis of the cohomology of the point and its torsion.**  For non-zero real numbers
`a 0`, `a 1`, `a 2` the classes of the constant functions `a j • suTwoFrame j` are a basis of the
cohomology of degree zero of the trivial `SU(2)`-connection on the point, and in this basis the
torsion for `-Re tr (X Y)` is `1 / |a 0 * a 1 * a 2|`: it is `1` for the orthonormal basis, and
it is divided by
`|c|` when a vector of the basis is multiplied by `c`. -/
theorem exists_isReidemeisterTorsion_pointConnection (a : Fin 3 → ℝ) (ha : ∀ j, a j ≠ 0) :
    ∃ h : ∀ q, Module.Basis (Fin (if q = 0 then 3 else 0)) ℝ
        (pointConnection.twistedCohomology q),
      (∀ j : Fin 3, ∃ η : LinearMap.ker (pointConnection.covariantExtDerivLinear 0),
        (Submodule.Quotient.mk η : pointConnection.twistedCohomology 0) = h 0 j ∧
          η.1.1 0 0 = a j • suTwoFrame j) ∧
      IsReidemeisterTorsion pointConnection (traceForm 2) h |a 0 * a 1 * a 2|⁻¹ := by
  have hmem : ∀ j, a j • suTwoFrame j ∈
      Submodule.span ℝ (lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ)) := fun j =>
    Submodule.smul_mem _ _ (Submodule.subset_span (suTwoFrame_mem_lieAlgebra j))
  choose ζ hζ using fun j => exists_pointEval_mk_eq (hmem j)
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → pointConnection.twistedCohomology 0,
      ∀ j, v j = Submodule.Quotient.mk (ζ j) := ⟨fun j => Submodule.Quotient.mk (ζ j), fun _ => rfl⟩
  have hev : ∀ j, pointEval (v j) = a j • suTwoFrame j := fun j => by
    rw [hv, pointEval_mk, hζ]
  -- the classes are a basis
  have hli : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp pointEval ?_
    have h1 : pointEval ∘ v = (fun j => Units.mk0 (a j) (ha j)) • suTwoFrame :=
      funext fun j => hev j
    rw [h1]
    exact linearIndependent_suTwoFrame.units_smul _
  have hsp : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro c _
    obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    obtain ⟨h1, h2⟩ := conjTranspose_eq_neg_of_mem_span_lieAlgebra (θ.1.2.2 0 0)
    obtain ⟨b, hb⟩ := exists_coordinates_suTwoFrame h1 h2
    have h3 : (Submodule.Quotient.mk θ : pointConnection.twistedCohomology 0) =
        ∑ j, (b j / a j) • v j := by
      apply pointEval_injective
      rw [pointEval_mk, hb, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_smul, hev, smul_smul, div_mul_cancel₀ _ (ha j)]
    rw [h3]
    exact Submodule.sum_mem _ fun j _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  have hη : ∀ j : Fin 3, (Submodule.Quotient.mk (ζ j) : pointConnection.twistedCohomology 0) =
      pointBasisOf (Module.Basis.mk hli hsp) 0 j := fun j =>
    ((Module.Basis.mk_apply hli hsp j).trans (hv j)).symm
  refine ⟨pointBasisOf (Module.Basis.mk hli hsp), fun j => ⟨ζ j, hη j, hζ j⟩, ?_⟩
  refine (isReidemeisterTorsion_pointConnection_iff (k := fun q => if q = 0 then 3 else 0)
    (pointBasisOf (Module.Basis.mk hli hsp)) ζ hη _).2 ?_
  have hdet := det_traceForm_smul_of_orthonormal (m := if (0 : ℕ) = 0 then 3 else 0)
    (u := suTwoFrame) (traceForm_eq_ite_of_neg_trace_eq suTwoFrame_orthonormal) a
  have hprod : ∏ j : Fin (if (0 : ℕ) = 0 then 3 else 0), a j = a 0 * a 1 * a 2 :=
    Fin.prod_univ_three a
  have hgram : (Matrix.of fun i j : Fin (if (0 : ℕ) = 0 then 3 else 0) =>
      traceForm 2 ((ζ i).1.1 0 0) ((ζ j).1.1 0 0)) =
      Matrix.of fun i j : Fin (if (0 : ℕ) = 0 then 3 else 0) =>
        traceForm 2 (a i • suTwoFrame i) (a j • suTwoFrame j) := by
    ext i j
    rw [Matrix.of_apply, Matrix.of_apply, hζ, hζ]
  rw [hgram, hdet, hprod, Real.rpow_neg (sq_nonneg _), ← Real.sqrt_eq_rpow,
    Real.sqrt_sq_eq_abs]

end PointTorsion

end Gauge
