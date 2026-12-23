/-
The collar `(ℝ² / ℤ²) × [0, ∞)` of a torus, its sheared coordinates and constant connections on it.
-/
import Canon.Lemmas.Gauge.KirkKlassen.CollarModel
import Canon.Lemmas.Gauge.PlaneConnection
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The flat model of a collar of a torus

* `Gauge.CollarModel.shiftCollar f`: the coordinates `(x, y, r) ↦ ([x + f r, y], r)` of
  `(ℝ² / ℤ²) × [0, ∞)`, which for smooth `f` embed `T² × [0, 1]` with the face `r = 0` on the
  boundary and the part `r < 1` open.
* `Gauge.CollarModel.flatConnection a b`: the connection `2πi (a dx + b dy) diag (1, -1)`.
-/

open scoped Manifold ContDiff Matrix.Norms.L2Operator

open Set Manifold

noncomputable section

namespace Gauge.CollarModel

set_option maxSynthPendingDepth 3

/-- The part `r < 1` of the coordinate `r` fills an open set of the half-line. -/
theorem halfPoint_image_lt_one :
    halfPoint '' {r : Icc (0 : ℝ) 1 | (r : ℝ) < 1} =
      {z : EuclideanHalfSpace 1 | ((𝓡∂ 1) z) 0 < 1} := by
  ext z
  constructor
  · rintro ⟨r, hr, rfl⟩
    show ((𝓡∂ 1) (halfPoint r)) 0 < 1
    rw [halfPoint_val]
    simpa using hr
  · intro hz
    have h0 : 0 ≤ ((𝓡∂ 1) z) 0 := z.2
    refine ⟨⟨_, h0, le_of_lt hz⟩, hz, (𝓡∂ 1).injective ?_⟩
    rw [halfPoint_val]
    ext i
    fin_cases i
    simp

/-- The plane read in `ℝ²`. -/
def toEuclidean : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) +
    (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))

/-- The two coordinates of a point of the plane. -/
theorem toEuclidean_apply (v : ℝ × ℝ) : toEuclidean v 0 = v.1 ∧ toEuclidean v 1 = v.2 := by
  simp [toEuclidean]

/-- The model with corners of `(ℝ² / ℤ²) × [0, ∞)`. -/
abbrev flatModel := (𝓡 2).prod (𝓡∂ 1)

/-- The coordinates `(x, y, r) ↦ ([x + f r, y], r)`. -/
def shiftCollar (f : ℝ → ℝ) (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    FlatTorus 2 × EuclideanHalfSpace 1 :=
  (FlatTorus.proj (toEuclidean (p.1.1 + f p.2, p.1.2)), halfPoint p.2)

/-- The shifted coordinates are smooth, with the evident differential. -/
theorem hasMFDerivAt_shiftCollar {f : ℝ → ℝ} {f' : ℝ} (p : (ℝ × ℝ) × Icc (0 : ℝ) 1)
    (hf : HasDerivAt f f' p.2) :
    ∃ φ : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ, (∃ e, φ e = 1) ∧
      ∀ v : (ℝ × ℝ) × EuclideanSpace ℝ (Fin 1),
        mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) flatModel (shiftCollar f) p v =
          (toEuclidean (v.1.1 + f' * φ v.2, v.1.2), mfderiv (𝓡∂ 1) (𝓡∂ 1) halfPoint p.2 v.2) := by
  obtain ⟨φ, he, hd⟩ := hasMFDerivAt_collarVal p
  refine ⟨φ, he, ?_⟩
  have hg : HasFDerivAt (fun q : (ℝ × ℝ) × ℝ => toEuclidean (q.1.1 + f q.2, q.1.2))
      (toEuclidean.comp
        ((((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)) +
          f' • ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ).prod
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ))))
      (p.1, (p.2 : ℝ)) := by
    refine toEuclidean.hasFDerivAt.comp _ (HasFDerivAt.prodMk ?_
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt)
    exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
      (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).hasFDerivAt).add
        (hf.comp_hasFDerivAt (p.1, (p.2 : ℝ)) hasFDerivAt_snd)
  have hp := ((FlatTorus.contMDiff_proj (d := 2) ∞).mdifferentiableAt (by simp)
    (x := toEuclidean (p.1.1 + f p.2, p.1.2))).hasMFDerivAt
  rw [FlatTorus.mfderiv_proj] at hp
  have h1 := (hp.comp (p.1, (p.2 : ℝ)) hg.hasMFDerivAt).comp p hd
  have h2 := ((contMDiff_halfPoint p.2).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hasMFDerivAt_snd p : HasMFDerivAt ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) (𝓡∂ 1)
      (Prod.snd : (ℝ × ℝ) × Icc (0 : ℝ) 1 → Icc (0 : ℝ) 1) p _)
  intro v
  rw [show mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) flatModel (shiftCollar f) p = _ from
    (h1.prodMk h2).mfderiv]
  rfl

/-- The shifted coordinates are smooth. -/
theorem contMDiff_shiftCollar {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) flatModel ∞ (shiftCollar f) := by
  have hs : ContMDiff ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞
      fun p : (ℝ × ℝ) × Icc (0 : ℝ) 1 => toEuclidean (p.1.1 + f p.2, p.1.2) :=
    toEuclidean.contMDiff.comp
      ((((ContinuousLinearMap.fst ℝ ℝ ℝ).contMDiff.comp contMDiff_fst).add
        (hf.contMDiff.comp (contMDiff_subtypeVal_Icc.comp contMDiff_snd))).prodMk_space
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).contMDiff.comp contMDiff_fst))
  exact ((FlatTorus.contMDiff_proj ∞).comp hs).prodMk (contMDiff_halfPoint.comp contMDiff_snd)

/-- The shifted coordinates have injective differential. -/
theorem injective_mfderiv_shiftCollar {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (p : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    Function.Injective (mfderiv ((𝓘(ℝ, ℝ × ℝ)).prod (𝓡∂ 1)) flatModel (shiftCollar f) p) := by
  obtain ⟨φ, -, hd⟩ := hasMFDerivAt_shiftCollar p ((hf.differentiable (by simp)) _).hasDerivAt
  rintro ⟨v, w⟩ ⟨v', w'⟩ h
  replace h := (hd _).symm.trans (h.trans (hd _))
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  obtain rfl : w = w' := injective_mfderiv_halfPoint _ h2
  have e0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) h1
  have e1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) h1
  rw [(toEuclidean_apply _).1, (toEuclidean_apply _).1] at e0
  rw [(toEuclidean_apply _).2, (toEuclidean_apply _).2] at e1
  exact Prod.ext (Prod.ext (add_right_cancel e0) e1) rfl

/-- Two triples give one point exactly when they differ by integers in `x` and `y`. -/
theorem shiftCollar_eq_iff (f : ℝ → ℝ) (p q : (ℝ × ℝ) × Icc (0 : ℝ) 1) :
    shiftCollar f p = shiftCollar f q ↔
      p.2 = q.2 ∧ (∃ k : ℤ, p.1.1 - q.1.1 = k) ∧ ∃ k : ℤ, p.1.2 - q.1.2 = k := by
  simp only [shiftCollar, Prod.mk.injEq, FlatTorus.proj_eq_proj_iff, Fin.forall_fin_two,
    toEuclidean_apply, halfPoint_eq_iff]
  constructor
  · rintro ⟨⟨⟨k, hk⟩, ⟨l, hl⟩⟩, hr⟩
    rw [hr] at hk
    exact ⟨hr, ⟨-k, by push_cast; linarith⟩, ⟨-l, by push_cast; linarith⟩⟩
  · rintro ⟨hr, ⟨k, hk⟩, ⟨l, hl⟩⟩
    rw [hr]
    exact ⟨⟨⟨-k, by push_cast; linarith⟩, ⟨-l, by push_cast; linarith⟩⟩, rfl⟩

/-- The face `r = 0` lies in the boundary. -/
theorem shiftCollar_face_subset (f : ℝ → ℝ) :
    shiftCollar f '' {p | (p.2 : ℝ) = 0} ⊆
      flatModel.boundary (FlatTorus 2 × EuclideanHalfSpace 1) := by
  rintro _ ⟨p, hp, rfl⟩
  rw [ModelWithCorners.boundary_of_boundaryless_left, boundary_halfLine]
  exact ⟨mem_univ _, p.2, hp, rfl⟩

/-- The part `r < 1` is open. -/
theorem isOpen_shiftCollar (f : ℝ → ℝ) : IsOpen (shiftCollar f '' {p | (p.2 : ℝ) < 1}) := by
  have e : shiftCollar f '' {p | (p.2 : ℝ) < 1} =
      Prod.snd ⁻¹' (halfPoint '' {r : Icc (0 : ℝ) 1 | (r : ℝ) < 1}) := by
    ext ⟨q, z⟩
    constructor
    · rintro ⟨p, hp, hpe⟩
      exact ⟨p.2, hp, congrArg Prod.snd hpe⟩
    · rintro ⟨r, hr, hrz⟩
      refine ⟨((FlatTorus.lift q 0 - f r, FlatTorus.lift q 1), r), hr, Prod.ext ?_ hrz⟩
      refine Eq.trans (congrArg FlatTorus.proj ?_) (FlatTorus.proj_lift q)
      ext i
      fin_cases i <;> simp [toEuclidean_apply]
  rw [e, halfPoint_image_lt_one]
  exact (isOpen_lt ((PiLp.continuous_apply 2 _ 0).comp (𝓡∂ 1).continuous)
    continuous_const).preimage continuous_snd

/-- The generator `2πi (a dx + b dy) H` on `ℝ²`. -/
def flatLinear (a b : ℂ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
  (planeForm a b).comp ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).prod
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))

/-- Its values lie in the Lie algebra of `SL(2, ℂ)`. -/
theorem flatLinear_mem (a b : ℂ) (v : EuclideanSpace ℝ (Fin 2)) :
    flatLinear a b v ∈
      lieAlgebra (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) :=
  (Gauge.CollarModel.planeConnection a b).mem_lieAlgebra' ((0 : ℝ), (0 : ℝ)) fun _ => (v 0, v 1)

/-- The constant connection of the torus `ℝ² / ℤ²`. -/
def torusConnection (a b : ℂ) : Connection (𝓡 2) (FlatTorus 2)
    (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) :=
  Connection.ofPeriodic (fun _ => flatLinear a b) contDiff_const (fun _ _ _ => rfl)
    (fun _ => flatLinear_mem a b)

/-- The connection `2πi (a dx + b dy) H` on `(ℝ² / ℤ²) × [0, ∞)`. -/
def flatConnection (a b : ℂ) : Connection flatModel (FlatTorus 2 × EuclideanHalfSpace 1)
    (MonoidHom.mker (Matrix.detMonoidHom : Matrix (Fin 2) (Fin 2) ℂ →* ℂ)) where
  toFun := Manifold.pullback flatModel (𝓡 2)
    (Prod.fst : FlatTorus 2 × EuclideanHalfSpace 1 → FlatTorus 2) (torusConnection a b).toFun
  smooth' := Manifold.IsSmoothForm.pullback (η := (torusConnection a b).toFun)
    (torusConnection a b).smooth' contMDiff_fst
  mem_lieAlgebra' z v := (torusConnection a b).mem_lieAlgebra' z.1
    fun i => mfderiv flatModel (𝓡 2) (Prod.fst : FlatTorus 2 × EuclideanHalfSpace 1 → _) z (v i)

/-- The value of the connection on a tangent vector. -/
theorem flatConnection_apply (a b : ℂ) (z : FlatTorus 2 × EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 1)) :
    flatConnection a b z ![v] =
      (2 * Real.pi * Complex.I * (a * v.1 0 + b * v.1 1)) • Matrix.diagonal ![(1 : ℂ), -1] := by
  change flatLinear a b (mfderiv flatModel (𝓡 2)
    (Prod.fst : FlatTorus 2 × EuclideanHalfSpace 1 → _) z v) = _
  rw [show mfderiv flatModel (𝓡 2) (Prod.fst : FlatTorus 2 × EuclideanHalfSpace 1 → _) z = _ from
    (hasMFDerivAt_fst z).mfderiv]
  exact Gauge.CollarModel.planeConnection_apply a b ((0 : ℝ), (0 : ℝ)) (v.1 0, v.1 1)

end Gauge.CollarModel

end
