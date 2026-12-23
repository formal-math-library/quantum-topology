/-
The monodromy of the half twist of two points.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Fibres
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.Monodromy
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.DehnTwist.Slice
import Canon.Lemmas.Topology.SphereDegree

/-!
# The monodromy of the half twist

Transport along the fibres over two turning opposite points multiplies a Hermitian matrix by the
phase, so half a turn carries the sphere of Hermitian matrices to itself by the antipode.  A
Hamiltonian isotopy undoing it would give a homotopy of the antipode of the two-sphere with the
identity, so the identity is no monodromy.

## Main results

* `KhovanovStudies.SymplecticKhovanov.exists_isMonodromy_halfTwist`.
* `KhovanovStudies.SymplecticKhovanov.exists_flow_image_eq_of_isMonodromy`.
* `KhovanovStudies.SymplecticKhovanov.not_isMonodromy_halfTwist_id`.
-/

open Set Metric EmbeddedKahler SymplecticKhovanov SeidelSmith.Transport
open scoped InnerProductSpace ComplexConjugate ContDiff

noncomputable section

namespace KhovanovStudies.SymplecticKhovanov

/-- Lines of parallel transport in a tame family that start at one point agree. -/
theorem eqOn_of_isTransportLine {B E W : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [FiniteDimensional ℝ B] [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [FiniteDimensional ℂ W] {G : B × E → W} {O : Set B}
    (h : IsTameFamily G O) {β : ℝ → B} (hβ : ContDiff ℝ ∞ β) {a b σ : ℝ}
    (hO : ∀ s ∈ Icc a b, β s ∈ O) {u u' : ℝ → E}
    (hu : IsTransportLine (fun s => level G (β s)) σ u (Icc a b))
    (hu' : IsTransportLine (fun s => level G (β s)) σ u' (Icc a b)) (h0 : u a = u' a) :
    EqOn u u' (Icc a b) := fun s hs => by
  obtain ⟨φ, hφ⟩ := h.exists_isEvolution (isCompact_Icc.image hβ.continuous) (image_subset_iff.2 hO)
    (b := fun p : ℝ × ℝ => β p.2) (hβ.comp contDiff_snd) (σ := fun _ => σ) contDiff_const
    (S := univ) ordConnected_Icc fun _ _ s hs => mem_image_of_mem β hs
  rw [hφ.unique 0 trivial a b subset_rfl u ((h.isTransportLine_iff hO).1 hu) s hs,
    hφ.unique 0 trivial a b subset_rfl u' ((h.isTransportLine_iff hO).1 hu') s hs, h0]

variable {w σ : ℝ} {y : Slice 1}

/-- A Hermitian matrix that is multiplied by the phase is a line of parallel transport. -/
theorem isTransportLine_turn (hy : y ∈ realSphere (E := Slice 1) adjointMap 2) (I : Set ℝ) :
    IsTransportLine (fun s => fibre 1 (turn w s)) σ
      (fun s => Complex.exp ((w * s : ℝ) * Complex.I) • y) I :=
  isConjugation_adjointMap.isTransportLine_smul hy
    (fun s _ =>
      (((hasDerivAt_id s).const_mul w).ofReal_comp.mul_const Complex.I).cexp.hasDerivWithinAt)
    (fun _ _ => Complex.exp_ne_zero _) two_ne_zero
    (fun s _ => (fibre_turn w s).trans (by rw [mul_comm]; simp)) σ

/-- Transport along turning points multiplies a Hermitian matrix by the phase. -/
theorem eq_smul_of_isTransportLine_turn {u : ℝ → Slice 1}
    (hu : IsTransportLine (fun s => fibre 1 (turn w s)) σ u (Icc 0 1))
    (h0 : u 0 ∈ realSphere (E := Slice 1) adjointMap 2) :
    u 1 = Complex.exp (w * Complex.I) • u 0 := by
  have h1 := isTransportLine_turn (w := w) (σ := σ) h0 (Icc 0 1)
  simp only [← level_fibreEquation (le_refl 1)] at hu h1
  simpa using eqOn_of_isTransportLine (isTameFamily_fibreEquation le_rfl) (contDiff_turn w)
    (fun s _ => injective_turn w s) hu h1 (by simp) (right_mem_Icc.2 zero_le_one)

theorem fibre_turn_zero (w : ℝ) :
    fibre 1 (turn w 0) = quadric (E := Slice 1) adjointMap ((2 : ℝ) : ℂ) := by
  rw [fibre_turn, mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_pow, mul_one]
  norm_num

/-- Every rescaled transport along half a turn, whatever its level and rescaling, carries a
Hermitian matrix of the fibre to its negative. -/
theorem transport_halfTwist_eq_neg {c : ℝ} {U : Slice 1 → ℝ → Slice 1}
    (hw : Complex.exp (w * Complex.I) = -1)
    (hU : IsRescaledTransport (fun s => fibre 1 (turn w s)) c σ U)
    (hy : y ∈ realSphere (E := Slice 1) adjointMap 2) (hc : ‖y‖ ^ 2 / 4 ≤ c) :
    U y (1 + σ) = -y := by
  have hσ := hU.rescaling_pos
  have hy0 : y ∈ fibre 1 (turn w 0) := (fibre_turn_zero w).ge hy.2
  have h0 := hU.start y hy0 hc
  have h1 : U y 1 = -y := by
    rw [eq_smul_of_isTransportLine_turn (hU.isTransportLine y hy0 hc) (h0.symm ▸ hy), h0, hw,
      neg_one_smul]
  have hy' : -y ∈ realSphere (E := Slice 1) adjointMap 2 := by
    refine ⟨by rw [map_neg, hy.1], ?_⟩
    rw [← hy.2, quad, quad, map_neg, inner_neg_neg]
  have hF : fibre 1 (turn w 1) = quadric (E := Slice 1) adjointMap ((2 : ℝ) : ℂ) := by
    rw [fibre_turn, mul_one, hw]
    norm_num
  have h2 := isTransportLine_of_isLiouvilleLine (hU.isLiouvilleLine y hy0 hc)
  have h3 := isTransportLine_of_isLiouvilleLine (hF ▸ isConjugation_adjointMap.isLiouvilleLine_const
    hy' two_ne_zero (Icc 1 (1 + σ)))
  simp only [← level_fibreEquation (le_refl 1)] at h2 h3
  exact eqOn_of_isTransportLine (isTameFamily_fibreEquation le_rfl) contDiff_const
    (fun _ _ => injective_turn w 1) h2 h3 h1 (right_mem_Icc.2 (by linarith))

/-- The half twist has a monodromy that is the antipode of the sphere of Hermitian matrices. -/
theorem exists_isMonodromy_halfTwist (hw : Complex.exp (w * Complex.I) = -1) :
    ∃ Φ, IsMonodromy (fun s => fibre 1 (turn w s)) Φ ∧
      ∀ y ∈ realSphere (E := Slice 1) adjointMap 2, Φ y = -y := by
  have hF : fibre 1 (turn w 1) = fibre 1 (turn w 0) := by
    rw [fibre_turn, fibre_turn, mul_one, hw]
    simp
  simp only [← level_fibreEquation (le_refl 1)] at hF ⊢
  obtain ⟨Φ, hΦ, hl⟩ := (isTameFamily_fibreEquation le_rfl).exists_isMonodromy (contDiff_turn w)
    (fun s _ => injective_turn w s) hF
  refine ⟨Φ, hΦ, fun y hy => ?_⟩
  obtain ⟨u, hu, rfl, h1⟩ := hl y ((level_fibreEquation le_rfl _).ge ((fibre_turn_zero w).ge hy.2))
  simp only [level_fibreEquation (le_refl 1)] at hu
  rw [← h1, eq_smul_of_isTransportLine_turn hu hy, hw, neg_one_smul]

/-- The image of the sphere of the arc under a monodromy of the half twist is well defined up to
Hamiltonian isotopy: it is the time one image of the sphere under some Hamiltonian flow. -/
theorem exists_flow_image_eq_of_isMonodromy (hw : Complex.exp (w * Complex.I) = -1)
    {Φ : Slice 1 → Slice 1} (h : IsMonodromy (fun s => fibre 1 (turn w s)) Φ) :
    ∃ H Ψ, IsHamiltonianFlow (fibre 1 (turn w 0)) H Ψ ∧
      ∀ y ∈ realSphere (E := Slice 1) adjointMap 2, Ψ 1 (-y) = Φ y := by
  obtain ⟨c, σ, U, H, Ψ, hc, hU, hΨ, h⟩ := h.2.2 2
  refine ⟨H, Ψ, hΨ, fun y hy => ?_⟩
  have hn := IsConjugation.norm_sq_of_mem_realSphere hy
  rw [← transport_halfTwist_eq_neg hw hU hy (by linarith)]
  exact h y ⟨(fibre_turn_zero w).ge hy.2, mem_closedBall_zero_iff.2 (by nlinarith [norm_nonneg y])⟩

/-- The fixed points of the conjugate transpose are the Hermitian matrices. -/
theorem adjointMap_eq_self_iff (y : Slice 1) :
    adjointMap y = y ↔ (y.1 (0, 0, 0)).im = 0 ∧ y.1 (0, 1, 0) = conj (y.1 (0, 0, 1)) := by
  rw [← Complex.conj_eq_iff_im]
  refine ⟨fun h => ⟨congrArg (fun z : Slice 1 => z.1 (0, 0, 0)) h,
    (congrArg (fun z : Slice 1 => z.1 (0, 1, 0)) h).symm⟩, fun ⟨ha, hc⟩ => ?_⟩
  refine Subtype.ext (PiLp.ext fun p => ?_)
  obtain ⟨i, a, b⟩ := p
  obtain rfl : i = 0 := Subsingleton.elim _ _
  fin_cases a <;> fin_cases b <;>
    simp [ha, hc, eq_neg_of_add_eq_zero_right (y.2 0 rfl)]

/-- The real and imaginary parts of the entries that are kept by the conjugate transpose. -/
def realPart (y : Slice 1) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(y.1 (0, 0, 0)).re, ((y.1 (0, 0, 1)).re + (y.1 (0, 1, 0)).re) / 2,
    ((y.1 (0, 0, 1)).im - (y.1 (0, 1, 0)).im) / 2]

/-- The Hermitian matrix of a vector of `ℝ³`. -/
def hermitianPoint (u : EuclideanSpace ℝ (Fin 3)) : Slice 1 :=
  ⟨WithLp.toLp 2 fun p => if p.2 = (0, 0) then (u 0 : ℂ)
    else if p.2 = (0, 1) then u 1 + u 2 * Complex.I
    else if p.2 = (1, 0) then u 1 - u 2 * Complex.I else -(u 0 : ℂ), fun i _ => by simp⟩

theorem hermitianPoint_mem {u : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) :
    hermitianPoint u ∈ realSphere (E := Slice 1) adjointMap 2 := by
  refine ⟨(adjointMap_eq_self_iff _).2 (by simp [hermitianPoint, Complex.ext_iff]), ?_⟩
  have h : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by
    have := EuclideanSpace.norm_sq_eq u
    simp [Fin.sum_univ_three, hu] at this
    linarith
  rw [quad_adjointMap]
  apply Complex.ext <;> simp [hermitianPoint, sq] <;> nlinarith

/-- The antipode moves some Hermitian matrix. -/
theorem exists_neg_ne : ∃ y ∈ realSphere (E := Slice 1) adjointMap 2, -y ≠ y := by
  refine ⟨hermitianPoint (EuclideanSpace.single 0 1), hermitianPoint_mem (by simp), fun h => ?_⟩
  have h1 := congrArg (fun z : Slice 1 => z.1 (0, 0, 0)) h
  norm_num [hermitianPoint] at h1

theorem realPart_hermitianPoint (u : EuclideanSpace ℝ (Fin 3)) :
    realPart (hermitianPoint u) = u := by
  ext k
  fin_cases k <;> simp [realPart, hermitianPoint]

theorem realPart_ne_zero {y : Slice 1} (hy : y ∈ quadric (E := Slice 1) adjointMap 2) :
    realPart y ≠ 0 := by
  intro h
  have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) h
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 1) h
  have h2 := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 2) h
  simp [realPart] at h0 h1 h2
  have hq : quad (E := Slice 1) adjointMap y = 2 := hy
  rw [quad_adjointMap] at hq
  have hre := congrArg Complex.re hq
  simp [sq, h0] at hre
  rw [show (y.1 (0, 1, 0)).re = -(y.1 (0, 0, 1)).re by linarith,
    show (y.1 (0, 1, 0)).im = (y.1 (0, 0, 1)).im by linarith] at hre
  nlinarith [sq_nonneg (y.1 (0, 0, 0)).im, sq_nonneg (y.1 (0, 0, 1)).re,
    sq_nonneg (y.1 (0, 0, 1)).im]

theorem continuous_realPart : Continuous realPart := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
  have h : ∀ p, Continuous fun y : Slice 1 => y.1 p := fun p =>
    (PiLp.continuous_apply 2 _ p).comp continuous_subtype_val
  fin_cases k <;> simp <;> fun_prop

theorem continuous_hermitianPoint : Continuous hermitianPoint := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun p => ?_)) _
  split_ifs <;> fun_prop

/-- **The identity is no monodromy of the half twist**: turning two opposite points by half a
turn, either way. -/
theorem not_isMonodromy_halfTwist_id (hw : Complex.exp (w * Complex.I) = -1) :
    ¬ IsMonodromy (fun s => fibre 1 (turn w s)) id := by
  intro hM
  obtain ⟨H, Ψ, hΨ, hback⟩ := exists_flow_image_eq_of_isMonodromy hw hM
  rw [fibre_turn_zero] at hΨ
  have hcont := ((isConjugation_adjointMap.isRegularFibre_quadric
    (Complex.ofReal_ne_zero.2 two_ne_zero)).contDiffOn_flow
      hΨ.toIsExactHamiltonianIsotopy).continuousOn
  let R : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := LinearIsometryEquiv.neg ℝ
  let φ : C(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
    ⟨fun u => -u, continuous_neg⟩
  have hmem : ∀ q : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      ((q.1 : ℝ), hermitianPoint (-(q.2 : EuclideanSpace ℝ (Fin 3)))) ∈
        Icc (0 : ℝ) 1 ×ˢ quadric (E := Slice 1) adjointMap ((2 : ℝ) : ℂ) := fun q =>
    mk_mem_prod q.1.2 (hermitianPoint_mem (by simp)).2
  let ψ : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun q => realPart (Ψ q.1 (hermitianPoint (-(q.2 : EuclideanSpace ℝ (Fin 3)))))
  have hψ : Continuous ψ := continuous_realPart.comp (hcont.comp_continuous
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_hermitianPoint.comp (continuous_subtype_val.comp continuous_snd).neg)) hmem)
  have hne : ∀ q, ψ q ≠ 0 := fun q => realPart_ne_zero (by
    have := (hΨ.bijOn (q.1 : ℝ) q.1.2).mapsTo (mem_prod.1 (hmem q)).2
    simpa using this)
  have hhom : φ.Homotopic (ContinuousMap.id _) := ⟨
    { toFun := fun q => ⟨‖ψ q‖⁻¹ • ψ q, by simp [norm_smul, hne q]⟩
      continuous_toFun := (show Continuous fun q => ‖ψ q‖⁻¹ • ψ q from
        (hψ.norm.inv₀ fun q => norm_ne_zero_iff.2 (hne q)).smul hψ).subtype_mk
          fun q => by simp [norm_smul, hne q]
      map_zero_left := fun u => Subtype.ext (by
        simp [ψ, φ,
          hΨ.map_zero _ (hermitianPoint_mem (u := -(u : EuclideanSpace ℝ (Fin 3))) (by simp)).2,
          realPart_hermitianPoint])
      map_one_left := fun u => Subtype.ext (by
        have e := hback _ (hermitianPoint_mem (u := (u : EuclideanSpace ℝ (Fin 3))) (by simp))
        have e' : hermitianPoint (-(u : EuclideanSpace ℝ (Fin 3))) =
            -hermitianPoint (u : EuclideanSpace ℝ (Fin 3)) := by
          refine Subtype.ext (PiLp.ext fun p => ?_)
          obtain ⟨i, a, b⟩ := p
          fin_cases a <;> fin_cases b <;> simp [hermitianPoint] <;> ring_nf
        simp [ψ, e', e, realPart_hermitianPoint]) }⟩
  refine SphereDegree.not_homotopic_id_of_det_ne_one R ?_ φ (fun u => by simp [R, φ]) hhom.symm
  rw [show (R.toLinearEquiv : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
    (-1 : ℝ) • LinearMap.id from LinearMap.ext fun x => by simp [R], LinearMap.det_smul,
    LinearMap.det_id]
  norm_num [finrank_euclideanSpace_fin]

end KhovanovStudies.SymplecticKhovanov

end
