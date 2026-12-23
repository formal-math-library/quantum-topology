import Canon.Lemmas.Manifold3.EightResolution.Link
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold3.Brieskorn.Lift
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# The coordinates of the pieces of the link of `E₈` on the Brieskorn surface

The resolution maps to the surface `z₀² + z₁³ + z₂⁵ = 0` by `(x, y, z) ↦ (i x, y, z)`.  On the
piece of an arm of length `μ` a point of angle `θ` is the weighted rotation by `θ / (μ + 1)` of a
polynomial of one variable, so that the angle gives the direction of the rotation and the plane
coordinate a complex transverse one: the orientation is that of the link of the surface.

## Main definitions

* `FurtherProofs.DInvariant.Manifold3.EightResolution.surfaceCoord`: the map to the surface.
* `FurtherProofs.DInvariant.Manifold3.EightResolution.pieceFamily`: the pieces on the surface.

## Main results

* `FurtherProofs.DInvariant.Manifold3.EightResolution.Resolution.surfaceCoord_val_piece`: a piece
  is such a family.
* `FurtherProofs.DInvariant.Manifold3.EightResolution.preservesAt_pieceFamily`: the family is
  positive. -/

open scoped Manifold ContDiff Topology

open Module Set Filter Function Complex

noncomputable section

namespace FurtherProofs.DInvariant.Manifold3

open _root_.Manifold3

namespace EightResolution

open _root_.Manifold3.EightResolution

/-- The weights of `Σ(2, 3, 5)` are those of the resolution. -/
theorem brieskornWeight_two_three_five : brieskornWeight ![2, 3, 5] = weight := by
  funext i
  fin_cases i <;> rfl

/-- The coordinates `(i x, y, z)` on the surface `z₀² + z₁³ + z₂⁵ = 0`. -/
def surfaceCoord (v : Fin 3 → ℂ) : EuclideanSpace ℂ (Fin 3) := !₂[I * v 0, v 1, v 2]

/-- The length of the arm of a piece. -/
def pieceLength (k : Option (Fin 3)) : ℕ := k.elim 0 bound

/-- A piece at angle zero, as a polynomial of its plane coordinate. -/
def profile : Option (Fin 3) → ℂ → EuclideanSpace ℂ (Fin 3)
  | none, c => !₂[I * (c ^ 8 * (c - 1) ^ 10), c ^ 5 * (c - 1) ^ 7, c ^ 3 * (c - 1) ^ 4]
  | some i, c =>
    ![!₂[I * (c * (c ^ 2 - 1) ^ 10), (c ^ 2 - 1) ^ 7, (c ^ 2 - 1) ^ 4],
      !₂[I * (c ^ 3 + 1) ^ 8, c * (c ^ 3 + 1) ^ 5, (c ^ 3 + 1) ^ 3],
      !₂[I * (1 - c ^ 5) ^ 10, (1 - c ^ 5) ^ 7, c * (1 - c ^ 5) ^ 4]] i

/-- The share of the weighted rotation in the turn of the angle. -/
def turnRate (k : Option (Fin 3)) : ℂ := I / (pieceLength k + 1)

/-- The rate at which the plane coordinate turns with the angle. -/
def twistRate (k : Option (Fin 3)) : ℂ := pieceLength k * I / (pieceLength k + 1)

/-- The plane coordinate turned back to angle zero. -/
def twistedCoord (k : Option (Fin 3)) (x : ℝ × ℂ) : ℂ := x.2 * cexp ((x.1 : ℂ) * twistRate k)

/-- A piece on the surface, in the angle and the plane coordinate. -/
def pieceFamily (k : Option (Fin 3)) (x : ℝ × ℂ) : EuclideanSpace ℂ (Fin 3) :=
  weightScale (brieskornWeight ![2, 3, 5]) ((x.1 : ℂ) * turnRate k) (profile k (twistedCoord k x))

/-- The parameters of a piece. -/
def familyDomain (k : Option (Fin 3)) : Set (ℝ × ℂ) := {x | x.2 ∈ Resolution.pieceDomain k}

/-- The parameters of a piece form an open set. -/
theorem isOpen_familyDomain (k : Option (Fin 3)) : IsOpen (familyDomain k) := by
  cases k with
  | none =>
    exact (isOpen_ne_fun (g := fun _ : ℝ × ℂ => (0 : ℂ)) continuous_snd continuous_const).inter
      (isOpen_ne_fun (g := fun _ : ℝ × ℂ => (1 : ℂ)) continuous_snd continuous_const)
  | some i => exact isOpen_lt continuous_snd.norm continuous_const

/-- Turning back keeps the plane coordinate in the piece. -/
theorem twistedCoord_mem {k : Option (Fin 3)} {x : ℝ × ℂ} (hx : x ∈ familyDomain k) :
    twistedCoord k x ∈ Resolution.pieceDomain k := by
  cases k with
  | none => simpa [twistedCoord, twistRate, pieceLength, familyDomain] using hx
  | some i =>
    have h : ((x.1 : ℂ) * twistRate (some i)).re = 0 := by
      simp [twistRate, pieceLength, Complex.div_re, Complex.normSq]
    show ‖twistedCoord (some i) x‖ < 1 / 2
    rw [twistedCoord, norm_mul, Complex.norm_exp, h, Real.exp_zero, mul_one]
    exact hx

/-- The polynomials are on the surface. -/
theorem sum_pow_profile (k : Option (Fin 3)) (c : ℂ) :
    ∑ j, profile k c j ^ (![2, 3, 5] : Fin 3 → ℕ) j = 0 := by
  rcases k with _ | i
  · simp [profile, Fin.sum_univ_three, mul_pow]
    ring
  · fin_cases i <;> simp [profile, Fin.sum_univ_three, mul_pow] <;> ring

/-- A derivative given by coordinates. -/
theorem hasDerivAt_of_coord {f : ℂ → EuclideanSpace ℂ (Fin 3)} {U : EuclideanSpace ℂ (Fin 3)}
    {c : ℂ} (h : ∀ j, HasDerivAt (fun y => f y j) (U j) c) : HasDerivAt f U c := by
  have h1 : HasDerivAt (fun y j => f y j) (fun j => U j) c := hasDerivAt_pi.2 h
  exact (PiLp.continuousLinearEquiv 2 ℂ fun _ : Fin 3 => ℂ).symm.hasFDerivAt.comp_hasDerivAt c h1

/-- A power of a coordinate of modulus less than one is not a unit root. -/
theorem pow_ne_of_norm_lt {c a : ℂ} (hc : ‖c‖ < 1 / 2) (ha : ‖a‖ = 1) {n : ℕ} (hn : n ≠ 0) :
    c ^ n ≠ a := fun h => by
  have h1 := pow_lt_one₀ (norm_nonneg c) (hc.trans (by norm_num)) hn
  rw [← norm_pow, h, ha] at h1
  exact lt_irrefl _ h1

/-- **The polynomial of a piece is transverse to the weighted rotation.** -/
theorem exists_hasDerivAt_profile {k : Option (Fin 3)} {c : ℂ} (hc : c ∈ Resolution.pieceDomain k) :
    ∃ U : EuclideanSpace ℂ (Fin 3), HasDerivAt (profile k) U c ∧ ∃ i j : Fin 3,
      (brieskornWeight ![2, 3, 5] i : ℂ) * profile k c i * U j -
        (brieskornWeight ![2, 3, 5] j : ℂ) * profile k c j * U i ≠ 0 := by
  rw [brieskornWeight_two_three_five]
  rcases k with _ | i
  · refine ⟨!₂[I * (8 * c ^ 7 * (c - 1) ^ 10 + c ^ 8 * (10 * (c - 1) ^ 9)),
      5 * c ^ 4 * (c - 1) ^ 7 + c ^ 5 * (7 * (c - 1) ^ 6),
      3 * c ^ 2 * (c - 1) ^ 4 + c ^ 3 * (4 * (c - 1) ^ 3)], hasDerivAt_of_coord fun j => ?_, 0, 1, ?_⟩
    · have h : ∀ a b : ℕ, HasDerivAt (fun y : ℂ => y ^ a * (y - 1) ^ b)
          ((a : ℂ) * c ^ (a - 1) * (c - 1) ^ b + c ^ a * ((b : ℂ) * (c - 1) ^ (b - 1))) c :=
        fun a b => ((hasDerivAt_pow a c).mul (((hasDerivAt_id c).sub_const 1).pow b)).congr_deriv
          (by simp)
      fin_cases j
      · simpa [profile] using (h 8 10).const_mul I
      · simpa [profile] using h 5 7
      · simpa [profile] using h 3 4
    · have hne : (5 : ℂ) * I * c ^ 12 * (c - 1) ^ 16 ≠ 0 := mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) (pow_ne_zero _ hc.1))
        (pow_ne_zero _ (sub_ne_zero.2 hc.2))
      refine ne_of_eq_of_ne ?_ hne
      simp [profile, weight]
      ring
  · fin_cases i
    · refine ⟨!₂[I * ((c ^ 2 - 1) ^ 10 + c * (10 * (c ^ 2 - 1) ^ 9 * (2 * c))),
        7 * (c ^ 2 - 1) ^ 6 * (2 * c), 4 * (c ^ 2 - 1) ^ 3 * (2 * c)],
        hasDerivAt_of_coord fun j => ?_, 0, 1, ?_⟩
      · have h : ∀ b : ℕ, HasDerivAt (fun y : ℂ => (y ^ 2 - 1) ^ b)
            ((b : ℂ) * (c ^ 2 - 1) ^ (b - 1) * (2 * c)) c := fun b =>
          (((hasDerivAt_pow 2 c).sub_const 1).pow b).congr_deriv (by simp)
        fin_cases j
        · simpa [profile] using ((hasDerivAt_id c).fun_mul (h 10)).const_mul I
        · simpa [profile] using h 7
        · simpa [profile] using h 4
      · have hne : (10 : ℂ) * I * (c ^ 2 - 1) ^ 16 ≠ 0 := mul_ne_zero
          (mul_ne_zero (by norm_num) I_ne_zero)
          (pow_ne_zero _ (sub_ne_zero.2 (pow_ne_of_norm_lt hc norm_one two_ne_zero)))
        refine ne_of_eq_of_ne ?_ hne
        simp [profile, weight]
        ring
    · refine ⟨!₂[I * (8 * (c ^ 3 + 1) ^ 7 * (3 * c ^ 2)),
        (c ^ 3 + 1) ^ 5 + c * (5 * (c ^ 3 + 1) ^ 4 * (3 * c ^ 2)),
        3 * (c ^ 3 + 1) ^ 2 * (3 * c ^ 2)], hasDerivAt_of_coord fun j => ?_, 0, 1, ?_⟩
      · have h : ∀ b : ℕ, HasDerivAt (fun y : ℂ => (y ^ 3 + 1) ^ b)
            ((b : ℂ) * (c ^ 3 + 1) ^ (b - 1) * (3 * c ^ 2)) c := fun b =>
          (((hasDerivAt_pow 3 c).add_const 1).pow b).congr_deriv (by simp)
        fin_cases j
        · simpa [profile] using (h 8).const_mul I
        · simpa [profile] using (hasDerivAt_id c).fun_mul (h 5)
        · simpa [profile] using h 3
      · have hne : (15 : ℂ) * I * (c ^ 3 + 1) ^ 12 ≠ 0 := mul_ne_zero
          (mul_ne_zero (by norm_num) I_ne_zero)
          (pow_ne_zero _ fun h => pow_ne_of_norm_lt hc (a := -1) (by simp) three_ne_zero
            (eq_neg_of_add_eq_zero_left h))
        refine ne_of_eq_of_ne ?_ hne
        simp [profile, weight]
        ring
    · refine ⟨!₂[I * (10 * (1 - c ^ 5) ^ 9 * (-(5 * c ^ 4))), 7 * (1 - c ^ 5) ^ 6 * (-(5 * c ^ 4)),
        (1 - c ^ 5) ^ 4 + c * (4 * (1 - c ^ 5) ^ 3 * (-(5 * c ^ 4)))],
        hasDerivAt_of_coord fun j => ?_, 1, 2, ?_⟩
      · have h : ∀ b : ℕ, HasDerivAt (fun y : ℂ => (1 - y ^ 5) ^ b)
            ((b : ℂ) * (1 - c ^ 5) ^ (b - 1) * (-(5 * c ^ 4))) c := fun b =>
          (((hasDerivAt_pow 5 c).const_sub 1).pow b).congr_deriv (by simp)
        fin_cases j
        · simpa [profile] using (h 10).const_mul I
        · simpa [profile] using h 7
        · simpa [profile] using (hasDerivAt_id c).fun_mul (h 4)
      · have hne : (10 : ℂ) * (1 - c ^ 5) ^ 10 ≠ 0 := mul_ne_zero (by norm_num)
          (pow_ne_zero _ (sub_ne_zero.2
            (pow_ne_of_norm_lt hc norm_one (by norm_num : (5 : ℕ) ≠ 0)).symm))
        refine ne_of_eq_of_ne ?_ hne
        simp [profile, weight]
        ring

/-- The family lies on the surface, off the origin. -/
theorem pieceFamily_mem {k : Option (Fin 3)} {x : ℝ × ℂ} (hx : x ∈ familyDomain k) :
    pieceFamily k x ∈ surfaceCone ![2, 3, 5] := by
  refine weightScale_mem_surfaceCone _ ⟨fun h0 => ?_, sum_pow_profile k _⟩
  obtain ⟨U, -, i, j, h⟩ := exists_hasDerivAt_profile (twistedCoord_mem hx)
  exact h (by simp [h0])

/-- The polynomials are smooth. -/
theorem contDiff_profile (k : Option (Fin 3)) : ContDiff ℝ ∞ (profile k) := by
  refine (contDiff_piLp (p := 2)).2 fun j => ?_
  rcases k with _ | i
  · fin_cases j <;> simp [profile] <;> fun_prop
  · fin_cases i <;> fin_cases j <;> simp [profile] <;> fun_prop

/-- The family is smooth. -/
theorem contDiff_pieceFamily (k : Option (Fin 3)) : ContDiff ℝ ∞ (pieceFamily k) := by
  refine (contDiff_piLp (p := 2)).2 fun j => ?_
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℂ => (x.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (twistedCoord k) :=
    contDiff_snd.mul (h1.mul contDiff_const).cexp
  have h3 := (contDiff_piLp (p := 2)).1 ((contDiff_profile k).comp h2) j
  simpa [pieceFamily] using
    ((contDiff_const.mul (h1.mul contDiff_const)).cexp).mul h3

/-- A nonzero minor gives independence. -/
theorem linearIndependent_pair_of_minor {a b : EuclideanSpace ℂ (Fin 3)} (i j : Fin 3)
    (h : a i * b j - a j * b i ≠ 0) : LinearIndependent ℂ ![a, b] := by
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have hi : s * a i + t * b i = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v i) hst
  have hj : s * a j + t * b j = 0 := by
    simpa using congrArg (fun v : EuclideanSpace ℂ (Fin 3) => v j) hst
  exact ⟨(mul_eq_zero.1 (by linear_combination b j * hi - b i * hj :
      s * (a i * b j - a j * b i) = 0)).resolve_right h,
    (mul_eq_zero.1 (by linear_combination a i * hj - a j * hi :
      t * (a i * b j - a j * b i) = 0)).resolve_right h⟩

variable {M : Type*} [Nonempty M] {F : M → EuclideanSpace ℂ (Fin 3)} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M}

/-- **The family is positive.** -/
theorem preservesAt_pieceFamily
    (hF : Manifold.IsSmoothEmbedding (𝓡 3) 𝓘(ℝ, EuclideanSpace ℂ (Fin 3)) ∞ F)
    (hrange : range F = brieskornLink ![2, 3, 5]) (hor : IsLinkOrientationAlong ![2, 3, 5] F o)
    {k : Option (Fin 3)} {x : ℝ × ℂ} (hx : x ∈ familyDomain k) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt o
      (fun y => brieskornLift ![2, 3, 5] F (pieceFamily k y)) x := by
  have hp : ∀ i, 0 < (![2, 3, 5] : Fin 3 → ℕ) i := by decide
  obtain ⟨U₀, hU₀, i, j, hij⟩ := exists_hasDerivAt_profile (twistedCoord_mem hx)
  set W := brieskornWeight ![2, 3, 5]
  set E := cexp ((x.1 : ℂ) * twistRate k)
  set U : EuclideanSpace ℂ (Fin 3) := weightScale W ((x.1 : ℂ) * turnRate k) (E • U₀)
  set ν : ℝ := (pieceLength k : ℝ) + 1
  let T : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ := (ν⁻¹ • LinearMap.fst ℝ ℝ ℂ).prod
    (LinearMap.snd ℝ ℝ ℂ + (LinearMap.fst ℝ ℝ ℂ).smulRight (x.2 * twistRate k))
  refine preservesAt_brieskornLift hp hrange hF hor (isOpen_familyDomain k)
    (fun y _ => (contDiff_pieceFamily k).contDiffAt) (fun y hy => pieceFamily_mem hy) hx (U := U)
    ?_ (T := T) ?_ fun v => ?_
  · refine linearIndependent_pair_of_minor i j ?_
    have hne : cexp (W i * ((x.1 : ℂ) * turnRate k)) * cexp (W j * ((x.1 : ℂ) * turnRate k)) *
        E * ((W i : ℂ) * profile k (twistedCoord k x) i * U₀ j -
          (W j : ℂ) * profile k (twistedCoord k x) j * U₀ i) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (exp_ne_zero _) (exp_ne_zero _)) (exp_ne_zero _)) hij
    refine ne_of_eq_of_ne ?_ hne
    simp [U, W, pieceFamily, weightMul]
    ring
  · rw [← LinearMap.det_toMatrix realComplexBasis, Matrix.det_fin_three]
    simp [T, LinearMap.toMatrix_apply, realComplexBasis_zero, realComplexBasis_one,
      realComplexBasis_two, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two]
    positivity
  · ext l
    have hcast : HasFDerivAt (fun y : ℝ × ℂ => (y.1 : ℂ))
        (ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) x :=
      ofRealCLM.hasFDerivAt.comp x hasFDerivAt_fst
    have htw : HasFDerivAt (twistedCoord k)
        (x.2 • (E • twistRate k • ofRealCLM.comp (ContinuousLinearMap.fst ℝ ℝ ℂ)) +
          E • ContinuousLinearMap.snd ℝ ℝ ℂ) x :=
      hasFDerivAt_snd.fun_mul (hcast.mul_const (twistRate k)).cexp
    have hl : HasDerivAt (fun y => profile k y l) (U₀ l) (twistedCoord k x) :=
      (PiLp.proj 2 (fun _ : Fin 3 => ℂ) l :
        EuclideanSpace ℂ (Fin 3) →L[ℂ] ℂ).hasFDerivAt.comp_hasDerivAt _ hU₀
    have hprof := (hl.hasFDerivAt.restrictScalars ℝ).comp x htw
    have hexp := ((hcast.mul_const (turnRate k)).const_mul (W l : ℂ)).cexp
    rw [fderiv_apply_coord ((contDiff_pieceFamily k).differentiable (by simp) x)
      (hexp.mul hprof)]
    simp [U, W, T, E, ν, pieceFamily, weightMul, turnRate, Complex.real_smul]
    ring

/-- **A piece is the family of its polynomial.** -/
theorem Resolution.surfaceCoord_val_piece (T : Resolution) (k : Option (Fin 3))
    (v : EuclideanSpace ℝ (Fin 3)) :
    surfaceCoord (T.stage.val (T.piece k (0, v))) = pieceFamily k (v 2, planeCoord v) := by
  rcases k with _ | i
  · ext j
    simp only [pieceFamily, weightScale_apply, brieskornWeight_two_three_five, Resolution.piece,
      Stage.freePoint, surfaceCoord, T.stage.val_free]
    fin_cases j <;>
      simp [endParam, logCoord_apply, profile, weight, order, turnRate, twistRate, twistedCoord,
        pieceLength, ← Complex.exp_nat_mul] <;> ring
  · set w := cexp ((v 2 : ℂ) * turnRate (some i))
    have hm : ((bound i : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (bound i)
    have he : endParam (bound i) (0, v) = (planeCoord v, w ^ (bound i + 1)) := by
      rw [← Complex.exp_nat_mul]
      simp only [endParam, logCoord_apply, turnRate, pieceLength, Option.elim_some]
      simp
      field_simp
    have ht : cexp ((v 2 : ℂ) * twistRate (some i)) = w ^ bound i := by
      rw [← Complex.exp_nat_mul]
      simp only [twistRate, turnRate, pieceLength, Option.elim_some]
      ring_nf
    have hw : ∀ n : ℕ, cexp ((n : ℂ) * ((v 2 : ℂ) * turnRate (some i))) = w ^ n :=
      fun n => Complex.exp_nat_mul _ n
    ext j
    simp only [pieceFamily, twistedCoord, weightScale_apply, brieskornWeight_two_three_five,
        Resolution.piece,
      surfaceCoord, T.stage.val_arm, T.m_eq, he, ht, hw]
    fin_cases i <;> fin_cases j <;>
      simp [profile, transverse, unit, order, fstExp, sndExp, weight, bound] <;> ring

end EightResolution

end FurtherProofs.DInvariant.Manifold3

end
