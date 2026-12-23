import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.FloerTheory.NegativeDefinite.Cancel.Proofs.Trace.Framing

/-!
# The framings of a zero-framed tube

The parallel of a zero-framed tube twisted `n` times has `n` times the class of the meridian in
the first homology of the complement, so its rational framing, read with the clockwise meridian,
is `-n`.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace.apply_longitude_eq_of_isZeroFramed`:
  the framing. -/

open scoped Manifold ContDiff

open Set Manifold3 AlgebraicTopology SingularCochain SingularSimplex

noncomputable section

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

open FurtherProofs.DInvariant

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {K : Knot.Link (𝓡 3) M 1} {T : Knot.Tube K}

/-- The framing of a zero-framed tube twisted `n` times is `-n`, read with the clockwise
meridian at every radius. -/
theorem apply_longitude_eq_of_isZeroFramed (h0 : T.IsZeroFramed) (n : ℤ) {ρ : ℝ} (hρ : 0 < ρ)
    {g : singularCochain ↥((T.twist fun _ => n).scale ρ hρ.ne').exterior ℚ 1}
    (hg : g ∈ oneCocycles ↥((T.twist fun _ => n).scale ρ hρ.ne').exterior ℚ)
    {y : ↥((T.twist fun _ => n).scale ρ hρ.ne').exterior} (l m : Path y y)
    (hl : ∀ t : unitInterval,
      (l t : M) = (T.twist fun _ => n).scale ρ hρ.ne' 0 (2 * Real.pi * t, 1))
    (hm : ∀ t : unitInterval, (m t : M) =
      (T.twist fun _ => n).scale ρ hρ.ne' 0 (0, Complex.exp (-(2 * Real.pi * t) * Complex.I))) :
    g (ofPath l) = -(n : ℚ) * g (ofPath m) := by
  let T' := (T.twist fun _ => n).scale ρ hρ.ne'
  have hc : g ∈ singularCocyclesB ℚ ↥T'.exterior ℚ 1 := by rwa [singularCocycles_one_eq]
  set φ := singularCochainMap ℚ ℚ 1 T'.exteriorRetraction g
  have hφ : φ ∈ oneCocycles ↥K.complement ℚ :=
    TraceSquare.mem_oneCocycles_comap (R := ℚ) (Z := univ) T'.exteriorRetraction
      (fun _ => mem_univ _) fun σ _ => congrFun (mem_singularCocycles_iff.1 hc) σ
  have hback : ∀ p : Path y y, φ (ofPath (p.map T'.exteriorInclusion.continuous)) =
      g (ofPath p) := fun p => by
    show singularCochainMap ℚ ℚ 1 T'.exteriorRetraction g _ = _
    rw [singularCochainMap_apply]
    exact congrArg g (ext_toMap fun t => by
      show T'.exteriorRetraction (T'.exteriorInclusion (toMap (ofPath p) t)) = _
      exact T'.exteriorRetraction_exteriorInclusion _)
  have hrad : ∀ s : ℝ, 0 < (1 - (clampI s : ℝ)) * ρ + clampI s := fun s => by
    rcases eq_or_lt_of_le (clampI s).2.1 with h | h
    · rw [← h]; simpa using hρ
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (unitInterval.one_minus_nonneg _) hρ.le) h
  have hcont : Continuous fun p : ℝ × ℝ =>
      (((1 - (clampI p.1 : ℝ)) * ρ + clampI p.1 : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (((continuous_const.sub (continuous_subtype_val.comp
      (clampI.continuous.comp continuous_fst))).mul continuous_const).add
      (continuous_subtype_val.comp (clampI.continuous.comp continuous_fst)))
  have el : g (ofPath l) = φ (ofPath (T.torusLoop 0 n 1)) := by
    rw [← hback l]
    refine map_tubeLoop_eq (T := T) hφ
      ⟨fun p => 2 * Real.pi * p.2, continuous_const.mul continuous_snd⟩
      ⟨fun p => (((1 - (clampI p.1 : ℝ)) * ρ + clampI p.1 : ℝ) : ℂ) *
        Complex.exp (((n : ℝ) * (2 * Real.pi * p.2) : ℝ) * Complex.I),
        hcont.mul ((Complex.continuous_ofReal.comp (continuous_const.mul
          (continuous_const.mul continuous_snd))).mul continuous_const).cexp⟩
      (fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 (hrad _).ne') (Complex.exp_ne_zero _))
      (fun s => ?_) _ _ (fun t => ?_) fun t => ?_
    · show T 0 (2 * Real.pi * 0, _ * Complex.exp _) = T 0 (2 * Real.pi * 1, _ * Complex.exp _)
      simp only [mul_zero, mul_one, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
      push_cast
      rw [mul_assoc (n : ℂ), Complex.exp_int_mul_two_pi_mul_I, mul_one]
      simpa using (T.periodic 0 0 _).symm
    · refine (hl t).trans ?_
      simp [Knot.Tube.scale_apply, Knot.Tube.twist_apply, clampI_zero,
        mul_comm (ρ : ℂ)]
    · rw [T.coe_torusLoop]
      simp [clampI_one, mul_assoc]
  have em : g (ofPath m) = φ (ofPath (T.torusLoop 0 (-1) 0)) := by
    rw [← hback m]
    refine map_tubeLoop_eq (T := T) hφ (ContinuousMap.const _ 0)
      ⟨fun p => (((1 - (clampI p.1 : ℝ)) * ρ + clampI p.1 : ℝ) : ℂ) *
        Complex.exp (-(2 * Real.pi * p.2) * Complex.I),
        hcont.mul ((((continuous_const.mul
          (Complex.continuous_ofReal.comp continuous_snd))).neg).mul continuous_const).cexp⟩
      (fun p => mul_ne_zero (Complex.ofReal_ne_zero.2 (hrad _).ne') (Complex.exp_ne_zero _))
      (fun s => ?_) _ _ (fun t => ?_) fun t => ?_
    · show T 0 (0, _ * Complex.exp _) = T 0 (0, _ * Complex.exp _)
      congr 3
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      push_cast
      ring
    · refine (hm t).trans ?_
      simp [Knot.Tube.scale_apply, Knot.Tube.twist_apply, clampI_zero]
    · rw [T.coe_torusLoop]
      simp [clampI_one]
  let f : Additive (Abelianization (FundamentalGroup K.complement (T.basePoint 0))) →+ ℚ :=
    MonoidHom.toAdditiveLeft (Abelianization.lift
      (AddMonoidHom.toMultiplicativeRight (loopHom (T.basePoint 0) ⟨φ, hφ⟩)))
  have hf : ∀ p q : ℤ, f (torusClass T p q) = φ (ofPath (T.torusLoop 0 p q)) := fun p q =>
    loopHom_apply _ ⟨φ, hφ⟩ _
  have hzero : torusClass T 0 1 = 0 := congrArg Additive.ofMul
    ((T.isZeroFramed_iff_abelianization_of_eq_one (T.torusLoop 0 0 1) fun s => by
      rw [T.coe_torusLoop]; simp).1 h0)
  have hadd : ∀ p q : ℤ,
      torusClass T p q = p • torusClass T 1 0 + q • torusClass T 0 1 := fun p q => by
    rw [torusClass, T.fromPath_torusLoop 0 p q, map_mul, map_zpow, map_zpow, ofMul_mul,
      ofMul_zpow, ofMul_zpow]
  rw [el, em, ← hf, ← hf, hadd n, hadd (-1), hzero]
  simp [map_zsmul]

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.Trace

end
