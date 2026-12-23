/-
Moving strands with any field act as the identity on the cabled homology.
-/
import Canon.Lemmas.ContinuousLog.Basic
import Canon.Lemmas.Lasagna.CableBraid.Reduction.BraidFrames
import Canon.Lemmas.Lasagna.TwoHandle.InnerBall
import Canon.Lemmas.Lasagna.TwoHandle.Twist.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Homotopy
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.RadialChange
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Transport
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Shell.Values

/-!
# Moving strands with any field

The diagram of strands that move along a braid path which rests near the outer sphere, with any
field of vectors of the disc without zeros that is `I` at both ends, acts as the identity on the
cabled homology: its field is homotopic to one that turns whole numbers of times in the part
where the strands rest, and the diagram is then a turned product after a braid cobordism.

## Main results

* `Lasagna.IsBraidPath.cabledValue_fieldDiagram`.
-/

open scoped Manifold ContDiff DirectSum Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} {A : Theory.{v} R N} {T : Knot.Tube L}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- Braid cobordisms are trivial in the cabled homology. -/
theorem cabledValue_isBraid {b : CableBraid k}
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : E.IsBraid T b) (d : ℤ × ℤ)
    (v : A.space (cable T k) d) :
    cabledValue A E (fun _ => d) (fun _ => v) =
      cableClass A T k (DirectSum.of (fun p => A.space (cable T k) p) d v) := by
  rw [cableClass_of, cabledValue]
  refine congrArg _ ?_
  exact ((Submodule.Quotient.eq
    (Submodule.span R (cabledRelators A T fun i => (k.1 i : ℤ) - k.2 i))).2 (Submodule.subset_span
      (Or.inl ⟨⟨k, fun _ => rfl⟩, b, E, d, v, hE, rfl⟩))).symm

/-- Sheets of strands renamed by a permutation. -/
theorem sheets_relabel (π : CablePerm k) (γ V : Strand k → ℝ → ℂ) (J : Set ℝ) :
    sheetPoints T (fun a => γ (π.onStrands a)) J = sheetPoints T γ J ∧
      sheetBases T (fun a => γ (π.onStrands a)) J = sheetBases T γ J ∧
      sheetVectors T (fun a => γ (π.onStrands a)) (fun a => V (π.onStrands a)) J =
        sheetVectors T γ V J := by
  refine ⟨?_, ?_, ?_⟩ <;> ext x <;>
    refine Iff.trans (exists_congr fun a => ?_) π.onStrands.surjective.exists.symm <;>
    obtain ⟨i, j | j⟩ := a <;> rfl

/-- The vectors that turn a whole number of times are `I` at both ends. -/
theorem turnVec_ends (n : ℤ) :
    (∀ r ≤ (5 / 8 : ℝ), TwistModel.turnVec n r = Complex.I) ∧
      TwistModel.turnVec n 1 = Complex.I := by
  refine ⟨fun r hr => ?_, ?_⟩
  · simp [TwistModel.turnVec, TwistModel.turnProfile_eq_zero hr]
  · rw [TwistModel.turnVec, TwistModel.turnProfile_eq_one (by norm_num)]
    push_cast
    rw [mul_one, show 2 * (Real.pi : ℂ) * n * Complex.I = n * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **Moving strands with any field act as the identity.** -/
theorem IsBraidPath.cabledValue_fieldDiagram {π : CablePerm k} {γ V : Strand k → ℝ → ℂ}
    (hγ : IsBraidPath π γ) (hT : TwistModel.TwistInvariant A T) {b : ℝ}
    (hb : b ∈ Ioo (1 / 2 : ℝ) 1) (hrest : ∀ a, ∀ r ∈ Icc b 1, γ a r = γ a 1)
    (hV : ∀ a, ContDiff ℝ ∞ (V a)) (hV0 : ∀ a, ∀ r ∈ Icc (1 / 2 : ℝ) 1, V a r ≠ 0)
    (hVe : ∀ a, V a (1 / 2) = Complex.I ∧ V a 1 = Complex.I)
    {E : Diagram (fun _ : Unit => cable T k) (cable T k)} (hE : IsHalfBall (E.ball ()))
    (hEc : E.surface.carrier = strandCylinders T γ) (hEf : E.surface.frames = sheetFrames T γ)
    (hEn : E.surface.normal = sheetVectors T γ V (Icc (1 / 2 : ℝ) 1))
    (d : ℤ × ℤ) (v : A.space (cable T k) d) :
    cabledValue A E (fun _ => d) (fun _ => v) =
      cableClass A T k (DirectSum.of (fun p => A.space (cable T k) p) d v) := by
  have hb0 : 0 < b := by linarith [hb.1]
  set J : Set ℝ := Icc (1 / 2 : ℝ) 1 with hJ
  have hJI : UniqueDiffOn ℝ J := uniqueDiffOn_Icc (by norm_num)
  -- a change of the radius after which the strands rest from the radius `1/2` on
  obtain ⟨Θ, Θ', κ, κ', hκ, hκ', -, hback, hforth⟩ :=
    exists_isRadialChange (a := b) (b := 1 / 2) ⟨hb0, hb.2⟩ ⟨by norm_num, by norm_num⟩
  set c : ℝ := 1 / (4 * b) with hc
  have hc0 : 0 < c := by positivity
  have hc2 : c < 1 / 2 := by
    rw [hc, div_lt_iff₀ (by positivity)]
    linarith [hb.1]
  have hlin : ∀ r, 0 ≤ r → r ≤ b → κ r = 1 / (2 * b) * r := fun r h0 hr => by
    rw [hκ.eq_mul_of_le h0 hr, div_div]
  have hlin' : ∀ r, 0 ≤ r → r ≤ 1 / 2 → κ' r = 2 * b * r := fun r h0 hr => by
    rw [hκ'.eq_mul_of_le h0 hr]
    ring
  have hinv : ∀ r ∈ J, κ' (κ r) = r := fun r hr => by
    rcases le_total r b with h | h
    · rw [hlin r (by linarith [hr.1]) h, hlin' _ (by have := hr.1; positivity)]
      · field_simp
      · rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
        linarith
    · exact hback r ⟨h, hr.2⟩
  have hκpos : ∀ r ∈ J, 0 < deriv κ r := fun r hr => by
    rcases lt_or_ge r b with h | h
    · have he : κ =ᶠ[𝓝 r] fun s => 1 / (2 * b) * s := by
        filter_upwards [Ioo_mem_nhds (show (0 : ℝ) < r by linarith [hr.1]) h] with s hs
        exact hlin s hs.1.le hs.2.le
      rw [he.deriv_eq, deriv_const_mul _ differentiableAt_id, deriv_id'', mul_one]
      positivity
    · exact hκ.deriv_pos hb0 hb.2 (by norm_num) r ⟨h, hr.2⟩
  have himg : κ '' J = Icc c 1 := by
    refine Subset.antisymm ?_ fun η hη => ?_
    · rintro _ ⟨r, hr, rfl⟩
      rcases le_total r b with h | h
      · rw [hlin r (by linarith [hr.1]) h]
        constructor
        · calc c = 1 / (2 * b) * (1 / 2) := by rw [hc]; field_simp; norm_num
            _ ≤ 1 / (2 * b) * r := mul_le_mul_of_nonneg_left hr.1 (by positivity)
        · rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
          linarith
      · exact ⟨hc2.le.trans (hκ.mapsTo ⟨h, hr.2⟩).1, (hκ.mapsTo ⟨h, hr.2⟩).2⟩
    · rcases le_total η (1 / 2) with h | h
      · refine ⟨2 * b * η, ⟨?_, ?_⟩, ?_⟩
        · have := hη.1
          rw [hc, div_le_iff₀ (by positivity)] at this
          linarith
        · nlinarith [hb.2]
        · rw [hlin _ (by nlinarith [hc0, hη.1]) (by nlinarith)]
          field_simp
      · exact ⟨κ' η, ⟨hb.1.le.trans (hκ'.mapsTo ⟨h, hη.2⟩).1, (hκ'.mapsTo ⟨h, hη.2⟩).2⟩,
          hforth η ⟨h, hη.2⟩⟩
  have hact : ActsOnRays (Θ 1) κ J :=
    ⟨(hκ.supported.contDiff 1).differentiable (by simp), hκ.contDiff_radius, hκpos,
      fun r hr => hκ.eventually_apply_smul (by linarith [hr.1])⟩
  -- logarithms of the vectors along the strands
  have hlog : ∀ a, ∃ (lam : ℝ → ℂ) (n : ℤ), ContinuousOn lam J ∧
      (∀ r ∈ J, Complex.I * Complex.exp (lam r) = V a r) ∧ lam (1 / 2) = 0 ∧
      lam 1 = n * (2 * Real.pi * Complex.I) := fun a => by
    obtain ⟨φ, hφ, he⟩ := ContinuousLog.hasLogOn_of_isCompact_convex (isCompact_Icc (a := (1 / 2 : ℝ))
      (b := 1)) (convex_Icc _ _) (f := fun r => V a r / Complex.I)
      (((hV a).continuous.div_const _).continuousOn)
      fun r hr => div_ne_zero (hV0 a r hr) Complex.I_ne_zero
    have he' : ∀ r ∈ J, V a r / Complex.I = Complex.exp (φ r) := he
    have hh : ∀ r ∈ J, Complex.exp (φ r - φ (1 / 2)) = V a r / Complex.I := fun r hr => by
      rw [Complex.exp_sub, ← he' r hr, ← he' (1 / 2) ⟨le_rfl, by norm_num⟩, (hVe a).1,
        div_self Complex.I_ne_zero, div_one]
    have h1 := hh 1 ⟨by norm_num, le_rfl⟩
    rw [(hVe a).2, div_self Complex.I_ne_zero] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h1
    exact ⟨fun r => φ r - φ (1 / 2), n, hφ.sub continuousOn_const,
      fun r hr => by rw [hh r hr, mul_div_cancel₀ _ Complex.I_ne_zero], sub_self _, hn⟩
  choose lam n hlamc hlam hlam0 hlam1 using hlog
  -- the field that turns where the strands rest
  set U : Strand k → ℝ → ℂ := fun a η => TwistModel.turnVec (n a) η with hU
  have hturn : ∀ j : ℤ, ContDiff ℝ ∞ (TwistModel.turnVec j) := fun j =>
    contDiff_const.mul ((Complex.ofRealCLM.contDiff.comp
      (contDiff_const.mul TwistModel.contDiff_turnProfile)).mul contDiff_const).cexp
  have hU0 : ∀ a η, U a η ≠ 0 := fun a η => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _)
  have hκhalf : κ (1 / 2) ≤ 5 / 8 := by
    rw [hlin _ (by norm_num) hb.1.le, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
    linarith [hb.1]
  obtain ⟨E₁, hE₁, hE₁c, hE₁f, hE₁n⟩ := hγ.exists_fieldDiagram T (V := fun a r => U a (κ r))
    (fun a => (hturn _).comp hκ.contDiff_radius) (fun a r _ => hU0 a _)
    fun a => ⟨(turnVec_ends _).1 _ hκhalf, by simp [hU, hκ.map_one, (turnVec_ends _).2]⟩
  -- the fields are homotopic
  let W : ℝ → Strand k → ℝ → ℂ := fun s a r => Complex.I * Complex.exp ((1 - s : ℝ) * lam a r +
    (s : ℝ) * ((2 * Real.pi * n a * TwistModel.turnProfile (κ r) : ℝ) * Complex.I))
  have hW0 : ∀ a, EqOn (W 0 a) (V a) J := fun a r hr => by simp [W, hlam a r hr]
  have hW1 : W 1 = fun a r => U a (κ r) := funext fun a => funext fun r => by
    simp [W, hU, TwistModel.turnVec]
  have hiso : E.IsIsotopicRel E₁ := by
    refine hγ.isIsotopicRel_of_vectors hE hE₁ hEc hE₁c hEf hE₁f W (fun a => ?_)
      (fun s _ a r _ => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
      (fun s _ a => ⟨?_, ?_⟩) (hEn.trans (sheetVectors_congr (fun _ _ _ => rfl) hW0).symm)
      (by rw [hE₁n, hW1])
    · refine continuousOn_const.mul (ContinuousOn.cexp (ContinuousOn.add (ContinuousOn.mul ?_ ?_) ?_))
      · exact (Complex.continuous_ofReal.comp (continuous_const.sub continuous_fst)).continuousOn
      · exact (hlamc a).comp continuous_snd.continuousOn fun p hp => hp.2
      · exact ((Complex.continuous_ofReal.comp continuous_fst).mul
          ((Complex.continuous_ofReal.comp (continuous_const.mul
            (TwistModel.contDiff_turnProfile.continuous.comp
              (hκ.contDiff_radius.continuous.comp continuous_snd)))).mul
            continuous_const)).continuousOn
    · simp only [W, hlam0, TwistModel.turnProfile_eq_zero hκhalf, mul_zero, zero_mul,
        Complex.ofReal_zero]
    · simp only [W, hlam1, hκ.map_one, TwistModel.turnProfile_eq_one (show (7 / 8 : ℝ) ≤ 1 by
        norm_num)]
      congr 2
      push_cast
      ring
  -- the changed diagram
  obtain ⟨E₂, hE₂, -⟩ := (isBallIsotopy_of_supportedFamily hκ.supported).exists_image_diagram 1 E₁
  set γ₂ : Strand k → ℝ → ℂ := fun a η => γ a (κ' η) with hγ₂
  have hγ₂s : ∀ a, ContDiff ℝ ∞ (γ₂ a) := fun a => (hγ.1 a).comp hκ'.contDiff_radius
  have hγκ : ∀ a, EqOn (γ a) (fun r => γ₂ a (κ r)) J := fun a r hr => by
    simp only [hγ₂, hinv r hr]
  have hE₂c : E₂.surface.carrier = sheetPoints T γ₂ (Icc c 1) := by
    rw [← hE₂.2.1, hE₁c, ← himg, ← hact.image_sheetPoints, ← sheetPoints_congr hγκ]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinders_iff)
  have hE₂f : E₂.surface.frames = sheetBases T γ₂ (Icc c 1) := by
    rw [← hE₂.2.2.1, hE₁f, ← himg, ← hact.image_sheetBases hγ₂s,
      ← sheetBases_congr (γ' := fun a r => γ₂ a (κ r)) hJI hγ.1
        (fun a => (hγ₂s a).comp hκ.contDiff_radius) hγκ]
    rfl
  have hE₂n : E₂.surface.normal = sheetVectors T γ₂ U (Icc c 1) := by
    rw [← hE₂.2.2.2, hE₁n, ← himg, ← hact.image_sheetVectors,
      ← sheetVectors_congr hγκ (fun _ _ _ => rfl)]
  have hsplit : Icc c 1 = Icc (1 / 2 : ℝ) 1 ∪ Icc c (1 / 2) := by
    rw [union_comm, Icc_union_Icc_eq_Icc hc2.le (by norm_num)]
  -- the turned product
  set n' : Strand k → ℤ := fun a => n (π.onStrands.symm a)
  have hcst : IsBraidPath (1 : CablePerm k) (fun (a : Strand k) (_ : ℝ) => a.point) := by
    refine ⟨fun _ => contDiff_const, fun a => ⟨rfl, ?_⟩, fun a _ _ => a.norm_point_lt,
      fun a b _ _ hi he => Strand.point_injective hi he⟩
    obtain ⟨i, j | j⟩ := a <;> rfl
  obtain ⟨En, hEn', hEnc, hEnf, hEnn⟩ := hcst.exists_fieldDiagram T
    (V := fun a r => TwistModel.turnVec (n' a) r) (fun a => hturn _)
    (fun a r _ => mul_ne_zero Complex.I_ne_zero (Complex.exp_ne_zero _))
    fun a => ⟨(turnVec_ends _).1 _ (by norm_num), (turnVec_ends _).2⟩
  have htw : TwistModel.IsTwisted T n' En := by
    refine ⟨hEn', hEnc, hEnn.trans (Set.ext fun x => exists_congr fun a => ?_)⟩
    constructor
    · rintro ⟨r, θ, hr, rfl⟩
      exact ⟨a.direction * θ, r, hr, (radialField_parallelField ..).symm⟩
    · rintro ⟨t, r, hr, rfl⟩
      refine ⟨r, a.direction * t, hr, ?_⟩
      rw [TwistModel.turnField, radialField_parallelField]
      have h2 : a.direction * (a.direction * t) = t := by
        rcases a.direction_eq with e | e <;> simp [e]
      simp only [strandSheet, strandSheetField]
      rw [h2]
  -- the braid
  set c' : ℝ := 1 / (2 * b) with hc'
  have hc'I : c' ∈ Ioo (1 / 2 : ℝ) 1 := by
    constructor
    · rw [hc', lt_div_iff₀ (by positivity)]; linarith [hb.2]
    · rw [hc', div_lt_one (by positivity)]; linarith [hb.1]
  have hcc : 1 / 2 * c' = c := by rw [hc, hc']; field_simp; norm_num
  obtain ⟨G, G', φ, φ', hφ, hφ', -, hGback, hGforth⟩ :=
    exists_isRadialChange (a := 1 / 2) (b := c') ⟨by norm_num, by norm_num⟩
      ⟨by linarith [hc'I.1], hc'I.2⟩
  set γb : Strand k → ℝ → ℂ := fun a r => γ₂ a (1 / 2 * φ r) with hγb
  have hκ'b : κ' (1 / 2) = b := hκ'.map_radius
  have hrange : ∀ r ∈ J, κ' (1 / 2 * φ r) ∈ J := fun r hr => by
    have h := hφ.mapsTo hr
    rw [hlin' _ (by linarith [hc'I.1, h.1]) (by linarith [h.2])]
    constructor
    · have := mul_le_mul_of_nonneg_left h.1 hb0.le
      rw [hc', mul_div_assoc', mul_one, div_eq_div_iff (by positivity) two_ne_zero |>.2
        (by ring : b * 2 = 1 * (2 * b))] at this
      linarith
    · nlinarith [h.2, hb.2]
  have hpath : IsBraidPath π γb := by
    refine ⟨fun a => (hγ₂s a).comp (contDiff_const.mul hφ.contDiff_radius), fun a => ⟨?_, ?_⟩,
      fun a r hr => hγ.2.2.1 a _ (hrange r hr),
      fun a a' r hr => hγ.2.2.2 a a' _ (hrange r hr)⟩
    · simp only [hγb, hγ₂, hφ.map_radius, hcc, hlin' c hc0.le hc2.le]
      rw [show 2 * b * c = 1 / 2 by rw [hc]; field_simp; norm_num]
      exact (hγ.2.1 a).1
    · simp only [hγb, hγ₂, hφ.map_one, mul_one, hκ'b, hrest a b ⟨le_rfl, hb.2.le⟩]
      exact (hγ.2.1 a).2
  obtain ⟨Eb, hEb⟩ := hpath.exists_isBraidDiagram T
  obtain ⟨Eb', hEb', -⟩ :=
    (isBallIsotopy_of_supportedFamily hφ.supported).exists_image_diagram 1 Eb
  have hφimg : φ '' J = Icc c' 1 :=
    Subset.antisymm hφ.mapsTo.image_subset fun η hη => ⟨φ' η, hφ'.mapsTo hη, hGforth η hη⟩
  have hactG : ActsOnRays (G 1) φ J :=
    ⟨(hφ.supported.contDiff 1).differentiable (by simp), hφ.contDiff_radius,
      hφ.deriv_pos (by norm_num) (by norm_num) hc'I.2,
      fun r hr => hφ.eventually_apply_smul (by linarith [hr.1])⟩
  set γs : Strand k → ℝ → ℂ := fun a η => γ₂ a (1 / 2 * η) with hγs
  have hγss : ∀ a, ContDiff ℝ ∞ (γs a) := fun a => (hγ₂s a).comp (contDiff_const.mul contDiff_id)
  have hbc : Eb'.surface.carrier = sheetPoints T γs (Icc c' 1) := by
    rw [← hEb'.2.1, hEb.2.1, ← hφimg, ← hactG.image_sheetPoints]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinders_iff)
  have hbf : Eb'.surface.frames = sheetBases T γs (Icc c' 1) := by
    rw [← hEb'.2.2.1, hEb.2.2.1, ← hφimg, ← hactG.image_sheetBases hγss]
    rfl
  have hbn : Eb'.surface.normal = sheetVectors T γs (fun _ _ => Complex.I) (Icc c' 1) := by
    rw [← hEb'.2.2.2, hEb.2.2.2, ← hφimg, ← hactG.image_sheetVectors]
    exact congrArg _ (Set.ext fun _ => mem_strandCylinderField_iff)
  -- the changed diagram is the braid inserted into the turned product
  have hhalf : (fun η : ℝ => 1 / 2 * η) '' Icc c' 1 = Icc c (1 / 2) := by
    rw [image_mul_left_Icc (by norm_num) hc'I.2.le, hcc, mul_one]
  have hs := actsOnRays_smul (show (0 : ℝ) < 1 / 2 by norm_num) (Icc c' 1)
  have hball : ∀ p ∈ closedBall (0 : E4) 1, (En.ball ()).toFun p = (1 / 2 : ℝ) • p := hEn'
  have htan : ∀ q : TangentBundle (𝓡 4) E4, q.proj ∈ closedBall (0 : E4) 1 →
      tangentMap (𝓡 4) (𝓡 4) (En.ball ()).toFun q =
        tangentMap (𝓡 4) (𝓡 4) (fun x : E4 => (1 / 2 : ℝ) • x) q := fun q hq => by
    have he : fderiv ℝ (fun x : E4 => (1 / 2 : ℝ) • x) q.proj =
        (1 / 2 : ℝ) • ContinuousLinearMap.id ℝ E4 :=
      ((hasFDerivAt_id q.proj).fun_const_smul (1 / 2 : ℝ)).fderiv
    rw [tangentMap_euclidean_apply, tangentMap_euclidean_apply,
      hEn'.fderiv_eq (mem_closedBall_zero_iff.1 hq), hball _ hq, he]
  have hUI : ∀ a, EqOn (fun _ : ℝ => Complex.I) (fun η => U a (1 / 2 * η)) (Icc c' 1) :=
    fun a η hη => ((turnVec_ends _).1 _ (by linarith [hη.2])).symm
  have hout : ∀ a, EqOn (γ₂ a) (fun _ => (π.onStrands a).point) (Icc (1 / 2 : ℝ) 1) :=
    fun a η hη => by
      show γ a (κ' η) = _
      rw [hrest a _ (hκ'.mapsTo hη)]
      exact (hγ.2.1 a).2
  have hUout : ∀ a, EqOn (U a) (fun η => TwistModel.turnVec (n' (π.onStrands a)) η)
      (Icc (1 / 2 : ℝ) 1) := fun a η _ => by simp [hU, n']
  obtain ⟨hrc, hrf, hrn⟩ := sheets_relabel (T := T) π (fun (a : Strand k) (_ : ℝ) => a.point)
    (fun a η => TwistModel.turnVec (n' a) η) (Icc (1 / 2 : ℝ) 1)
  have hunion : Surface.IsUnionAlong (En.ball ()) En.surface Eb'.surface E₂.surface := by
    refine ⟨?_, ?_, ?_⟩
    · rw [hE₂c, hsplit, sheetPoints_union, hEnc, sheetPoints_congr hout, hrc, ← hhalf,
        ← hs.image_sheetPoints]
      congr 1
      · exact (Set.ext fun _ => mem_strandCylinders_iff).symm
      · rw [image_congr fun p hp => hball p (Eb'.carrier_subset' hp), hbc]
    · rw [hE₂f, hsplit, sheetBases_union, hEnf, sheetBases_congr hJI hγ₂s (fun _ => contDiff_const)
        hout, hrf, ← hhalf, ← hs.image_sheetBases hγ₂s]
      congr 1
      rw [image_congr (g := Prod.map (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / 2 : ℝ) • x)
          (tangentMap (𝓡 4) (𝓡 4) fun x : E4 => (1 / 2 : ℝ) • x)) fun q hq => Prod.ext
        (htan q.1 (Eb'.carrier_subset' (Eb'.surface.proj_mem_carrier_of_mem_frames hq).1))
        (htan q.2 (Eb'.carrier_subset' (Eb'.surface.proj_mem_carrier_of_mem_frames hq).2)), hbf]
    · rw [hE₂n, hsplit, sheetVectors_union, hEnn, sheetVectors_congr hout hUout, hrn, ← hhalf,
        ← hs.image_sheetVectors]
      congr 1
      rw [image_congr fun q hq => htan q (Eb'.carrier_subset'
        (Eb'.surface.proj_mem_carrier_of_mem_normal hq)), hbn,
        sheetVectors_congr (fun _ _ _ => rfl) hUI]
  have hins : ∀ j, ∀ p ∈ closedBall (0 : E4) 1,
      (E₂.ball j).toFun p = (En.ball ()).toFun ((Eb'.ball j).toFun p) := fun _ p hp => by
    have hn : ‖(1 / 2 : ℝ) • p‖ ≤ 1 / 2 := by
      rw [norm_smul]
      norm_num
      linarith [mem_closedBall_zero_iff.1 hp]
    rw [hball _ (ball_subset_closedBall (Eb'.image_subset' _ (mem_image_of_mem _ hp))),
      hE₂.1 () p hp, hE₁ p hp, hκ.apply_of_le _ (hn.trans hb.1.le), hEb'.1 () p hp, hEb.1 p hp,
      hφ.apply_of_le _ hn]
    simp only [smul_smul]
    congr 1
    rw [hc']
    field_simp
  calc cabledValue A E (fun _ => d) (fun _ => v)
      = cabledValue A E₁ (fun _ => d) (fun _ => v) := (cabledValue_eq_of_isIsotopicRel hiso _ _).symm
    _ = cabledValue A E₂ (fun _ => d) (fun _ => v) :=
        (cabledValue_eq_of_isImageUnder hκ.supported hE₂ _ _).symm
    _ = cabledValue A En (fun _ => Eb'.surface.degree N fun _ => d)
          (fun _ => A.evaluate Eb' (fun _ => d) fun _ => v) :=
        cabledValue_of_oneBall Eb' En E₂ hins hunion _ _
    _ = cabledValue A Eb' (fun _ => d) (fun _ => v) := by
        rw [hT k n' En htw, cabledValue_eq Eb']
    _ = cabledValue A Eb (fun _ => d) (fun _ => v) :=
        cabledValue_eq_of_isImageUnder hφ.supported hEb' _ _
    _ = _ := cabledValue_isBraid (b := ⟨π, γb, hpath⟩) hEb.isBraid d v

end Lasagna

end
