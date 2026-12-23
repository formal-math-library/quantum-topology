/-
Surfaces which cross the neck of a closed sum.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.CrossingIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.RegularNecks
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.SurfaceSquares
import Canon.Lemmas.FurtherProofs.InstantonKnot.Moduli.ProperIntegral
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.ClosedSums

/-!
# Surfaces which cross the neck of a closed sum

Let a surface cross the neck of a closed sum.  The integral of the square of its form over the
anti-self-dual connections changes little if the surface is cut off in the middle of a long neck.

## Main result

* `FurtherProofs.InstantonKnot.ClosedSum.exists_abs_integral_le`
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Filter Module
open FurtherProofs.PropertyP (FormSpace halfCut)

noncomputable section

namespace FurtherProofs.InstantonKnot

open QuaternionBundle

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E₁ : Type*} [NormedAddCommGroup E₁]
  [NormedSpace ℝ E₁] [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} [I₁.Boundaryless] {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace H₁ X] [IsManifold I₁ ∞ X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [SigmaCompactSpace X] [TopologicalSpace Y] [ChartedSpace H₁ Y] [IsManifold I₁ ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] [T2Space Y] [SigmaCompactSpace Y] {K : SliceDatum J}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [T2Space M] [CompactSpace M] {L : Half I₁ X K 1} {R : Half I₁ Y K (-1)}

/-- **Two copies of a surface which crosses the neck** of a closed sum.  Their integral changes
little if the surface is cut off in the middle of a long neck. -/
theorem ClosedSum.exists_abs_integral_le (S : ClosedSum I M L R)
    (hX : ∀ U : Set X, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < L.ends.time y)
    (hY : ∀ U : Set Y, IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < R.ends.time y)
    (hE : finrank ℝ E = 4) (hE₁ : finrank ℝ E₁ = 4) (hE' : finrank ℝ E' = 3)
    (hL : L.ends.IsRegularUpTo 0 4) (hR : R.ends.IsRegularUpTo 0 4)
    (hS : ∀ᶠ n in atTop, ∀ A, (S.bundle n).IsSolution 0 A →
      (0 : Perturbation (S.bundle n)).IsRegularPoint 4 A) :
    ∃ a₀ : ℝ, ∀ a > a₀, ∀ {b : ℝ}, 3 ≤ b → ∀ (θ' : L.ends.SliceFields a b)
      (θ'' : R.ends.SliceFields a b) (c : ℝ) {δ : ℝ}, 0 < δ → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n in atTop,
        ∀ θ : (S.bundle n).ConnectionField ((S.neck n).sliceIrreducibles (S.bundle n) L.ends a)
          univ, (S.neck n).IsJointField θ' θ'' θ →
            ∀ o : ((0 : Perturbation (S.bundle n)).family Unit).Signs univ, o.IsInvariant →
              ((0 : Perturbation (S.bundle n)).family Unit).IsProperAt () →
              |(0 : Perturbation (S.bundle n)).problem.integral univ o.sgn
                (((θ.surfaceForm fun _ => surfaceBivector c).wedge
                  (θ.surfaceForm fun _ => surfaceBivector c) -
                (θ.surfaceForm fun x =>
                  surfaceBivector (c * (S.neck n).sideCut (m - 5 / 4) x)).wedge
                (θ.surfaceForm fun x =>
                  surfaceBivector (c * (S.neck n).sideCut (m - 5 / 4) x))).onPairs Unit)| ≤ δ := by
  have h := S.isStretching
  have hP := h.eventually_isRegularUpTo hX hY hE hE₁ hE₁ hE' hL hR (by norm_num) (by norm_num)
    fun n => ⟨fun _ _ => .one, ⟨0, isEmptyElim⟩, 0, Perturbation.isLocalOver_zero, Empty.rec⟩
  obtain ⟨a₁, h1⟩ := h.exists_hasVelocityBound () hX hY hE hE₁ hE₁ hE' (x := isEmptyElim)
    (y := isEmptyElim) (d := 2 + 2) (by norm_num) hL hR S.exists_hasPlaneFactor
      L.exists_hasPlaneFactor.choose_spec R.exists_hasPlaneFactor.choose_spec fun n =>
        ⟨2 * (n + 1), by push_cast; rfl⟩
  obtain ⟨a₂, h2⟩ := h.eventually_mem_sliceIrreducibles hX hY hE hE₁ hE₁ hE' (d := 4) (by norm_num)
    hL hR
  refine ⟨max 3 (max a₁ a₂), fun a ha b hb θ' θ'' c δ hδ => ?_⟩
  simp only [gt_iff_lt, max_lt_iff] at ha
  obtain ⟨ha3, ha1, ha2⟩ := ha
  obtain ⟨D, B, h1⟩ := h1 a ha1 hb θ' θ'' c
  obtain ⟨m₀, h3⟩ := h.exists_lintegral_value_le () hX hY hE hE₁ hE₁ hE' (d := 2 + 2) (by norm_num)
    hL hR hP (x := isEmptyElim) (y := isEmptyElim) D B (ENNReal.ofReal_pos.2 hδ)
  refine ⟨max m₀ (D + 2), fun m hm => ?_⟩
  filter_upwards [h1 m ((le_max_right _ _).trans hm), h2 a ha2, h3 m ((le_max_left _ _).trans hm),
    hS] with n h1 h2 h3 hS θ hθ o ho hp
  obtain ⟨κ₀, hκ₀⟩ := S.exists_hasPlaneFactor n
  have h𝒟 (A) (hA : (S.bundle n).IsSolution 0 A) :
      A ∈ (S.neck n).sliceIrreducibles (S.bundle n) L.ends a :=
    h2 _ A (((S.ends n).solutions_ofDimension_eq (P := 0) hS (Sum.rec isEmptyElim isEmptyElim)).ge
      ⟨Perturbation.isSolution_problem_iff.2 hA, trivial⟩)
  have hb (β : M → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ) : (S.bundle n).IsBasic
      ((S.neck n).sliceIrreducibles (S.bundle n) L.ends a) (θ.surfaceForm β) :=
    ConnectionField.isBasic_surfaceForm isOpen_univ (subset_univ _) fun A hA u hu =>
      (h.joinsEnds n).gaugeTransform_mem_sliceIrreducibles ha3 hA hu
  have h4 := θ.isExtDeriv_surfaceForm_of_isClosedBivector isOpen_univ (subset_univ _)
    (hκ₀.isClosedBivector c)
  have h5 {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) :
      ContMDiff I 𝓘(ℝ) ∞ fun x => halfCut (n + 1 + f x - (m - 5 / 4)) :=
    PropertyP.contDiff_halfCut.comp_contMDiff ((contMDiff_const.add hf).sub contMDiff_const)
  have h6 := θ.isExtDeriv_surfaceForm isOpen_univ (subset_univ _) (hκ₀.isBivector
    (f := fun x => c * (S.neck n).sideCut (m - 5 / 4) x) (contMDiff_const.mul
      ((h5 (S.neck n).isNeckTime.contMDiff).add (h5 (S.neck n).swap.isNeckTime.contMDiff)))
        (.of_compactSpace _))
  have h7 := ((S.ends n).integral_eq_and_integrable Perturbation.hasSmoothBounds_zero.isSmoothTerm
    hp ho h𝒟 (Sum.rec isEmptyElim isEmptyElim) hS (((hb _).wedge (hb _)).add
      (((hb _).wedge (hb _)).const_smul (-1))) ((h4.wedge h4).add
        ((h6.leibniz h6).const_smul (-1)))).1
  have h8 (Ω₁ Ω₂ : SectionForm M FormSpace (2 + 2)) : Ω₁ + (-1 : ℝ) • Ω₂ = Ω₁ - Ω₂ :=
    funext fun A => AlternatingMap.ext fun a => by
      show Ω₁ A a + -1 * Ω₂ A a = Ω₁ A a - Ω₂ A a
      ring
  rw [h8] at h7
  rw [← Complex.ofReal_inj.1 h7, ← ENNReal.ofReal_le_ofReal_iff hδ.le, ← Real.enorm_eq_ofReal_abs]
  exact (enorm_integral_le_lintegral_enorm _).trans (h3 _ (h1 θ hθ) _)

end FurtherProofs.InstantonKnot
