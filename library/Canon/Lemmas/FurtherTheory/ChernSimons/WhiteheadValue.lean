/-
The Chern–Simons invariant of the manifold of the Whitehead link is `π² / 4`.
-/
import Canon.FiniteTypeFoundations.ComplexVolume
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.GaugeExistence
import Canon.Lemmas.FiniteTypeFoundations.ComplexVolume.OrientedQuotient
import Canon.Lemmas.FiniteTypeFoundations.SpinLift.Lift
import Canon.Lemmas.FiniteTypeFoundations.WhiteheadTriangulation.Orientation
import Canon.Lemmas.FurtherTheory.ChernSimons.WhiteheadRigidity
import Canon.Lemmas.Hyperbolic.Whitehead.Volume
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The Chern–Simons invariant of the Whitehead link

The octahedron of the Whitehead link has four tetrahedra of shapes `i, -i, -i, i` with signs
`1, -1, -1, 1`, and the flattenings `(-1, 0), (0, 0), (0, 0), (-1, 0)` are strong. The real part
of their signed Rogers sum is `-π² / 4`, so on every oriented manifold with a positive structure
of this group the Chern–Simons invariant is the class of `π² / 4` modulo `π²`: all positive
structures of finite volume, gauges and fundamental domains give it, and there are such data.

## Main results

* `FurtherTheory.ChernSimons.re_sum_octFlattening`: the real part of the sum.
* `FurtherTheory.ChernSimons.chernSimonsClass_eq_pi_sq_div_four`: the class of every gauge.
* `FurtherTheory.ChernSimons.isChernSimonsInvariant_whitehead`: the invariant.
-/

noncomputable section

open Hyperbolic Hyperbolic.UpperHalfSpace Hyperbolic.CompleteStructure MeasureTheory Complex
  FiniteTypeFoundations
open scoped MatrixGroups Real Manifold ComplexConjugate ContDiff

namespace FurtherTheory.ChernSimons

/-- The dilogarithms of `i` and `-i` are complex conjugates. -/
theorem dilog_neg_I : dilog (-I) = conj (dilog I) := by
  simp only [dilog, map_neg]
  rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
    ← integral_conj]
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun t => ?_)
  have h : (1 - (t : ℂ) * I).arg ≠ π := fun e => by
    have := (arg_eq_pi_iff.1 e).1
    simp at this
    linarith
  show log (1 - (t : ℂ) * -I) / t = conj (log (1 - (t : ℂ) * I) / t)
  rw [map_div₀, conj_ofReal, ← log_conj _ h]
  simp

/-- The value of the extended Rogers dilogarithm as a number. -/
def rogersValue (F : FlattenedBloch.Flattening) : ℂ :=
  dilog F.z.1 + log F.z.1 * log (1 - F.z.1) / 2
    + π * I / 2 * (F.q * log F.z.1 + F.p * log (1 - F.z.1)) - (π : ℂ) ^ 2 / 6

/-- The extended Rogers dilogarithm is the class of that number. -/
theorem extendedRogers_eq_mk (F : FlattenedBloch.Flattening) :
    extendedRogers F = QuotientAddGroup.mk (rogersValue F) :=
  rfl

/-- **The real part of the signed sum at the Whitehead link.** -/
theorem re_sum_octFlattening :
    (∑ t : Fin 4, (Whitehead.octSign t : ℂ) * rogersValue (Whitehead.octFlattening t)).re =
      -(π ^ 2 / 4) := by
  simp [Fin.sum_univ_four, rogersValue, Whitehead.octFlattening, Whitehead.octShape,
    Whitehead.octSign, dilog_neg_I, Whitehead.log_one_sub_octShape.1,
    Whitehead.log_one_sub_octShape.2, Complex.log_I, Complex.log_neg_I, sub_neg_eq_add]
  ring

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X}
  {f : UpperHalfSpace → SL(2, ℂ)} {F : Set UpperHalfSpace}

/-- A structure with the group of the Whitehead link has finite volume. -/
theorem volume_ne_top_of_group (h₀ : S.Γ = Hyperbolic.Whitehead.group) : S.volume ≠ ⊤ := by
  rw [Hyperbolic.Whitehead.volume_eq_eight_mul_lobachevsky_of_Γ_eq_group S h₀]
  exact ENNReal.ofReal_ne_top

/-- The integral of every gauge of the model of the Whitehead link over every fundamental domain
is the Rogers sum of the octahedron, modulo `π²`. -/
theorem mk_chernSimonsIntegral_model (hf : Hyperbolic.Whitehead.model.IsGauge f)
    (hF : IsFundamentalDomain Hyperbolic.Whitehead.model.Γ F) :
    (QuotientAddGroup.mk (chernSimonsIntegral f F) :
        ℂ ⧸ AddSubgroup.zmultiples ((π : ℂ) ^ 2)) =
      QuotientAddGroup.mk
        (∑ t : Fin 4, (Whitehead.octSign t : ℂ) * rogersValue (Whitehead.octFlattening t)) := by
  rw [← sum_extendedRogers_eq_chernSimonsIntegral Whitehead.isOriented_model
    Whitehead.isCuspCoordinates (volume_ne_top_of_group rfl) hf hF
    (Whitehead.octData.hasDegreeOne Whitehead.isOriented_model Whitehead.isCuspCoordinates)
    Whitehead.octData.idealization (fun t => Subtype.ext (Whitehead.shape_octData t).symm)
    Whitehead.isStrongFlattening_sign_octData]
  show ∑ t : Fin 4, Whitehead.octData.sign t • extendedRogers (Whitehead.octFlattening t) = _
  rw [QuotientAddGroup.mk_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Whitehead.sign_octData, extendedRogers_eq_mk, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]

/-- The model of the Whitehead link has a gauge and a fundamental domain. -/
theorem exists_gauge_model :
    ∃ (f : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace),
      Hyperbolic.Whitehead.model.IsGauge f ∧
        IsFundamentalDomain Hyperbolic.Whitehead.model.Γ F := by
  obtain ⟨ρ, hρ⟩ := SpinLift.exists_lift_SL2 Whitehead.isOriented_model Whitehead.isCuspCoordinates
  obtain ⟨f, hf⟩ := FiniteTypeFoundations.exists_isGauge Whitehead.isOriented_model
    Whitehead.isCuspCoordinates hρ
  obtain ⟨D, Ω, Λ, hD⟩ :=
    CompleteStructure.exists_smoothData Whitehead.isOriented_model Whitehead.isCuspCoordinates
  exact ⟨f, _, hf, hD.isFundamentalDomain⟩

/-- **The class of every gauge and fundamental domain** of a structure of finite volume whose
group is conjugate to that of the Whitehead link by a Möbius transformation is `π² / 4`. -/
theorem chernSimonsClass_eq_pi_sq_div_four {A : SL(2, ℂ)}
    (hA : S.Γ = Hyperbolic.Whitehead.group.map (MulAut.conj (moebius A)).toMonoidHom)
    (hvol : S.volume ≠ ⊤) (hf : S.IsGauge f) (hF : IsFundamentalDomain S.Γ F) :
    chernSimonsClass f F = ((π ^ 2 / 4 : ℝ) : AddCircle (π ^ 2)) := by
  obtain ⟨f₀, F₀, hf₀, hF₀⟩ := exists_gauge_model
  rw [← chernSimonsClass_eq_of_map Whitehead.isOriented_model Whitehead.isCuspCoordinates
    (volume_ne_top_of_group rfl) hvol hA hf₀ hF₀ hf hF]
  obtain ⟨n, hn⟩ := AddSubgroup.mem_zmultiples_iff.1
    (QuotientAddGroup.eq.1 (mk_chernSimonsIntegral_model hf₀ hF₀))
  refine QuotientAddGroup.eq.2 (AddSubgroup.mem_zmultiples_iff.2 ⟨-n, ?_⟩)
  have e := congrArg Complex.re hn
  simp only [zsmul_eq_mul, ← Complex.ofReal_pow, ← Complex.ofReal_intCast, ← Complex.ofReal_mul,
    Complex.ofReal_re, Complex.add_re, Complex.neg_re] at e
  have e' := e.trans (congrArg (-(chernSimonsIntegral f₀ F₀).re + ·) re_sum_octFlattening)
  rw [zsmul_eq_mul, Int.cast_neg]
  linarith

/-- A gauge of one structure is a gauge of every structure with the same group, and so is a
fundamental domain. -/
theorem exists_gauge_of_group (h₀ : S.Γ = Hyperbolic.Whitehead.group) :
    ∃ (f : UpperHalfSpace → SL(2, ℂ)) (F : Set UpperHalfSpace),
      S.IsGauge f ∧ IsFundamentalDomain S.Γ F := by
  obtain ⟨f, F, hf, hF⟩ := exists_gauge_model
  refine ⟨f, F, ?_, h₀ ▸ hF⟩
  unfold CompleteStructure.IsGauge at hf ⊢
  rw [h₀]
  exact hf

/-- **The Chern–Simons invariant of the Whitehead link.** On an oriented manifold with a positive
structure whose group is that of the Whitehead link, a number is the Chern–Simons invariant
exactly when it is congruent to `π² / 4` modulo `π²`. -/
theorem isChernSimonsInvariant_whitehead {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M]
    {o : Manifold.Orientation (𝓡 3) M} {S : CompleteStructure M} (hS : S.IsPositive o)
    (h₀ : S.Γ = Hyperbolic.Whitehead.group) (c : ℝ) :
    IsChernSimonsInvariant o c ↔
      (c : AddCircle (π ^ 2)) = ((π ^ 2 / 4 : ℝ) : AddCircle (π ^ 2)) := by
  obtain ⟨f, F, hf, hF⟩ := exists_gauge_of_group h₀
  have hvol := volume_ne_top_of_group h₀
  have hone : S.Γ = Hyperbolic.Whitehead.group.map (MulAut.conj (moebius 1)).toMonoidHom := by
    rw [h₀, map_one, map_one]
    exact (Subgroup.map_id _).symm
  refine ⟨fun h => (h.2 S f F hS hvol hf hF).trans
    (chernSimonsClass_eq_pi_sq_div_four hone hvol hf hF), fun hc =>
    ⟨⟨S, f, F, hS, hvol, hf, hF⟩, fun S' f' F' hS' hvol' hf' hF' => ?_⟩⟩
  obtain ⟨A, hA⟩ := exists_moebius_conj_of_isPositive hS h₀ hS'
  rw [h₀] at hA
  rw [hc, chernSimonsClass_eq_pi_sq_div_four hA hvol' hf' hF']

end FurtherTheory.ChernSimons

end
