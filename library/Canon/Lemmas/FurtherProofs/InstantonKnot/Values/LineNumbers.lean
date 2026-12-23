/-
The numbers for other line elements on a circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Equivalence.ClosedDimension
import Canon.Lemmas.FurtherProofs.InstantonKnot.OddTori.CircleMetrics
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.MetricPath
import Canon.Lemmas.FurtherProofs.InstantonKnot.Wall.LineRegular

/-!
# The numbers for other line elements on a circle

Let a bundle over the product of a closed surface and the flat torus be odd over the fibres.  The
second circle of the torus gets another line element, which is not shorter.  If the area of the
surface is large compared with the charge and the new length, then the numbers stay the same.

## Main result

* `FurtherProofs.InstantonKnot.QuaternionBundle.HasNumbers.of_line`
-/

open scoped Manifold ContDiff Real
open Set Manifold MeasureTheory Function
open FurtherProofs.PropertyP (FormSpace)
open Manifold (FlatTorus)

noncomputable section

namespace FurtherProofs.InstantonKnot

/-- A path from the constant line element to the function `w`. -/
private theorem exists_path {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w) (hw0 : ∀ t, 0 < w t)
    (hw1 : Periodic w 1) (hL : 1 ≤ ∫ t in 0..1, w t) :
    ∃ v : ℝ × ℝ → ℝ, ContDiff ℝ ∞ v ∧ (∀ z, 0 < v z) ∧ (∀ s, Periodic (fun t => v (s, t)) 1) ∧
      (∀ t, v (0, t) = 1) ∧ (∀ t, v (1, t) = w t) ∧
        ∀ s, ∫ t in 0..1, v (s, t) ∈ Icc 1 (∫ t in 0..1, w t) := by
  let θ (s : ℝ) : ℝ := Real.smoothTransition s
  have hθ (s : ℝ) : 0 ≤ θ s ∧ θ s ≤ 1 :=
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hθ' : ContDiff ℝ ∞ fun z : ℝ × ℝ => θ z.1 :=
    Real.smoothTransition.contDiff.comp contDiff_fst
  refine ⟨fun z => 1 - θ z.1 + θ z.1 * w z.2, (contDiff_const.sub hθ').add
    (hθ'.mul (hw.comp contDiff_snd)), fun z => ?_, fun s t => by simp only [hw1 t],
    fun t => by simp [θ], fun t => by simp [θ], fun s => ?_⟩
  · obtain ⟨h1, h2⟩ := hθ z.1
    rcases h1.eq_or_lt with h1 | h1
    · simp [← h1]
    · have h3 := mul_pos h1 (hw0 z.2)
      linarith
  · have h1 : Continuous fun t => θ s * w t := continuous_const.mul hw.continuous
    rw [intervalIntegral.integral_add (by simp) (h1.intervalIntegrable 0 1),
      intervalIntegral.integral_const_mul]
    simp only [intervalIntegral.integral_const, sub_zero, one_smul]
    constructor <;> nlinarith [hθ s]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {B : Type*} [TopologicalSpace B] [ChartedSpace H B] [IsManifold I ∞ B]
  [MeasurableSpace B] [BorelSpace B] [T2Space B] [CompactSpace B] [ConnectedSpace B]
  {S : MetricFrame I B 2} {T : MetricFrame (I.prod (𝓡 2)) (B × FlatTorus 2) 4}
  {κ : B × FlatTorus 2 → ℝ} {F : QuaternionBundle T}

/-- **The numbers for another line element** on the second circle are the same, if the area of the
surface is large. -/
theorem QuaternionBundle.HasNumbers.of_line (hTS : T.frame = (S.prod squareTorus).frame)
    (hT : T.HasPlaneFactor κ) (hF : ∀ x, F.IsOddTorus fun z => (x, FlatTorus.proj !₂[z.1, z.2]))
    (hd : ∀ A, F.IsConnection A → (0 : Perturbation F).problem.HasDimension ((), A) 4)
    (hq : ∫ x, F.chargeDensity 0 x ∂T.volume < 2 * π ^ 2) {w : ℝ → ℝ} (hw : ContDiff ℝ ∞ w)
    (hw0 : ∀ t, 0 < w t) (hw1 : Periodic w 1) (hL : 1 ≤ ∫ t in 0..1, w t)
    (hc : 100 * π * (1 + (∫ t in 0..1, w t) ^ 2) ^ 2 * ∫ x, F.chargeDensity 0 x ∂T.volume <
      S.volume.real univ) {G : T.Stretch}
    (hG : ∀ x y, G.toFun (x, FlatTorus.proj y) = Matrix.diagonal ![1, 1, 1, (w (y 1))⁻¹])
    {β : B × FlatTorus 2 → PiLp 2 fun _ : Fin 4 => PiLp 2 fun _ : Fin 4 => ℝ}
    (hβ : IsClosedBivector T β) {p q : ℝ} (h : F.HasNumbers β p q) :
    (F.stretch G).HasNumbers (T.carryBivector (T.stretch G) β) p q := by
  have : ConnectedSpace (FlatTorus 2) := inferInstanceAs (ConnectedSpace (UnitAddTorus (Fin 2)))
  obtain ⟨v, hv, hv0, hv1, hv2, hv3, hvL⟩ := exists_path hw hw0 hw1 hL
  obtain ⟨g, hg, hg'⟩ := exists_isSmoothFamily_diagonal hTS hv hv0 hv1
  have h0 (x) : (g 0).toFun x = 1 := by
    obtain ⟨x, y⟩ := x
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    rw [hg', hv2, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> simp
  obtain rfl : g 1 = G := by
    refine MetricFrame.Stretch.ext (funext fun x => ?_)
    obtain ⟨x, y⟩ := x
    obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective y
    rw [hg', hG, hv3]
  refine QuaternionBundle.HasNumbers.of_metrics hg (fun k hk => ?_) hq (fun s _ A hA => ?_) hβ
    (h.stretch (fun x => ?_) hβ)
  · obtain ⟨x⟩ : Nonempty B := inferInstance
    exact (hF x).source_ne_univ k hk
  · refine QuaternionBundle.isRegularPoint_of_surjective (((F.isEquivalence_stretch (G := g s)
      isCompact_univ fun x h => (h (mem_univ x)).elim).hasDimension_iff F.isConnection_zero
        hA.isConnection).2 (hd _ F.isConnection_zero)) (hT.surjective_of_line hTS
          (hg' s) (v := fun t => v (s, t)) (hv.comp (contDiff_const.prodMk contDiff_id))
            (fun t => hv0 (s, t)) (hv1 s) hF hA ?_)
    obtain ⟨h2, h3⟩ := hvL s
    refine lt_of_lt_of_le ?_ (le_mul_of_one_le_left measureReal_nonneg h2)
    rcases le_or_gt 0 (∫ x, F.chargeDensity 0 x ∂T.volume) with h4 | h4
    · refine lt_of_le_of_lt ?_ hc
      gcongr
    · exact (mul_neg_of_pos_of_neg (by positivity) h4).trans_le measureReal_nonneg
  · rw [h0]
    exact one_mem _

end FurtherProofs.InstantonKnot
