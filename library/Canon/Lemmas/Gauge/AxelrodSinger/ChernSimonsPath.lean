/-
The path of framings between the Gram-Schmidt framings of two metrics.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.ChernSimons
import Canon.Lemmas.Gauge.AxelrodSinger.FamilyInterface
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Family data between two metrics

The Gram–Schmidt framings of one positive framing for two metrics are both triangular in it with
positive diagonal, so every convex combination of them is a positive framing.  With the convex
combination of the two Levi-Civita connections this gives family data which are constant near both
ends.

## Main results

* `Gauge.AxelrodSinger.contDiffOn_frameConnectionVector`: the connection of a frame is smooth.
* `Gauge.AxelrodSinger.exists_isFamilyData`: the family data.
* `Gauge.AxelrodSinger.exists_isFamilyData_of_framing`: the same starting from any framing, with the
  values of the integral at both ends.
-/

open Set Module Bundle
open scoped Manifold ContDiff

noncomputable section

namespace Gauge.AxelrodSinger

open Manifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The connection of a smooth frame, read in a chart, is smooth. -/
theorem contDiffOn_frameConnectionVector {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (x₀ : M) :
    ContDiffOn ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 3) =>
      (frameConnectionVector he ((extChartAt (𝓡 3) x₀).symm z)).comp
        (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z)
          ((extChartAt (𝓡 3) x₀).symm z))) (extChartAt (𝓡 3) x₀).target := by
  let a : Fin 3 → M → EuclideanSpace ℝ (Fin 3) := fun l x =>
    ∑ i : Fin 3, frameLeviCivitaCoeff he l (i + 1) (i + 2) x • EuclideanSpace.single i 1
  have ha : ∀ l, ContMDiff (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ (a l) := fun l =>
    ContMDiff.sum fun i _ => ((((contMDiff_structureFunction he _ _ _).sub
      (contMDiff_structureFunction he _ _ _)).add
      (contMDiff_structureFunction he _ _ _)).div_const 2).smul contMDiff_const
  have h := isSmoothForm_ofFrame he ha x₀
  refine ((ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := EuclideanSpace ℝ (Fin 3))
    (F := EuclideanSpace ℝ (Fin 3)) (0 : Fin 1)).symm.contDiff.comp_contDiffOn h).congr
    fun z _ => ?_
  refine ContinuousLinearMap.ext fun v => ?_
  set x := (extChartAt (𝓡 3) x₀).symm z
  show frameConnectionVector he x (tangentCoordChange (𝓡 3) x₀ x x v) =
    ∑ l, he.coeff l x (tangentCoordChange (𝓡 3) x₀ x x v) • a l x
  generalize tangentCoordChange (𝓡 3) x₀ x x v = w
  simp only [frameConnectionVector, a, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine (_root_.sum_apply _ _ _).trans (Finset.sum_congr rfl fun i _ => ?_)
  show ((∑ l, frameLeviCivitaCoeff he l (i + 1) (i + 2) x • he.coeff l x) w) •
    EuclideanSpace.single i (1 : ℝ) = _
  refine (congrArg (· • EuclideanSpace.single i (1 : ℝ)) (LinearMap.sum_apply _ _ _)).trans ?_
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun l _ => congrArg (· • EuclideanSpace.single i (1 : ℝ))
    (mul_comm _ _)

/-- The parameter of the path: zero up to `1/3`, one from `2/3` on. -/
def pathParameter (t : ℝ) : ℝ := Real.smoothTransition (3 * t - 1)

/-- The parameter of the path is smooth. -/
theorem contDiff_pathParameter : ContDiff ℝ ∞ pathParameter :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The parameter vanishes up to `1/3`. -/
theorem pathParameter_of_le {t : ℝ} (h : t ≤ 1 / 3) : pathParameter t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The parameter is one from `2/3` on. -/
theorem pathParameter_of_ge {t : ℝ} (h : 2 / 3 ≤ t) : pathParameter t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

variable {f τ₀ τ₁ : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

/-- **Family data between the Gram–Schmidt framings of two metrics**, constant near the ends with
the Levi-Civita connection of the metric there. -/
theorem exists_isFamilyData {o : Manifold.Orientation (𝓡 3) M}
    {g₀ g₁ : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)}
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ)
    (hpos : ∀ p, _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) (f p)
      ((Manifold.Orientation.euclidean 3).toFun 0) = o.toFun p)
    (hτ₀ : IsOrthonormalFraming g₀ o τ₀) (hτ₁ : IsOrthonormalFraming g₁ o τ₁)
    (h₀ : IsGramSchmidtFrame g₀ f (fun i p => τ₀ p (EuclideanSpace.single i 1)))
    (h₁ : IsGramSchmidtFrame g₁ f (fun i p => τ₁ p (EuclideanSpace.single i 1))) :
    ∃ (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)),
      IsFamilyData o τ α ∧
      (∀ t : ℝ, t ≤ 1 / 3 → τ t = τ₀ ∧ ∀ x, α (t, x) = (frameConnectionVector hτ₀.smooth x).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) ∧
      ∀ t : ℝ, 2 / 3 ≤ t → τ t = τ₁ ∧ ∀ x, α (t, x) = (frameConnectionVector hτ₁.smooth x).comp
        (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) := by
  let s : ℝ → ℝ := pathParameter
  have hs : ∀ t, 0 ≤ s t ∧ s t ≤ 1 := fun t =>
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  let L : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] TangentSpace (𝓡 3) p := fun t p =>
    (1 - s t) • (τ₀ p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] TangentSpace (𝓡 3) p) +
      s t • (τ₁ p : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] TangentSpace (𝓡 3) p)
  have hLb : ∀ t p i, L t p (b i) = (1 - s t) • τ₀ p (EuclideanSpace.single i 1) +
      s t • τ₁ p (EuclideanSpace.single i 1) := fun t p i => by
    simp [L, b]
  have hdet : ∀ t p, 0 < (framingBasis f p).det fun i => L t p (b i) := fun t p => by
    refine det_pos_of_triangular _ (fun i => ?_) fun i j hij => ?_
    · rw [hLb, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
      have ha := (repr_pos_of_isGramSchmidtFrame hf h₀ p i).1
      have hb := (repr_pos_of_isGramSchmidtFrame hf h₁ p i).1
      obtain ⟨hs0, hs1⟩ := hs t
      rcases eq_or_lt_of_le hs1 with h | h
      · simpa [h] using hb
      · exact add_pos_of_pos_of_nonneg (mul_pos (sub_pos.2 h) ha) (mul_nonneg hs0 hb.le)
    · rw [hLb, map_add, map_smul, map_smul, Finsupp.add_apply, Finsupp.smul_apply,
        Finsupp.smul_apply, (repr_pos_of_isGramSchmidtFrame hf h₀ p i).2 j hij,
        (repr_pos_of_isGramSchmidtFrame hf h₁ p i).2 j hij, smul_zero, smul_zero, add_zero]
  let τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p := fun t p =>
    linearEquivOfDetNeZero b (framingBasis f p) (L t p) (hdet t p).ne'
  have hτL : ∀ t p v, τ t p v = L t p v := fun t p v =>
    linearEquivOfDetNeZero_apply b (framingBasis f p) (L t p) (hdet t p).ne' v
  let α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := fun q =>
    ((1 - s q.1) • (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        frameConnectionVector hτ₀.smooth q.2) +
      s q.1 • (show EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) from
        frameConnectionVector hτ₁.smooth q.2)).comp
      (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
  refine ⟨τ, α, ⟨fun i => ?_, fun t p => ?_, fun x₀ => ?_⟩, fun t ht => ⟨?_, fun x => ?_⟩,
    fun t ht => ⟨?_, fun x => ?_⟩⟩
  · intro q₀
    refine (Bundle.contMDiffAt_totalSpace).2 ⟨contMDiffAt_snd, ?_⟩
    have hsec : ∀ (τ' : (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p),
        IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
          (fun i p => τ' p (EuclideanSpace.single i 1)) univ →
        ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞
          (fun q : ℝ × M => tangentCoordChange (𝓡 3) q.2 q₀.2 q.2
            (τ' q.2 (EuclideanSpace.single i 1))) q₀ := fun τ' h =>
      ((Bundle.contMDiffAt_section (IB := 𝓡 3) (F := EuclideanSpace ℝ (Fin 3))
        (E := (TangentSpace (𝓡 3) : M → Type _)) (n := ∞)
        (s := fun p => τ' p (EuclideanSpace.single i 1)) q₀.2).1
        ((h.contMDiffOn i).contMDiffAt Filter.univ_mem)).comp q₀ contMDiffAt_snd
    have hcoef : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (fun q : ℝ × M => s q.1) q₀ :=
      contDiff_pathParameter.contMDiff.contMDiffAt.comp q₀ contMDiffAt_fst
    refine ((((contMDiffAt_const (c := (1 : ℝ))).sub hcoef).smul (hsec τ₀ hτ₀.smooth)).add
      (hcoef.smul (hsec τ₁ hτ₁.smooth))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun q => ?_)
    show tangentCoordChange (𝓡 3) q.2 q₀.2 q.2 (τ q.1 q.2 (EuclideanSpace.single i 1)) =
      (1 - s q.1) • tangentCoordChange (𝓡 3) q.2 q₀.2 q.2 (τ₀ q.2 (EuclideanSpace.single i 1)) +
        s q.1 • tangentCoordChange (𝓡 3) q.2 q₀.2 q.2 (τ₁ q.2 (EuclideanSpace.single i 1))
    rw [hτL]
    exact (map_add (tangentCoordChange (𝓡 3) q.2 q₀.2 q.2) _ _).trans (congrArg₂ (· + ·)
      (map_smul (tangentCoordChange (𝓡 3) q.2 q₀.2 q.2) (1 - s q.1)
        (τ₀ q.2 (EuclideanSpace.single i 1)))
      (map_smul (tangentCoordChange (𝓡 3) q.2 q₀.2 q.2) (s q.1)
        (τ₁ q.2 (EuclideanSpace.single i 1))))
  · rw [← hpos p, map_euclidean_eq (τ t) p, map_euclidean_eq f p, eq_comm,
      Basis.orientation_eq_iff_det_pos, Basis.det_reindex]
    refine lt_of_lt_of_eq (hdet t p) (congrArg _ (funext fun i => ?_))
    simp only [Function.comp_apply, Basis.reindex_apply, Equiv.symm_apply_apply]
    rw [framingBasis_apply, hτL]
    simp [b]
  · have hA : ∀ {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
        (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ),
        ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
          (frameConnectionVector he ((extChartAt (𝓡 3) x₀).symm z.2)).comp
            (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm z.2)
              ((extChartAt (𝓡 3) x₀).symm z.2))) (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
      fun he => (contDiffOn_frameConnectionVector he x₀).comp contDiff_snd.contDiffOn
        fun z hz => hz.2
    have hc : ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => s z.1)
        (univ ×ˢ (extChartAt (𝓡 3) x₀).target) :=
      (contDiff_pathParameter.comp contDiff_fst).contDiffOn
    exact (((((contDiffOn_const (c := (1 : ℝ))).sub hc).smul (hA hτ₀.smooth)).add
      (hc.smul (hA hτ₁.smooth))).clm_comp
      (contDiffOn_const (c := ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))))).congr
      fun z _ => rfl
  · funext p
    refine LinearEquiv.ext fun v => (hτL t p v).trans ?_
    simp [L, s, pathParameter_of_le ht]
  · refine ContinuousLinearMap.ext fun v => ?_
    show (1 - pathParameter t) • frameConnectionVector hτ₀.smooth x v.2 +
      pathParameter t • frameConnectionVector hτ₁.smooth x v.2 = _
    rw [pathParameter_of_le ht]
    simp
    rfl
  · funext p
    refine LinearEquiv.ext fun v => (hτL t p v).trans ?_
    simp [L, s, pathParameter_of_ge ht]
  · refine ContinuousLinearMap.ext fun v => ?_
    show (1 - pathParameter t) • frameConnectionVector hτ₀.smooth x v.2 +
      pathParameter t • frameConnectionVector hτ₁.smooth x v.2 = _
    rw [pathParameter_of_ge ht]
    simp
    rfl

/-- Any framing and two metrics give positive orthonormal framings whose
connections compute the integrals of the framing, and family data between them. -/
theorem exists_isFamilyData_of_framing [T2Space M] [CompactSpace M]
    (o : Manifold.Orientation (𝓡 3) M)
    (hf : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun i x => f x (EuclideanSpace.single i 1)) univ)
    (g g' : Bundle.ContMDiffRiemannianMetric (𝓡 3) ∞ (EuclideanSpace ℝ (Fin 3))
      (fun x : M => TangentSpace (𝓡 3) x)) :
    ∃ (τ : ℝ → (p : M) → EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] TangentSpace (𝓡 3) p)
      (α : ℝ × M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
      (h₀ : IsOrthonormalFraming g o (τ 0)) (h₁ : IsOrthonormalFraming g' o (τ 1)),
      IsFamilyData o τ α ∧
      (∀ x v, α (0, x) (0, v) = frameConnectionVector h₀.smooth x v) ∧
      (∀ x v, α (1, x) (0, v) = frameConnectionVector h₁.smooth x v) ∧
      (∀ s, IsGravitationalChernSimons o g f s ↔ s = 1 / (8 * Real.pi ^ 2) *
        integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry h₀.smooth))) ∧
      ∀ s, IsGravitationalChernSimons o g' f s ↔ s = 1 / (8 * Real.pi ^ 2) *
        integral (𝓡 3) o (matrixChernSimonsForm (frameConnectionEntry h₁.smooth)) := by
  obtain ⟨f', hf', hpos, hcs⟩ := exists_positive_framing o hf
  obtain ⟨τ₀, h₀, hg₀, hs₀⟩ := exists_isOrthonormalFraming o hf' hpos g
  obtain ⟨τ₁, h₁, hg₁, hs₁⟩ := exists_isOrthonormalFraming o hf' hpos g'
  obtain ⟨τ, α, hd, hle, hge⟩ := exists_isFamilyData hf' hpos h₀ h₁ hg₀ hg₁
  obtain ⟨e0, hα₀⟩ := hle 0 (by norm_num)
  obtain ⟨e1, hα₁⟩ := hge 1 (by norm_num)
  subst e0 e1
  exact ⟨τ, α, h₀, h₁, hd, fun x v => by rw [hα₀]; rfl, fun x v => by rw [hα₁]; rfl,
    fun s => (hcs g s).trans (hs₀ s), fun s => (hcs g' s).trans (hs₁ s)⟩

end Gauge.AxelrodSinger

end
