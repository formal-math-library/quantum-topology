/-
The preliminary integral of a framed knot and its push-off as a sum over words of pairs of edges.
-/
import Canon.Lemmas.Kontsevich.Pushoff.Pairings
import Canon.Lemmas.ChordDiagram.Order
import Canon.Lemmas.ChordDiagram.Endpoints

/-!
# The integral of a framed knot and its push-off as a sum over words

Let the push-off `K'` of a framed knot `K` have the same edges as `K`. The value of a linear
functional on the chord diagrams at the part of degree `m` of the integral `Z(K, K_ε)` is a sum,
over the words of `m` pairs of an edge of `K` and an edge of `K'`, of absolutely convergent
integrals over the decreasing sequences of heights (`Kontsevich.Pushoff.apply_term_eq`). Unlike for
one knot the diagram of a word depends on the heights: a foot on `K` and a foot on `K'` on one edge
can change their order.
-/

open ChordDiagram MeasureTheory Set

noncomputable section

namespace Kontsevich

namespace Pushoff

open Invariance

variable {m : ℕ} {K : Knot.FramedLink (EuclideanSpace ℝ (Fin 3)) 1} {ε : ℝ} {K₀ K' : Knot3}
  {M : Picture} {ζ : Fin M.c → ℝ → ℂ} {s : Fin (M.c + 1) → ℝ}

/-- The diagram of a word of `m` chords has `m` chords. -/
theorem order_mixedDiagram (w : Fin m → Fin M.c × Fin M.c) (τ : Fin m → ℝ) :
    (mixedDiagram K₀ K' s w τ).order = m :=
  order_ofEndpoints _

/-- The integrand of a word stays integrable when it is multiplied by a function of its diagram. -/
theorem integrable_mixedIntegrand_mul (hP : M.PresentsBy K₀ s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) {δ : ℝ} (hδ : 0 < δ)
    (hd : ∀ x y, δ ≤ ‖K₀ 0 x - K' 0 y‖) (w : Fin m → Fin M.c × Fin M.c) (g : OnCircles 1 → ℂ) :
    Integrable fun τ => mixedIntegrand M ζ w τ * g (mixedDiagram K₀ K' s w τ) := by
  refine (integrable_mixedIntegrand hP hP' hδ hd w).mul_bdd
    (c := ∑ D ∈ OnCircles.ofOrder 1 m, ‖g D‖)
    (measurable_mixedDiagram hP hP' w g).aestronglyMeasurable
    (Filter.Eventually.of_forall fun τ => ?_)
  exact Finset.single_le_sum (f := fun D => ‖g D‖) (fun D _ => norm_nonneg _)
    (OnCircles.mem_ofOrder.2 (order_mixedDiagram w τ))

/-- **The preliminary framed integral as a sum over words.** -/
theorem apply_term_eq (hP : M.PresentsBy K.toLink s)
    (hP' : Picture.PresentsBy { M with pos := ζ } K' s) (hK' : K' 0 = K.shiftPoint ε) {δ : ℝ}
    (hδ : 0 < δ) (hd : ∀ x y, δ ≤ ‖K.toFun 0 x - K' 0 y‖) (φ : Space ℂ 1 →ₗ[ℂ] ℂ) :
    φ (preliminaryFramedIntegral.term K ε m) = ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m *
      ∑ w : Fin m → Fin M.c × Fin M.c, (wordSign M.up w : ℂ) *
        ∫ τ in {τ : Fin m → ℝ | StrictAnti τ}, mixedIntegrand M ζ w τ *
          φ (Space.of ℂ (mixedDiagram K.toLink K' s w τ)) := by
  classical
  have hlev : preliminaryFramedIntegral.levels K ε m =
      {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K.toLink (τ j)} := by
    ext τ
    exact and_congr_right fun _ => forall_congr' fun j => isRegularLevel_iff hP hP' hK' _
  have hL := hP.measurableSet_regular m
  have hint : ∀ (w : Fin m → Fin M.c × Fin M.c) (g : OnCircles 1 → ℂ), IntegrableOn
      (fun τ => (wordSign M.up w : ℂ) * (mixedIntegrand M ζ w τ *
        g (mixedDiagram K.toLink K' s w τ)))
      {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K.toLink (τ j)} := fun w g =>
    ((integrable_mixedIntegrand_mul hP hP' hδ hd w g).const_mul _).integrableOn
  obtain ⟨g, hg⟩ : ∃ g : OnCircles 1 → OnCircles 1 → ℂ, ∀ D E, g D E = if E = D then 1 else 0 :=
    ⟨_, fun _ _ => rfl⟩
  -- the coefficient of a diagram
  have hcoef : ∀ D : OnCircles 1, preliminaryFramedIntegral.coefficient K ε m D =
      ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ w : Fin m → Fin M.c × Fin M.c,
        ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K.toLink (τ j)},
          (wordSign M.up w : ℂ) * (mixedIntegrand M ζ w τ *
            g D (mixedDiagram K.toLink K' s w τ)) := by
    intro D
    unfold preliminaryFramedIntegral.coefficient
    rw [hlev]
    congr 1
    refine (setIntegral_congr_fun hL fun τ hτ => sum_pairings_eq hP hP' hK' hτ.2 D).trans ?_
    refine Eq.trans (setIntegral_congr_fun hL fun τ _ => Finset.sum_congr rfl fun w _ => ?_)
      (integral_finsetSum _ fun w _ => hint w (g D))
    rw [hg]
    split_ifs <;> simp
  -- the sum over the diagrams
  have hterm : preliminaryFramedIntegral.term K ε m = ∑ D ∈ OnCircles.ofOrder 1 m,
      preliminaryFramedIntegral.coefficient K ε m D • Space.of ℂ D := by
    unfold preliminaryFramedIntegral.term
    rw [← finsum_mem_coe_finset]
    refine finsum_congr fun D => finsum_congr_Prop (propext ?_) fun _ => rfl
    exact OnCircles.mem_ofOrder.symm
  have hsum : ∀ E : OnCircles 1, E.order = m →
      ∑ D ∈ OnCircles.ofOrder 1 m, g D E * φ (Space.of ℂ D) = φ (Space.of ℂ E) := by
    intro E hE
    simp only [hg, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq, if_pos (OnCircles.mem_ofOrder.2 hE)]
  calc φ (preliminaryFramedIntegral.term K ε m)
      = ((4 * (Real.pi : ℂ) * Complex.I)⁻¹) ^ m * ∑ w : Fin m → Fin M.c × Fin M.c,
          ∑ D ∈ OnCircles.ofOrder 1 m,
            ∫ τ in {τ : Fin m → ℝ | StrictAnti τ ∧ ∀ j, integral.IsRegularLevel K.toLink (τ j)},
              (wordSign M.up w : ℂ) * (mixedIntegrand M ζ w τ *
                (g D (mixedDiagram K.toLink K' s w τ) * φ (Space.of ℂ D))) := by
        rw [hterm, map_sum, Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun D _ => ?_
        rw [map_smul, smul_eq_mul, hcoef, mul_assoc, Finset.sum_mul]
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← integral_mul_const]
        simp only [mul_assoc]
    _ = _ := by
        congr 1
        refine Finset.sum_congr rfl fun w _ => ?_
        rw [← integral_finsetSum _ fun D _ =>
          hint w fun E => g D E * φ (Space.of ℂ D), ← integral_const_mul]
        simp only [← Finset.mul_sum, hsum _ (order_mixedDiagram w _)]
        refine (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_strictAnti m).nullMeasurableSet (fun τ hτ => hτ.1) ?_).symm
        filter_upwards [measure_eq_zero_iff_ae_notMem.1
          (volume_critical_eq_zero K.toLink s m)] with τ hτ hmem
        obtain ⟨j, hj⟩ : ∃ j, ¬ integral.IsRegularLevel K.toLink (τ j) := by
          by_contra hcon
          exact hmem.2 ⟨hmem.1, fun j => not_not.1 fun hj => hcon ⟨j, hj⟩⟩
        have hdead : ¬ M.Alive (w j).1 (τ j) := fun ha =>
          hj ((hP.isRegularLevel_iff (τ j)).2 ⟨⟨_, ha⟩, fun e he => hτ ⟨j, e, he.symm⟩⟩)
        have h0 : mixedIntegrand M ζ w τ = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ j) (if_neg fun ha => hdead ha.1)
        rw [h0, zero_mul, mul_zero]

end Pushoff

end Kontsevich

end
