import Canon.GaussDiagram.Formula.LongKnot
import Canon.Lemmas.Tangle.RigidCollar

/-!
# Isotopies of long knots are ambient

Long knots are isotopic when a smooth family of long knots, constant outside a compact set,
joins them. By isotopy extension this is the same as being carried into each other by an isotopy
of `ℝ³` that is fixed outside a compact set.

## Main results

* `Knot.LongKnot.isClosedEmbedding`: a long knot is a closed embedding of the line.
* `Knot.LongKnot.isotopic_iff_exists_ambient`: isotopic long knots are those that a compactly
  supported ambient isotopy carries into each other.
-/

open Set Function Topology Filter
open scoped ContDiff

namespace Knot.LongKnot

/-- The distance of a point of the fixed line from the origin. -/
theorem norm_line (t : ℝ) : ‖line t‖ = |t| := by
  simp [line, EuclideanSpace.norm_eq, Fin.sum_univ_three, Real.sqrt_sq_eq_abs]

/-- A long knot is a closed embedding of the line in `ℝ³`: it is injective, and proper as it is a
straight line near both ends. -/
theorem isClosedEmbedding (K : LongKnot) : IsClosedEmbedding K := by
  obtain ⟨R, hR⟩ := K.eq_line'
  have hcont := K.contDiff'.continuous
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap hcont K.injective'
    (isProperMap_iff_tendsto_cocompact.2 ⟨hcont, ?_⟩).isClosedMap
  rw [← Metric.cobounded_eq_cocompact, ← Metric.cobounded_eq_cocompact,
    ← tendsto_norm_atTop_iff_cobounded]
  refine (tendsto_norm_cobounded_atTop (E := ℝ)).congr' ?_
  filter_upwards [(tendsto_norm_cobounded_atTop (E := ℝ)).eventually_ge_atTop R] with t ht
  rw [hR t ht, norm_line, Real.norm_eq_abs]

/-- Isotopy of long knots is ambient isotopy: `K` and `K'` are isotopic exactly when a smooth
family of diffeomorphisms of `ℝ³`, which starts at the identity and is the identity outside one
ball, carries `K` to `K'`. -/
theorem isotopic_iff_exists_ambient (K K' : LongKnot) : K.Isotopic K' ↔
    ∃ H : ℝ → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
      ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 3) => H p.1 p.2) ∧ (∀ x, H 0 x = x) ∧
      (∀ u, ∃ G, ContDiff ℝ ∞ G ∧ LeftInverse G (H u) ∧ RightInverse G (H u)) ∧
      (∃ r : ℝ, ∀ u x, r ≤ ‖x‖ → H u x = x) ∧ ∀ t, H 1 (K t) = K' t := by
  constructor
  · rintro ⟨F, hF, ⟨R, hR⟩, rfl, rfl⟩
    obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (s := Icc (0 : ℝ) 1 ×ˢ Icc (-R) R) hF.continuous.continuousOn
    have hM' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, M < ‖F u t‖ → R ≤ |t| := fun u hu t ht => by
      by_contra hlt
      exact absurd (hM (u, t) ⟨hu, abs_le.1 (not_le.1 hlt).le⟩) (not_le.2 ht)
    let N : ℝ := max |M| |R|
    have hMN : M ≤ N := (le_abs_self M).trans (le_max_left _ _)
    have hRN : R ≤ N := (le_abs_self R).trans (le_max_right _ _)
    have hN : 0 ≤ N := (abs_nonneg M).trans (le_max_left _ _)
    let f : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) := ⟨N + 1, N + 2, by linarith, by linarith⟩
    have hu : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
    obtain ⟨H, hH, hfix, hcarry⟩ :=
      IsotopyExtension.exists_isAmbientIsotopyRel_of_family_of_cutoff (I := Unit)
      (fun _ => Icc (-(N + 2)) (N + 2)) (fun _ s t => F (Real.smoothTransition s) t)
      (fun _ => hF.comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd))
      (fun s => isCompact_iUnion fun _ => isCompact_Icc.image (F _).contDiff'.continuous)
      (fun s _ t₁ _ ε hε => by
        have h := (F (Real.smoothTransition s)).isClosedEmbedding.isInducing.nhds_eq_comap t₁
        obtain ⟨U, hU, hsub⟩ := mem_comap.1 (h ▸ Metric.ball_mem_nhds t₁ hε)
        exact ⟨U, hU, fun _ t' _ ht' => ⟨t', hsub ht', fun _ => rfl⟩⟩)
      (fun s _ t _ => (F _).deriv_ne_zero' t) (lam := f) f.contDiff
      (fun s₀ _ t _ hlam s => by
        have hlt : N + 1 < ‖F (Real.smoothTransition s₀) t‖ := by
          by_contra hle
          exact hlam (f.one_of_mem_closedBall (mem_closedBall_zero_iff.2 (not_lt.1 hle)))
        have ht := hM' _ (hu s₀) t (by linarith)
        exact (hR _ t ht).trans (hR _ t ht).symm)
    refine ⟨H, hH.1, hH.2.1, fun u => (hH.2.2 u).1, ⟨N + 2, fun u x hx => hfix u x ?_⟩, fun t => ?_⟩
    · exact f.zero_of_le_dist (by rwa [dist_zero_right])
    · by_cases ht : t ∈ Icc (-(N + 2)) (N + 2)
      · simpa using hcarry () t ht
      · have ht' : N + 2 < |t| := by
          by_contra hle
          exact ht (abs_le.1 (not_lt.1 hle))
        have hRt : R ≤ |t| := by linarith
        rw [hR 0 t hRt, hR 1 t hRt]
        exact hfix 1 _ (f.zero_of_le_dist (by
          rw [dist_zero_right, norm_line]
          exact ht'.le))
  · rintro ⟨H, hH, h0, hinv, ⟨r, hr⟩, h1⟩
    obtain ⟨R, hR⟩ := K.eq_line'
    have hu : ∀ u, ContDiff ℝ ∞ (H u) := fun u => hH.comp (contDiff_const.prodMk contDiff_id)
    have heq : ∀ u t, max R r ≤ |t| → H u (K t) = line t := fun u t ht => by
      rw [hR t (le_of_max_le_left ht)]
      exact hr u _ ((le_of_max_le_right ht).trans (norm_line t).ge)
    refine ⟨fun u => ⟨fun t => H u (K t), (hu u).comp K.contDiff', fun t hd => ?_, ?_, max R r,
      heq u⟩, hH.comp (contDiff_fst.prodMk (K.contDiff'.comp contDiff_snd)), ⟨max R r, heq⟩,
      LongKnot.ext fun t => h0 _, LongKnot.ext h1⟩
    · obtain ⟨G, hG, hl, -⟩ := hinv u
      refine K.deriv_ne_zero' t ?_
      have hK : K.toFun = G ∘ fun t => H u (K t) := funext fun t => (hl (K t)).symm
      rw [hK, fderiv_comp_deriv (f := fun t => H u (K t)) t (hG.differentiable (by simp) _)
        (((hu u).comp K.contDiff').differentiable (by simp) t)]
      exact (congrArg _ hd).trans (map_zero _)
    · obtain ⟨G, -, hl, -⟩ := hinv u
      exact hl.injective.comp K.injective'

end Knot.LongKnot
