import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.Cone
import Canon.Lemmas.FurtherNotions.WeightFiltration.TorusQuotient.ZariskiClosure

/-!
# The cone of a torus quotient is Zariski closed

The cone over the quotient of a closed set by a torus is Zariski closed when the orbits meet a
compact set: the lines through a compact set that does not contain the origin form a closed set.

## Main statements

* `FurtherNotions.WeightFiltration.closure_cone_subset`: the cone over a compact set.
* `FurtherNotions.WeightFiltration.isZariskiClosed_insert_quotCone`: the cone of a torus quotient.
-/

open MvPolynomial Topology

namespace FurtherNotions.WeightFiltration

/-- The lines through a compact set that does not contain the origin form a closed set. -/
theorem closure_cone_subset {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {S : Set V}
    (hS : IsCompact S) (h0 : (0 : V) ∉ S) :
    closure {w | ∃ c : ℂˣ, ∃ s ∈ S, w = (c : ℂ) • s} ⊆
      {w | ∃ c : ℂˣ, ∃ s ∈ S, w = (c : ℂ) • s} ∪ {0} := by
  intro w hw
  obtain ⟨δ, hδ, hδS⟩ : ∃ δ > 0, ∀ s ∈ S, δ ≤ ‖s‖ := by
    obtain rfl | hne := S.eq_empty_or_nonempty
    · exact ⟨1, one_pos, by simp⟩
    · obtain ⟨s, hs, hmin⟩ := hS.exists_isMinOn hne continuous_norm.continuousOn
      exact ⟨‖s‖, norm_pos_iff.2 fun h => h0 (h ▸ hs), hmin⟩
  have hK : IsClosed ((fun p : ℂ × V => p.1 • p.2) ''
      (Metric.closedBall 0 ((‖w‖ + 1) / δ) ×ˢ S)) :=
    (((isCompact_closedBall _ _).prod hS).image (by fun_prop)).isClosed
  have hsub : Metric.ball w 1 ∩ {w | ∃ c : ℂˣ, ∃ s ∈ S, w = (c : ℂ) • s} ⊆
      (fun p : ℂ × V => p.1 • p.2) '' (Metric.closedBall 0 ((‖w‖ + 1) / δ) ×ˢ S) := by
    rintro _ ⟨hv, c, s, hs, rfl⟩
    refine ⟨(c, s), ⟨mem_closedBall_zero_iff.2 ((le_div_iff₀ hδ).2 ?_), hs⟩, rfl⟩
    calc ‖(c : ℂ)‖ * δ ≤ ‖(c : ℂ)‖ * ‖s‖ := by gcongr; exact hδS s hs
      _ = ‖(c : ℂ) • s‖ := (norm_smul _ _).symm
      _ ≤ ‖w‖ + 1 := by
        have := norm_le_norm_add_norm_sub w ((c : ℂ) • s)
        rw [mem_ball_iff_norm'] at hv
        linarith
  obtain ⟨⟨c, s⟩, ⟨-, hs⟩, rfl⟩ := closure_minimal hsub hK
    (Metric.isOpen_ball.inter_closure ⟨Metric.mem_ball_self one_pos, hw⟩)
  obtain rfl | hc := eq_or_ne c 0
  · exact Or.inr (zero_smul ℂ s)
  · exact Or.inl ⟨Units.mk0 c hc, s, hs, rfl⟩

variable {ι J : Type*} [Fintype J] [DecidableEq J] {ψ : ι → J → ℤ}

/-- The monomials are continuous. -/
theorem continuous_quotMap (N : ℕ) : Continuous (quotMap ψ N) := by
  refine continuous_pi fun ⟨a, o⟩ => ?_
  cases o <;> simp only [quotMap] <;> fun_prop

/-- **The cone of a torus quotient is Zariski closed**, together with the origin, when the set is
closed where the torus acts freely and its orbits meet a compact set. -/
theorem isZariskiClosed_insert_quotCone [Finite ι] {N : ℕ} (hN : ∀ i j, ψ i j ≤ N) (hN0 : N ≠ 0)
    {Y : Set (ι → ℂ)} (hT : ∀ t, ∀ y ∈ Y, torusAct ψ t y ∈ Y)
    (h0 : ∀ y ∈ Y, ∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) {P : Set (MvPolynomial ι ℂ)}
    (hP : ∀ y : ι → ℂ, (∀ j, ∃ i, ψ i = Pi.single j 1 ∧ y i ≠ 0) →
      (y ∈ Y ↔ ∀ p ∈ P, eval y p = 0))
    {K : Set (ι → ℂ)} (hK : IsCompact K) (hKY : K ⊆ Y) (hYK : ∀ y ∈ Y, ∃ t, torusAct ψ t y ∈ K) :
    IsZariskiClosed (quotCone ψ N Y ∪ {0}) := by
  choose Q hQ using exists_equations_chart hN hN0 hT hP
  have hA : IsZariskiClosed
      {w : QuotIndex ψ → ℂ | ∀ a, w (a, none) = 0 ∨ ∀ q ∈ Q a, eval w q = 0} :=
    ⟨⋃ a, (X (a, none) * ·) '' Q a, fun w => by
      simp only [Set.mem_iUnion, forall_exists_index, Set.mem_ofPred_eq]
      rw [forall_comm]
      refine forall_congr' fun a => ?_
      rw [Set.forall_mem_image]
      simp only [map_mul, eval_X, mul_eq_zero, forall_or_left]⟩
  have hB : IsZariskiClosed {w : QuotIndex ψ → ℂ | ∀ a : Frame ψ, w (a, none) = 0} :=
    ⟨Set.range fun a => X (a, none), fun w => by simp⟩
  have hC : IsZariskiClosed ({0} : Set (QuotIndex ψ → ℂ)) :=
    ⟨Set.range X, fun w => by rw [Set.forall_mem_range]; simp only [eval_X]; exact funext_iff⟩
  have hAB : quotCone ψ N Y = {w | ∀ a, w (a, none) = 0 ∨ ∀ q ∈ Q a, eval w q = 0} \
      {w | ∀ a : Frame ψ, w (a, none) = 0} := by
    ext w
    refine ⟨fun hw => ⟨fun a => or_iff_not_imp_left.2 fun h => (hQ a w h).1 hw, fun h => ?_⟩,
      fun ⟨hw, hw'⟩ => ?_⟩
    · obtain ⟨a, ha⟩ := exists_ne_zero_of_mem_quotCone h0 hw
      exact ha (h a)
    · obtain ⟨a, ha⟩ := not_forall.1 hw'
      exact (hQ a w ha).2 ((hw a).resolve_left ha)
  have hcone : quotCone ψ N Y = {w | ∃ c : ℂˣ, ∃ s ∈ quotMap ψ N '' K, w = (c : ℂ) • s} := by
    ext w
    refine ⟨?_, fun ⟨c, _, ⟨y, hy, rfl⟩, h⟩ => ⟨c, y, hKY hy, h⟩⟩
    rintro ⟨c, y, hy, rfl⟩
    obtain ⟨t, ht⟩ := hYK y hy
    refine ⟨c * (∏ j, t j ^ N)⁻¹, _, ⟨_, ht, rfl⟩, ?_⟩
    rw [quotMap_torusAct hN, smul_smul, Units.val_mul, mul_assoc, Units.inv_mul, mul_one]
  have := Fintype.ofFinite (QuotIndex ψ)
  rw [hAB]
  refine hA.sdiff_union hB hC ?_
  rw [← hAB, hcone]
  refine closure_cone_subset (hK.image (continuous_quotMap N)) ?_
  rintro ⟨y, hy, h⟩
  obtain ⟨a, ha⟩ := exists_ne_zero_of_mem_quotCone (N := N) h0 ⟨1, y, hKY hy, rfl⟩
  rw [h, smul_zero] at ha
  exact ha rfl

end FurtherNotions.WeightFiltration
