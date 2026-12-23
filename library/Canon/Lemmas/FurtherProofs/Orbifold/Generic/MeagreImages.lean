/-
Parameters of solutions which satisfy infinitely many further conditions.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Meagre sets of parameters

An equation depends on a parameter in a normed space, and its linearisation is Fredholm for fixed
parameters.  So near a solution the others are determined by their parameters and finitely many
coordinates.  Let the solutions with a property have parameters which are determined by the other
data of the solution, in arbitrarily many directions in which the equation hardly changes.  Then
these parameters are a nowhere dense set, since a subset of a space of small dimension has no image
of large dimension under a Lipschitz map.  Neither the property nor the set of solutions with this
property has to be smooth.

## Main results

* `FurtherProofs.Orbifold.exists_isGδ_forall_notMem`: generic parameters avoid countably many sets
  whose images are locally meagre.
* `FurtherProofs.Orbifold.exists_isMeagre_image`: the parameters of the solutions with a property.
-/

open Set Filter Module Metric
open scoped Topology

namespace FurtherProofs.Orbifold

/-- Points in a normed space which are determined by few bounded coordinates, in the directions of a
subspace of larger dimension and up to small errors, are nowhere dense. -/
private theorem isNowhereDense_range_of_norm_le {Z P V E : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hVE : finrank ℝ E < finrank ℝ V) {p : Z → P} {e : Z → E} (he : Bornology.IsBounded (range e))
    {τ : P →L[ℝ] V} {σ : V →L[ℝ] P} (hτσ : ∀ v, τ (σ v) = v) {μ : P → ℝ} (hμ : Continuous μ)
    {C θ : ℝ} (hθ : θ < 1) (hσ : ∀ v, μ (σ v) ≤ θ * ‖v‖)
    (h : ∀ z z', ‖τ (p z - p z')‖ ≤ C * ‖e z - e z'‖ + μ (p z - p z')) :
    IsNowhereDense (range p) := by
  rw [IsNowhereDense, eq_empty_iff_forall_notMem]
  intro p₀ hp₀
  have h1 : (fun v => p₀ + σ v) ⁻¹' closure (range p) ∈ 𝓝 (0 : V) :=
    (continuous_const.add σ.continuous).continuousAt.preimage_mem_nhds (by
      simpa using mem_interior_iff_mem_nhds.1 hp₀)
  set s := (fun v => p₀ + σ v) ⁻¹' closure (range p)
  -- limits of the coordinates
  have h2 (v : s) : ∃ (l : Ultrafilter Z) (x : E), Tendsto p l (𝓝 (p₀ + σ v)) ∧
      Tendsto e l (𝓝 x) := by
    obtain ⟨l, hl, hlp⟩ : ∃ l : Ultrafilter P, range p ∈ l ∧ (l : Filter P) ≤ 𝓝 (p₀ + σ v) :=
      mem_closure_iff_ultrafilter.1 v.2
    have : NeBot (comap p l) := comap_neBot_iff.2 fun t ht => by
      obtain ⟨_, ha, z, rfl⟩ := (l.neBot.nonempty_of_mem (inter_mem ht hl))
      exact ⟨z, ha⟩
    obtain ⟨l', hl'⟩ := Ultrafilter.exists_le (comap p l)
    obtain ⟨x, -, hx⟩ := (he.isCompact_closure).ultrafilter_le_nhds (l'.map e)
      (le_principal_iff.2 (mem_map.2 (univ_mem' fun z => subset_closure (mem_range_self z))))
    exact ⟨l', x, ((map_mono hl').trans map_comap_le).trans hlp, hx⟩
  choose l x hp hx using h2
  have h3 (v w : s) : (1 - θ) * ‖(v : V) - w‖ ≤ C * ‖x v - x w‖ := by
    have h4 : Tendsto (fun z : Z × Z => p z.1 - p z.2) (l v ×ˢ l w) (𝓝 (σ (v - w))) := by
      have h5 := ((hp v).comp tendsto_fst).sub ((hp w).comp tendsto_snd)
      rwa [add_sub_add_left_eq_sub, ← map_sub] at h5
    have h5 := le_of_tendsto_of_tendsto' ((τ.continuous.tendsto _).comp h4).norm
      ((((((hx v).comp tendsto_fst).sub ((hx w).comp tendsto_snd)).norm).const_mul C).add
        ((hμ.tendsto _).comp h4)) fun z => h z.1 z.2
    rw [hτσ] at h5
    linarith [hσ (v - w)]
  have h4 : AntilipschitzWith (C / (1 - θ)).toNNReal x := .of_le_mul_dist fun v w => by
    have h5 := (le_div_iff₀' (sub_pos.2 hθ)).2 (h3 v w)
    rw [Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    exact h5.trans ((mul_div_right_comm _ _ _).trans_le
      (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _)))
  have h5 := h4.le_dimH_image univ
  rw [← isometry_subtype_coe.dimH_image, image_univ, Subtype.range_coe, Real.dimH_of_mem_nhds h1,
    ← not_lt] at h5
  exact h5 ((dimH_mono (subset_univ _)).trans_lt (by
    rw [Real.dimH_univ_eq_finrank]
    exact_mod_cast hVE))

/-- **Generic parameters** avoid countably many sets whose images in the space of parameters are
locally meagre. -/
theorem exists_isGδ_forall_notMem {S P : Type*} [TopologicalSpace S] [SecondCountableTopology S]
    [TopologicalSpace P] [BaireSpace P] {π : S → P} {ι : Type*} [Countable ι] {C : ι → Set S}
    (h : ∀ i, ∀ s ∈ C i, ∃ U ∈ 𝓝 s, IsMeagre (π '' (U ∩ C i))) :
    ∃ G : Set P, IsGδ G ∧ Dense G ∧ ∀ i, ∀ s ∈ C i, π s ∉ G := by
  have h1 (i : ι) : IsMeagre (π '' C i) := by
    choose! U hU hUC using h i
    obtain ⟨T, hTC, hT, hCT⟩ := TopologicalSpace.countable_cover_nhdsWithin
      (s := C i) (f := U) fun s hs => mem_nhdsWithin_of_mem_nhds (hU s hs)
    refine IsMeagre.mono ?_ (isMeagre_biUnion hT fun s hs => hUC s (hTC hs))
    rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, hst⟩ := mem_iUnion₂.1 (hCT hs)
    exact mem_iUnion₂.2 ⟨t, ht, s, ⟨hst, hs⟩, rfl⟩
  obtain ⟨G, hGC, hG, hGd⟩ := mem_residual.1 (isMeagre_iUnion h1)
  exact ⟨G, hG, hGd, fun i s hs hsG => hGC hsG (mem_iUnion_of_mem i (mem_image_of_mem π hs))⟩

/-- Two zeros of a map near a point at which its derivative is Fredholm for fixed parameters: their
difference is determined by finitely many coordinates and by the parameters. -/
private theorem exists_eventually_norm_sub_le {P X Y : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y] {F : P × X → Y} {L : P × X →L[ℝ] Y}
    {z₀ : P × X} (hF : HasStrictFDerivAt F L z₀) (hL : (L ∘L .inr ℝ P X).IsFredholm) :
    ∃ (κ : X →L[ℝ] X) (C : ℝ), FiniteDimensional ℝ κ.range ∧ 0 < C ∧ ∀ ε > 0,
      ∀ᶠ z in 𝓝 (z₀, z₀), F z.1 = F z.2 → ‖z.1.2 - z.2.2‖ ≤
        C * (‖κ (z.1.2 - z.2.2)‖ + ‖L (z.1.1 - z.2.1, 0)‖ + ε * ‖z.1.1 - z.2.1‖) := by
  obtain ⟨v, hv⟩ := hL.exists_isQuasiInverse
  refine ⟨v ∘L L ∘L .inr ℝ P X - .id ℝ X, 2 * (1 + ‖v‖), ?_, by positivity, fun ε hε => ?_⟩
  · exact Module.Finite.iff_fg.2
      (LinearMap.FiniteRangeSetoid.equiv_iff_hasFiniteRange.1 hv.1).fg_range
  set κ : X →L[ℝ] X := v ∘L L ∘L .inr ℝ P X - .id ℝ X
  have h0 : 0 < 1 / (2 * (1 + ‖v‖)) := by positivity
  filter_upwards [hF.isLittleO.bound (lt_min hε h0)] with z hz hFz
  rw [hFz, sub_self, zero_sub, norm_neg] at hz
  set p := z.1.1 - z.2.1
  set x := z.1.2 - z.2.2
  have h1 : z.1 - z.2 = (p, x) := rfl
  rw [h1] at hz
  have h2 : x = v (L (p, x)) - v (L (p, 0)) - κ x := by
    have h2 : L (p, x) = L (p, 0) + L (0, x) := by rw [← map_add]; simp
    rw [h2, map_add]
    simp [κ]
  have h3 : ‖x‖ ≤ ‖v‖ * ‖L (p, x)‖ + ‖v‖ * ‖L (p, 0)‖ + ‖κ x‖ := by
    conv_lhs => rw [h2]
    exact (norm_sub_le _ _).trans (add_le_add_left ((norm_sub_le _ _).trans
      (add_le_add (v.le_opNorm _) (v.le_opNorm _))) _)
  have h4 : ‖L (p, x)‖ ≤ ε * ‖p‖ + 1 / (2 * (1 + ‖v‖)) * ‖x‖ :=
    calc _ ≤ min ε (1 / (2 * (1 + ‖v‖))) * (‖p‖ + ‖x‖) := hz.trans
          (mul_le_mul_of_nonneg_left (max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _))
            (lt_min hε h0).le)
      _ ≤ _ := by
          rw [mul_add]
          gcongr
          exacts [min_le_left _ _, min_le_right _ _]
  have h5 : ‖v‖ * (1 / (2 * (1 + ‖v‖)) * ‖x‖) ≤ 1 / 2 * ‖x‖ := by
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    rw [mul_one_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  have h6 := mul_le_mul_of_nonneg_left h4 (norm_nonneg v)
  have h7 := norm_nonneg v
  have h8 := norm_nonneg (κ x)
  have h9 := norm_nonneg (L (p, 0))
  have h10 := mul_nonneg hε.le (norm_nonneg p)
  nlinarith [mul_nonneg h7 h8]

variable {Λ P X Y A : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [FiniteDimensional ℝ Λ] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] [NormedAddCommGroup Y]
  [NormedSpace ℝ Y] [CompleteSpace Y] [NormedAddCommGroup A] [NormedSpace ℝ A]
  [FiniteDimensional ℝ A] {F : (Λ × P) × X → Y} {L : (Λ × P) × X →L[ℝ] Y} {z₀ : (Λ × P) × X}
  (hF : HasStrictFDerivAt F L z₀) (hL : (L ∘L .inr ℝ (Λ × P) X).IsFredholm)
  {R : (Λ × P) × X → A → Prop}
include hF hL

/-- The parameters in `P` of the solutions which satisfy the condition `R` for a coefficient near
`a₀`. -/
private theorem exists_isNowhereDense_image {a₀ : A}
    (h : ∀ n : ℕ, ∃ m > n, ∃ (τ : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (C : ℝ),
      (∀ δ > 0, ∃ σ : EuclideanSpace ℝ (Fin m) →L[ℝ] P, (∀ v, τ (σ v) = v) ∧
        ∀ v, ‖L ((0, σ v), 0)‖ ≤ δ * ‖v‖) ∧
      ∀ ε > 0, ∀ᶠ z in 𝓝 ((z₀, a₀), (z₀, a₀)), R z.1.1 z.1.2 → R z.2.1 z.2.2 →
        ‖τ (z.1.1.1.2 - z.2.1.1.2)‖ ≤ C * (‖z.1.1.2 - z.2.1.2‖ + ‖z.1.1.1.1 - z.2.1.1.1‖ +
          ‖z.1.2 - z.2.2‖) + ε * ‖z.1.1.1.2 - z.2.1.1.2‖) :
    ∃ N ∈ 𝓝 (z₀, a₀), IsNowhereDense ((fun z => z.1.1.2) '' {z ∈ N | F z.1 = 0 ∧ R z.1 z.2}) := by
  obtain ⟨κ, C, hκ, hC, hzero⟩ := exists_eventually_norm_sub_le hF hL
  obtain ⟨m, hm, τ, C', hσ, hR⟩ := h (finrank ℝ (Λ × κ.range × A))
  wlog hC' : 0 ≤ C' generalizing C'
  · refine this |C'| (fun ε hε => ?_) (abs_nonneg _)
    filter_upwards [hR ε hε] with z hz h1 h2
    refine (hz h1 h2).trans ?_
    gcongr
    exact le_abs_self _
  obtain ⟨σ, hτσ, hσL⟩ := hσ (1 / (4 * (1 + C' * C))) (by positivity)
  set ε := 1 / (4 * (1 + C' * C) * (1 + ‖σ‖))
  have hε : 0 < ε := by positivity
  have h0 : Tendsto (fun z : (((Λ × P) × X) × A) × (((Λ × P) × X) × A) => (z.1.1, z.2.1))
      (𝓝 ((z₀, a₀), (z₀, a₀))) (𝓝 (z₀, z₀)) :=
    Continuous.tendsto' (by fun_prop) _ _ rfl
  have h1 := inter_mem (h0.eventually (hzero ε hε)) (hR ε hε)
  rw [nhds_prod_eq, mem_prod_self_iff] at h1
  obtain ⟨N, hN, hNz⟩ := h1
  refine ⟨N ∩ ball (z₀, a₀) 1, inter_mem hN (ball_mem_nhds _ one_pos), ?_⟩
  rw [← Subtype.range_coe (s := {z ∈ N ∩ ball (z₀, a₀) 1 | F z.1 = 0 ∧ R z.1 z.2}), ← range_comp]
  refine isNowhereDense_range_of_norm_le (V := EuclideanSpace ℝ (Fin m)) (E := Λ × κ.range × A)
    (by simpa using hm) (e := fun z => (z.1.1.1.1, ⟨κ z.1.1.2, _, rfl⟩, z.1.2)) ?_ hτσ
    (μ := fun q => C' * C * (‖L ((0, q), 0)‖ + ε * ‖q‖) + ε * ‖q‖) (by fun_prop)
    (C := C' * (C * (1 + ‖L‖ + ε) + 2)) (θ := 1 / 2) (by norm_num) (fun v => ?_) fun z z' => ?_
  · refine isBounded_iff_forall_norm_le.2 ⟨(1 + ‖κ‖) * (‖(z₀, a₀)‖ + 1), ?_⟩
    rintro _ ⟨z, rfl⟩
    have h1 : ‖z.1‖ ≤ ‖(z₀, a₀)‖ + 1 := by
      have h1 := mem_ball_iff_norm.1 z.2.1.2
      linarith [norm_le_norm_add_norm_sub' z.1 (z₀, a₀)]
    have h2 := (norm_fst_le z.1).trans h1
    have h3 := (norm_fst_le z.1.1.1).trans ((norm_fst_le z.1.1).trans h2)
    have h4 := (κ.le_opNorm z.1.1.2).trans
      (mul_le_mul_of_nonneg_left ((norm_snd_le z.1.1).trans h2) (norm_nonneg κ))
    have h5 := mul_nonneg (norm_nonneg κ) (add_nonneg (norm_nonneg (z₀, a₀)) zero_le_one)
    have h6 := (norm_snd_le z.1).trans h1
    rw [norm_prod_le_iff, norm_prod_le_iff]
    refine ⟨?_, ?_, ?_⟩
    · linarith
    · show ‖κ z.1.1.2‖ ≤ _
      linarith [norm_nonneg (z₀, a₀)]
    · linarith
  · have h1 := hσL v
    have h2 := σ.le_opNorm v
    have h3 : 0 < 1 + C' * C := by positivity
    have h4 : 0 < 1 + ‖σ‖ := by positivity
    have h5 : (1 + C' * C) * (1 / (4 * (1 + C' * C)) * ‖v‖) = 1 / 4 * ‖v‖ := by field_simp
    have h6 : (1 + C' * C) * (ε * ((1 + ‖σ‖) * ‖v‖)) = 1 / 4 * ‖v‖ := by
      simp only [ε]
      field_simp
    have h7 := mul_le_mul_of_nonneg_left h1 h3.le
    have h8 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hε.le) h3.le
    have h9 : 0 ≤ (1 + C' * C) * (ε * ‖v‖) := by positivity
    have h10 := norm_nonneg (L ((0, σ v), 0))
    have h11 := norm_nonneg (σ v)
    nlinarith
  · have h1 := hNz (mk_mem_prod z.2.1.1 z'.2.1.1)
    have h2 := h1.1 (z.2.2.1.trans z'.2.2.1.symm)
    have h3 := h1.2 z.2.2.2 z'.2.2.2
    set u : Λ := z.1.1.1.1 - z'.1.1.1.1
    set q : P := z.1.1.1.2 - z'.1.1.1.2
    set E := ‖(z.1.1.1.1, (⟨κ z.1.1.2, _, rfl⟩ : κ.range), z.1.2) -
      (z'.1.1.1.1, (⟨κ z'.1.1.2, _, rfl⟩ : κ.range), z'.1.2)‖
    have hE := norm_prod_le_iff.1 (le_refl E)
    have hE' := norm_prod_le_iff.1 hE.2
    have h4 : ‖u‖ ≤ E := hE.1
    have h5 : ‖κ (z.1.1.2 - z'.1.1.2)‖ ≤ E := by rw [map_sub]; exact hE'.1
    have h6 : ‖z.1.2 - z'.1.2‖ ≤ E := hE'.2
    have h7 : ‖L (z.1.1.1 - z'.1.1.1, 0)‖ ≤ ‖L‖ * E + ‖L ((0, q), 0)‖ := by
      have h7 : ((z.1.1.1 - z'.1.1.1, 0) : (Λ × P) × X) = ((u, 0), 0) + ((0, q), 0) := by
        simp [u, q, Prod.ext_iff]
      rw [h7, map_add]
      refine (norm_add_le _ _).trans (add_le_add_left ((L.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left ?_ (norm_nonneg L))) _)
      simpa [Prod.norm_def] using h4
    have h8 : ‖z.1.1.1 - z'.1.1.1‖ ≤ E + ‖q‖ := norm_prod_le_iff.2
      ⟨h4.trans (le_add_of_nonneg_right (norm_nonneg q)),
        le_add_of_nonneg_left ((norm_nonneg u).trans h4)⟩
    calc _ ≤ _ := h3
      _ ≤ C' * (C * (E + (‖L‖ * E + ‖L ((0, q), 0)‖) + ε * (E + ‖q‖)) + E + E) + ε * ‖q‖ := by
        gcongr
        exact h2.trans (by gcongr)
      _ = C' * (C * (1 + ‖L‖ + ε) + 2) * E + (C' * C * (‖L ((0, q), 0)‖ + ε * ‖q‖) +
          ε * ‖q‖) := by ring

/-- **Solutions which satisfy a further condition** for some coefficient in the compact set `K` have
meagre parameters in `P`, if the condition determines arbitrarily many coordinates of the parameter
by the other data, and the equation hardly changes in their directions. -/
theorem exists_isMeagre_image {K : Set A} (hK : IsCompact K)
    (h : ∀ a ∈ K, ∀ n : ℕ, ∃ m > n, ∃ (τ : P →L[ℝ] EuclideanSpace ℝ (Fin m)) (C : ℝ),
      (∀ δ > 0, ∃ σ : EuclideanSpace ℝ (Fin m) →L[ℝ] P, (∀ v, τ (σ v) = v) ∧
        ∀ v, ‖L ((0, σ v), 0)‖ ≤ δ * ‖v‖) ∧
      ∀ ε > 0, ∀ᶠ z in 𝓝 ((z₀, a), (z₀, a)), R z.1.1 z.1.2 → R z.2.1 z.2.2 →
        ‖τ (z.1.1.1.2 - z.2.1.1.2)‖ ≤ C * (‖z.1.1.2 - z.2.1.2‖ + ‖z.1.1.1.1 - z.2.1.1.1‖ +
          ‖z.1.2 - z.2.2‖) + ε * ‖z.1.1.1.2 - z.2.1.1.2‖) :
    ∃ N ∈ 𝓝 z₀, IsMeagre ((fun z => z.1.2) '' {z ∈ N | F z = 0 ∧ ∃ a ∈ K, R z a}) := by
  choose! N hN hNd using fun a ha => exists_isNowhereDense_image hF hL (h a ha)
  have h1 (a : A) (ha : a ∈ K) : ∃ U ∈ 𝓝 z₀, ∃ V ∈ 𝓝 a, U ×ˢ V ⊆ N a := by
    have h1 := hN a ha
    rwa [nhds_prod_eq, mem_prod_iff] at h1
  choose! U hU V hV hUV using h1
  obtain ⟨t, ht, hKt⟩ := hK.elim_nhds_subcover V hV
  refine ⟨⋂ a ∈ t, U a, (biInter_finset_mem t).2 fun a ha => hU a (ht a ha), ?_⟩
  refine IsMeagre.mono ?_ (isMeagre_biUnion t.countable_toSet fun a ha =>
    (hNd a (ht a ha)).isMeagre)
  rintro _ ⟨z, ⟨hz, hz0, a, ha, hR⟩, rfl⟩
  obtain ⟨b, hb, hab⟩ := mem_iUnion₂.1 (hKt ha)
  exact mem_iUnion₂.2 ⟨b, hb, (z, a), ⟨hUV b (ht b hb) ⟨mem_iInter₂.1 hz b hb, hab⟩, hz0, hR⟩, rfl⟩

end FurtherProofs.Orbifold
