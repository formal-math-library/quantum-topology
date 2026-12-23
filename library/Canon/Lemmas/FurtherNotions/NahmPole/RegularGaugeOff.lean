/-
A gauge in which a solution is polyhomogeneous at the boundary off a closed set.
-/
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.ShrinkingLemma
import Canon.Lemmas.FurtherNotions.NahmPole.GaugeLimit
import Canon.Lemmas.FurtherNotions.NahmPole.GlobalGaugeStep
import Canon.Lemmas.FurtherNotions.NahmPole.PoleWindowAt
import Canon.Lemmas.FurtherNotions.NahmPole.RegularAt

/-!
# Regular gauges off a closed set

A solution with the Nahm pole at the boundary points off a closed set is made polyhomogeneous at
all of them by infinitely many gauge transformations, each supported near a boundary point and
locally finitely many off the closed set.

## Main results

* `FurtherNotions.NahmPole.exists_locallyFinite_cover`: countable covers by compact sets.
* `FurtherNotions.NahmPole.exists_regular_gauge_off`: the gauge transformation.
-/

open Set Filter Gauge KapustinWitten KapustinWitten.StatementNotions
open scoped Manifold ContDiff Topology Matrix Matrix.Norms.Frobenius

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherNotions.NahmPole

universe w

/-- **Locally finite covers.**  Given a neighbourhood of every point of a closed set, countably many
compact sets cover the closed set, each inside an open set inside one of the neighbourhoods, and
these open sets are locally finite. -/
theorem exists_locallyFinite_cover {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SigmaCompactSpace X] {S : Set X} (hS : IsClosed S) (hne : S.Nonempty)
    {N : X → Set X} (hN : ∀ x ∈ S, N x ∈ 𝓝 x) :
    ∃ (c : ℕ → X) (K O : ℕ → Set X), (∀ m, c m ∈ S ∧ IsCompact (K m) ∧ K m ⊆ O m ∧ IsOpen (O m) ∧
      O m ⊆ N (c m)) ∧ S ⊆ ⋃ m, K m ∧ LocallyFinite O := by
  have hC : ∀ x ∈ S, ∃ C, C ∈ 𝓝 x ∧ C ⊆ N x ∧ IsCompact C := fun x hx =>
    local_compact_nhds (hN x hx)
  choose! C hC using hC
  obtain ⟨α, c, r, hc, hcov, hfin⟩ := refinement_of_locallyCompact_sigmaCompact_of_nhds_basis_set hS
    fun x hx => (nhds_basis_opens x).restrict_subset (hC x hx).1
  obtain ⟨v, hv, -, hvr⟩ := exists_subset_iUnion_closure_subset hS (fun a => (hc a).2.1.2)
    (fun x _ => hfin.point_finite x) hcov
  have hα : Countable α := countable_univ_iff.1
    (hfin.countable_univ fun a => ⟨c a, (hc a).2.1.1⟩)
  obtain ⟨e, he⟩ := Countable.exists_injective_nat α
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨Function.extend e c fun _ => x₀, Function.extend e (fun a => closure (v a)) fun _ => ∅,
    Function.extend e r fun _ => ∅, fun m => ?_, fun x hx => ?_, fun x => ?_⟩
  · by_cases hm : ∃ a, e a = m
    · obtain ⟨a, rfl⟩ := hm
      simp only [he.extend_apply]
      exact ⟨(hc a).1, (hC _ (hc a).1).2.2.of_isClosed_subset isClosed_closure
        ((hvr a).trans (hc a).2.2), hvr a, (hc a).2.1.2, (hc a).2.2.trans (hC _ (hc a).1).2.1⟩
    · simp only [Function.extend_apply' _ _ _ hm]
      exact ⟨hx₀, isCompact_empty, subset_rfl, isOpen_empty, empty_subset _⟩
  · obtain ⟨a, ha⟩ := mem_iUnion.1 (hv hx)
    exact mem_iUnion.2 ⟨e a, by rw [he.extend_apply]; exact subset_closure ha⟩
  · obtain ⟨V, hV, hf⟩ := hfin x
    refine ⟨V, hV, (hf.image e).subset fun m hm => ?_⟩
    by_cases h : ∃ a, e a = m
    · obtain ⟨a, rfl⟩ := h
      exact ⟨a, by simpa only [mem_ofPred_eq, he.extend_apply] using hm, rfl⟩
    · simp [Function.extend_apply' _ _ _ h] at hm

/-- Unitary matrices are bounded. -/
theorem exists_norm_le_of_isCompactSimpleUnitaryGroup {n : Type*} [Fintype n] [DecidableEq n]
    {G : Submonoid (Matrix n n ℂ)} (hG : IsCompactSimpleUnitaryGroup G) :
    ∃ B : ℝ, ∀ a ∈ G, ‖a‖ ≤ B := by
  refine ⟨(∑ _i : n, ∑ _j : n, (1 : ℝ)) ^ (1 / 2 : ℝ), fun a ha => ?_⟩
  rw [Matrix.frobenius_norm_def]
  refine Real.rpow_le_rpow (by positivity) (Finset.sum_le_sum fun i _ => Finset.sum_le_sum
    fun j _ => ?_) (by norm_num)
  exact Real.rpow_le_one (norm_nonneg _)
    (entry_norm_bound_of_unitary (hG.mem_unitaryGroup a ha) i j) (by norm_num)

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {t : Fin 3 → Matrix n n ℂ} {F : Fields P}

/-- **Regular gauges off a closed set.**  A solution on a compact manifold with the Nahm pole at the
boundary points off a closed set is gauge equivalent to one that is polyhomogeneous near them. -/
theorem exists_regular_gauge_off [CompactSpace W] [T2Space W] (hG : IsCompactSimpleUnitaryGroup G)
    (ht : IsPrincipalTriple G t) (hsol : IsSolution g o F) {Z : Set W} (hZ : IsClosed Z)
    (hwin : ∀ x ∈ (𝓡∂ 4).boundary W, x ∉ Z → HasPoleWindow g o t F x) :
    ∃ F' : Fields P, IsGaugeEquivalent F F' ∧
      ∀ x ∈ (𝓡∂ 4).boundary W, x ∉ Z → HasPoleWindow g o t F' x ∧ IsRegularAt F' x := by
  obtain ⟨𝒰⟩ := nonempty_atlas P o
  rcases ((𝓡∂ 4).boundary W \ Z).eq_empty_or_nonempty with h0 | ⟨x₀, hx₀⟩
  · exact ⟨F, .refl F, fun x hx hxZ => (h0.subset ⟨hx, hxZ⟩).elim⟩
  have hbd : IsClosed ((𝓡∂ 4).boundary W) := ModelWithCorners.isClosed_boundary (n := ∞) (by simp)
  set Y := Z ∩ (𝓡∂ 4).boundary W with hY
  have hYo : IsOpen Yᶜ := (hZ.inter hbd).isOpen_compl
  have hH := (𝓡∂ 4).secondCountableTopology
  have hsc : SecondCountableTopology W :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 4) W
  have hlc : LocallyCompactSpace (Yᶜ : Set W) := hYo.locallyCompactSpace
  have hstep : ∀ x : (Yᶜ : Set W), (x : W) ∈ (𝓡∂ 4).boundary W → HasPoleWindow g o t F x :=
    fun x hx => hwin x hx fun hxZ => x.2 ⟨hxZ, hx⟩
  choose! N hN hxN hstep using fun x hx => (hstep x hx).exists_regular_step 𝒰 hG ht
  obtain ⟨c, K, O, hKO, hK, hO⟩ := exists_locallyFinite_cover
    (S := {x : (Yᶜ : Set W) | (x : W) ∈ (𝓡∂ 4).boundary W}) (hbd.preimage continuous_subtype_val)
    ⟨⟨x₀, fun h => hx₀.2 h.1⟩, hx₀.1⟩ (N := fun x => Subtype.val ⁻¹' N x)
    fun x hx => ((hN x hx).preimage continuous_subtype_val).mem_nhds (hxN x hx)
  let T := {q : Fields P × ℝ // IsSolution g o q.1 ∧ IsClose q.2 F q.1 ∧ 0 < q.2}
  have hnext : ∀ (m : ℕ) (q : T), ∃ (q' : T)
      (h : (interiorBundle P).IsomorphismOn (interiorBundle P) univ) (M : Set W),
      Carries h q.1.1 q'.1.1 ∧ (IsClosed M ∧ M ⊆ Subtype.val '' O m ∧
        IsSmallGauge 𝒰 h M ((1 / 2) ^ m)) ∧
      (∀ y ∈ (𝓡∂ 4).boundary W, y ∈ Subtype.val '' K m → IsRegularAt q'.1.1 y) ∧
      ∀ y ∈ (𝓡∂ 4).boundary W, IsRegularAt q.1.1 y → IsRegularAt q'.1.1 y := by
    rintro m ⟨⟨F₁, ε₁⟩, hs, hcl, hε₁⟩
    obtain ⟨hcm, hKm, hKOm, hOm, hON⟩ := hKO m
    obtain ⟨h, F₂, M, ε₂, hca, hcl₂, hε₂, hM, hr, hk⟩ := hstep (c m) hcm F₁ ε₁ hs hcl hε₁
      (Subtype.val '' K m) (hKm.image continuous_subtype_val)
      (image_subset_iff.2 (hKOm.trans hON)) (Subtype.val '' O m)
      (hYo.isOpenMap_subtype_val _ hOm) (image_mono hKOm) ((1 / 2) ^ m) (by positivity)
    exact ⟨⟨⟨F₂, min ε₁ ε₂⟩, hca.isSolution hs, (hcl.mono (min_le_left _ _)).trans
      (hcl₂.mono (min_le_right _ _)), lt_min hε₁ hε₂⟩, h, M, hca, hM, hr, hk⟩
  choose next h M hca hM hr hk using hnext
  let q : ℕ → T := Nat.rec ⟨⟨F, 1⟩, hsol, .refl 1 F, one_pos⟩ next
  have hq : ∀ m, q (m + 1) = next m (q m) := fun _ => rfl
  obtain ⟨B, hB⟩ := exists_norm_le_of_isCompactSimpleUnitaryGroup hG
  have hOY : ∀ m, M m (q m) ⊆ Yᶜ := fun m => (hM m (q m)).2.1.trans (Subtype.coe_image_subset _ _)
  obtain ⟨F', hF', hlim⟩ := exists_limit_fields (F := fun m => (q m).1.1) (h := fun m => h m (q m))
    (M := fun m => M m (q m)) (η := fun m => (1 / 2) ^ m) (fun m => (hM m (q m)).2.2)
    (hasCurves hG) (fun m => hca m (q m)) summable_geometric_two (fun m => by positivity) hB
    (Z := Y) inter_subset_right (fun m => (hM m (q m)).1)
    (fun m => disjoint_left.2 fun x hx => hOY m hx) fun x hx => by
      obtain ⟨V, hV, hf⟩ := hO ⟨x, hx⟩
      refine ⟨Subtype.val '' V, hYo.isOpenMap_subtype_val.image_mem_nhds hV, hf.subset ?_⟩
      rintro m ⟨y, hy, z, hz, rfl⟩
      obtain ⟨z', hz', he⟩ := (hM m (q m)).2.1 hy
      exact ⟨z, Subtype.val_injective he ▸ hz', hz⟩
  refine ⟨F', hF', fun x hx hxZ => ?_⟩
  have hxY : x ∉ Y := fun h => hxZ h.1
  obtain ⟨l, hl⟩ := mem_iUnion.1 (hK (show (⟨x, hxY⟩ : (Yᶜ : Set W)) ∈ _ from hx))
  have hreg : ∀ m ≥ l + 1, IsRegularAt (q m).1.1 x := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => exact hr l (q l) x hx ⟨_, hl, rfl⟩
    | succ m _ ih => exact hk m (q m) x hx ih
  obtain ⟨V, hV, hxV, L, hL⟩ := hlim x hxY
  have hs := (q (max L (l + 1))).2
  exact ⟨((hwin x hx hxZ).of_isClose hG hs.1 hs.2.1 hs.2.2).congr hG (hF'.isSolution hsol) hV hxV
    fun i y hy => hL _ (le_max_left _ _) i y hy,
    (hreg _ (le_max_right _ _)).congr hV hxV fun i y hy => hL _ (le_max_left _ _) i y hy⟩

end FurtherNotions.NahmPole

end
