/-
Parallel lifts of continuous maps to the adjoint bundle of a flat connection.
-/
import Canon.Lemmas.Gauge.TorsionExistence.StarFrames
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Parallel lifts

Along a continuous map into a manifold with a flat connection one can carry a vector of the Lie
algebra by parallel sections of the adjoint bundle.  The lift is unique on a connected set with a
given value at one point, and it exists on a compact convex set.

## Main definitions and results

* `Gauge.IsParallelLift A B r γ K σ`: near every point of `K` the function `σ` is a combination
  with constant coefficients of a parallel frame read along `γ`.
* `Gauge.IsParallelLift.eqOn`: uniqueness on connected sets.
* `Gauge.exists_isParallelLift`: existence on compact convex sets.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Filter Metric IsReidemeisterTorsion

set_option maxSynthPendingDepth 3

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  {X : Type*} [TopologicalSpace X]

/-- Near every point of `K` the function `σ` is a combination with constant coefficients of a
parallel frame of `A`, orthonormal for `B`, read along the map `γ`. -/
def IsParallelLift (A : Connection I M G) (B : LinearMap.BilinForm ℝ 𝔸) (r : ℕ) (γ : X → M)
    (K : Set X) (σ : X → 𝔸) : Prop :=
  ∀ x ∈ K, ∃ U : Set M, IsOpen U ∧ γ x ∈ U ∧ ∃ e : Fin r → M → 𝔸, IsParallelFrameOn A B U e ∧
    ∃ c : Fin r → ℝ, ∀ᶠ y in 𝓝[K] x, σ y = ∑ i, c i • e i (γ y)

variable {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {γ : X → M} {K : Set X}
  {σ σ' : X → 𝔸} {U : Set M} {e : Fin r → M → 𝔸} {x : X}

/-- A combination of a parallel frame is a lift where the map stays in its domain. -/
theorem IsParallelFrameOn.isParallelLift (he : IsParallelFrameOn A B U e) (hU : IsOpen U)
    (hγ : MapsTo γ K U) (c : Fin r → ℝ) :
    IsParallelLift A B r γ K fun y => ∑ i, c i • e i (γ y) :=
  fun _ hx => ⟨U, hU, hγ hx, e, he, c, Eventually.of_forall fun _ => rfl⟩

/-- A lift is a lift on every smaller set. -/
theorem IsParallelLift.mono (h : IsParallelLift A B r γ K σ) {K' : Set X} (hK : K' ⊆ K) :
    IsParallelLift A B r γ K' σ := fun x hx => by
  obtain ⟨U, hU, hxU, e, he, c, hc⟩ := h x (hK hx)
  exact ⟨U, hU, hxU, e, he, c, hc.filter_mono (nhdsWithin_mono x hK)⟩

/-- A lift composed with a continuous map is a lift along the composed map. -/
theorem IsParallelLift.comp (h : IsParallelLift A B r γ K σ) {Y : Type*} [TopologicalSpace Y]
    {f : Y → X} {L : Set Y} (hf : ContinuousOn f L) (hLK : MapsTo f L K) :
    IsParallelLift A B r (γ ∘ f) L (σ ∘ f) := fun y hy => by
  obtain ⟨U, hU, hyU, e, he, c, hc⟩ := h (f y) (hLK hy)
  exact ⟨U, hU, hyU, e, he, c, ((hf y hy).tendsto_nhdsWithin hLK).eventually hc⟩

/-- A lift depends on the map only through its values on the set. -/
theorem IsParallelLift.congr_map (h : IsParallelLift A B r γ K σ) {γ' : X → M}
    (hγ : EqOn γ' γ K) : IsParallelLift A B r γ' K σ := fun x hx => by
  obtain ⟨U, hU, hxU, e, he, c, hc⟩ := h x hx
  refine ⟨U, hU, (hγ hx).symm ▸ hxU, e, he, c, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with y hy hyK
  rw [hy, hγ hyK]

/-- The values of a lift are in the Lie algebra. -/
theorem IsParallelLift.mem_span (h : IsParallelLift A B r γ K σ) (hx : x ∈ K) :
    σ x ∈ Submodule.span ℝ (lieAlgebra G) := by
  obtain ⟨U, hU, hxU, e, he, c, hc⟩ := h x hx
  have hxc := hc.self_of_nhdsWithin hx
  rw [hxc]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he.mem_span i _ hxU)

variable [FiniteDimensional ℝ 𝔸] [I.Boundaryless]

/-- In any parallel frame the coordinates of a lift are locally constant, and the lift is their
combination. -/
theorem IsParallelLift.eventually_eq_sum (h : IsParallelLift A B r γ K σ) (hγ : ContinuousOn γ K)
    (he : IsParallelFrameOn A B U e) (hU : IsOpen U) (hx : x ∈ K) (hxU : γ x ∈ U) :
    ∀ᶠ y in 𝓝[K] x, σ y = ∑ i, B (e i (γ x)) (σ x) • e i (γ y) := by
  obtain ⟨V, hV, hxV, f, hf, c, hc⟩ := h x hx
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hconst : ∀ i j, ∀ᶠ z in 𝓝 (γ x), B (e i z) (f j z) = B (e i (γ x)) (f j (γ x)) := by
    intro i j
    have hs := hf.indicator_mem_parallelSections hW inter_subset_right j
    filter_upwards [he.eventually_coord_eq hW inter_subset_left hs i ⟨hxU, hxV⟩,
      hW.mem_nhds ⟨hxU, hxV⟩] with z hz hzW
    have hxW : γ x ∈ U ∩ V := ⟨hxU, hxV⟩
    rwa [Set.indicator_of_mem hzW, Set.indicator_of_mem hxW] at hz
  have hall : ∀ᶠ z in 𝓝 (γ x), z ∈ U ∩ V ∧
      ∀ i j, B (e i z) (f j z) = B (e i (γ x)) (f j (γ x)) :=
    (eventually_mem_set.2 (hW.mem_nhds ⟨hxU, hxV⟩)).and
      (eventually_all.2 fun i => eventually_all.2 fun j => hconst i j)
  have hxc : σ x = ∑ i, c i • f i (γ x) := hc.self_of_nhdsWithin hx
  filter_upwards [hc, (hγ x hx).eventually hall] with y hy hz
  have hmem : σ y ∈ Submodule.span ℝ (lieAlgebra G) := by
    rw [hy]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (hf.mem_span i _ hz.1.2)
  refine (he.sum_smul_eq _ hz.1.1 _ hmem).symm.trans (Finset.sum_congr rfl fun i _ => ?_)
  congr 1
  rw [hy, hxc, map_sum, map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul, map_smul, hz.2 i j]

/-- The inner product of two lifts is locally constant. -/
theorem IsParallelLift.eventually_bilin_eq (h : IsParallelLift A B r γ K σ)
    (h' : IsParallelLift A B r γ K σ') (hγ : ContinuousOn γ K) (hx : x ∈ K) :
    ∀ᶠ y in 𝓝[K] x, B (σ y) (σ' y) = B (σ x) (σ' x) := by
  obtain ⟨U, hU, hxU, e, he, -, -⟩ := h x hx
  have h1 := h.eventually_eq_sum hγ he hU hx hxU
  have h2 := h'.eventually_eq_sum hγ he hU hx hxU
  have e1 := h1.self_of_nhdsWithin hx
  have e2 := h2.self_of_nhdsWithin hx
  filter_upwards [h1, h2, (hγ x hx).eventually (hU.mem_nhds hxU)] with y hy hy' hyU
  rw [hy, hy']
  conv_rhs => rw [e1, e2]
  rw [bilin_sum_smul_sum_smul (he.orthonormal _ hyU),
    bilin_sum_smul_sum_smul (he.orthonormal _ hxU)]

/-- **Uniqueness of lifts.**  On a connected set two lifts that agree at one point are equal. -/
theorem IsParallelLift.eqOn (h : IsParallelLift A B r γ K σ) (h' : IsParallelLift A B r γ K σ')
    (hγ : ContinuousOn γ K) (hK : IsPreconnected K) (hx : x ∈ K) (hxx : σ x = σ' x) :
    EqOn σ σ' K := by
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK
  have hloc : IsLocallyConstant fun p : K => σ p = σ' p := by
    rw [IsLocallyConstant.iff_eventually_eq]
    intro p
    obtain ⟨U, hU, hpU, e, he, -, -⟩ := h p p.2
    have h1 := h.eventually_eq_sum hγ he hU p.2 hpU
    have h2 := h'.eventually_eq_sum hγ he hU p.2 hpU
    have hev : ∀ᶠ y in 𝓝[K] (p : X), (σ y = σ' y) = (σ p = σ' p) := by
      filter_upwards [h1, h2, (hγ p p.2).eventually (hU.mem_nhds hpU)] with y hy hy' hyU
      refine propext ⟨fun heq => ?_, fun heq => by rw [hy, hy', heq]⟩
      have hco : ∀ i, B (e i (γ p)) (σ p) = B (e i (γ p)) (σ' p) := fun i => by
        have k := bilin_sum_smul (he.orthonormal _ hyU) (fun l => B (e l (γ p)) (σ p)) i
        have k' := bilin_sum_smul (he.orthonormal _ hyU) (fun l => B (e l (γ p)) (σ' p)) i
        rw [← hy] at k
        rw [← hy'] at k'
        exact k.symm.trans ((congrArg (B (e i (γ y))) heq).trans k')
      rw [h1.self_of_nhdsWithin p.2, h2.self_of_nhdsWithin p.2]
      exact Finset.sum_congr rfl fun i _ => by rw [hco i]
    exact (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto p,
      Eventually.of_forall fun q => q.2⟩).eventually hev
  intro y hy
  have := hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩
  exact this.mpr hxx

/-- On a connected set the inner product of two lifts is constant. -/
theorem IsParallelLift.bilin_eq (h : IsParallelLift A B r γ K σ)
    (h' : IsParallelLift A B r γ K σ') (hγ : ContinuousOn γ K) (hK : IsPreconnected K) {y : X}
    (hx : x ∈ K) (hy : y ∈ K) : B (σ y) (σ' y) = B (σ x) (σ' x) := by
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.1 hK
  have hloc : IsLocallyConstant fun p : K => B (σ p) (σ' p) := by
    rw [IsLocallyConstant.iff_eventually_eq]
    exact fun p => (tendsto_nhdsWithin_iff.2 ⟨continuous_subtype_val.tendsto p,
      Eventually.of_forall fun q => q.2⟩).eventually (h.eventually_bilin_eq h' hγ p.2)
  exact hloc.apply_eq_of_preconnectedSpace ⟨y, hy⟩ ⟨x, hx⟩

/-- Combinations with constant coefficients of lifts are lifts. -/
theorem isParallelLift_sum_smul (hA : HasLocalFrames A B r) (hγ : ContinuousOn γ K) {ι : Type*}
    (t : Finset ι) (a : ι → ℝ) {τ : ι → X → 𝔸} (hτ : ∀ j ∈ t, IsParallelLift A B r γ K (τ j)) :
    IsParallelLift A B r γ K fun y => ∑ j ∈ t, a j • τ j y := by
  intro x hx
  obtain ⟨U, hU, hxU, e, he⟩ := hA (γ x)
  refine ⟨U, hU, hxU, e, he, fun i => ∑ j ∈ t, a j * B (e i (γ x)) (τ j x), ?_⟩
  have hall : ∀ᶠ y in 𝓝[K] x, ∀ j ∈ t, τ j y = ∑ i, B (e i (γ x)) (τ j x) • e i (γ y) :=
    (eventually_all_finset t).2 fun j hj => (hτ j hj).eventually_eq_sum hγ he hU hx hxU
  filter_upwards [hall] with y hy
  simp only [Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [hy j hj, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => smul_smul _ _ _

/-- A parallel section read along a map into its domain is a lift. -/
theorem isParallelLift_parallelSections (hA : HasLocalFrames A B r) (hγ : ContinuousOn γ K)
    {V : Set M} (hV : IsOpen V) {s : M → 𝔸} (hs : s ∈ parallelSections A V)
    (hKV : MapsTo γ K V) : IsParallelLift A B r γ K (s ∘ γ) := by
  intro x hx
  obtain ⟨U, hU, hxU, e, he⟩ := hA (γ x)
  have hW : IsOpen (U ∩ V) := hU.inter hV
  have hs' : (U ∩ V).indicator s ∈ parallelSections A (U ∩ V) :=
    Gauge.IsReidemeisterTorsion.indicator_mem_parallelSections A hW inter_subset_right hs
  refine ⟨U, hU, hxU, e, he, fun i => B (e i (γ x)) (s (γ x)), ?_⟩
  have hall : ∀ᶠ z in 𝓝 (γ x), z ∈ U ∩ V ∧
      ∀ i, B (e i z) ((U ∩ V).indicator s z) = B (e i (γ x)) ((U ∩ V).indicator s (γ x)) :=
    (eventually_mem_set.2 (hW.mem_nhds ⟨hxU, hKV hx⟩)).and (eventually_all.2 fun i =>
      he.eventually_coord_eq hW inter_subset_left hs' i ⟨hxU, hKV hx⟩)
  filter_upwards [(hγ x hx).eventually hall] with y hy
  refine (he.sum_smul_eq _ hy.1.1 _ ((hs (γ y)).2 hy.1.2).1).symm.trans
    (Finset.sum_congr rfl fun i _ => ?_)
  have h2 := hy.2 i
  have hxW : γ x ∈ U ∩ V := ⟨hxU, hKV hx⟩
  rw [Set.indicator_of_mem hy.1, Set.indicator_of_mem hxW] at h2
  congr 1

end

noncomputable section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r : ℕ}
  [FiniteDimensional ℝ 𝔸] [I.Boundaryless]
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸}
  {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- One step outwards: from a lift on a set to one on a set whose points are carried by a
continuous map into the first at a distance below the mesh `δ`. -/
theorem exists_isParallelLift_step {K S S' : Set P} {γ : P → M} {δ : ℝ} {ρ : P → P} {σ : P → 𝔸}
    (hγ : ContinuousOn γ K) (hK : Convex ℝ K)
    (hcov : ∀ a ∈ K, ∃ U : Set M, IsOpen U ∧ ∃ e : Fin r → M → 𝔸,
      IsParallelFrameOn A B U e ∧ MapsTo γ (ball a δ ∩ K) U)
    (hS : S ⊆ K) (hS' : S' ⊆ K) (hρ : Continuous ρ) (hρS : MapsTo ρ S' S)
    (hd : ∀ y ∈ S', dist y (ρ y) < δ) (hσ : IsParallelLift A B r γ S σ) :
    ∃ σ' : P → 𝔸, IsParallelLift A B r γ S' σ' ∧ ∀ y ∈ S', ρ y = y → σ' y = σ y := by
  classical
  choose! U hU e he hUm using hcov
  have hδ : ∀ y ∈ S', 0 < δ := fun y hy => dist_nonneg.trans_lt (hd y hy)
  refine ⟨fun y => ∑ i, B (e (ρ y) i (γ (ρ y))) (σ (ρ y)) • e (ρ y) i (γ y), ?_, ?_⟩
  · intro y hy
    have ha : ρ y ∈ K := hS (hρS hy)
    have hyU : γ y ∈ U (ρ y) := hUm _ ha ⟨mem_ball.2 (hd y hy), hS' hy⟩
    have haU : γ (ρ y) ∈ U (ρ y) := hUm _ ha ⟨mem_ball_self (hδ y hy), ha⟩
    refine ⟨U (ρ y), hU _ ha, hyU, e (ρ y), he _ ha,
      fun i => B (e (ρ y) i (γ (ρ y))) (σ (ρ y)), ?_⟩
    have h1 : ∀ᶠ z in 𝓝[S] ρ y, σ z =
        ∑ i, B (e (ρ y) i (γ (ρ y))) (σ (ρ y)) • e (ρ y) i (γ z) :=
      hσ.eventually_eq_sum (hγ.mono hS) (he _ ha) (hU _ ha) (hρS hy) haU
    have h2 := ((hρ.continuousWithinAt (s := S') (x := y)).tendsto_nhdsWithin hρS).eventually h1
    have h3 : ∀ᶠ z in 𝓝[S'] y, z ∈ ball (ρ y) δ :=
      nhdsWithin_le_nhds (isOpen_ball.mem_nhds (mem_ball.2 (hd y hy)))
    have h4 : ∀ᶠ z in 𝓝[S'] y, ρ z ∈ ball (ρ y) δ :=
      nhdsWithin_le_nhds (hρ.continuousAt.preimage_mem_nhds
        (isOpen_ball.mem_nhds (mem_ball_self (hδ y hy))))
    filter_upwards [h2, h3, h4, self_mem_nhdsWithin] with z hz hzb hρzb hzS
    have hb : ρ z ∈ K := hS (hρS hzS)
    set W := (ball (ρ y) δ ∩ ball (ρ z) δ) ∩ K
    have hW : IsPreconnected W :=
      (((convex_ball _ _).inter (convex_ball _ _)).inter hK).isPreconnected
    have l1 := ((he _ hb).isParallelLift (hU _ hb) (γ := γ) (K := W)
      (fun w hw => hUm _ hb ⟨hw.1.2, hw.2⟩) fun i => B (e (ρ z) i (γ (ρ z))) (σ (ρ z)))
    have l2 := ((he _ ha).isParallelLift (hU _ ha) (γ := γ) (K := W)
      (fun w hw => hUm _ ha ⟨hw.1.1, hw.2⟩) fun i => B (e (ρ y) i (γ (ρ y))) (σ (ρ y)))
    refine l1.eqOn l2 (hγ.mono inter_subset_right) hW (x := ρ z)
      ⟨⟨hρzb, mem_ball_self (hδ z hzS)⟩, hb⟩ ?_ ⟨⟨hzb, mem_ball.2 (hd z hzS)⟩, hS' hzS⟩
    refine ((he _ hb).sum_smul_eq _ (hUm _ hb ⟨mem_ball_self (hδ z hzS), hb⟩) _
      (hσ.mem_span (hρS hzS))).trans ?_
    exact hz
  · intro y hy hρy
    simp only [hρy]
    have hyK : y ∈ K := hS' hy
    exact (he _ hyK).sum_smul_eq _ (hUm _ hyK ⟨mem_ball_self (hδ y hy), hyK⟩) _
      (hσ.mem_span (hρy ▸ hρS hy))

/-- **Existence of lifts.**  Along a continuous map on a compact convex set every vector of the
Lie algebra at one of the points has a parallel lift. -/
theorem exists_isParallelLift (hA : HasLocalFrames A B r) {K : Set P} (hKc : IsCompact K)
    (hK : Convex ℝ K) {γ : P → M} (hγ : ContinuousOn γ K) {x₀ : P} (hx₀ : x₀ ∈ K) {Y : 𝔸}
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra G)) :
    ∃ σ : P → 𝔸, IsParallelLift A B r γ K σ ∧ σ x₀ = Y := by
  classical
  choose V hV hxV f hf using hA
  have hO : ∀ z, ∃ O : Set P, IsOpen O ∧ γ ⁻¹' V z ∩ K = O ∩ K := fun z =>
    (continuousOn_iff'.1 hγ) (V z) (hV z)
  choose O hOo hOe using hO
  obtain ⟨δ, hδ, hcov'⟩ := lebesgue_number_lemma_of_metric hKc hOo fun a ha =>
    mem_iUnion.2 ⟨γ a, ((Set.ext_iff.1 (hOe (γ a)) a).1 ⟨hxV (γ a), ha⟩).1⟩
  have hcov : ∀ a ∈ K, ∃ U : Set M, IsOpen U ∧ ∃ e : Fin r → M → 𝔸,
      IsParallelFrameOn A B U e ∧ MapsTo γ (ball a δ ∩ K) U := fun a ha => by
    obtain ⟨z, hz⟩ := hcov' a ha
    exact ⟨V z, hV z, f z, hf z,
      fun w hw => ((Set.ext_iff.1 (hOe z) w).2 ⟨hz hw.1, hw.2⟩).1⟩
  obtain ⟨D, hD⟩ := (isBounded_iff_subset_closedBall x₀).1 hKc.isBounded
  obtain ⟨N, hN⟩ := exists_nat_gt (max D 0 / δ)
  have hN0 : (0 : ℝ) < N := lt_of_le_of_lt (div_nonneg (le_max_right _ _) hδ.le) hN
  set φ : ℕ → P → P := fun n k => x₀ + ((n : ℝ) / N) • (k - x₀) with hφ
  have hsub : ∀ n : ℕ, n ≤ N → φ n '' K ⊆ K := fun n hn => image_subset_iff.2 fun k hk =>
    hK.add_smul_sub_mem hx₀ hk ⟨div_nonneg n.cast_nonneg hN0.le,
      (div_le_one hN0).2 (Nat.cast_le.2 hn)⟩
  have hfix : ∀ n, φ n x₀ = x₀ := fun n => by simp [hφ]
  have key : ∀ n : ℕ, n ≤ N → ∃ σ : P → 𝔸, IsParallelLift A B r γ (φ n '' K) σ ∧ σ x₀ = Y := by
    intro n
    induction n with
    | zero =>
      intro _
      refine ⟨fun _ => Y, fun x hx => ?_, rfl⟩
      obtain ⟨k, -, rfl⟩ := hx
      have hk0 : φ 0 k = x₀ := by simp [hφ]
      rw [hk0]
      refine ⟨V (γ x₀), hV _, hxV _, f (γ x₀), hf _,
        fun i => B (f (γ x₀) i (γ x₀)) Y, ?_⟩
      filter_upwards [self_mem_nhdsWithin] with y hy
      obtain ⟨k', -, rfl⟩ := hy
      have : φ 0 k' = x₀ := by simp [hφ]
      rw [this]
      exact ((hf _).sum_smul_eq _ (hxV _) _ hY).symm
    | succ n ih =>
      intro hn
      obtain ⟨σ, hσ, hσ0⟩ := ih (Nat.le_of_succ_le hn)
      set ρ : P → P := fun y => x₀ + ((n : ℝ) / (n + 1 : ℕ)) • (y - x₀) with hρ
      have hρφ : ∀ k, ρ (φ (n + 1) k) = φ n k := by
        intro k
        simp only [hρ, hφ, add_sub_cancel_left, smul_smul]
        congr 2
        have : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 n.succ_ne_zero
        field_simp
      obtain ⟨σ', hσ', hfix'⟩ := exists_isParallelLift_step (δ := δ) (ρ := ρ)
        (S' := φ (n + 1) '' K) hγ hK hcov (hsub n (Nat.le_of_succ_le hn)) (hsub (n + 1) hn)
        (by fun_prop) (by
          rintro _ ⟨k, hk, rfl⟩
          exact ⟨k, hk, (hρφ k).symm⟩) (by
          rintro _ ⟨k, hk, rfl⟩
          rw [hρφ k, dist_eq_norm]
          have hval : φ (n + 1) k - φ n k = ((1 : ℝ) / N) • (k - x₀) := by
            simp only [hφ, add_sub_add_left_eq_sub, ← sub_smul, Nat.cast_succ]
            congr 1
            ring
          rw [hval, norm_smul, Real.norm_of_nonneg (div_nonneg zero_le_one hN0.le)]
          have hkd : ‖k - x₀‖ ≤ max D 0 := by
            rw [← dist_eq_norm]
            exact (mem_closedBall.1 (hD hk)).trans (le_max_left _ _)
          calc 1 / (N : ℝ) * ‖k - x₀‖ ≤ 1 / (N : ℝ) * max D 0 :=
                mul_le_mul_of_nonneg_left hkd (div_nonneg zero_le_one hN0.le)
            _ = max D 0 / N := by ring
            _ < δ := by
                rw [div_lt_iff₀ hN0, mul_comm]
                exact (div_lt_iff₀ hδ).1 hN) hσ
      refine ⟨σ', hσ', (hfix' x₀ ⟨x₀, hx₀, hfix (n + 1)⟩ ?_).trans hσ0⟩
      simp [hρ]
  obtain ⟨σ, hσ, hσ0⟩ := key N le_rfl
  refine ⟨σ, hσ.mono fun k hk => ⟨k, hk, ?_⟩, hσ0⟩
  simp [hφ, div_self hN0.ne']

end Convex

end Gauge
