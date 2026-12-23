/-
Smoothing of singular chains relative to a subset.
-/
import Canon.Lemmas.Geometry.Manifold.SmoothHomology

/-!
# Smoothing chains relative to a subset

Let a manifold `M` be a smooth retract of an open set of a normed space and `L` a closed subset
in the interior of `L'`.  Subdivision followed by the straight homotopy is a chain homotopy `D`
from the identity to an operator with smooth values, which keeps smooth chains and sends the
chains that avoid `L'` to chains that avoid `L`.  So a chain whose boundary avoids `L'` is
homologous relative to the complement of `L` to a smooth one, and a smooth chain that is null
homologous relative to the complement of `L'` is so by smooth chains relative to that of `L`.

## Main results

* `Manifold.exists_smoothing_operator`: the chain homotopy.
* `Manifold.exists_toSChain_eq_add_of_retraction`: smooth representatives of relative classes.
* `Manifold.exists_eq_chainBoundary_add_of_retraction`: smooth relative boundaries.
-/

open scoped Manifold ContDiff Topology
open SingularSubdivision Finsupp

universe u

noncomputable section

namespace SingularSubdivision

variable {X : Type*} [TopologicalSpace X] {n : ℕ}

/-- The boundary keeps small chains. -/
theorem SmallSupp.map_sbdry {𝒱 : Set (Set X)} {c : SChain X (n + 1)} (hc : SmallSupp 𝒱 c) :
    SmallSupp 𝒱 (sbdry X n c) := by
  refine hc.apply _ fun σ hσ => ?_
  rw [sbdry_single]
  exact smallSupp_sum _ _ fun i _ => (smallSupp_single (hσ.comp _) 1).zsmul _

/-- The chain map to small chains keeps the chains that are small for any family. -/
theorem SmallSupp.map_toSmall {𝒰 𝒱 : Set (Set X)} {c : SChain X n} (hc : SmallSupp 𝒱 c) :
    SmallSupp 𝒱 (toSmall 𝒰 n c) := by
  cases n with
  | zero => exact hc.sub hc.map_hop.map_sbdry
  | succ n => exact (hc.sub hc.map_hop.map_sbdry).sub hc.map_sbdry.map_hop

end SingularSubdivision

namespace Manifold

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {ι : M → V}
  {U : Set V} {r : V → M} {n : ℕ} {L L' : Set M}

/-- The boundary of a chain of smooth maps is a chain of smooth maps. -/
theorem sbdry_mem_supported {c : SChain M (n + 1)}
    (hc : c ∈ supported ℤ ℤ (smoothMaps I M (n + 1))) :
    sbdry M n c ∈ supported ℤ ℤ (smoothMaps I M n) := by
  obtain ⟨d, rfl⟩ := exists_toSChain_eq hc
  rw [sbdry_toSChain]
  exact toSChain_mem _

variable (hι : ContMDiff I 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U) (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U)
  (hmem : ∀ x, ι x ∈ U) (hrι : ∀ x, r (ι x) = x) (hL : IsClosed L) (hLL : L ⊆ interior L')

include hι hU hr hmem hrι hL hLL

/-- **The smoothing operator.**  A chain homotopy `D` from the identity to an operator with
smooth values, which keeps smooth chains and sends chains avoiding `L'` to chains avoiding
`L`. -/
theorem exists_smoothing_operator :
    ∃ D : ∀ n, SChain M n →ₗ[ℤ] SChain M (n + 1),
      (∀ (n : ℕ) (c : SChain M (n + 1)), c + sbdry M (n + 1) (D (n + 1) c) + D n (sbdry M n c) ∈
        supported ℤ ℤ (smoothMaps I M (n + 1))) ∧
      (∀ (n : ℕ), ∀ c ∈ supported ℤ ℤ (smoothMaps I M n),
        D n c ∈ supported ℤ ℤ (smoothMaps I M (n + 1))) ∧
      ∀ (n : ℕ) (c : SChain M n), SmallSupp {L'ᶜ} c → SmallSupp {Lᶜ} (D n c) := by
  classical
  set 𝒰 : Set (Set M) := {S | convexHull ℝ (ι '' S) ⊆ U ∧
    (r '' convexHull ℝ (ι '' S) ⊆ Lᶜ ∨ r '' convexHull ℝ (ι '' S) ⊆ interior L')}
  have h𝒰 : ⋃ S ∈ 𝒰, interior S = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ?_
    obtain ⟨W, hW, hxW, hW'⟩ :
        ∃ W : Set M, IsOpen W ∧ x ∈ W ∧ (W = Lᶜ ∨ W = interior L') := by
      by_cases hx : x ∈ L
      · exact ⟨_, isOpen_interior, hLL hx, Or.inr rfl⟩
      · exact ⟨_, hL.isOpen_compl, hx, Or.inl rfl⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1
      (hr.continuousOn.isOpen_inter_preimage hU hW) (ι x)
      ⟨hmem x, by rw [Set.mem_preimage, hrι]; exact hxW⟩
    have hsub : convexHull ℝ (ι '' (ι ⁻¹' Metric.ball (ι x) ε)) ⊆ U ∩ r ⁻¹' W :=
      (convexHull_min (Set.image_preimage_subset _ _) (convex_ball _ _)).trans hball
    refine Set.mem_biUnion (x := ι ⁻¹' Metric.ball (ι x) ε) ⟨hsub.trans Set.inter_subset_left,
      ?_⟩ ?_
    · have h := Set.image_subset_iff.2 (hsub.trans Set.inter_subset_right)
      rcases hW' with rfl | rfl
      · exact Or.inl h
      · exact Or.inr h
    · rw [(Metric.isOpen_ball.preimage hι.continuous).interior_eq]
      exact Metric.mem_ball_self hε
  have hhull : ∀ {k : ℕ} {c : SChain M k}, SmallSupp 𝒰 c →
      SmallSupp {S : Set M | convexHull ℝ (ι '' S) ⊆ U} c := fun hc σ hσ => by
    obtain ⟨S, hS, hσS⟩ := hc σ hσ
    exact ⟨S, hS.1, hσS⟩
  let K := straight hι.continuous r hr.continuousOn
  refine ⟨fun n => prismChain K n ∘ₗ toSmall 𝒰 n - hop 𝒰 n, fun n c => ?_, fun n c hc => ?_,
    fun n c hc => ?_⟩
  · have he := sbdry_prismChain_straight (hι := hι.continuous) (hr := hr.continuousOn) hrι
      (hhull (smallSupp_toSmall h𝒰 c))
    rw [sbdry_toSmall] at he
    have hT : toSmall 𝒰 (n + 1) c =
        c - sbdry M (n + 1) (hop 𝒰 (n + 1) c) - hop 𝒰 n (sbdry M n c) := rfl
    have key : c + sbdry M (n + 1) ((prismChain K (n + 1) ∘ₗ toSmall 𝒰 (n + 1) -
        hop 𝒰 (n + 1)) c) + (prismChain K n ∘ₗ toSmall 𝒰 n - hop 𝒰 n) (sbdry M n c) =
          moveChain K (n + 1) (toSmall 𝒰 (n + 1) c) := by
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub]
      linear_combination (norm := abel) he - hT
    rw [key]
    exact moveChain_straight_mem hU hr _
  · have hT : toSmall 𝒰 n c ∈ supported ℤ ℤ (smoothMaps I M n) := by
      cases n with
      | zero => exact Submodule.sub_mem _ hc (sbdry_mem_supported (hop_mem_supported _ hc))
      | succ n =>
        exact Submodule.sub_mem _ (Submodule.sub_mem _ hc
          (sbdry_mem_supported (hop_mem_supported _ hc)))
          (hop_mem_supported _ (sbdry_mem_supported hc))
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    refine Submodule.sub_mem _ (map_mem_supported _ (fun σ hσ => ?_) hT) (hop_mem_supported _ hc)
    simp only [prismChain, Finsupp.linearCombination_single, one_smul]
    exact real_mem_supported (straight_mem hι hU hr hσ) _
  · have hc' : SmallSupp ({Lᶜ} : Set (Set M)) c := fun σ hσ => by
      obtain ⟨_, rfl, h⟩ := hc σ hσ
      exact ⟨_, rfl, h.trans (Set.compl_subset_compl.2 (hLL.trans interior_subset))⟩
    simp only [LinearMap.sub_apply, LinearMap.comp_apply]
    refine SmallSupp.sub ?_ hc'.map_hop
    · intro τ hτ
      have hmemT : toSmall 𝒰 n c ∈ supported ℤ ℤ
          {σ | IsSmall 𝒰 σ ∧ IsSmall ({L'ᶜ} : Set (Set M)) σ} := fun σ hσ =>
        ⟨smallSupp_toSmall h𝒰 c σ hσ, hc.map_toSmall σ hσ⟩
      obtain ⟨σ, hσ, hτσ⟩ := Finset.mem_biUnion.1
        (support_apply_subset (prismChain K n) _ hτ)
      obtain ⟨⟨S, hS, hσS⟩, _, rfl, hσL⟩ := hmemT hσ
      simp only [prismChain, Finsupp.linearCombination_single, one_smul] at hτσ
      obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hτσ)
      refine ⟨Lᶜ, rfl, ?_⟩
      have hx : Set.range (K n σ) ⊆ r '' convexHull ℝ (ι '' S) := by
        rintro _ ⟨x, rfl⟩
        have h : ∀ x, straightValue ι σ x ∈ convexHull ℝ (ι '' S) :=
          straightValue_mem subset_rfl hσS
        simp only [K, straight, dif_pos fun x => hS.1 (h x)]
        exact ⟨_, h x, rfl⟩
      refine (range_comp_subset hx _).trans ?_
      rcases hS.2 with h | h
      · exact h
      · exfalso
        refine hσL ⟨vertices n 0, rfl⟩ (interior_subset (h ⟨ι (σ (vertices n 0)), ?_, hrι _⟩))
        exact subset_convexHull ℝ _ ⟨_, hσS ⟨_, rfl⟩, rfl⟩

/-- A chain whose boundary avoids `L'` is homologous relative to the complement of `L` to a
smooth chain. -/
theorem exists_toSChain_eq_add_of_retraction {c : SChain M (n + 1)}
    (hc : SmallSupp {L'ᶜ} (sbdry M n c)) :
    ∃ (d : SmoothSimplex I M (n + 1) →₀ ℤ) (w : SChain M (n + 2)) (e : SChain M (n + 1)),
      SmallSupp {Lᶜ} e ∧ toSChain (n + 1) d = c + sbdry M (n + 1) w + e := by
  obtain ⟨D, hD, -, hDL⟩ := exists_smoothing_operator hι hU hr hmem hrι hL hLL
  obtain ⟨d, hd⟩ := exists_toSChain_eq (hD n c)
  exact ⟨d, _, _, hDL n _ hc, hd⟩

/-- A smooth chain that is a boundary plus a chain avoiding `L'` is a smooth boundary plus a
smooth chain avoiding `L`. -/
theorem exists_eq_chainBoundary_add_of_retraction {c : SmoothSimplex I M (n + 1) →₀ ℤ}
    {w : SChain M (n + 2)} {e : SChain M (n + 1)} (he : SmallSupp {L'ᶜ} e)
    (h : toSChain (n + 1) c = sbdry M (n + 1) w + e) :
    ∃ (v : SmoothSimplex I M (n + 2) →₀ ℤ) (u : SmoothSimplex I M (n + 1) →₀ ℤ),
      c = chainBoundary (n + 1) v + u ∧ SmallSupp {Lᶜ} (toSChain (n + 1) u) := by
  obtain ⟨D, hD, hDs, hDL⟩ := exists_smoothing_operator hι hU hr hmem hrι hL hLL
  have hce : sbdry M n (toSChain (n + 1) c) = sbdry M n e := by
    rw [h, map_add, sbdry_sbdry, zero_add]
  obtain ⟨v₀, hv₀⟩ := exists_toSChain_eq (hD (n + 1) w)
  obtain ⟨v₁, hv₁⟩ := exists_toSChain_eq (hDs (n + 1) _ (toSChain_mem c))
  obtain ⟨u₀, hu₀⟩ := exists_toSChain_eq (hD n e)
  obtain ⟨u₁, hu₁⟩ := exists_toSChain_eq
    (hDs n _ (sbdry_mem_supported (toSChain_mem c)))
  have hu : toSChain (n + 1) (u₀ - u₁) = e + sbdry M (n + 1) (D (n + 1) e) := by
    rw [map_sub, hu₀, hu₁, hce]
    abel
  refine ⟨v₀ - v₁, u₀ - u₁, toSChain_injective ?_, ?_⟩
  · rw [map_add, ← sbdry_toSChain, map_sub, hv₀, hv₁, hu]
    simp only [map_sub, map_add, sbdry_sbdry, h]
    abel
  · rw [hu]
    have hLL' : SmallSupp ({Lᶜ} : Set (Set M)) e := fun σ hσ => by
      obtain ⟨_, rfl, h'⟩ := he σ hσ
      exact ⟨_, rfl, h'.trans (Set.compl_subset_compl.2 (hLL.trans interior_subset))⟩
    exact hLL'.add (hDL (n + 1) e he).map_sbdry

end Manifold
