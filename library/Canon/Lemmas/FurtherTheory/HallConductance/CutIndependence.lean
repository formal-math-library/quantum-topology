/-
The Kubo response of a gapped ground state does not depend on the cuts.
-/
import Canon.Lemmas.FurtherTheory.GappedResponse
import Canon.Lemmas.FurtherTheory.HallConductance.Currents
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Regions that do not respond to a boundary

In a ground state of bounded terms of finite range with the gap inequality the time averages of the
currents through the boundaries of two finite regions act as their charges, which commute, so these
currents have no response.  By dominated convergence the same holds for an infinite region whose
sites are near a boundary only in a summable set of pairs.

* `FurtherTheory.exists_norm_kuboSummand_le`: the response of distant terms.
* `FurtherTheory.sum_sum_kuboSummand_eq_zero`: two finite regions.
* `FurtherTheory.tsum_sum_kuboSummand_eq_zero`: a finite region and any boundary.
* `FurtherTheory.summable_kuboSummand`: convergence.
* `FurtherTheory.hasSum_kuboSummand_zero`: an infinite region and a boundary.
-/

open Filter Topology MeasureTheory ComplexOrder
open CStarAlgebra (IsState)
open Quantum.Lattice LatticeDynamics

namespace FurtherTheory

/-- A nonnegative function below a summable one of a map with boundedly many points over each
value is summable. -/
theorem summable_of_card_fiber_le {α β : Type*} {f : β → ℝ} (hf : Summable f) (hf0 : ∀ b, 0 ≤ f b)
    (g : α → β) {e : α → ℝ} (he0 : ∀ a, 0 ≤ e a) (he : ∀ a, e a ≤ f (g a)) (N : ℕ)
    (hN : ∀ b (s : Finset α), (∀ a ∈ s, g a = b ∧ e a ≠ 0) → s.card ≤ N) : Summable e := by
  classical
  refine summable_of_sum_le he0 (c := N * ∑' b, f b) fun s => ?_
  set s' := s.filter fun a => e a ≠ 0
  calc ∑ a ∈ s, e a = ∑ a ∈ s', e a := (Finset.sum_filter_ne_zero s).symm
    _ ≤ ∑ a ∈ s', f (g a) := Finset.sum_le_sum fun a _ => he a
    _ = ∑ b ∈ s'.image g, ∑ a ∈ s'.filter fun a => g a = b, f (g a) :=
        (Finset.sum_fiberwise_of_maps_to (fun a ha => Finset.mem_image_of_mem g ha) _).symm
    _ ≤ ∑ b ∈ s'.image g, N * f b := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.1 ha).2], Finset.sum_const,
          nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hN b _ fun a ha => ?_)) (hf0 b)
        exact ⟨(Finset.mem_filter.1 ha).2, (Finset.mem_filter.1 (Finset.mem_filter.1 ha).1).2⟩
    _ ≤ N * ∑' b, f b := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hf.sum_le_tsum _ fun b _ => hf0 b) N.cast_nonneg

section General

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {G : SiteGeometry V} {R : ℕ} (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
  {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
  {Q : ∀ j : V, VolumeOp d {j}} {q : ℝ} (hq0 : 0 ≤ q) (hq : ∀ j, ‖Q j‖ ≤ q)

include hR hM hq0 hq

/-- The response of two terms decays faster than every power of their distance. -/
theorem exists_norm_kuboSummand_le {ψ : A →ₗ[ℂ] ℂ} (hψ : IsState ψ) {W : ℝ → ℝ}
    (hW : Integrable W) {K η : ℝ} (hη : 0 < η)
    (hdec : ∀ t, |W t| ≤ K * Real.exp (-(η * logDampedExponent |t|))) (p : ℕ) :
    ∃ C, 0 < C ∧ ∀ (S₁ S₂ : Set V) (Z Z' : Finset V), ∀ x ∈ Z, ∀ y ∈ Z',
      ‖kuboSummand hτ ψ W Q S₁ S₂ (Z, Z')‖ ≤ C * ((1 + G.dist x y : ℝ) ^ p)⁻¹ := by
  have hι := hτ.isQuasiLocalAlgebra
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM ∅)
  obtain ⟨C₁, c, hC₁, hc, happ⟩ :=
    exists_hasRapidApprox_filteredEvolution (G := G) hR hM hτ hW hη hdec R
  obtain ⟨C₂, hC₂, hcomm⟩ := exists_norm_commutator_le_of_hasRapidApprox (G := G)
    hι.isLocalNet_localRange hc p
  set B := 2 * M * (G.growth * (1 + R : ℝ) ^ G.dim * q) with hB
  have hg := G.growth_nonneg
  have hB0 : 0 ≤ B := by positivity
  have hcur : ∀ (S : Set V) (Z : Finset V), ∀ x ∈ Z, HasRapidApprox (localRange ι) G x
      (filteredEvolution τ W (boundaryCurrent hι Φ Q S Z)) (C₁ * B + 1) c := fun S Z x hx => by
    by_cases hΦ : Φ Z = 0
    · have h0 : filteredEvolution τ W (boundaryCurrent hι Φ Q S Z) = 0 := by
        simp [boundaryCurrent, hΦ, filteredEvolution]
      rw [h0]
      exact ⟨by rw [norm_zero]; positivity, fun n => ⟨0, zero_mem _, by
        rw [sub_zero, norm_zero]; positivity⟩⟩
    · have hZ : Z ⊆ G.ball x R := fun y hy => (G.mem_ball _ _ _).2 (hR Z hΦ x hx y hy)
      obtain ⟨a, ha⟩ := exists_apply_eq_boundaryCurrent hι (Φ := Φ) Q S Z
      rw [ha]
      refine (happ x Z hZ a).mono ?_ le_rfl
      rw [← hι.norm_apply Z a, ← ha]
      gcongr
      refine (norm_boundaryCurrent_le hι Φ Q (hM Z) hq0 hq S).trans ?_
      rw [hB]
      gcongr
      exact G.card_le x R Z fun z hz => (G.mem_ball _ _ _).1 (hZ hz)
  refine ⟨C₂ * ((C₁ * B + 1) * (C₁ * B + 1)), by positivity, fun S₁ S₂ Z Z' x hx y hy => ?_⟩
  rw [kuboSummand, norm_mul, Complex.norm_I, one_mul]
  exact (hψ.norm_apply_le _).trans (hcomm (hcur S₁ Z x hx) (hcur S₂ Z' y hy))

omit [DecidableEq V] hM hq0 hq in
/-- The nonzero terms with a given site are boundedly many. -/
theorem card_le_of_mem (b : V) (s : Finset (Finset V)) (hs : ∀ Z ∈ s, Φ Z ≠ 0 ∧ b ∈ Z) :
    s.card ≤ smallSetMult G R := by
  calc s.card ≤ (G.ball b R).powerset.card := Finset.card_le_card fun Z hZ =>
        Finset.mem_powerset.2 fun y hy => (G.mem_ball _ _ _).2 (hR Z (hs Z hZ).1 b (hs Z hZ).2 y hy)
    _ ≤ _ := by
        rw [Finset.card_powerset]
        exact Nat.pow_le_pow_right two_pos (Nat.le_floor (G.card_ball_le b R))

end General

section Gapped

variable {V : Type*} [DecidableEq V] {d : V → ℕ} {A : Type*} [CStarAlgebra A]
  {ι : ∀ X : Finset V, VolumeOp d X →⋆ₐ[ℂ] A} {Φ : ∀ X : Finset V, VolumeOp d X}
  {G : SiteGeometry V} {R : ℕ} (hR : ∀ X, Φ X ≠ 0 → ∀ x ∈ X, ∀ y ∈ X, G.dist x y ≤ R)
  {M : ℝ} (hM : ∀ X, ‖Φ X‖ ≤ M) {τ : ℝ → (A ≃⋆ₐ[ℂ] A)} (hτ : IsDynamics ι Φ τ)
  (Q : ∀ j : V, VolumeOp d {j})
  {ψ : A →ₗ[ℂ] ℂ} (hψ : IsGroundState ι Φ ψ) {γ : ℝ} (hγ : 0 < γ)
  (hgap : ∀ (X : Finset V) (a : VolumeOp d X) (b : A), HasCommutator ι Φ (ι X a) b →
    γ * ((ψ (star (ι X a) * ι X a)).re - ‖ψ (ι X a)‖ ^ 2) ≤ (ψ (star (ι X a) * b)).re)
  {W : ℝ → ℝ} (hW : IsGapFilter γ W)

include hR hM hψ hγ hgap hW in
/-- The average of all currents through the boundary of a finite region is minus its charge, up to
a scalar and an element invisible in the state. -/
theorem isNegligible_sum_boundaryCurrent (x₀ : V) (T : Finset V) (U : Finset (Finset V))
    (hU : ∀ Z ∉ U, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q (T : Set V) Z = 0) :
    IsNegligible ψ (∑ Z ∈ U, filteredEvolution τ W
      (boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q (T : Set V) Z) -
      -regionCharge hτ.isQuasiLocalAlgebra Q T -
      ψ (regionCharge hτ.isQuasiLocalAlgebra Q T) • 1) := by
  obtain ⟨b, hb⟩ := exists_apply_eq_regionCharge hτ.isQuasiLocalAlgebra Q T
  have hc := hasCommutator_regionCharge hτ.isQuasiLocalAlgebra Φ Q T U hU
  rw [← hb] at hc
  have h := isNegligible_filteredEvolution_add hR x₀ hM hψ hγ hgap hW hτ hc
  rwa [hb, smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul,
    filteredEvolution_sum hτ.continuous hW.integrable, ← sub_neg_eq_add] at h

include hR hM hψ hγ hgap hW in
/-- The currents through the boundaries of two finite regions have no response: their averages are
the charges, which commute. -/
theorem sum_sum_kuboSummand_eq_zero (x₀ : V) (T T' : Finset V) (U U' : Finset (Finset V))
    (hU : ∀ Z ∉ U, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q (T : Set V) Z = 0)
    (hU' : ∀ Z ∉ U', boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q (T' : Set V) Z = 0) :
    ∑ Z' ∈ U', ∑ Z ∈ U, kuboSummand hτ ψ W Q T T' (Z, Z') = 0 := by
  have h := apply_commutator_eq_of_isNegligible
    (isNegligible_sum_boundaryCurrent hR hM hτ Q hψ hγ hgap hW x₀ T U hU)
    (isNegligible_sum_boundaryCurrent hR hM hτ Q hψ hγ hgap hW x₀ T' U' hU')
  rw [neg_mul_neg, neg_mul_neg, (commute_regionCharge hτ.isQuasiLocalAlgebra Q T T').eq, sub_self,
    map_zero] at h
  simp only [kuboSummand, ← Finset.mul_sum, ← map_sum, Finset.sum_sub_distrib]
  rw [mul_eq_zero]
  right
  rw [← h]
  congr 2
  · rw [Finset.sum_mul_sum, Finset.sum_comm]
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _

/-- The responses of disjoint regions add up. -/
theorem kuboSummand_union (hWi : Integrable W) {S S' T : Set V} (h : Disjoint S S')
    (p : Finset V × Finset V) : kuboSummand hτ ψ W Q (S ∪ S') T p =
      kuboSummand hτ ψ W Q S T p + kuboSummand hτ ψ W Q S' T p := by
  simp only [kuboSummand, boundaryCurrent_union _ _ _ h, filteredEvolution_add hτ.continuous hWi,
    map_sub, add_mul, mul_add, map_add]
  ring

/-- A site of a nonempty set. -/
noncomputable def anchor [Nonempty V] (Z : Finset V) : V := Classical.epsilon fun x => x ∈ Z

omit [DecidableEq V] in
/-- The chosen site is in the set. -/
theorem anchor_mem [Nonempty V] {Z : Finset V} (h : Z.Nonempty) : anchor Z ∈ Z :=
  Classical.epsilon_spec h

/-- A term without current has no response. -/
theorem kuboSummand_of_current_eq_zero {S₁ S₂ : Set V} {Z Z' : Finset V}
    (h : boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₁ Z = 0 ∨
      boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₂ Z' = 0) :
    kuboSummand hτ ψ W Q S₁ S₂ (Z, Z') = 0 := by
  have h0 : filteredEvolution τ W 0 = 0 := by simp [filteredEvolution]
  rcases h with h | h <;> simp [kuboSummand, h, h0]

include hR in
/-- The currents through the boundary of a finite region come from finitely many terms. -/
theorem boundaryCurrent_of_notMem_powerset {S : Set V} {F' : Finset V} (hS : ∀ x ∈ S, x ∈ F')
    {Z : Finset V} (hZ : Z ∉ (F'.biUnion fun x => G.ball x R).powerset) :
    boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z = 0 := by
  by_cases hΦ : Φ Z = 0
  · simp [boundaryCurrent, hΦ]
  · refine boundaryCurrent_of_disjoint _ _ _ fun x hx hxS => hZ (Finset.mem_powerset.2
      fun y hy => Finset.mem_biUnion.2 ⟨x, hS x hxS, ?_⟩)
    exact (G.mem_ball _ _ _).2 (hR Z hΦ x hx y hy)

variable [Nonempty V] {F : V × V → ℝ} (hF0 : ∀ x, 0 ≤ F x) (hF : ∀ x, Summable fun y => F (x, y))
  (hresp : ∀ (S₁ S₂ : Set V) (Z Z' : Finset V), ∀ x ∈ Z, ∀ y ∈ Z',
    ‖kuboSummand hτ ψ W Q S₁ S₂ (Z, Z')‖ ≤ F (x, y))

include hR hM hψ hγ hgap hW hF0 hF hresp

open scoped Classical in
/-- The currents through the boundary of a finite region have no response to those through the
boundary of any other one. -/
theorem tsum_sum_kuboSummand_eq_zero (T : Finset V) (U : Finset (Finset V))
    (hU : ∀ Z ∉ U, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q (T : Set V) Z = 0) (S : Set V) :
    ∑' Z', ∑ Z ∈ U, kuboSummand hτ ψ W Q T S (Z, Z') = 0 := by
  let w : Finset V → Finset V → ℝ := fun Z Z' =>
    if (Φ Z ≠ 0 ∧ Z.Nonempty) ∧ (Φ Z' ≠ 0 ∧ Z'.Nonempty) then F (anchor Z, anchor Z') else 0
  have hw : ∀ (S₁ S₂ : Set V) (Z Z' : Finset V), ‖kuboSummand hτ ψ W Q S₁ S₂ (Z, Z')‖ ≤ w Z Z' :=
    fun S₁ S₂ Z Z' => by
      by_cases h : (Φ Z ≠ 0 ∧ Z.Nonempty) ∧ (Φ Z' ≠ 0 ∧ Z'.Nonempty)
      · simp only [w, if_pos h]
        exact hresp S₁ S₂ Z Z' _ (anchor_mem h.1.2) _ (anchor_mem h.2.2)
      · rw [kuboSummand_of_current_eq_zero hτ Q ((not_and_or.1 h).imp
          (not_imp_comm.1 ne_zero_and_nonempty_of_boundaryCurrent_ne_zero)
          (not_imp_comm.1 ne_zero_and_nonempty_of_boundaryCurrent_ne_zero)), norm_zero]
        simp only [w, if_neg h, le_refl]
  have hws : ∀ Z, Summable (w Z) := fun Z => by
    refine summable_of_card_fiber_le (hF (anchor Z)) (fun y => hF0 _) anchor (fun Z' => ?_)
      (fun Z' => ?_) (smallSetMult G R) fun b s hs => card_le_of_mem hR b s fun Z' hZ' => ?_
    · simp only [w]; split_ifs; exacts [hF0 _, le_rfl]
    · simp only [w]; split_ifs; exacts [le_rfl, hF0 _]
    · obtain ⟨h1, h2⟩ := hs Z' hZ'
      simp only [w, ne_eq, ite_eq_right_iff, Classical.not_imp] at h2
      exact ⟨h2.1.2.1, h1 ▸ anchor_mem h2.1.2.2⟩
  have hlim : Tendsto (fun F' : Finset V => ∑' Z', ∑ Z ∈ U,
      kuboSummand hτ ψ W Q T ((F'.filter fun x => x ∈ S : Finset V) : Set V) (Z, Z')) atTop
      (𝓝 (∑' Z', ∑ Z ∈ U, kuboSummand hτ ψ W Q T S (Z, Z'))) := by
    refine tendsto_tsum_of_dominated_convergence (bound := fun Z' => ∑ Z ∈ U, w Z Z')
      (summable_sum fun Z _ => hws Z) (fun Z' => ?_) (.of_forall fun F' Z' =>
        norm_sum_le_of_le _ fun Z _ => hw _ _ _ _)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop Z').mono fun F' hF' => ?_)
    refine Finset.sum_congr rfl fun Z _ => ?_
    have h : boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z' = boundaryCurrent
        hτ.isQuasiLocalAlgebra Φ Q ((F'.filter fun x => x ∈ S : Finset V) : Set V) Z' :=
      boundaryCurrent_congr _ _ _ fun x hx => by simp [hF' hx]
    simp only [kuboSummand, h]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun F' => ?_)
  have hU' := fun Z' => boundaryCurrent_of_notMem_powerset hR hτ Q (F' := F') (Z := Z')
    (S := (F'.filter fun x => x ∈ S : Finset V)) fun x hx => (Finset.mem_filter.1 hx).1
  rw [tsum_eq_sum (s := (F'.biUnion fun x => G.ball x R).powerset) fun Z' hZ' =>
    Finset.sum_eq_zero fun Z _ => kuboSummand_of_current_eq_zero hτ Q (.inr (hU' Z' hZ'))]
  exact (sum_sum_kuboSummand_eq_zero hR hM hτ Q hψ hγ hgap hW (Classical.arbitrary V) T _ U _ hU
    hU').symm

omit hM hψ hγ hgap hW hF hresp hτ in
/-- The weights of the pairs of terms near a summable set of pairs of sites are summable. -/
theorem summable_indicator_anchor {p p' : Finset V → Prop} (hp : ∀ Z, p Z → Φ Z ≠ 0 ∧ Z.Nonempty)
    (hp' : ∀ Z, p' Z → Φ Z ≠ 0 ∧ Z.Nonempty) {D : Set (V × V)} (hD : Summable (D.indicator F))
    (h : ∀ Z Z', p Z → p' Z' → ∀ x ∈ Z, ∀ y ∈ Z', (x, y) ∈ D) :
    Summable ({Z : Finset V × Finset V | p Z.1 ∧ p' Z.2}.indicator
      fun Z => F (anchor Z.1, anchor Z.2)) := by
  refine summable_of_card_fiber_le hD (fun b => Set.indicator_nonneg (fun x _ => hF0 x) b)
    (fun Z => (anchor Z.1, anchor Z.2)) (fun Z => Set.indicator_nonneg (fun x _ => hF0 _) Z)
    (fun Z => ?_) (smallSetMult G R * smallSetMult G R) fun b s hs => ?_
  · by_cases hZ : p Z.1 ∧ p' Z.2
    · rw [Set.indicator_of_mem (show Z ∈ {Z : Finset V × Finset V | p Z.1 ∧ p' Z.2} from hZ),
        Set.indicator_of_mem (h Z.1 Z.2 hZ.1 hZ.2 _ (anchor_mem (hp _ hZ.1).2) _
          (anchor_mem (hp' _ hZ.2).2))]
    · rw [Set.indicator_of_notMem (show Z ∉ {Z : Finset V × Finset V | p Z.1 ∧ p' Z.2} from hZ)]
      exact Set.indicator_nonneg (fun x _ => hF0 x) _
  · have hs' : ∀ Z ∈ s, (Φ Z.1 ≠ 0 ∧ b.1 ∈ Z.1) ∧ (Φ Z.2 ≠ 0 ∧ b.2 ∈ Z.2) := fun Z hZ => by
      obtain ⟨h1, h2⟩ := hs Z hZ
      have h2 := Set.mem_of_indicator_ne_zero h2
      rw [← h1]
      exact ⟨⟨(hp _ h2.1).1, anchor_mem (hp _ h2.1).2⟩, (hp' _ h2.2).1, anchor_mem (hp' _ h2.2).2⟩
    classical
    calc s.card ≤ (s.image Prod.fst ×ˢ s.image Prod.snd).card :=
          Finset.card_le_card Finset.subset_product
      _ ≤ _ := by
        rw [Finset.card_product]
        refine Nat.mul_le_mul (card_le_of_mem hR b.1 _ fun Z hZ => ?_)
          (card_le_of_mem hR b.2 _ fun Z hZ => ?_)
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hZ
          exact (hs' Y hY).1
        · obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.1 hZ
          exact (hs' Y hY).2

omit hM hψ hγ hgap hW hF in
/-- **Convergence.** The response of two boundaries that are near each other in a summable set of
pairs converges absolutely. -/
theorem summable_kuboSummand {S₁ S₂ : Set V} {D : Set (V × V)} (hD : Summable (D.indicator F))
    (h : ∀ Z Z' : Finset V, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₁ Z ≠ 0 →
      boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S₂ Z' ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z', (x, y) ∈ D) :
    Summable (kuboSummand hτ ψ W Q S₁ S₂) := by
  have hne : ∀ S Z, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z ≠ 0 → Φ Z ≠ 0 ∧ Z.Nonempty :=
    fun S Z => ne_zero_and_nonempty_of_boundaryCurrent_ne_zero
  refine .of_norm_bounded (summable_indicator_anchor hR hF0 (hne S₁) (hne S₂) hD h) fun Z => ?_
  refine Set.le_indicator_apply (fun hZ => ?_) fun hZ => ?_
  · exact hresp S₁ S₂ Z.1 Z.2 _ (anchor_mem (hne _ _ hZ.1).2) _ (anchor_mem (hne _ _ hZ.2).2)
  · exact (norm_eq_zero.2 (kuboSummand_of_current_eq_zero hτ Q ((not_and_or.1 hZ).imp not_not.1
      not_not.1))).le

open scoped Classical in
/-- **A region that is near a boundary in a summable set of pairs does not respond to it.** -/
theorem hasSum_kuboSummand_zero {T S : Set V} {D : Set (V × V)} (hD : Summable (D.indicator F))
    (hTS : ∀ Z Z' : Finset V, (Φ Z ≠ 0 ∧ ∃ x ∈ Z, x ∈ T) →
      boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z' ≠ 0 → ∀ x ∈ Z, ∀ y ∈ Z', (x, y) ∈ D) :
    HasSum (kuboSummand hτ ψ W Q T S) 0 := by
  have hne : ∀ Z, boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z ≠ 0 → Φ Z ≠ 0 ∧ Z.Nonempty :=
    fun Z => ne_zero_and_nonempty_of_boundaryCurrent_ne_zero
  have hws := summable_indicator_anchor hR hF0 (fun Z h => ⟨h.1, h.2.imp fun x hx => hx.1⟩) hne hD
    hTS
  have hw : ∀ T' ⊆ T, ∀ Z, ‖kuboSummand hτ ψ W Q T' S Z‖ ≤
      {Z : Finset V × Finset V | (Φ Z.1 ≠ 0 ∧ ∃ x ∈ Z.1, x ∈ T) ∧
        boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q S Z.2 ≠ 0}.indicator
        (fun Z => F (anchor Z.1, anchor Z.2)) Z := fun T' hT' Z => by
    refine Set.le_indicator_apply (fun h => ?_) fun h => ?_
    · exact hresp T' S Z.1 Z.2 _ (anchor_mem (h.1.2.imp fun x hx => hx.1)) _
        (anchor_mem (hne _ h.2).2)
    · refine (norm_eq_zero.2 (kuboSummand_of_current_eq_zero hτ Q ?_)).le
      rcases not_and_or.1 h with h | h
      · left
        by_cases hΦ : Φ Z.1 = 0
        · simp [boundaryCurrent, hΦ]
        · exact boundaryCurrent_of_disjoint _ _ _ fun x hx hxT => h ⟨hΦ, x, hx, hT' hxT⟩
      · exact .inr (not_not.1 h)
  have hsum : ∀ T' ⊆ T, Summable (kuboSummand hτ ψ W Q T' S) := fun T' hT' =>
    .of_norm_bounded hws (hw T' hT')
  refine (hsum T subset_rfl).hasSum_iff.2 ?_
  have hsub : ∀ F' : Finset V, ((F'.filter fun x => x ∈ T : Finset V) : Set V) ⊆ T := fun F' x hx =>
    (Finset.mem_filter.1 hx).2
  have hlim : Tendsto (fun F' : Finset V => ∑' Z, kuboSummand hτ ψ W Q
      ((F'.filter fun x => x ∈ T : Finset V) : Set V) S Z) atTop
      (𝓝 (∑' Z, kuboSummand hτ ψ W Q T S Z)) := by
    refine tendsto_tsum_of_dominated_convergence hws (fun Z => ?_)
      (.of_forall fun F' Z => hw _ (hsub F') Z)
    refine tendsto_const_nhds.congr' ((eventually_ge_atTop Z.1).mono fun F' hF' => ?_)
    have h : boundaryCurrent hτ.isQuasiLocalAlgebra Φ Q T Z.1 = boundaryCurrent
        hτ.isQuasiLocalAlgebra Φ Q ((F'.filter fun x => x ∈ T : Finset V) : Set V) Z.1 :=
      boundaryCurrent_congr _ _ _ fun x hx => by simp [hF' hx]
    simp only [kuboSummand, h]
  refine tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun F' => ?_)
  set T' := F'.filter fun x => x ∈ T
  have hU := fun Z => boundaryCurrent_of_notMem_powerset hR hτ Q (S := T') (F' := F') (Z := Z)
    fun x hx => (Finset.mem_filter.1 hx).1
  have hs := (hsum T' (hsub F')).prod_symm
  refine (((Equiv.prodComm _ _).tsum_eq _).symm.trans (hs.tsum_prod.trans (Eq.trans ?_
    (tsum_sum_kuboSummand_eq_zero hR hM hτ Q hψ hγ hgap hW hF0 hF hresp T' _ hU S)))).symm
  exact tsum_congr fun Z' => tsum_eq_sum fun Z hZ =>
    kuboSummand_of_current_eq_zero hτ Q (.inl (hU Z hZ))

end Gapped

end FurtherTheory
