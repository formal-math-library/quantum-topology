import Canon.Lemmas.FurtherNotions.MathlibLinks.CartanRootSystem
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.PositiveRoots
import Canon.Lemmas.Tilting.Linkage.Separation
import Canon.Published.RootSystem.Linkage
import Canon.RootSystem.Facet
import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.Analysis.Real.Cardinality
import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.Topology.Algebra.Module.Basic

/-!
# Walls for the dot action of an affine Weyl group

A wall of a root datum, in the sense of `RootPairing.Base.IsWall`, is a hyperplane spanned by a
facet in the closure of an alcove. Every hyperplane `⟨x + ρ, β^∨⟩ = k p` of a positive root `β` has
points on no other such hyperplane, and the facet of such a point spans it; so the walls are just
these hyperplanes. For a Cartan datum they are the walls `Published.RootSystem.IsWall` at every `ℓ`
that is prime to the ratio of the square lengths of long and short roots.

## Main results

* `Published.Links.Walls.isWall_iff`: the walls of a reduced root datum.
* `Published.RootSystem.isWall_iff_isWall_baseOf`: the walls of a simple Cartan datum.
-/

namespace Published.Links.Walls

open scoped TensorProduct Topology
open Filter RootPairing

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]

/-- The pairing of a pure tensor with the coroot of a root. -/
theorem realCorootPairing_tmul (P : RootPairing ι ℤ M N) (β : ι) (r : ℝ) (x : M) :
    P.realCorootPairing β (r ⊗ₜ x) = r * P.coroot' β x := by
  simp [realCorootPairing, mul_comm]

variable [Fintype ι] {P : RootPairing ι ℤ M N} (b : P.Base)

/-- For two different positive roots `β` and `γ` of a reduced root datum some point is orthogonal
to the coroot of `β` and not to that of `γ`. -/
theorem exists_realCorootPairing_eq_zero_and_ne_zero [P.IsReduced] {β γ : ι} (hβ : b.IsPos β)
    (hγ : b.IsPos γ) (h : γ ≠ β) :
    ∃ w, P.realCorootPairing β w = 0 ∧ P.realCorootPairing γ w ≠ 0 := by
  have := Module.IsReflexive.of_isPerfPair P.toLinearMap
  refine ⟨1 ⊗ₜ (2 • P.root γ - P.pairing γ β • P.root β), ?_, ?_⟩
  · rw [realCorootPairing_tmul]
    simp [mul_comm]
  · have h4 : P.coxeterWeight γ β ≠ 4 := by
      rw [← P.linearIndependent_iff_coxeterWeight_ne_four, IsReduced.linearIndependent_iff]
      refine ⟨h, fun h' => ?_⟩
      have h1 : P.reflectionPerm β β = γ := P.root.injective (by rw [h']; simp)
      rw [← h1] at hγ
      exact (Base.IsPos.neg_iff_not b β).1 hγ hβ
    rw [realCorootPairing_tmul, one_mul, Int.cast_ne_zero]
    contrapose! h4
    simp at h4
    rw [coxeterWeight]
    linarith

/-- If a point lies strictly between two neighbouring hyperplanes for each positive root except
possibly `β`, then so do the points near it on every line through it. -/
theorem eventually_facet (p : ℕ) (n : ι → ℤ) {x w : ℝ ⊗[ℤ] M} {β : ι}
    (h : ∀ γ, b.IsPos γ → γ ≠ β →
      (n γ - 1) * p < P.realCorootPairing γ x ∧ P.realCorootPairing γ x < n γ * p) :
    ∀ᶠ s in 𝓝 (0 : ℝ), ∀ γ, b.IsPos γ → γ ≠ β →
      (n γ - 1) * p < P.realCorootPairing γ (x + s • w) ∧
        P.realCorootPairing γ (x + s • w) < n γ * p := by
  refine eventually_all.2 fun γ => ?_
  by_cases hγ : b.IsPos γ ∧ γ ≠ β
  · have hc : Tendsto (fun s : ℝ => P.realCorootPairing γ (x + s • w)) (𝓝 0)
        (𝓝 (P.realCorootPairing γ x)) := by
      have : Continuous fun s : ℝ => P.realCorootPairing γ (x + s • w) := by
        simp only [map_add, map_smul, smul_eq_mul]
        fun_prop
      simpa using this.tendsto 0
    filter_upwards [hc.eventually_const_lt (h γ hγ.1 hγ.2).1,
      hc.eventually_lt_const (h γ hγ.1 hγ.2).2] with s h1 h2 _ _ using ⟨h1, h2⟩
  · exact Eventually.of_forall fun s h1 h2 => absurd ⟨h1, h2⟩ hγ

/-- Each hyperplane has a point that lies on no hyperplane of another positive root. -/
theorem exists_generic [P.IsReduced] (p : ℕ) {β : ι} (hβ : b.IsPos β) (k : ℤ) :
    ∃ x : ℝ ⊗[ℤ] M, P.realCorootPairing β x = k * p ∧ ∀ γ, b.IsPos γ → γ ≠ β → ∀ m : ℤ,
      P.realCorootPairing γ x ≠ m * p := by
  obtain ⟨v, hv, hv'⟩ := Module.Dual.exists_forall_mem_ne_zero_of_forall_exists
    (LinearMap.ker (P.realCorootPairing β))
    (fun γ : {γ // b.IsPos γ ∧ γ ≠ β} => P.realCorootPairing γ) fun γ =>
      exists_realCorootPairing_eq_zero_and_ne_zero b hβ γ.2.1 γ.2.2
  have hc : (⋃ (γ : {γ // b.IsPos γ ∧ γ ≠ β}) (m : ℤ), {t : ℝ |
      P.realCorootPairing γ ((k * p / 2 : ℝ) ⊗ₜ P.root β + t • v) = m * p}).Countable := by
    refine Set.countable_iUnion fun γ => Set.countable_iUnion fun m =>
      Set.Subsingleton.countable fun t ht t' ht' => ?_
    have h := (show _ = _ from ht).trans (show _ = _ from ht').symm
    rw [map_add, map_add, add_right_inj, map_smul, map_smul] at h
    exact smul_left_injective ℝ (hv' γ) h
  obtain ⟨t, ht⟩ : ∃ t, t ∉ ⋃ (γ : {γ // b.IsPos γ ∧ γ ≠ β}) (m : ℤ), {t : ℝ |
      P.realCorootPairing γ ((k * p / 2 : ℝ) ⊗ₜ P.root β + t • v) = m * p} := by
    by_contra! h
    exact Set.not_countable_univ ((Set.eq_univ_of_forall h) ▸ hc)
  refine ⟨(k * p / 2 : ℝ) ⊗ₜ P.root β + t • v, ?_, fun γ hγ hne m h => ht ?_⟩
  · rw [map_add, realCorootPairing_tmul, map_smul, LinearMap.mem_ker.1 hv]
    simp
  · exact Set.mem_iUnion₂.2 ⟨⟨γ, hγ, hne⟩, m, h⟩

/-- **The walls of a reduced root datum** are the hyperplanes `⟨x + ρ, β^∨⟩ = k p` for the positive
roots `β` and the integers `k`. -/
theorem isWall_iff [P.IsReduced] {p : ℕ} (hp : 0 < p) (H : Set (ℝ ⊗[ℤ] M)) :
    b.IsWall p H ↔ ∃ β, b.IsPos β ∧ ∃ k : ℤ,
      H = {x | P.realCorootPairing β (x + b.halfSumPosRoots) = k * p} := by
  constructor
  · rintro ⟨C, -, S, n, -, -, -, ⟨β, m, rfl⟩, -⟩
    rcases Base.IsPos.or_neg b β with h | h
    · exact ⟨β, h, m, rfl⟩
    · refine ⟨P.reflectionPerm β β, h, -m, Set.ext fun x => ?_⟩
      have h1 : P.realCorootPairing (P.reflectionPerm β β) = -P.realCorootPairing β := by
        ext y
        simp [realCorootPairing_tmul]
      simp only [Set.mem_ofPred_eq, h1, LinearMap.neg_apply, Int.cast_neg, neg_mul, neg_inj]
  · rintro ⟨β, hβ, k, rfl⟩
    classical
    have hp' : (0 : ℝ) < p := by exact_mod_cast hp
    obtain ⟨x, hx, hx'⟩ := exists_generic b p hβ k
    let n : ι → ℤ := Function.update (fun γ => ⌈P.realCorootPairing γ x / p⌉) β k
    have hnβ : n β = k := Function.update_self ..
    have hn : ∀ γ, b.IsPos γ → γ ≠ β →
        (n γ - 1) * p < P.realCorootPairing γ x ∧ P.realCorootPairing γ x < n γ * p := by
      intro γ hγ hne
      have h1 : n γ = ⌈P.realCorootPairing γ x / p⌉ := Function.update_of_ne hne ..
      have h2 := Int.ceil_lt_add_one (P.realCorootPairing γ x / p)
      have h3 := Int.le_ceil (P.realCorootPairing γ x / p)
      rw [← h1] at h2 h3
      refine ⟨?_, lt_of_le_of_ne ?_ (hx' γ hγ hne _)⟩
      · rw [← lt_div_iff₀ hp']
        linarith
      · rwa [← div_le_iff₀ hp']
    -- the facet of `x` and an alcove below it
    have hF : ∀ y, y ∈ b.facetSet p {β} n ↔ P.realCorootPairing β (y + b.halfSumPosRoots) = k * p ∧
        ∀ γ, b.IsPos γ → γ ≠ β → (n γ - 1) * p < P.realCorootPairing γ (y + b.halfSumPosRoots) ∧
          P.realCorootPairing γ (y + b.halfSumPosRoots) < n γ * p := by
      intro y
      constructor
      · intro h
        exact ⟨hnβ ▸ (h β hβ).1 rfl, fun γ hγ hne => (h γ hγ).2 hne⟩
      · rintro ⟨h1, h2⟩ γ hγ
        refine ⟨?_, fun h => h2 γ hγ h⟩
        rintro rfl
        rw [h1, hnβ]
    have hxF : x - b.halfSumPosRoots ∈ b.facetSet p {β} n := by
      rw [hF, sub_add_cancel]
      exact ⟨hx, hn⟩
    have hC : (b.facetSet p ∅ n).Nonempty := by
      obtain ⟨s, h1, h2, h3⟩ := (((eventually_facet b p n hn
        (w := -((1 : ℝ) ⊗ₜ P.root β))).filter_mono nhdsWithin_le_nhds).and
          (Ioo_mem_nhdsGT (half_pos hp'))).exists
      refine ⟨x + s • -((1 : ℝ) ⊗ₜ P.root β) - b.halfSumPosRoots, fun γ hγ =>
        ⟨fun h => absurd h (Set.notMem_empty _), fun _ => ?_⟩⟩
      rw [sub_add_cancel]
      by_cases hne : γ = β
      · subst hne
        have h4 : P.realCorootPairing γ (x + s • -((1 : ℝ) ⊗ₜ P.root γ)) = k * p - s * 2 := by
          rw [map_add, hx, map_smul, map_neg, realCorootPairing_tmul]
          simp [sub_eq_add_neg]
        rw [h4, hnβ]
        constructor <;> linarith
      · exact h1 γ hγ hne
    refine ⟨b.facetSet p ∅ n, ⟨hC, n, rfl⟩, {β}, n, ⟨_, hxF⟩, ⟨β, ⟨hβ, rfl⟩, fun _ h => h.2⟩, ?_,
      ⟨β, k, rfl⟩, ?_⟩
    · intro y hy
      rw [hF] at hy
      refine ⟨∅, n, hC, rfl, fun γ hγ => ⟨fun h => absurd h (Set.notMem_empty _), fun _ => ?_⟩⟩
      by_cases hne : γ = β
      · subst hne
        rw [hy.1, hnβ]
        constructor
        · nlinarith
        · exact le_rfl
      · exact ⟨(hy.2 γ hγ hne).1.le, (hy.2 γ hγ hne).2.le⟩
    · apply Set.Subset.antisymm
      · intro y hy
        have hz : P.realCorootPairing β (y + b.halfSumPosRoots - x) = 0 := by
          rw [map_sub, hx, show _ = _ from hy, sub_self]
        obtain ⟨s, h1, h2⟩ := (((eventually_facet b p n hn
          (w := y + b.halfSumPosRoots - x)).filter_mono nhdsWithin_le_nhds).and
            (self_mem_nhdsWithin (s := Set.Ioi (0 : ℝ)))).exists
        have h3 : x + s • (y + b.halfSumPosRoots - x) - b.halfSumPosRoots ∈
            b.facetSet p {β} n := by
          rw [hF, sub_add_cancel]
          exact ⟨by rw [map_add, hx, map_smul, hz, smul_zero, add_zero], h1⟩
        have h4 := AffineMap.lineMap_mem s⁻¹ (subset_affineSpan ℝ _ hxF)
          (subset_affineSpan ℝ _ h3)
        have h5 : s⁻¹ * s = 1 := inv_mul_cancel₀ (ne_of_gt h2)
        rwa [AffineMap.lineMap_apply_module', sub_sub_sub_cancel_right, add_sub_cancel_left,
          smul_smul, h5, one_smul, sub_add_sub_cancel, add_sub_cancel_right] at h4
      · have h1 : affineSpan ℝ (b.facetSet p {β} n) ≤ AffineSubspace.mk' (x - b.halfSumPosRoots)
            (LinearMap.ker (P.realCorootPairing β)) := by
          refine affineSpan_le.2 fun y hy => ?_
          rw [SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, ← sub_add,
            sub_add_eq_add_sub, map_sub, hx, ((hF y).1 hy).1, sub_self]
        intro y hy
        have h2 := h1 hy
        rw [AffineSubspace.mem_mk', vsub_eq_sub, LinearMap.mem_ker, ← sub_add,
            sub_add_eq_add_sub, map_sub, hx, sub_eq_zero] at h2
        exact h2

end Published.Links.Walls

namespace Published.RootSystem

open QuantumGroup QuantumGroup.CartanDatum FurtherNotions Links.Walls
open FurtherNotions.QuantumGroup.CartanDatum (dotProductEquiv_simpleRoot_single)
open scoped TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I}

/-- The natural isomorphism `ℝ ⊗ ℤ^I ≃ ℝ^I` carries the pairing with the coroot of a root, in the
root datum of a Cartan datum, to `Published.RootSystem.realCorootPairing`. -/
theorem realCorootPairing_piScalarRight (hC : C.IsFiniteType) (β : C.roots) (x : ℝ ⊗[ℤ] (I → ℤ)) :
    realCorootPairing C β (TensorProduct.piScalarRight ℤ ℝ ℝ I x) =
      (hC.rootPairing ℤ).realCorootPairing β x := by
  induction x with
  | zero => simp [realCorootPairing]
  | add x y hx hy =>
    rw [map_add, map_add, ← hx, ← hy]
    simp only [realCorootPairing, Pi.add_apply, mul_add, Finset.sum_add_distrib, add_div]
  | tmul r x =>
    have h := hC.rootPairing_coroot'_intCast (R := ℤ) β x
    simp only [Int.cast_id] at h
    have h0 : (C.rootNorm β : ℝ) ≠ 0 := by exact_mod_cast (C.rootNorm_pos_of_mem_roots β.2).ne'
    have h1 := congrArg (Int.cast : ℤ → ℝ) (corootPairing_mul_rootNorm (C := C) β.2 x)
    push_cast [form] at h1
    rw [realCorootPairing_tmul, h, realCorootPairing, div_eq_iff h0, mul_assoc, h1,
      Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp
    ring

/-- The half sum of the positive roots has all coordinates `1` in the fundamental weights. -/
theorem piScalarRight_halfSumPosRoots (hC : C.IsFiniteType) [Fintype C.roots] :
    TensorProduct.piScalarRight ℤ ℝ ℝ I
        (hC.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)).halfSumPosRoots =
      fun i => (C.rho i : ℝ) := by
  classical
  have h1 : ∑ β ∈ Finset.univ.filter (hC.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)).IsPos,
      (hC.rootPairing ℤ).root β = 2 • C.rho := by
    rw [← hC.finsum_toWeight_positiveRoots, finsum_mem_eq_finite_toFinset_sum _
      hC.finite_positiveRoots]
    refine Finset.sum_bij (fun β _ => β.1) (fun β hβ => ?_) (fun _ _ _ _ h => Subtype.ext h)
      (fun β hβ => ?_) fun β _ => ?_
    · exact (Set.Finite.mem_toFinset _).2 ((hC.isPos_baseOf_iff _ _ β).1 (Finset.mem_filter.1 hβ).2)
    · have h := (Set.Finite.mem_toFinset _).1 hβ
      exact ⟨⟨β, h.1⟩, Finset.mem_filter.2
        ⟨Finset.mem_univ _, (hC.isPos_baseOf_iff _ _ _).2 h⟩, rfl⟩
    · funext i
      exact (hC.rootPairing_root_apply β i).trans Int.cast_id
  have h2 : (hC.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)).halfSumPosRoots =
      (1 / 2 : ℝ) ⊗ₜ[ℤ] (2 • C.rho) := by
    rw [← h1, RootPairing.Base.halfSumPosRoots]
  rw [h2]
  funext i
  simp [mul_comm]

/-- **The walls of a simple Cartan datum.**  If `ℓ` is positive and prime to the ratio of the square
lengths of long and short roots, then the walls `Published.RootSystem.IsWall` at `ℓ` are the walls
`RootPairing.Base.IsWall` at `ℓ` of the root datum of `C` with its base of simple roots. -/
theorem isWall_iff_isWall_baseOf (hC : C.IsSimple) [Fintype C.roots] {ℓ : ℕ} (hℓ : 0 < ℓ)
    (hD : ℓ.Coprime C.lacingNumber) (H : Set (I → ℝ)) :
    IsWall C ℓ H ↔ (hC.1.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)).IsWall ℓ
      (TensorProduct.piScalarRight ℤ ℝ ℝ I ⁻¹' H) := by
  have h1 (β : C.roots) : rootLevel C ℓ β = ℓ := by
    obtain ⟨i, hi, -⟩ := C.exists_rootNorm_eq_and_dvd_form β.2
    rw [rootLevel, hi, Int.mul_ediv_cancel_left _ two_ne_zero, Int.gcd_natCast_natCast,
      (C.coprime_d_of_coprime_lacingNumber hC hD i).gcd_eq_one, Nat.div_one]
  have h2 (β : C.roots) (k : ℤ) :
      H = {x | realCorootPairing C β (fun i => x i + C.rho i) = k * rootLevel C ℓ β} ↔
        TensorProduct.piScalarRight ℤ ℝ ℝ I ⁻¹' H =
          {x | (hC.1.rootPairing ℤ).realCorootPairing β (x +
            (hC.1.baseOf _ (dotProductEquiv_simpleRoot_single ℤ)).halfSumPosRoots) = k * ℓ} := by
    rw [← Set.preimage_eq_preimage (TensorProduct.piScalarRight ℤ ℝ ℝ I).surjective]
    refine Eq.congr_right (Set.ext fun x => ?_)
    rw [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_ofPred_eq, h1,
      ← realCorootPairing_piScalarRight hC.1, map_add, piScalarRight_halfSumPosRoots]
    rfl
  rw [isWall_iff _ hℓ]
  constructor
  · rintro ⟨β, hβ, k, h⟩
    exact ⟨⟨β, hβ.1⟩, (hC.1.isPos_baseOf_iff _ _ _).2 hβ, k, (h2 _ k).1 h⟩
  · rintro ⟨β, hβ, k, h⟩
    exact ⟨β, (hC.1.isPos_baseOf_iff _ _ β).1 hβ, k, (h2 β k).2 h⟩

end Published.RootSystem
