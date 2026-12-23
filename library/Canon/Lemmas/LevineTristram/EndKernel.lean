/-
Loops at the end of a three-manifold: half of their classes die in the manifold.
-/
import Canon.Lemmas.Duality.Oriented.EndHalfDimension
import Canon.Lemmas.Duality.UniversalCoefficient
import Canon.Lemmas.SingularHomology.LoopChain

/-!
# The kernel of a three-manifold with an end

Let `V` be a compact preconnected oriented manifold of dimension `k + k` which is the end of an
oriented manifold `M`.  The classes of `V` that extend over `M` pair to zero, so there are at most
half as many as classes of `V`.  Dually, of finitely many loops of `M` which can be moved into the
end, the rational combinations killed by every class of `M` form a subspace of codimension at most
half the first Betti number of `V`; a combination killed by every class bounds after multiplying
by a non-zero integer.

## Main results

* `AlgebraicTopology.End.two_mul_finrank_restrictionClasses_le`: half dies, at most half lives.
* `AlgebraicTopology.exists_smul_eq_boundary`: a chain killed by all cocycles is torsion.
* `AlgebraicTopology.End.exists_loops_subspace`: the subspace of dying combinations.
-/

open CategoryTheory Simplicial Opposite Set Topology Module

noncomputable section

namespace AlgebraicTopology

/-- A chain on which every rational cocycle vanishes has a non-zero multiple that is a boundary. -/
theorem exists_smul_eq_boundary {X : Type} [TopologicalSpace X] {k : ℕ} {γ : singularChain X k}
    (h : ∀ φ ∈ singularCocyclesB ℚ X ℚ k, Finsupp.linearCombination ℤ φ γ = 0) :
    ∃ (m : ℤ) (w : singularChain X (k + 1)), m ≠ 0 ∧
      singularChainBoundary X (k + 1) w = m • γ := by
  by_contra hne
  push Not at hne
  set B := LinearMap.range (singularChainBoundary X (k + 1))
  let g : ℤ →ₗ[ℤ] singularChain X k ⧸ B := LinearMap.toSpanSingleton ℤ _ (B.mkQ γ)
  have hg : Function.Injective g := LinearMap.ker_eq_bot.1 <| (Submodule.eq_bot_iff _).2 fun m hm => by
    by_contra hm0
    rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, ← map_smul, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero] at hm
    obtain ⟨w, hw⟩ := hm
    exact hne m w hm0 hw
  obtain ⟨e, he⟩ := (Module.Baer.of_divisible ℚ).extension_property g hg
    (LinearMap.toSpanSingleton ℤ ℚ (1 : ℚ))
  have h1 : e (B.mkQ γ) = 1 := by
    simpa [g] using LinearMap.congr_fun he 1
  have hφ : cochainOfLinearMap (e.comp B.mkQ) ∈ singularCocyclesB ℚ X ℚ k := by
    rw [singularCocyclesB, LinearMap.mem_ker]
    funext τ
    rw [singularCoboundary_cochainOfLinearMap_apply, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero B).2 (LinearMap.mem_range_self _ _), map_zero]
    rfl
  have h2 := h _ hφ
  rw [linearCombination_cochainOfLinearMap, LinearMap.comp_apply, h1] at h2
  exact one_ne_zero h2

/-- Homotopic loops have the same value under a cocycle. -/
theorem linearCombination_loopChain_eq_of_homotopic {X : Type} [TopologicalSpace X]
    {φ : singularCochain X ℚ 1} (hφ : φ ∈ singularCocyclesB ℚ X ℚ 1) {c c' : C(Circle, X)}
    (h : c.Homotopic c') :
    Finsupp.linearCombination ℤ φ (loopChain c) = Finsupp.linearCombination ℤ φ (loopChain c') := by
  obtain ⟨G⟩ := h
  have hb := singularChainBoundary_annulusChain G.toContinuousMap c c' (fun z => G.apply_zero z)
    fun z => G.apply_one z
  rw [eq_comm, ← sub_eq_zero, ← map_sub, ← hb,
    ← linearCombination_singularCoboundary_eq (R := ℚ), LinearMap.mem_ker.1 hφ,
    linearCombination_zero_cochain]

/-- The values of classes on finitely many loops, as a linear map on cohomology. -/
theorem exists_loopPeriods {X : Type} [TopologicalSpace X] {ι : Type*} (d : ι → C(Circle, X)) :
    ∃ S : singularCohomologyB ℚ X ℚ 1 →ₗ[ℚ] (ι → ℚ),
      ∀ (φ : singularCochain X ℚ 1) (hφ : φ ∈ singularCocyclesB ℚ X ℚ 1) j,
        S (cocycleClass hφ) j = Finsupp.linearCombination ℤ φ (loopChain (d j)) := by
  let s : singularCocyclesB ℚ X ℚ 1 →ₗ[ℚ] (ι → ℚ) :=
    { toFun := fun φ j => Finsupp.linearCombination ℤ φ.1 (loopChain (d j))
      map_add' := fun φ ψ => funext fun j => linearCombination_add_cochain φ.1 ψ.1 _
      map_smul' := fun r φ => funext fun j => linearCombination_smul_cochain r φ.1 _ }
  refine ⟨Submodule.liftQ _ s fun φ hφ => ?_, fun φ hφ j => rfl⟩
  obtain ⟨η, hη⟩ := hφ
  refine LinearMap.mem_ker.2 (funext fun j => ?_)
  show Finsupp.linearCombination ℤ φ.1 (loopChain (d j)) = 0
  rw [show φ.1 = _ from hη.symm, linearCombination_singularCoboundary_eq (R := ℚ),
    singularChainBoundary_loopChain, map_zero]

namespace End

variable {V M : Type} [TopologicalSpace V] [TopologicalSpace M] {β : C(ℝ × V, M)}
  (hβ : IsOpenEmbedding β) [T2Space M] [T2Space V] [CompactSpace V] [PreconnectedSpace V]

include hβ in
/-- **At most half lives.**  Classes which extend over `M` pair to zero. -/
theorem two_mul_finrank_restrictionClasses_le {n k : ℕ} {O : singularChain V n → V → Prop}
    {O' : singularChain M (n + 1) → M → Prop} (hO : IsOrientation O) (hO' : IsOrientation O')
    (hn : n ≠ 0) (hk : k + k = n) (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ)))
    (hcpt : IsCompact (band β)ᶜ) :
    2 * finrank ℚ (restrictionClasses β k) ≤ finrank ℚ (singularCohomologyB ℚ V ℚ k) := by
  have := Oriented.finiteDimensional_middle hO hn hk
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO' hcpt
  obtain ⟨c, hc, hcz⟩ := exists_cycle hβ hz
  obtain ⟨μ, hμ, hμ0, hkey⟩ := exists_factor hβ hO hO' hn hclosed hcpt hz hc hcz
  obtain ⟨z₀, hz₀⟩ := exists_isOrientedFundamentalChain hO (isCompact_univ (X := V))
  obtain ⟨r, hr0, hr⟩ : ∃ r : ℚ, r ≠ 0 ∧ ∀ v, μ v = r := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨1, one_ne_zero, fun v => isEmptyElim v⟩
    · exact ⟨μ hV.some, hμ0 _, fun v => hμ.apply_eq_of_preconnectedSpace _ _⟩
  set i := slice β (-1)
  have hres : ∀ {φ : singularCochain M ℚ k}, φ ∈ singularCocyclesB ℚ M ℚ k →
      singularCochainMap ℚ ℚ k i φ ∈ singularCocyclesB ℚ V ℚ k := fun hφ => by
    rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
      LinearMap.mem_ker.1 hφ, map_zero]
  have hzero : restrictionClasses β k ≤
      (Oriented.selfPairing hO hk).orthogonal (restrictionClasses β k) := by
    intro x hx y hy
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨a', rfl⟩ := hy
    obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq a
    obtain ⟨φ', hφ', rfl⟩ := exists_cocycleClass_eq a'
    show Oriented.selfPairing hO hk (cocycleClass (hres hφ')) (cocycleClass (hres hφ)) = 0
    have hcup : cochainCupAux (LinearMap.mul ℚ ℚ) k k n φ' φ ∈ singularCocyclesB ℚ M ℚ n := by
      subst hk
      exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) hφ' hφ
    have hcupV : cochainCupAux (LinearMap.mul ℚ ℚ) k k n (singularCochainMap ℚ ℚ k i φ')
        (singularCochainMap ℚ ℚ k i φ) ∈ singularCocyclesB ℚ V ℚ n := by
      subst hk
      exact cochainCup_mem_singularCocycles (LinearMap.mul ℚ ℚ) (hres hφ') (hres hφ)
    rw [Oriented.selfPairing_mk_eq hO hk _ (hres hφ) isCompact_univ
      (by rw [compl_univ]; exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim) hz₀]
    have h := hkey _ hcupV z₀ hz₀
    have hsc : ∀ ψ : singularCochain V ℚ n, scaleCochain μ ψ = r • ψ := fun ψ =>
      funext fun σ => by simp only [scaleCochain, hr, Pi.smul_apply, smul_eq_mul]
    rw [hsc, linearCombination_smul_cochain] at h
    refine (smul_eq_zero.1 (h.symm.trans ?_)).resolve_left hr0
    rw [← singularCochainMap_cochainCupAux, linearCombination_singularCochainMap_eq,
      ← singularChainPush_comp, linearCombination_push_negIncl ?_ hc, hcz,
      ← linearCombination_singularCoboundary_eq (R := ℚ), LinearMap.mem_ker.1 hcup,
      linearCombination_zero_cochain]
    rw [mem_cocyclesOn, LinearMap.mem_ker.1 hcup]
    exact isVanishingOn_zero _ _
  have hker : LinearMap.ker (Oriented.selfPairing hO hk) = ⊥ := (Submodule.eq_bot_iff _).2
    fun x hx => Oriented.eq_zero_of_selfPairing hO hn hk fun y => by
      rw [LinearMap.mem_ker.1 hx, LinearMap.zero_apply]
  have h := LinearMap.BilinForm.finrank_add_finrank_orthogonal'
    (B := Oriented.selfPairing hO hk) (restrictionClasses β k)
  have h1 := Submodule.finrank_mono hzero
  rw [hker, inf_bot_eq, finrank_bot] at h
  omega

include hβ in
/-- **Dying loops.**  Among the rational combinations of loops which move into the end, those
killed by every class of `M` form a subspace of codimension at most `N / 2`, where `N` bounds the
first Betti number of `V`. -/
theorem exists_loops_subspace {O : singularChain V 2 → V → Prop}
    {O' : singularChain M 3 → M → Prop} (hO : IsOrientation O) (hO' : IsOrientation O')
    (hclosed : ∀ a : ℝ, IsClosed (β '' (Iic a ×ˢ univ))) (hcpt : IsCompact (band β)ᶜ)
    {N : ℕ} (hN : finrank ℚ (singularCohomologyB ℚ V ℚ 1) ≤ N) {ι : Type*} [Fintype ι]
    (c : ι → C(Circle, M))
    (hc : ∀ j, ∃ d : C(Circle, V), (c j).Homotopic ((slice β (-1)).comp d)) :
    ∃ Z : Submodule ℚ (ι → ℚ), 2 * Fintype.card ι ≤ 2 * finrank ℚ Z + N ∧
      ∀ x ∈ Z, ∀ φ ∈ singularCocyclesB ℚ M ℚ 1,
        ∑ j, x j * Finsupp.linearCombination ℤ φ (loopChain (c j)) = 0 := by
  classical
  choose d hd using hc
  obtain ⟨S, hS⟩ := exists_loopPeriods d
  set W := (restrictionClasses β 1).map S
  let L : (ι → ℚ) →ₗ[ℚ] Module.Dual ℚ W :=
    LinearMap.mk₂ ℚ (fun x w => ∑ j, x j * (w : ι → ℚ) j)
      (fun x y w => by simp [add_mul, Finset.sum_add_distrib])
      (fun r x w => by simp [Finset.mul_sum, mul_assoc])
      (fun x w w' => by simp [mul_add, Finset.sum_add_distrib])
      (fun r x w => by simp [Finset.mul_sum, mul_left_comm])
  refine ⟨LinearMap.ker L, ?_, fun x hx φ hφ => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker L
    have h2 := Submodule.finrank_le (LinearMap.range L)
    have := Oriented.finiteDimensional_middle hO two_ne_zero (rfl : (1 : ℕ) + 1 = 2)
    have h3 : finrank ℚ W ≤ finrank ℚ (restrictionClasses β 1) := Submodule.finrank_map_le S _
    have h4 := two_mul_finrank_restrictionClasses_le hβ hO hO' two_ne_zero (k := 1) rfl hclosed hcpt
    rw [Subspace.dual_finrank_eq] at h2
    rw [finrank_fintype_fun_eq_card] at h1
    omega
  · have hres : singularCochainMap ℚ ℚ 1 (slice β (-1)) φ ∈ singularCocyclesB ℚ V ℚ 1 := by
      rw [singularCocyclesB, LinearMap.mem_ker, ← singularCochainMap_singularCoboundary,
        LinearMap.mem_ker.1 hφ, map_zero]
    have hw : S (cocycleClass hres) ∈ W :=
      Submodule.mem_map_of_mem ⟨cocycleClass hφ, rfl⟩
    have h := LinearMap.congr_fun (LinearMap.mem_ker.1 hx) ⟨_, hw⟩
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) h
    show _ = x j * S (cocycleClass hres) j
    rw [hS, linearCombination_singularCochainMap_eq,
      linearCombination_loopChain_eq_of_homotopic hφ (hd j), singularChainPush,
      lmapDomain_loopChain]

end End

end AlgebraicTopology
