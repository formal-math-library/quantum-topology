/-
Poincaré duality modulo a prime on a closed oriented manifold, from integral duality.
-/
import Canon.Bridge.Proofs.Manifold.PoincareDualMap
import Canon.Lemmas.AlgebraicTopology.CapLeibniz
import Canon.Lemmas.Bordism.Lagrangian
import Canon.Lemmas.SingularCohomology.Chains

/-!
# Duality modulo a prime

A cocycle modulo a prime of a closed oriented manifold which is orthogonal to all cocycles of the
complementary degree is a coboundary.  A cycle modulo the prime is, up to boundaries and multiples
of the prime, the cap product of a cocycle modulo the prime with the fundamental cycle: its boundary
divided by the prime is an integral cycle, to which integral duality applies in the next degree.

## Main results

* `FurtherProofs.InvolutiveCobordism.exists_capChain_of_boundary_eq_smul`
* `FurtherProofs.InvolutiveCobordism.mem_singularCoboundariesB_of_forall_cup_eq_zero`
* `FurtherProofs.InvolutiveCobordism.subsingleton_singularCohomologyB_complement`
-/

open AlgebraicTopology CategoryTheory Simplicial Opposite
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.InvolutiveCobordism

section Cap

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
  {o : Manifold.Orientation (𝓡 n) M} {μ : singularChain M n}

omit [T2Space M] [CompactSpace M] in
/-- The fundamental cycle of a manifold without boundary has no boundary. -/
private theorem boundary_eq_zero (hμ : Manifold.IsFundamentalCycle o μ) :
    singularChainBoundary M n μ = 0 := by
  have h := hμ.2.1
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at h
  exact eq_zero_of_mem_singularChainsIn_of_disjoint (disjoint_bot_left (a := (∅ : Set M))) h h

/-- **Cycles modulo an integer are cap products.** -/
theorem exists_capChain_of_boundary_eq_smul (hμ : Manifold.IsFundamentalCycle o μ) {m : ℤ}
    (hm : m ≠ 0) {p q : ℕ} (h : q + 2 + (p + 1) = n) {z : singularChain M (q + 2)}
    {w : singularChain M (q + 1)} (hz : singularChainBoundary M (q + 2) z = m • w) :
    ∃ (α : singularCochain M ℤ (p + 1)) (β : singularCochain M ℤ (p + 1 + 1))
      (a : singularChain M (q + 3)) (b : singularChain M (q + 2)),
      singularCoboundary ℤ M ℤ (p + 1) α = m • β ∧
        singularChainBoundary M (q + 3) a = capChain (q + 2) (p + 1) n α μ - z + m • b := by
  have hμb := boundary_eq_zero hμ
  have hw : singularChainBoundary M (q + 1) w = 0 := by
    have h1 := singularChainBoundary_singularChainBoundary q z
    rw [hz, map_zsmul] at h1
    exact (smul_eq_zero.1 h1).resolve_left hm
  obtain ⟨β, hβ, a₁, ha₁⟩ := hμ.exists_capChain_sub_eq_boundary (p := p + 1) (q := q) (by omega) hw
  have hmβ : m • β ∈ singularCocyclesB ℤ M ℤ (p + 1 + 1) := Submodule.smul_mem _ m hβ
  obtain ⟨ξ, hξ⟩ := mem_singularCoboundaries_succ_iff.1
    (hμ.mem_singularCoboundaries_of_capChain_eq_boundary (p := p + 1) (q := q) (by omega) hmβ
      ⟨z + m • a₁, by rw [map_add, map_zsmul, ha₁, capChain_zsmul_left, hz, ← smul_add,
        add_sub_cancel]⟩)
  have hcap := capChain_singularCoboundary (q + 1) (p + 1) n (by omega) ξ μ hμb
  rw [hξ, capChain_zsmul_left] at hcap
  set s : ℤ := (-1) ^ (q + 1 + 1)
  have hs : s * s = 1 := by rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  obtain ⟨α₀, hα₀, a₂, ha₂⟩ := hμ.exists_capChain_sub_eq_boundary (p := p) (q := q + 1) (by omega)
    (z := z + m • a₁ - s • capChain (q + 2) (p + 1) n ξ μ) (by
      rw [map_sub, map_add, map_zsmul, map_zsmul, ha₁, hz, ← smul_add, add_sub_cancel, hcap,
        sub_self])
  refine ⟨α₀ + s • ξ, s • β, a₂, -a₁, ?_, ?_⟩
  · rw [map_add, mem_singularCocycles_iff.1 hα₀, zero_add, map_zsmul, hξ, smul_comm]
  · rw [capChain_add_left, capChain_zsmul_left, ha₂, smul_neg]
    abel

end Cap

section Field

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- A cocycle modulo a prime which vanishes on the integral chains with boundary divisible by the
prime is a coboundary. -/
theorem mem_singularCoboundariesB_of_forall_boundary_eq_smul {X : Type} [TopologicalSpace X]
    {q : ℕ} {φ : singularCochain X (ZMod ℓ) (q + 1)}
    (hφ : φ ∈ singularCocyclesB (ZMod ℓ) X (ZMod ℓ) (q + 1))
    (h : ∀ (z : singularChain X (q + 1)) (w : singularChain X q),
      singularChainBoundary X (q + 1) z = (ℓ : ℤ) • w → Finsupp.linearCombination ℤ φ z = 0) :
    φ ∈ singularCoboundariesB (ZMod ℓ) X (ZMod ℓ) (q + 1) := by
  classical
  -- integral lifts of chains modulo the prime
  have hlift : ∀ (n : ℕ) (c : ((((singularChainComplexFunctor (ModuleCat.{0} (ZMod ℓ))).obj
      (ModuleCat.of (ZMod ℓ) (ULift.{0} (ZMod ℓ)))).obj (TopCat.of X)).X n)),
      ∃ z : singularChain X n, ∀ ψ : singularCochain X (ZMod ℓ) n,
        Finsupp.linearCombination ℤ ψ z = singularChainEval (ZMod ℓ) n ψ c := fun n c => by
    obtain ⟨z, hz⟩ := Finsupp.mapRange_surjective (Int.cast : ℤ → ZMod ℓ) Int.cast_zero
      ZMod.intCast_surjective (singularChainLinearEquivFinsupp (ZMod ℓ) X n c)
    refine ⟨z, fun ψ => ?_⟩
    show _ = Finsupp.llift (ZMod ℓ) (ZMod ℓ) (ZMod ℓ) _ ψ
      (singularChainLinearEquivFinsupp (ZMod ℓ) X n c)
    rw [← hz, Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.linearCombination_apply,
      Finsupp.sum_mapRange_index (by simp)]
    exact Finsupp.sum_congr fun s _ => by rw [zsmul_eq_mul, smul_eq_mul]
  suffices h0 : @Eq (singularCohomologyB (ZMod ℓ) X (ZMod ℓ) (q + 1))
      (Submodule.Quotient.mk ⟨φ, hφ⟩) 0 from singularCohomologyB.mk_eq_zero_iff.1 h0
  refine singularCohomologyB.kronecker_injective_of_field (ZMod ℓ) X (ZMod ℓ) (q + 1)
    (LinearMap.ext fun y => ?_)
  obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat _ (q + 1) y
  refine (singularCohomologyB.kronecker_mk_homologyπ (ZMod ℓ) _ c).trans ?_
  rw [map_zero]
  obtain ⟨z, hz⟩ := hlift _ (((((singularChainComplexFunctor (ModuleCat.{0} (ZMod ℓ))).obj
      (ModuleCat.of (ZMod ℓ) (ULift.{0} (ZMod ℓ)))).obj (TopCat.of X)).iCycles (q + 1)).hom c)
  have hdvd : ∀ s, (ℓ : ℤ) ∣ singularChainBoundary X (q + 1) z s := fun s => by
    have h1 := linearCombination_singularCoboundary_eq (R := ZMod ℓ) q
      (Pi.single s (1 : ZMod ℓ) : singularCochain X (ZMod ℓ) q) z
    rw [hz, singularChainEval_singularCoboundary_iCycles, Finsupp.linearCombination_apply,
      Finsupp.sum_eq_single s (fun t _ hts => by rw [Pi.single_eq_of_ne hts, smul_zero])
        (fun _ => zero_smul _ _), Pi.single_eq_same, zsmul_one] at h1
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1.symm
  choose w hw using hdvd
  exact (hz φ).symm.trans (h z (Finsupp.onFinset (singularChainBoundary X (q + 1) z).support w
    fun s hs => Finsupp.mem_support_iff.2 fun h0 => hs ((mul_eq_zero.1
      ((hw s).symm.trans h0)).resolve_left (by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero)))
    (Finsupp.ext fun s => hw s))

variable {n : ℕ} {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) 1 M]
  {o : Manifold.Orientation (𝓡 n) M} {μ : singularChain M n}

/-- **Duality modulo a prime**: a cocycle orthogonal to all cocycles of the complementary degree
is a coboundary. -/
theorem mem_singularCoboundariesB_of_forall_cup_eq_zero (hμ : Manifold.IsFundamentalCycle o μ)
    {p q : ℕ} (h : q + 2 + (p + 1) = n) {φ : singularCochain M (ZMod ℓ) (q + 2)}
    (hφ : φ ∈ singularCocyclesB (ZMod ℓ) M (ZMod ℓ) (q + 2))
    (h0 : ∀ ψ ∈ singularCocyclesB (ZMod ℓ) M (ZMod ℓ) (p + 1), Finsupp.linearCombination ℤ
      (cochainCupAux (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) (q + 2) (p + 1) n φ ψ) μ = 0) :
    φ ∈ singularCoboundariesB (ZMod ℓ) M (ZMod ℓ) (q + 2) := by
  refine mem_singularCoboundariesB_of_forall_boundary_eq_smul hφ fun z w hz => ?_
  obtain ⟨α, β, a, b, hα, ha⟩ := exists_capChain_of_boundary_eq_smul hμ
    (show (ℓ : ℤ) ≠ 0 by exact_mod_cast (Fact.out : ℓ.Prime).ne_zero) h hz
  have hℓ : ∀ x : ZMod ℓ, (ℓ : ℤ) • x = 0 := fun x => by
    rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
  have h1 := congrArg (Finsupp.linearCombination ℤ φ) ha
  have h2 : Finsupp.linearCombination ℤ φ (singularChainBoundary M (q + 3) a) = 0 := by
    refine (linearCombination_singularCoboundary_eq (R := ZMod ℓ) (q + 2) φ a).symm.trans ?_
    rw [mem_singularCocycles_iff.1 hφ]
    exact LinearMap.congr_fun (Finsupp.linearCombination_zero _ _ _) a
  have h3 : Finsupp.linearCombination ℤ φ (capChain (q + 2) (p + 1) n α μ) = 0 := by
    refine (linearCombination_capChain _ _ _ α φ μ).trans (Eq.trans ?_
      (h0 (fun s => (α s : ZMod ℓ)) (mem_singularCocycles_iff.2 (funext fun s => ?_))))
    · refine congrArg (fun f => Finsupp.linearCombination ℤ f μ) (funext fun s => ?_)
      rw [cochainCupAux_apply, LinearMap.mul_apply', zsmul_eq_mul, mul_comm]
    · have h4 := congrArg (Int.cast : ℤ → ZMod ℓ) (congrFun hα s)
      rw [singularCoboundary_apply] at h4 ⊢
      refine Eq.trans ?_ (h4.trans ?_)
      · push_cast
        simp
      · rw [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
        rfl
  have h5 : Finsupp.linearCombination ℤ φ (singularChainBoundary M (q + 3) a) =
      Finsupp.linearCombination ℤ φ (capChain (q + 2) (p + 1) n α μ) -
        Finsupp.linearCombination ℤ φ z + (ℓ : ℤ) • Finsupp.linearCombination ℤ φ b :=
    h1.trans (by rw [map_add, map_sub, map_zsmul])
  rw [h2, h3, hℓ, add_zero, zero_sub, eq_comm, neg_eq_zero] at h5
  exact h5

/-- **Complementary degrees**: without classes of a positive degree modulo a prime there are none
of the complementary degree, if this is at least two. -/
theorem subsingleton_singularCohomologyB_complement (hμ : Manifold.IsFundamentalCycle o μ)
    {p q : ℕ} (h : q + 2 + (p + 1) = n)
    [Subsingleton (singularCohomologyB (ZMod ℓ) M (ZMod ℓ) (p + 1))] :
    Subsingleton (singularCohomologyB (ZMod ℓ) M (ZMod ℓ) (q + 2)) := by
  subst h
  refine subsingleton_of_forall_eq 0 fun a => ?_
  obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  refine singularCohomologyB.mk_eq_zero_iff.2
    (mem_singularCoboundariesB_of_forall_cup_eq_zero hμ rfl φ.2 fun ψ hψ => ?_)
  obtain ⟨η, rfl⟩ := mem_singularCoboundaries_succ_iff.1 (singularCohomologyB.mk_eq_zero_iff.1
    (Subsingleton.elim (α := singularCohomologyB (ZMod ℓ) M (ZMod ℓ) (p + 1))
      (Submodule.Quotient.mk ⟨ψ, hψ⟩) 0))
  have hL := singularCoboundary_cochainCupAux (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) (q + 2) p φ.1 η
  have h0 := linearCombination_singularCoboundary_eq (R := ZMod ℓ) (q + 2 + p)
    (cochainCupAux (LinearMap.mul (ZMod ℓ) (ZMod ℓ)) (q + 2) p (q + 2 + p) φ.1 η) μ
  rw [hL, mem_singularCocycles_iff.1 φ.2, map_zero, LinearMap.zero_apply, zero_add,
    linearCombination_zsmul_fun] at h0
  replace h0 := h0.trans ((congrArg _ (boundary_eq_zero hμ)).trans (map_zero _))
  rcases neg_one_pow_eq_or ℤ (q + 2) with h | h
  · rwa [h, one_zsmul] at h0
  · rwa [h, neg_one_zsmul, neg_eq_zero] at h0

end Field

end FurtherProofs.InvolutiveCobordism

end
