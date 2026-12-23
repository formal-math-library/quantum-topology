import Canon.Lemmas.Duality.Oriented.PoincareDualityOpen
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Duality.Oriented.PairingCohomology

/-!
# The intersection form of a compact manifold

Let `M` be a compact Hausdorff manifold of dimension `n = k + k`, `k` positive, with an
orientation `O` on chains.  The cup pairing makes the rational cohomology of degree `k` a space
of finite dimension with a nondegenerate form, symmetric when `k` is even.

For an open `U` the classes of the cocycles with compact support in `U` form the subspace
`classesIn U`.  A class orthogonal to it is zero on `U`.  If `U` and `U'` are open and every
class which is zero on both is zero near the rest of `M`, then the orthogonal of
`classesIn U ⊔ classesIn U'` is contained in that subspace, and for disjoint `U`, `U'` the two
parts are orthogonal: this is the linear algebra behind the additivity of the signature.

## Main results

* `FurtherProofs.DInvariant.AlgebraicTopology.Oriented.selfPairing`: the form on `H^k(M; ℚ)`.
-/

open Set Submodule

noncomputable section

namespace FurtherProofs.DInvariant.AlgebraicTopology

open _root_.AlgebraicTopology

section Classes

variable {M : Type} [TopologicalSpace M]

/-- The rational cohomology class of a cocycle. -/
def cocycleClass {k : ℕ} {φ : singularCochain M ℚ k} (hφ : φ ∈ singularCocyclesB ℚ M ℚ k) :
    singularCohomologyB ℚ M ℚ k :=
  Submodule.Quotient.mk ⟨φ, hφ⟩

/-- Every class is the class of a cocycle. -/
theorem exists_cocycleClass_eq {k : ℕ} (x : singularCohomologyB ℚ M ℚ k) :
    ∃ (φ : singularCochain M ℚ k) (hφ : φ ∈ singularCocyclesB ℚ M ℚ k), x = cocycleClass hφ := by
  obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  exact ⟨φ, hφ, rfl⟩

/-- The class of a cocycle is zero exactly when the cocycle is a coboundary. -/
theorem cocycleClass_eq_zero_iff {k : ℕ} {φ : singularCochain M ℚ k}
    (hφ : φ ∈ singularCocyclesB ℚ M ℚ k) :
    cocycleClass hφ = 0 ↔ φ ∈ singularCoboundariesB ℚ M ℚ k :=
  singularCohomologyB.mk_eq_zero_iff

/-- On a compact space every cocycle has compact support. -/
theorem mem_compactSupportCocycles_univ [CompactSpace M] {q : ℕ} {φ : singularCochain M ℚ q}
    (hφ : φ ∈ singularCocyclesB ℚ M ℚ q) : φ ∈ compactSupportCocycles (univ : Set M) q :=
  ⟨⟨univ, isCompact_univ, subset_rfl, by
    rw [compl_univ]
    exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim⟩, hφ⟩

end Classes

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {n : ℕ}
  {O : singularChain M n → M → Prop} {k : ℕ}

/-- The cup pairing of a compact manifold on the cohomology of the middle degree. -/
def selfPairing (hO : IsOrientation O) (hk : k + k = n) :
    LinearMap.BilinForm ℚ (singularCohomologyB ℚ M ℚ k) :=
  ((cocycleCupPairing hO hk).compl₂
    (Submodule.inclusion fun _ hφ => mem_compactSupportCocycles_univ hφ)).liftQ₂ _ _
    (fun ψ hψ => by
      ext φ
      exact cupPairing_eq_zero_of_mem_coboundariesOn hO isOpen_univ hk
        (by rw [coboundariesOn_univ]; exact hψ) (mem_compactSupportCocycles_univ φ.2))
    (fun φ hφ => by
      ext ψ
      refine cupPairing_eq_zero_of_mem_compactSupportCoboundaries hO isOpen_univ hk
        (by rw [cocyclesOn_univ]; exact ψ.2) ?_
      cases k with
      | zero => exact mem_compactSupportCoboundaries_zero.2 ((Submodule.mem_bot ℚ).1 hφ)
      | succ i =>
        obtain ⟨η, hη⟩ := hφ
        exact mem_compactSupportCoboundaries_succ.2 ⟨η, ⟨univ, isCompact_univ, subset_rfl, by
          rw [compl_univ]
          exact fun σ hσ => (hσ (stdSimplex.vertex 0)).elim⟩, hη⟩)

/-- The form on the classes of two cocycles is their cup pairing. -/
theorem selfPairing_mk (hO : IsOrientation O) (hk : k + k = n) {φ ψ : singularCochain M ℚ k}
    (hφ : φ ∈ singularCocyclesB ℚ M ℚ k) (hψ : ψ ∈ singularCocyclesB ℚ M ℚ k) :
    selfPairing hO hk (cocycleClass hφ) (cocycleClass hψ) = cupPairing O univ φ ψ :=
  rfl

/-- The form is computed by a fundamental chain of any compact set off which the second cocycle
vanishes. -/
theorem selfPairing_mk_eq (hO : IsOrientation O) (hk : k + k = n) {φ ψ : singularCochain M ℚ k}
    (hφ : φ ∈ singularCocyclesB ℚ M ℚ k) (hψ : ψ ∈ singularCocyclesB ℚ M ℚ k) {K : Set M}
    (hK : IsCompact K) (hψK : IsVanishingOn ψ Kᶜ) {z : singularChain M n}
    (hz : IsOrientedFundamentalChain O K z) :
    selfPairing hO hk (cocycleClass hφ) (cocycleClass hψ) =
      Finsupp.linearCombination ℤ (cochainCupAux (LinearMap.mul ℚ ℚ) k k n φ ψ) z :=
  cupPairing_eq hO isOpen_univ hk (by rw [cocyclesOn_univ]; exact hφ) hψ hK (subset_univ K) hψK
    ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hz

/-- Poincaré duality: only zero is orthogonal to every class. -/
theorem eq_zero_of_selfPairing (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n)
    {x : singularCohomologyB ℚ M ℚ k} (hx : ∀ y, selfPairing hO hk x y = 0) : x = 0 := by
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
  refine (cocycleClass_eq_zero_iff hφ).2 ?_
  rw [← coboundariesOn_univ]
  refine (isPoincareDualityOn_univ hO hn).mem_coboundariesOn (by rw [cocyclesOn_univ]; exact hφ)
    fun q hq ψ hψ => ?_
  obtain rfl : q = k := by omega
  exact hx (cocycleClass (show ψ ∈ singularCocyclesB ℚ M ℚ q from hψ.2))

/-- The form is a bijection onto the dual space. -/
theorem bijective_selfPairing (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n) :
    Function.Bijective (selfPairing hO hk) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx =>
    eq_zero_of_selfPairing hO hn hk fun y => by rw [hx, LinearMap.zero_apply], fun l => ?_⟩
  obtain ⟨l', hl'⟩ := LinearMap.exists_extend
    (l ∘ₗ ((singularCoboundariesB ℚ M ℚ k).submoduleOf (singularCocyclesB ℚ M ℚ k)).mkQ)
  have hl'' : ∀ (φ : singularCochain M ℚ k) (hφ : φ ∈ singularCocyclesB ℚ M ℚ k),
      l' φ = l (cocycleClass hφ) := fun φ hφ => LinearMap.congr_fun hl' ⟨φ, hφ⟩
  obtain ⟨ψ, hψ, h⟩ := (isPoincareDualityOn_univ hO hn).exists_cupPairing_eq (j := k) hk l'
    fun φ hφ => by
      have hφZ : φ ∈ singularCocyclesB ℚ M ℚ k :=
        (compactSupportCoboundaries_le_compactSupportCocycles univ k hφ).2
      rw [LinearMap.mem_ker, hl'' φ hφZ, (cocycleClass_eq_zero_iff hφZ).2 ?_, map_zero]
      cases k with
      | zero => rw [mem_compactSupportCoboundaries_zero.1 hφ]; exact Submodule.zero_mem _
      | succ i =>
        obtain ⟨η, -, hη⟩ := mem_compactSupportCoboundaries_succ.1 hφ
        exact ⟨η, hη⟩
  rw [cocyclesOn_univ] at hψ
  refine ⟨cocycleClass hψ, LinearMap.ext fun y => ?_⟩
  obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq y
  rw [selfPairing_mk, h φ (mem_compactSupportCocycles_univ hφ), hl'' φ hφ]

/-- The cohomology of the middle degree of a compact oriented manifold has finite dimension. -/
theorem finiteDimensional_middle (hO : IsOrientation O) (hn : n ≠ 0) (hk : k + k = n) :
    FiniteDimensional ℚ (singularCohomologyB ℚ M ℚ k) :=
  (Basis.linearEquiv_dual_iff_finiteDimensional).1
    ⟨LinearEquiv.ofBijective _ (bijective_selfPairing hO hn hk)⟩

end Oriented

end FurtherProofs.DInvariant.AlgebraicTopology
