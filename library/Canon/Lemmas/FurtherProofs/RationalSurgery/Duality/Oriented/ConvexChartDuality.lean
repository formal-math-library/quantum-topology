/-
Poincaré duality, in pairing form, on a convex piece of a chart of an oriented manifold.
-/
import Canon.Lemmas.Duality.Oriented.CupPairing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.ConvexChartTop

/-!
# Poincaré duality on a convex piece of a chart

Let `M` be a Hausdorff manifold of dimension `n ≠ 0` with an orientation `O` on chains
(`AlgebraicTopology.IsOrientation`), and let `U` be an open subset of the source of a chart of `M`
whose image in the chart is convex.  Then Poincaré duality in pairing form holds on `U`
(`AlgebraicTopology.Oriented.IsPoincareDualityOn`): this is the base case of the Mayer–Vietoris
induction over the open subsets of `M`.  The chart is any chart of `M`; it need not be related to
the orientation.

The cohomology of `U` is that of a point and its cohomology with compact support is `ℚ` in degree
`n`, by evaluation on fundamental chains, and zero in the other degrees; the cup pairing of the
constant cochain `1` with a cocycle with compact support is that evaluation.

## Main results

* `AlgebraicTopology.cochainCupAux_const_left`: a constant cochain of degree `0` is a left unit
  of the cup product of cochains, up to the constant.
* `AlgebraicTopology.Oriented.cupPairing_const`: the cup pairing with a constant cochain of
  degree `0`.
* `AlgebraicTopology.Oriented.isPoincareDualityOn_of_forall`: Poincaré duality on an open set
  with the cohomology of a point and the cohomology with compact support of `ℝⁿ`.
* `AlgebraicTopology.Oriented.isPoincareDualityOn_of_isOpenEmbedding`: Poincaré duality on an
  open set which a function to `ℝⁿ` maps by an open embedding onto a convex set.
* `AlgebraicTopology.Oriented.isPoincareDualityOn_of_convex_chart`: Poincaré duality on a convex
  piece of a chart.
-/

open Set

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

open _root_.AlgebraicTopology

section Const

/-- A constant `0`-cochain is a left unit of the cup product of cochains, up to the constant: the
product of the constant `0`-cochain `a` with a `q`-cochain `ψ` is `s ↦ m a (ψ s)`. -/
theorem cochainCupAux_const_left {R : Type*} [CommRing R] {A B C : Type*} [AddCommGroup A]
    [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] {S : SSet}
    (m : A →ₗ[R] B →ₗ[R] C) (q : ℕ) (a : A) (ψ : S.obj (Opposite.op (SimplexCategory.mk q)) → B)
    (s : S.obj (Opposite.op (SimplexCategory.mk q))) :
    cochainCupAux m 0 q q (fun _ => a) ψ s = m a (ψ s) := by
  rw [cochainCupAux_apply, map_backFace_self S q q rfl s]
  rfl

/-- A constant rational `0`-cochain is a cocycle, on every subset. -/
theorem const_mem_cocyclesOn {M : Type} [TopologicalSpace M] (W : Set M) (a : ℚ) :
    (fun _ => a : singularCochain M ℚ 0) ∈ cocyclesOn W 0 := fun σ _ => by
  rw [singularCoboundary_zero_apply, sub_self]

end Const

namespace Oriented

open _root_.AlgebraicTopology.Oriented

variable {M : Type} [TopologicalSpace M] {n : ℕ} {O : singularChain M n → M → Prop}

/-- **The cup pairing with a constant.**  The cup pairing on the open set `W` of the constant
`0`-cochain `a` with a cocycle `φ` of degree `n` which vanishes off the compact subset `K` of `W`
is `a` times the value of `φ` on any fundamental chain of `K` carried by `W`. -/
theorem cupPairing_const [T2Space M] (hO : IsOrientation O) {W K : Set M} (hW : IsOpen W)
    (a : ℚ) {φ : singularCochain M ℚ n} (hφ : singularCoboundary ℚ M ℚ n φ = 0)
    (hK : IsCompact K) (hKW : K ⊆ W) (hφK : IsVanishingOn φ Kᶜ) {z : singularChain M n}
    (hz : z ∈ singularChainsIn M W n) (hzK : IsOrientedFundamentalChain O K z) :
    cupPairing O W (fun _ => a : singularCochain M ℚ 0) φ =
      a * Finsupp.linearCombination ℤ φ z := by
  rw [cupPairing_eq hO hW (Nat.zero_add n) (const_mem_cocyclesOn W a) hφ hK hKW hφK hz hzK]
  have h : cochainCupAux (LinearMap.mul ℚ ℚ) 0 n n (fun _ => a : singularCochain M ℚ 0) φ =
      a • φ := funext fun s => cochainCupAux_const_left _ n a φ s
  rw [h, linearCombination_smul_cochain, smul_eq_mul]

/-- **Poincaré duality on an open set whose cohomology with compact support is that of `ℝⁿ`.**
Let `W` be an open subset of a Hausdorff oriented manifold of dimension `n` such that

* a cochain of degree `0` whose coboundary vanishes on `W` is constant on `W`, and a cochain of
  positive degree whose coboundary vanishes on `W` agrees on `W` with a coboundary;
* in the degrees other than `n`, the cocycles with compact support in `W` are coboundaries of
  cochains with compact support in `W`, and so are the cocycles of degree `n` which vanish on a
  fundamental chain of a compact set off which they vanish;
* if `W` is not empty, some cocycle of degree `n` with compact support in `W` takes the value
  `1` on a fundamental chain.

Then Poincaré duality in pairing form holds on `W`. -/
theorem isPoincareDualityOn_of_forall [T2Space M] (hO : IsOrientation O) {W : Set M}
    (hW : IsOpen W)
    (h₀ : ∀ ψ : singularCochain M ℚ 0, IsVanishingOn (singularCoboundary ℚ M ℚ 0 ψ) W →
      ∃ c : ℚ, ∀ x ∈ W, ψ (SingularSimplex.vertexAt x) = c)
    (h₁ : ∀ (k : ℕ) (ψ : singularCochain M ℚ (k + 1)),
      IsVanishingOn (singularCoboundary ℚ M ℚ (k + 1) ψ) W →
        ∃ β : singularCochain M ℚ k, IsVanishingOn (ψ - singularCoboundary ℚ M ℚ k β) W)
    (hc : ∀ q, q ≠ n → compactSupportCocycles W q ≤ compactSupportCoboundaries W q)
    (ha : ∀ φ ∈ compactSupportCocycles W n, ∀ (K : Set M) (z : singularChain M n),
      IsCompact K → K ⊆ W → IsVanishingOn φ Kᶜ → IsOrientedFundamentalChain O K z →
        Finsupp.linearCombination ℤ φ z = 0 → φ ∈ compactSupportCoboundaries W n)
    (hb : W.Nonempty → ∃ φ₀ ∈ compactSupportCocycles W n, ∃ (K : Set M) (z : singularChain M n),
      IsCompact K ∧ K ⊆ W ∧ IsVanishingOn φ₀ Kᶜ ∧ z ∈ singularChainsIn M W n ∧
        IsOrientedFundamentalChain O K z ∧ Finsupp.linearCombination ℤ φ₀ z = 1) :
    IsPoincareDualityOn O W := by
  -- the zero cochain represents the zero functional
  have hzero : ∀ {j q : ℕ}, j + q = n → ∀ l : singularCochain M ℚ q →ₗ[ℚ] ℚ,
      compactSupportCoboundaries W q ≤ LinearMap.ker l →
      compactSupportCocycles W q ≤ compactSupportCoboundaries W q →
      ∃ ψ ∈ cocyclesOn W j, ∀ φ ∈ compactSupportCocycles W q, cupPairing O W ψ φ = l φ := by
    intro j q hjq l hl hle
    refine ⟨0, Submodule.zero_mem _, fun φ hφ => ?_⟩
    rw [cupPairing_eq_zero_of_mem_coboundariesOn hO hW hjq (Submodule.zero_mem _) hφ]
    exact (LinearMap.mem_ker.1 (hl (hle hφ))).symm
  rcases W.eq_empty_or_nonempty with rfl | hne
  · -- the empty set
    have hle : ∀ q, compactSupportCocycles (∅ : Set M) q ≤ compactSupportCoboundaries ∅ q := by
      intro q φ hφ
      obtain ⟨K, -, hK, hφK⟩ := hφ.1
      have h0 : φ = 0 := by
        rw [← isVanishingOn_univ_iff]
        rwa [subset_empty_iff.1 hK, compl_empty] at hφK
      rw [h0]
      exact Submodule.zero_mem _
    exact ⟨fun _ _ => mem_coboundariesOn_of_isVanishingOn (isVanishingOn_empty _),
      fun hjq l hl => hzero hjq l hl (hle _), fun q _ => hle q⟩
  -- a cocycle with compact support of total mass one
  obtain ⟨φ₀, hφ₀, K₀, z₀, hK₀, hK₀W, hφ₀K, hz₀W, hz₀, h1⟩ := hb hne
  have hδ₀ := (mem_compactSupportCocycles.1 hφ₀).2
  have hI₀ : ∀ a : ℚ, cupPairing O W (fun _ => a : singularCochain M ℚ 0) φ₀ = a := fun a => by
    rw [cupPairing_const hO hW a hδ₀ hK₀ hK₀W hφ₀K hz₀W hz₀, h1, mul_one]
  refine ⟨?_, ?_, fun q hq => hc q (ne_of_gt hq)⟩
  · -- the pairing detects coboundaries
    intro j ψ hψ h
    cases j with
    | zero =>
      obtain ⟨c, hcW⟩ := h₀ ψ hψ
      have hv : IsVanishingOn (ψ - fun _ => c) W := by
        intro σ hσ
        obtain ⟨x, rfl⟩ := SingularSimplex.exists_vertexAt σ
        have hx : x ∈ W := by
          have h' := hσ default
          rwa [SingularSimplex.vertexAt, SingularSimplex.toMap_ofMap] at h'
        rw [Pi.sub_apply, hcW x hx, sub_self]
      have h0 := cupPairing_eq_zero_of_mem_coboundariesOn hO hW (Nat.zero_add n)
        (mem_coboundariesOn_zero.2 hv) hφ₀
      rw [cupPairing_sub_left hO hW (Nat.zero_add n) hψ (const_mem_cocyclesOn W c) hφ₀,
        h n (Nat.zero_add n) φ₀ hφ₀, hI₀ c, zero_sub, neg_eq_zero] at h0
      rw [h0] at hv
      refine mem_coboundariesOn_zero.2 fun σ hσ => ?_
      have h' := hv σ hσ
      rwa [Pi.sub_apply, sub_zero] at h'
    | succ i => exact mem_coboundariesOn_succ.2 (h₁ i ψ hψ)
  · -- every functional is a pairing
    intro j q hjq l hl
    by_cases hq : q = n
    · subst hq
      obtain rfl : j = 0 := by omega
      refine ⟨fun _ => l φ₀, const_mem_cocyclesOn W _, fun φ hφ => ?_⟩
      obtain ⟨K, z, hK, hKW, hφK, hφ₀K', hz, hzK⟩ :=
        exists_isOrientedFundamentalChain_of_mem_compactSupportCochains₂ hO hW hφ.1 hφ₀.1
      have hδ := (mem_compactSupportCocycles.1 hφ).2
      have h1' : Finsupp.linearCombination ℤ φ₀ z = 1 := by
        have h := cupPairing_const hO hW 1 hδ₀ hK hKW hφ₀K' hz hzK
        rwa [hI₀ 1, one_mul, eq_comm] at h
      obtain ⟨a, ha'⟩ : ∃ a : ℚ, a = Finsupp.linearCombination ℤ φ z := ⟨_, rfl⟩
      have hB : φ - a • φ₀ ∈ compactSupportCoboundaries W q :=
        ha _ (Submodule.sub_mem _ hφ (Submodule.smul_mem _ a hφ₀)) K z hK hKW
          (hφK.sub (hφ₀K'.smul a)) hzK (by
            rw [linearCombination_sub_cochain, linearCombination_smul_cochain, h1', ← ha',
              smul_eq_mul, mul_one, sub_self])
      have hl0 := LinearMap.mem_ker.1 (hl hB)
      rw [map_sub, map_smul, sub_eq_zero, smul_eq_mul] at hl0
      rw [cupPairing_const hO hW _ hδ hK hKW hφK hz hzK, ← ha', hl0, mul_comm]
    · exact hzero hjq l hl (hc q hq)

/-- **Poincaré duality on an open set with convex image.**  Let `M` be a Hausdorff manifold of
dimension `n ≠ 0` with an orientation `O`, and `U` an open subset of `M` which a function `f` to
`ℝⁿ` maps by an open embedding onto a convex set.  Then Poincaré duality in pairing form holds on
`U`. -/
theorem isPoincareDualityOn_of_isOpenEmbedding [T2Space M] (hO : IsOrientation O) (hn : n ≠ 0)
    {U : Set M} (hU : IsOpen U) {f : M → EuclideanSpace ℝ (Fin n)}
    (hf : Topology.IsOpenEmbedding (U.domRestrict f)) (hUc : Convex ℝ (f '' U)) :
    IsPoincareDualityOn O U :=
  isPoincareDualityOn_of_forall hO hU
    (exists_forall_vertexAt_eq_of_isOpenEmbedding hf hUc)
    (fun _ => exists_isVanishingOn_sub_coboundary_of_isOpenEmbedding hf hUc)
    (fun _ hq =>
      compactSupportCocycles_le_compactSupportCoboundaries_of_isOpenEmbedding hU hf hUc hq)
    (fun _ hφ _ _ hK hKU hφK hz h0 =>
      mem_compactSupportCoboundaries_of_linearCombination_eq_zero hO hn hf hUc hφ hK hKU hφK hz
        h0)
    (exists_compactSupportCocycle_linearCombination_eq_one hO hn hU)

/-- **Poincaré duality on a convex piece of a chart.**  Let `M` be a Hausdorff manifold of
dimension `n ≠ 0` with an orientation `O`, and `U` an open subset of the source of a chart `e` of
`M` whose image `e '' U` is convex.  Then Poincaré duality in pairing form holds on `U`. -/
theorem isPoincareDualityOn_of_convex_chart [T2Space M] (hO : IsOrientation O) (hn : n ≠ 0)
    {U : Set M} (hU : IsOpen U) {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (hUe : U ⊆ e.source) (hUc : Convex ℝ (e '' U)) : IsPoincareDualityOn O U :=
  isPoincareDualityOn_of_isOpenEmbedding hO hn hU (e.isOpenEmbedding_domRestrict hU hUe) hUc

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology
