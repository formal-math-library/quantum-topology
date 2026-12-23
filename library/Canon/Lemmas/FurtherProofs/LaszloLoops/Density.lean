/-
Linear forms that vanish at the orbit vectors of the words near one word.
-/
import Canon.Lemmas.ConformalBlock.Coordinates.Series
import Canon.Lemmas.FurtherProofs.LaszloLoops.Regular

/-!
# The orbit vectors near one word

A linear form on the vacuum module that vanishes at the orbit vectors of all words near one word
is zero: its derivatives in the coefficients of further factors are its values at the products of
root loops applied to the vacuum vector, which span the module.

## Main results

* `LaszloLoops.eq_top_of_rootLoop_mem`: the root loops and the vacuum vector generate the module.
* `LaszloLoops.eq_zero_of_eventually`: forms that vanish near one word.
-/

noncomputable section

open Filter Topology
open scoped TensorProduct
open CFT CFT.Propagation LieAlgebra LieAlgebra.AffineLaurent LieAlgebra.SpecialLinear LaurentSeries
  QuantumRep.SUn FarTopology.ConformalBlocks Module.End

attribute [local instance 100] LieRing.ofAssociativeRing

namespace LaszloLoops

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ}

/-- A subspace that contains the vacuum vector and is stable under the root loops is everything. -/
theorem eq_top_of_rootLoop_mem {S : Submodule ℂ (vacuumModule hN K)}
    (hv : slHighestVector hN (vacuumWeight hN K) ∈ S)
    (h : ∀ (i j : Fin N) (hij : i ≠ j) (m : ℤ), ∀ u ∈ S,
      (vacuumRep hN K).toLieHom (rootLoop _ _ i j hij m) u ∈ S) : S = ⊤ := by
  have hsingle : ∀ (i j : Fin N) (hij : i ≠ j) (f : LaurentSeries ℂ), ∀ u ∈ S,
      op (vacuumRep hN K) f (single i j hij (1 : ℂ)) u ∈ S := by
    intro i j hij f u hu
    obtain ⟨n, hn⟩ := isSmoothModule_slRep hN _ u
    obtain ⟨M, hM⟩ := exists_mem_orderFrom f
    have h0 := hn _ (single i j hij (1 : ℂ)) (exists_sum_single_add (N := n) hM)
    rw [TensorProduct.sub_tmul, map_sub, map_sub, LinearMap.sub_apply, sub_eq_zero] at h0
    rw [op, h0]
    simp only [TensorProduct.sum_tmul, ← TensorProduct.smul_tmul', map_sum, map_smul,
      LinearMap.sum_apply, LinearMap.smul_apply]
    exact sum_mem fun m _ => S.smul_mem _ (h i j hij m u hu)
  let W : Submodule ℂ (sl (Fin N) ℂ) :=
    { carrier := {x | ∀ f, ∀ u ∈ S, op (vacuumRep hN K) f x u ∈ S}
      add_mem' := fun {x y} hx hy f u hu => by
        rw [op, TensorProduct.tmul_add, map_add, map_add, LinearMap.add_apply]
        exact S.add_mem (hx f u hu) (hy f u hu)
      zero_mem' := fun f u _ => by
        rw [op, TensorProduct.tmul_zero, map_zero, map_zero, LinearMap.zero_apply]
        exact S.zero_mem
      smul_mem' := fun a x hx f u hu => by
        rw [op, TensorProduct.tmul_smul, map_smul, map_smul, LinearMap.smul_apply]
        exact S.smul_mem a (hx f u hu) }
  have hW : ∀ x, x ∈ W := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    refine fun x => mem_of_single_mem (diagonalPart_le_span_singleSubSingle.trans
      (Submodule.span_le.2 ?_) (diagonalOf_mem_diagonalPart x)) fun i j hij _ => hsingle i j hij
    rintro _ ⟨i, rfl⟩ f u hu
    beta_reduce
    rcases eq_or_ne i (Fin.last n) with rfl | hi
    · rw [show singleSubSingle (Fin.last n) (Fin.last n) (1 : ℂ) = 0 by ext; simp]
      exact W.zero_mem f u hu
    · have key := LinearMap.congr_fun (comm_loop (vacuumRep hN K) f 1
        (single i (Fin.last n) hi (1 : ℂ)) (single (Fin.last n) i hi.symm (1 : ℂ))) u
      rw [single_lie_single_self, mul_one, LinearMap.add_apply, ← sub_eq_iff_eq_add] at key
      rw [op, ← key]
      exact S.sub_mem (S.sub_mem (hsingle _ _ hi f _ (hsingle _ _ hi.symm 1 u hu))
        (hsingle _ _ hi.symm 1 _ (hsingle _ _ hi f u hu))) (S.smul_mem _ hu)
  exact slRep_eq_top_of_mem hN _ S hv fun u x hx =>
    apply_mem_of_loop_apply_mem (vacuumRep hN K) (fun f x => hW x f) u hx

/-- A form that vanishes at the exponentials of the small multiples of an endomorphism applied to
a vector vanishes at the endomorphism applied to it. -/
theorem apply_eq_zero_of_eventually_locExp {V : Type*} [AddCommGroup V] [Module ℂ V]
    {φ : Module.Dual ℂ V} {D : Module.End ℂ V} {u : V}
    (hD : ∀ (a : ℂ) (v : V), ∃ n, ((a • D) ^ n) v = 0)
    (h : ∀ᶠ a in 𝓝 (0 : ℂ), φ (locExp (a • D) (hD a) u) = 0) : φ (D u) = 0 := by
  obtain ⟨n, hn⟩ := hD 1 u
  rw [one_smul] at hn
  let p : Polynomial ℂ := ∑ j ∈ Finset.range (n + 2),
    Polynomial.monomial j ((j.factorial : ℂ)⁻¹ * φ ((D ^ j) u))
  have hp : ∀ a, p.eval a = φ (locExp (a • D) (hD a) u) := fun a => by
    rw [locExp_apply_eq_truncExp (hD a) (N := n) (by rw [smul_pow, LinearMap.smul_apply, hn,
      smul_zero]) (Nat.le_add_right n 2), truncExp_apply, map_sum, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Polynomial.eval_monomial, smul_pow, LinearMap.smul_apply, map_smul, map_smul, smul_eq_mul,
      smul_eq_mul]
    ring
  have h0 : p = 0 := p.eq_zero_of_infinite_isRoot <|
    (infinite_of_mem_nhds (0 : ℂ) h).mono fun a ha => (hp a).trans ha
  have h1 := congrArg (Polynomial.coeff · 1) h0
  simpa [p, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial] using h1

/-- **Forms that vanish near one word.**  A form that vanishes at the orbit vectors of the products
of one word with the words of small coefficients is zero. -/
theorem eq_zero_of_eventually {φ : Module.Dual ℂ (vacuumModule hN K)} {w₀ : List (RootFactor N)}
    (h : ∀ (n : ℕ) (f : Fin n → {p : Fin N × Fin N // p.1 ≠ p.2} × ℤ),
      ∀ᶠ x in 𝓝 (0 : Fin n → ℂ), φ (loopOrbitVector hN K
        (w₀ ++ List.ofFn fun i => ((f i).1, (f i).2, x i))) = 0) : φ = 0 := by
  let A : Set (Module.Dual ℂ (vacuumModule hN K)) :=
    {ψ | ∀ (n : ℕ) (f : Fin n → {p : Fin N × Fin N // p.1 ≠ p.2} × ℤ), ∀ᶠ x in 𝓝 (0 : Fin n → ℂ),
      ψ (loopOrbitVector hN K (List.ofFn fun i => ((f i).1, (f i).2, x i))) = 0}
  have hS : ⨅ ψ ∈ A, LinearMap.ker ψ = ⊤ := by
    refine eq_top_of_rootLoop_mem ?_ fun i j hij m u hu => ?_
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker]
      exact fun ψ hψ => (hψ 0 Fin.elim0).self_of_nhds
    · simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu ⊢
      intro ψ hψ
      refine hu (ψ ∘ₗ (vacuumRep hN K).toLieHom (rootLoop _ _ i j hij m)) fun n f => ?_
      have hc : Continuous fun q : (Fin n → ℂ) × ℂ => (Fin.cons q.2 q.1 : Fin (n + 1) → ℂ) :=
        continuous_pi (Fin.cases continuous_snd fun k => (continuous_apply k).comp continuous_fst)
      have ht := hc.tendsto (0, 0)
      rw [show (Fin.cons (0 : ℂ) (0 : Fin n → ℂ) : Fin (n + 1) → ℂ) = 0 from
        funext (Fin.cases rfl fun _ => rfl), nhds_prod_eq] at ht
      filter_upwards [(ht.eventually (hψ (n + 1) (Fin.cons (⟨(i, j), hij⟩, m) f))).curry] with x hx
      refine apply_eq_zero_of_eventually_locExp (fun a v => ?_) (hx.mono fun a ha => ?_)
      · obtain ⟨k, hk⟩ := slRep_rootLoop_pow_apply_eq_zero hN (vacuumWeight hN K) i j hij m v
        exact ⟨k, by rw [smul_pow, LinearMap.smul_apply, hk, smul_zero]⟩
      · rw [List.ofFn_succ] at ha
        exact ha
  refine LinearMap.ext fun u => ?_
  have hu : (seriesOperator hN K (w₀.map monomialFactor)).symm u ∈ ⨅ ψ ∈ A, LinearMap.ker ψ :=
    hS ▸ Submodule.mem_top
  simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hu
  have h1 := hu (φ ∘ₗ (seriesOperator hN K (w₀.map monomialFactor)).toLinearMap) fun n f => by
    filter_upwards [h n f] with x hx
    rwa [loopOrbitVector_eq, List.map_append, seriesOperator_append, ← loopOrbitVector_eq] at hx
  rwa [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h1

end LaszloLoops
