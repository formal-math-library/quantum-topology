/-
Bracelets with coefficients are a basis where the bangles are.
-/
import Canon.Lemmas.MarkedSurface.Basis.Chebyshev
import Canon.Lemmas.MarkedSurface.Basis.UnitriangularModule
import Canon.MarkedSurface.BandGraph.Collection
import Mathlib.RingTheory.Polynomial.Dickson

/-!
# From the bangles to products over any bracelets

If, for every loop and every `k ≥ 1`, some element is a unit times a monic polynomial of degree `k`
in the element of the loop, then the products of these elements over the compatible collections are
a basis exactly where the bangles are.

## Main results

* `FurtherTheorems.LoopPositivity.basis_of_bangleProd`.
* `FurtherTheorems.LoopPositivity.monic_dickson`: the Dickson polynomials of the first kind are monic.
-/

open Polynomial MarkedSurface
open scoped Manifold

namespace FurtherTheorems.LoopPositivity

/-- For `n ≠ 0` the `n`-th Dickson polynomial of the first kind is monic of degree `n`. -/
theorem monic_dickson {R : Type*} [CommRing R] [Nontrivial R] (a : R) :
    ∀ n ≠ 0, (dickson 1 a n).Monic ∧ (dickson 1 a n).natDegree = n
  | 1, _ => by simp [monic_X]
  | 2, _ => by
    rw [show dickson 1 a 2 = X ^ 2 - C (a * 2) by rw [dickson_two, C_mul, C_ofNat]; norm_num]
    exact ⟨monic_X_pow_sub_C _ two_ne_zero, natDegree_X_pow_sub_C⟩
  | n + 3, _ => by
    obtain ⟨h1, d1⟩ := monic_dickson a (n + 2) (by omega)
    obtain ⟨-, d2⟩ := monic_dickson a (n + 1) (by omega)
    have d : (X * dickson 1 a (n + 2)).natDegree = n + 3 := by
      rw [monic_X.natDegree_mul h1, natDegree_X, d1, add_comm]
    have hlt : (C a * dickson 1 a (n + 1)).natDegree < (X * dickson 1 a (n + 2)).natDegree :=
      (natDegree_C_mul_le _ _).trans_lt (by omega)
    rw [dickson_add_two]
    exact ⟨(monic_X.mul h1).sub_of_left (degree_lt_degree hlt),
      (natDegree_sub_eq_left_of_natDegree_lt hlt).trans d⟩

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S] {M : Finset S}

/-- **From the bangles to any bracelets.**  Let `b ℓ k`, for `k ≥ 1`, be a unit times a monic
polynomial of degree `k` in the value of the loop `ℓ`. If the bangles are independent and span `A`,
then so do the products in which a loop of multiplicity `k` enters by `b ℓ k`. -/
theorem basis_of_bangleProd {K F : Type*} [CommRing K] [Nontrivial K] [CommRing F] [Algebra K F]
    (a : Arc I M → F) (u : EssentialLoop I M → F) (b : EssentialLoop I M → ℕ → F)
    (hb : ∀ ℓ k, k ≠ 0 → ∃ (c : Kˣ) (Q : K[X]), Q.Monic ∧ Q.natDegree = k ∧
      b ℓ k = c • aeval (u ℓ) Q)
    (hind : LinearIndependent K (CompatibleCollection.bangleProd a u)) :
    LinearIndependent K (fun μ : CompatibleCollection I M => μ.1.prod fun c k =>
        Sum.elim (fun γ => a γ ^ k) (fun ℓ => b ℓ k) c) ∧
      Submodule.span K (Set.range fun μ : CompatibleCollection I M => μ.1.prod fun c k =>
        Sum.elim (fun γ => a γ ^ k) (fun ℓ => b ℓ k) c) =
        Submodule.span K (Set.range (CompatibleCollection.bangleProd a u)) := by
  classical
  choose! e Q hQ hdeg he using hb
  let w : CompatibleCollection I M → ℕ := fun μ => μ.1.sum fun _ k => k
  let q : CurveClass I M → ℕ → K[X] := fun c k => Sum.elim (fun _ => X ^ k) (fun ℓ => Q ℓ k) c
  let G : CompatibleCollection I M → F := fun μ =>
    μ.1.prod fun c k => aeval (Sum.elim a u c) (q c k)
  let ε : CompatibleCollection I M → Kˣ := fun μ =>
    μ.1.prod fun c k => Sum.elim (fun _ => 1) (fun ℓ => e ℓ k) c
  have hq : ∀ c k, k ≠ 0 → (q c k).Monic ∧ (q c k).natDegree = k := by
    rintro (γ | ℓ) k hk
    · exact ⟨monic_X_pow k, natDegree_X_pow k⟩
    · exact ⟨hQ ℓ k hk, hdeg ℓ k hk⟩
  have hGF : ∀ μ, G μ - CompatibleCollection.bangleProd a u μ ∈
      Submodule.span K (CompatibleCollection.bangleProd a u '' {ν | w ν < w μ}) := by
    intro μ
    refine Submodule.span_mono ?_ (prod_aeval_sub_prod_pow_mem_span (Sum.elim a u) q hq μ.1)
    rintro _ ⟨ν, hν : ν < μ.1, rfl⟩
    refine ⟨⟨ν, μ.2.mono (Finset.coe_subset.2 (Finsupp.support_mono hν.le))⟩, ?_, rfl⟩
    have h1 : μ.1 = ν + (μ.1 - ν) := (add_tsub_cancel_of_le hν.le).symm
    have h2 : μ.1 - ν ≠ 0 := fun h0 => hν.ne (by rw [h1, h0, add_zero])
    show (ν.sum fun _ k => k) < μ.1.sum fun _ k => k
    rw [h1, Finsupp.sum_add_index' (fun _ => rfl) fun _ _ _ => rfl]
    obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 h2
    exact Nat.lt_add_of_pos_right ((Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hc)).trans_le
      (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hc))
  obtain ⟨h1, h2⟩ := unitriangular_linearIndependent_span_eq w hind hGF
  have hε : (fun μ : CompatibleCollection I M => μ.1.prod fun c k =>
      Sum.elim (fun γ => a γ ^ k) (fun ℓ => b ℓ k) c) = ε • G := by
    funext μ
    refine (Finset.prod_congr rfl fun c hc => ?_).trans (Finset.prod_smul μ.1.support
      (fun c => Sum.elim (fun _ => (1 : Kˣ)) (fun ℓ => e ℓ (μ.1 c)) c)
      fun c => aeval (Sum.elim a u c) (q c (μ.1 c)))
    rcases c with γ | ℓ
    · simp [q]
    · exact he ℓ _ (Finsupp.mem_support_iff.1 hc)
  rw [hε, ← h2]
  refine ⟨h1.units_smul ε, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨μ, rfl⟩
    exact Submodule.smul_mem _ (ε μ : K) (Submodule.subset_span ⟨μ, rfl⟩)
  · rintro _ ⟨μ, rfl⟩
    have h := Submodule.smul_mem _ ((ε μ)⁻¹ : Kˣ).1
      (Submodule.subset_span (R := K) (s := Set.range (ε • G)) ⟨μ, rfl⟩)
    rwa [show ((ε μ)⁻¹ : Kˣ).1 • (ε • G) μ = G μ from inv_smul_smul (ε μ) (G μ)] at h

end FurtherTheorems.LoopPositivity
