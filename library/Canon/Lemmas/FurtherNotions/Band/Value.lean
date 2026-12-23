/-
The value of a band in the skein algebra.
-/
import Canon.Lemmas.FurtherNotions.Band.CycleAverage
import Canon.Lemmas.FurtherNotions.Band.CycleCurves
import Canon.Lemmas.FurtherNotions.Band.OpenBand
import Canon.Lemmas.FurtherNotions.Band.TransverseFamily
import Canon.Lemmas.FurtherNotions.LoopClass.Class

/-!
# The value of a band in the skein algebra

The `k`-th band of a simple loop `L` is the average over the permutations `σ` of `k` strands of
the diagrams `D σ` that run once along `L` and close up after the permutation `σ`.  Each of these
diagrams is the union of closed curves, one for each cycle of `σ`, that run around the annulus as
often as the cycle is long and cross one another.  So its class is the product of Chebyshev
polynomials of the first kind at the class of `L`, and the average of these products is the
Chebyshev polynomial of the second kind.

* `FurtherNotions.mk_of_isOpenBandDiagram`: the class of the diagram of a permutation.
* `FurtherNotions.eq_of_isBand`: the value of the band.
-/

open Set Topology MarkedSurface Function
open scoped Real TensorProduct

namespace FurtherNotions

variable {S : Type*} [TopologicalSpace S] {M L : Set S}

open LoopClass Bracelet

/-- The image of a generic closed curve of the ring is a curve diagram. -/
theorem isCurveDiagram_ringMap_range {φ : Circle × ℝ → S} (hφ : IsAnnularNeighbourhood M L φ)
    {c : ℝ → ℂ} {T : ℝ} (h : IsGenericLoop c T) (hc : range c ⊆ ring) :
    IsCurveDiagram M (ringMap φ '' range c) := by
  have h1 : IsCurveDiagram (∅ : Set ℂ) (range c) := h.isCurveDiagram
    (fun u => ⟨OpenPartialHomeomorph.refl ℂ, mem_univ _⟩) fun u => notMem_empty _
  have hM : ∀ p ∈ ringMap φ '' range c, p ∉ M := by
    rintro _ ⟨z, hz, rfl⟩
    exact ringMap_notMem hφ (hc hz)
  refine ⟨h1.isCompact.image_of_continuousOn ((continuousOn_ringMap hφ).mono hc), ?_,
    fun p hp hpM => absurd hpM (hM p hp), by
      rw [(disjoint_left.2 hM : Disjoint (ringMap φ '' range c) M).inter_eq]
      exact finite_empty⟩
  rintro _ ⟨z, hz, rfl⟩ -
  exact (h1.unmarked z hz (notMem_empty z)).imp (planarAt_ringMap_image hφ hc (hc hz))
    (planarAt_ringMap_image hφ hc (hc hz))

variable [T2Space S]

open Classical in
/-- **The class of a band diagram** is the product, over the cycles of its permutation, of the
Chebyshev polynomials of the first kind at the class of the loop, each of the degree that is the
length of the cycle. -/
theorem mk_of_isOpenBandDiagram {φ : Circle × ℝ → S} {θ θ' : ℝ} {k : ℕ} {t : Fin k → ℝ}
    {σ : Equiv.Perm (Fin k)} {γ : Fin k → unitInterval → S} {D : Set S}
    (h : IsOpenBandDiagram M L φ θ θ' t σ γ D) :
    SkeinAlgebra.mk M D = ∏ i : Quotient (Equiv.Perm.SameCycle.setoid σ),
      Polynomial.aeval (SkeinAlgebra.mk M L) (Polynomial.Chebyshev.C ℤ
        ((Fintype.card {a // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = i} : ℕ) : ℤ)) := by
  obtain ⟨E, hE, hring, rfl⟩ := exists_isStrandSystem h
  have hφ := h.isAnnularNeighbourhood
  have hout : ∀ i j : Quotient (Equiv.Perm.SameCycle.setoid σ), i ≠ j →
      ¬ σ.SameCycle i.out j.out := fun i j hij h1 => hij (by
    rw [← i.out_eq, ← j.out_eq]
    exact Quotient.sound h1)
  have hsub : ∀ i₀, cycleCurve σ E i₀ ⊆ ring := fun i₀ => iUnion₂_subset fun i _ => hring i
  -- the curve of a cycle
  have hloop : ∀ i₀ : Fin k, IsCurveDiagram M (ringMap φ '' cycleCurve σ E i₀) ∧
      SkeinAlgebra.mk M (ringMap φ '' cycleCurve σ E i₀) = Polynomial.aeval (SkeinAlgebra.mk M L)
        (Polynomial.Chebyshev.C ℤ ((minimalPeriod σ i₀ : ℕ) : ℤ)) := fun i₀ => by
    obtain ⟨F, hF, hshift, hgen, hrange, heven⟩ := hE.exists_loop i₀
    have h1 : range (fun u => Complex.exp (F u)) = cycleCurve σ E i₀ := hrange
    have h2 : range (fun u => Complex.exp (F u)) ⊆ ring := h1 ▸ hsub i₀
    rw [← h1]
    refine ⟨isCurveDiagram_ringMap_range hφ hgen h2, ?_⟩
    rw [mk_ringMap_range hφ hgen (fun u => h2 (mem_range_self u)) (w := (minimalPeriod σ i₀ : ℕ))
      ⟨F, hF, fun u => rfl, fun u => by
        rw [hshift]
        push_cast
        ring⟩, Int.negOnePow_even _ (by exact_mod_cast (by convert! heven using 1; ring))]
    simp
  have hunion : ⋃ i, Complex.exp '' E i =
      ⋃ i : Quotient (Equiv.Perm.SameCycle.setoid σ), cycleCurve σ E i.out := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (iUnion_subset fun i => iUnion₂_subset
      fun j _ => subset_iUnion (fun i => Complex.exp '' E i) j)
    refine Subset.trans ?_ (subset_iUnion (fun i : Quotient (Equiv.Perm.SameCycle.setoid σ) =>
      cycleCurve σ E i.out) (Quotient.mk _ i))
    exact subset_biUnion_of_mem (u := fun j => Complex.exp '' E j)
      (show σ.SameCycle (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i).out i from
        Quotient.mk_out (s := Equiv.Perm.SameCycle.setoid σ) i)
  have hring' : ∀ {i₀ j₀ : Fin k} {p : S},
      p ∈ ringMap φ '' cycleCurve σ E i₀ ∩ ringMap φ '' cycleCurve σ E j₀ →
      ∃ z ∈ cycleCurve σ E i₀ ∩ cycleCurve σ E j₀, ringMap φ z = p := by
    rintro i₀ j₀ _ ⟨⟨z, hz, rfl⟩, w, hw, hzw⟩
    exact ⟨z, ⟨hz, injOn_ringMap hφ (hsub _ hw) (hsub _ hz) hzw ▸ hw⟩, rfl⟩
  have hprod := (isCurveDiagram_biUnion_and_mk (M := M) Finset.univ
    (K := fun i : Quotient (Equiv.Perm.SameCycle.setoid σ) => ringMap φ '' cycleCurve σ E i.out)
    (fun i _ => (hloop _).1) (fun i _ => ?_) (fun i _ j _ hij p hp => ?_)
    fun i _ j _ l _ hij hil hjl p hp hpl => ?_).2
  · simp only [Finset.mem_univ, iUnion_true] at hprod
    rw [hunion, image_iUnion, hprod]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [(hloop _).2, ← card_sameCycle, Fintype.card_subtype]
    congr 4
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    conv_rhs => rw [← i.out_eq, eq_comm]
    exact (Quotient.eq (r := Equiv.Perm.SameCycle.setoid σ)).symm
  · refine disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩
    exact ringMap_notMem hφ (hsub _ hz)
  · obtain ⟨z, hz, rfl⟩ := hring' hp
    exact crossesAt_ringMap_image hφ (hsub _) (hsub _) (hsub _ hz.1)
      (hE.crossesAt_cycleCurve (hout i j hij) hz)
  · obtain ⟨z, hz, rfl⟩ := hring' hp
    obtain ⟨w, hw, hwz⟩ := hpl
    exact hE.notMem_cycleCurve (hout i j hij) (hout i l hil) (hout j l hjl) hz
      (injOn_ringMap hφ (hsub _ hw) (hsub _ hz.1) hwz ▸ hw)

/-- **The value of a band.**  The `k`-th band of a simple loop `L` is the value at `⟨L⟩` of the
Chebyshev polynomial `U_k`, where `U_0 = 1`, `U_1 = z` and `U_(k+1) = z U_k - U_(k-1)`. -/
theorem eq_of_isBand (hM : IsClosed M) {k : ℕ} {x : SkeinAlgebra M ⊗[ℤ] ℚ} (h : IsBand M L k x) :
    x = Polynomial.aeval (SkeinAlgebra.mk M L) (Polynomial.Chebyshev.S ℤ k) ⊗ₜ[ℤ] (1 : ℚ) := by
  classical
  obtain ⟨-, φ, θ, t, D, hD, rfl⟩ := h
  have hσ : ∀ σ, SkeinAlgebra.mk M (D σ) = Polynomial.aeval (SkeinAlgebra.mk M L)
      (∏ i : Quotient (Equiv.Perm.SameCycle.setoid σ), Polynomial.Chebyshev.C ℤ
        ((Fintype.card {a // Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a = i} : ℕ) : ℤ)) :=
    fun σ => by
      obtain ⟨φ', θ', γ, h'⟩ := exists_isOpenBandDiagram hM (hD σ)
      rw [mk_of_isOpenBandDiagram h', map_prod]
  have hsum := sum_perm_prod_cycles_chebyshev (α := Fin k)
    (fun σ => Quotient.mk (Equiv.Perm.SameCycle.setoid σ)) (fun σ => Quotient.mk_surjective)
    fun σ a b => Quotient.eq (r := Equiv.Perm.SameCycle.setoid σ)
  rw [Fintype.card_fin] at hsum
  rw [bandAverage, ← TensorProduct.sum_tmul]
  simp_rw [hσ]
  rw [← map_sum, hsum, map_nsmul, ← Nat.cast_smul_eq_nsmul ℤ, TensorProduct.smul_tmul,
    zsmul_eq_mul, Int.cast_natCast, mul_inv_cancel₀ (by exact_mod_cast k.factorial_ne_zero)]

end FurtherNotions
