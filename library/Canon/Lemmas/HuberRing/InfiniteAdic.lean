import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# The adic topology of infinitely many variables

The polynomials in countably many variables over a field, with the topology of the powers of the
ideal of polynomials without constant term. The ring is adic, and no open subring of it is adic
with respect to a finitely generated ideal.
-/

open Filter Topology MvPolynomial

noncomputable section

namespace InfiniteAdic

variable {k : Type*} [Field k]

/-- The polynomials without constant term. -/
abbrev augmentation (k : Type*) [Field k] : Ideal (MvPolynomial ℕ k) :=
  RingHom.ker constantCoeff

/-- No open subring is adic with respect to a finitely generated ideal. -/
theorem not_isAdic_of_fg {A₀ : Subring (MvPolynomial ℕ k)}
    (hopen : IsOpen[(augmentation k).adicTopology] (A₀ : Set (MvPolynomial ℕ k)))
    (J : Ideal A₀) (hJ : J.FG) :
    ¬ @IsAdic _ _ (TopologicalSpace.induced Subtype.val (augmentation k).adicTopology) J := by
  intro hadic
  let _ := (augmentation k).adicTopology
  have : NonarchimedeanRing (MvPolynomial ℕ k) := (augmentation k).nonarchimedean
  obtain ⟨ho, hsmall⟩ := isAdic_iff.1 (show IsAdic J from hadic)
  have hm := (augmentation k).hasBasis_nhds_zero_adic
  have hJopen : IsOpen ((J : Ideal A₀) : Set A₀) := by simpa using ho 1
  obtain ⟨U, hU, hUJ⟩ := isOpen_induced_iff.1 hJopen
  have h0 : (0 : MvPolynomial ℕ k) ∈ U := by
    have h : (0 : A₀) ∈ Subtype.val ⁻¹' U := by
      rw [hUJ]
      exact J.zero_mem
    exact h
  obtain ⟨N, -, hN⟩ := hm.mem_iff.1 (inter_mem (hU.mem_nhds h0) (hopen.mem_nhds A₀.zero_mem))
  have hnil : ∀ g ∈ J, constantCoeff (g : MvPolynomial ℕ k) = 0 := by
    intro g hg
    have hmem : (Subtype.val ⁻¹' ((augmentation k ^ 1 : Ideal _) : Set (MvPolynomial ℕ k)))
        ∈ 𝓝 (0 : A₀) :=
      continuous_subtype_val.continuousAt.preimage_mem_nhds (hm.mem_of_mem trivial)
    obtain ⟨n, hn⟩ := hsmall _ hmem
    have h : ((g ^ n : A₀) : MvPolynomial ℕ k) ∈ augmentation k ^ 1 :=
      hn (Ideal.pow_mem_pow hg n)
    rw [pow_one, RingHom.mem_ker, SubmonoidClass.coe_pow, map_pow] at h
    exact eq_zero_of_pow_eq_zero h
  classical
  obtain ⟨s, hs⟩ := hJ
  let B : ℕ := (s.sup fun g => (g : MvPolynomial ℕ k).vars.sup id) + 1
  let φ : MvPolynomial ℕ k →+* Polynomial k :=
    eval₂Hom Polynomial.C fun i => if i < B then 0 else Polynomial.X
  have hgen : ∀ g ∈ s, φ (g : MvPolynomial ℕ k) = 0 := fun g hg => by
    have hv : ∀ i ∈ (g : MvPolynomial ℕ k).vars, i < B := fun i hi =>
      Nat.lt_succ_of_le ((Finset.le_sup (f := id) hi).trans
        (Finset.le_sup (f := fun g : A₀ => (g : MvPolynomial ℕ k).vars.sup id) hg))
    have hc : φ (g : MvPolynomial ℕ k) = eval₂Hom Polynomial.C (fun _ => (0 : Polynomial k))
        (g : MvPolynomial ℕ k) :=
      eval₂Hom_congr' rfl (fun i hi _ => if_pos (hv i hi)) rfl
    rw [hc, eval₂Hom_zero'_apply, hnil g (hs ▸ Ideal.subset_span hg), map_zero]
  have hker : J ≤ (RingHom.ker φ).comap A₀.subtype := by
    rw [← hs]
    exact Ideal.span_le.2 hgen
  have hX : X B ^ N ∈ augmentation k ^ N :=
    Ideal.pow_mem_pow (by simp [augmentation]) N
  obtain ⟨hXU, hXA⟩ := hN hX
  have hXJ : (⟨X B ^ N, hXA⟩ : A₀) ∈ (J : Set A₀) := by
    rw [← hUJ]
    exact hXU
  have hzero := RingHom.mem_ker.1 (Ideal.mem_comap.1 (hker hXJ))
  have hval : φ (X B ^ N) = Polynomial.X ^ N := by
    rw [map_pow, eval₂Hom_X', if_neg (lt_irrefl B)]
  rw [show A₀.subtype (⟨X B ^ N, hXA⟩ : A₀) = X B ^ N from rfl, hval] at hzero
  exact pow_ne_zero N Polynomial.X_ne_zero hzero

end InfiniteAdic

end
