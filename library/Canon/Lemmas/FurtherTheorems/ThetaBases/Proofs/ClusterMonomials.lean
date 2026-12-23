/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Bridge.Proofs.Cluster.ThetaBases.Finiteness
import Canon.Lemmas.FurtherTheorems.ThetaBases.LineDeformation
import Canon.Lemmas.FurtherTheorems.ThetaBases.Proofs.FieldChange

/-!
# The theta function of a cluster monomial in the chambers of all seeds

The exponent of a cluster monomial has finitely many broken lines at every point of the chamber of
every seed, and the theta function at the general points there is the cluster monomial, written in
the variables of that seed.

## Main statements

* `FurtherTheorems.ThetaBases.finite_multiplierBrokenLine`;
* `FurtherTheorems.ThetaBases.exists_finsupp_eq_prod`;
* `FurtherTheorems.ThetaBases.exists_finsupp_eq_prod_of_pos`.
-/

noncomputable section

namespace FurtherTheorems.ThetaBases

open Cluster Matrix Finset Cluster.ScatteringDiagram

variable {ι : Type*} [Fintype ι] {ex : Finset ι} {d : ι → ℕ+} {B : Matrix ι ex ℤ}

/-- The exponent map of the matrix of fixed data is injective on degrees. -/
theorem injective_wallExponent_scaledMatrix (hB : IsScaledFullRank d B) :
    Function.Injective (wallExponent (scaledMatrix d B) : (ex →₀ ℕ) → ι → ℤ) := fun _ _ h =>
  Finsupp.ext fun j => Int.ofNat.inj (congrFun (hB.injective h) j)

/-- A general point of the positive chamber. -/
theorem exists_isGenericOn_pos (ex : Finset ι) :
    ∃ P : ι → ℝ, IsGenericOn 0 P ∧ ∀ i ∈ ex, 0 < P i := by
  obtain ⟨P, hP, hg⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left 1)
    ((isOpen_biInter_finset (s := ex) (f := fun l => {P : ι → ℝ | 0 < P l})
      fun l _ => isOpen_lt continuous_const (continuous_apply l)).mem_nhds
        (Set.mem_iInter₂.2 fun l _ => by simp))
  exact ⟨P, hg, fun l hl => Set.mem_iInter₂.1 hP l hl⟩

variable [DecidableEq ι] {F : Type*} [Field F] [Algebra ℚ F] {S T x : ι → F} {v w : ι → ι → ℤ}
  {a : ι → ℤ} {Q : ι → ℝ} {𝔇 : ScatteringDiagram (scaledMatrix d B) ℚ}

/-- The sums over the broken lines for the exponent of a cluster monomial have finite support in
the chamber of every seed. -/
theorem finite_support_lineSum (hS : IsChamberVectors S x B v) (hT : IsChamberVectors T x B w)
    (hB : IsScaledFullRank d B) (ha : ∀ i ∈ ex, 0 ≤ a i) (h : 𝔇.IsClusterDiagram d)
    (hQ : IsGenericOn 0 Q) (hQw : Q ∈ chamberCone ex d w) :
    (Function.support ((𝔇.rescale d).lineSum 1 (dualBasisPoint d (∑ i, a i • v i)) Q)).Finite := by
  obtain ⟨P, hP, hPpos⟩ := exists_isGenericOn_pos ex
  exact (hT.finite_support_lineSum_iff hB h _ hQ hQw hP hPpos).2
    (hS.finsum_eq_prod hB ha h hP hPpos).1

/-- **Finitely many broken lines** for the exponent of a cluster monomial end at every point of the
chamber of a seed. -/
theorem finite_multiplierBrokenLine {k : Type*} [Field k] [CharZero k]
    {𝔇 : ScatteringDiagram (scaledMatrix d B) k} (hS : IsChamberVectors S x B v)
    (hT : IsChamberVectors T x B w) (hB : IsScaledFullRank d B) (ha : ∀ i ∈ ex, 0 ≤ a i)
    (h : 𝔇.IsClusterDiagram d) (hQw : Q ∈ chamberCone ex d w) :
    Finite (MultiplierBrokenLine 𝔇 d (dualBasisPoint d (∑ i, a i • v i)) Q) := by
  obtain ⟨𝔇₀, h₀⟩ := hB.exists_isClusterDiagram
  have hU := isOpen_chamberCone (ex := ex) (d := d) hT.exists_sum_smul_eq
  have hm := isMultiplierExponent_dualBasisPoint d (∑ i, a i • v i)
  have hinj := injective_wallExponent_scaledMatrix hB
  obtain ⟨P, hP, hPgen⟩ := exists_isGenericOn_nhds 0 (intPairing_zero_left Q) (hU.mem_nhds hQw)
  choose N hN using fun ν => h₀.exists_nat_lineSum h₀.skew hm ν P (hPgen.isArrivalPoint _)
  refine finite_multiplierBrokenLine_of_isOpen (N := N) h hinj hm hU
    (s := (finite_support_lineSum hS hT hB ha h₀ hPgen hP).toFinset)
    (fun z hz hzgen ν => ?_) (fun ν hν => ?_) hQw
  · rw [← algebraMap_lineSum h₀ h ν z (hzgen.isArrivalPoint _),
      hT.lineSum_eq_of_mem hB h₀ hm hPgen hP hzgen hz ν, hN, map_natCast]
  · rwa [Set.Finite.mem_toFinset, Function.notMem_support, hN, Nat.cast_eq_zero] at hν

/-- **The theta function of a cluster monomial** at a general point of the chamber of a seed, with
the variables of the seed in place of the monomials of its vectors, is the cluster monomial. -/
theorem exists_finsupp_eq_prod (hS : IsChamberVectors S x B v) (hT : IsChamberVectors T x B w)
    (hB : IsScaledFullRank d B) (ha : ∀ i ∈ ex, 0 ≤ a i) (h : 𝔇.IsClusterDiagram d)
    (hQ : IsGenericOn 0 Q) (hQw : Q ∈ chamberCone ex d w) :
    ∃ P : (ι → ℤ) →₀ ℕ,
      (∀ b, (P b : ℚ) = 𝔇.multiplierTheta d Q (dualBasisPoint d (∑ i, a i • v i))
        (dualBasisPoint d (∑ i, b i • w i))) ∧
      P.sum (fun b c => (c : F) * ∏ i, T i ^ b i) = ∏ i, S i ^ a i := by
  classical
  set g := ∑ i, a i • v i
  set G := dualBasisPoint d g
  have hG : IsMultiplierExponent d G := isMultiplierExponent_dualBasisPoint d g
  have hinj := injective_wallExponent_scaledMatrix hB
  have hfin := finite_support_lineSum hS hT hB ha h hQ hQw
  obtain ⟨P₀, hP₀, hP₀pos⟩ := exists_isGenericOn_pos ex
  choose b hb using fun ν : ex →₀ ℕ => hT.exists_sum_smul_eq (g + B *ᵥ (Nat.cast ∘ ν))
  have hexp : ∀ ν, dualBasisPoint d (∑ i, b ν i • w i) =
      G + wallExponent (scaledMatrix d B) ν := fun ν => by
    rw [hb, dualBasisPoint_add_mulVec]
  choose N hN using fun y : ι → ℤ =>
    (h.exists_nat_multiplierTheta h.skew Q hG (dualBasisPoint d (∑ i, y i • w i))).1
  have hNb : ∀ ν, ((N (b ν) : ℕ) : ℚ) = (𝔇.rescale d).lineSum 1 G Q ν := fun ν => by
    rw [← hN, hexp, multiplierTheta_add_wallExponent h hinj hQ hG]
  have hsupp : ∀ y, N y ≠ 0 → y ∈ hfin.toFinset.image b := by
    intro y hy
    have hne := hN y ▸ (Nat.cast_ne_zero (R := ℚ)).2 hy
    obtain ⟨ν, hν⟩ := (h.exists_nat_multiplierTheta h.skew Q hG _).2 hne
    rw [← hexp] at hν
    obtain rfl := eq_of_sum_smul_eq hT.exists_sum_smul_eq (dualBasisHom_injective d hν)
    refine Finset.mem_image.2 ⟨ν, hfin.mem_toFinset.2 ?_, rfl⟩
    rw [Function.mem_support, ← hNb]
    exact Nat.cast_ne_zero.2 hy
  refine ⟨Finsupp.onFinset (hfin.toFinset.image b) N fun y hy => hsupp y hy,
    fun y => (hN y).symm, ?_⟩
  rw [Finsupp.onFinset_sum _ fun y => by simp, Finset.sum_image,
    ← (hS.finsum_eq_prod hB ha h hP₀ hP₀pos).2,
    ← hT.finsum_eq_finsum hB h g
      (fun U u hU z hz hzu => finite_support_lineSum hS hU hB ha h hz hzu)
      hP₀ hP₀pos hQ hQw hb,
    finsum_eq_sum_of_support_subset _ (s := hfin.toFinset) fun ν hν =>
      hfin.mem_toFinset.2 fun h0 =>
        hν (mul_eq_zero_of_left ((congrArg (algebraMap ℚ _) h0).trans (map_zero _)) _)]
  · exact Finset.sum_congr rfl fun ν _ => by rw [← hNb, map_natCast]
  · intro p _ q _ hpq
    refine hinj (add_left_cancel (a := G) ?_)
    rw [← hexp, ← hexp, hpq]

/-- **The theta function of a cluster monomial in the positive chamber**, over any field of
characteristic zero. -/
theorem exists_finsupp_eq_prod_of_pos {k F : Type*} [Field k] [CharZero k] [Field F] [Algebra k F]
    {S x : ι → F} {𝔇 : ScatteringDiagram (scaledMatrix d B) k} (hS : IsChamberVectors S x B v)
    (hB : IsScaledFullRank d B) (ha : ∀ i ∈ ex, 0 ≤ a i) (h : 𝔇.IsClusterDiagram d) :
    ∃ θ : (ι → ℤ) →₀ k,
      (∀ Q, IsGenericOn 0 Q → (∀ i ∈ ex, 0 < Q i) → ∀ b,
        𝔇.multiplierTheta d Q (dualBasisPoint d (∑ i, a i • v i)) (dualBasisPoint d b) = θ b) ∧
      θ.sum (fun b c => algebraMap k F c * ∏ i, x i ^ b i) = ∏ i, S i ^ a i := by
  classical
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap k F).injective
  obtain ⟨𝔇₀, h₀⟩ := hB.exists_isClusterDiagram
  have hm := isMultiplierExponent_dualBasisPoint d (∑ i, a i • v i)
  have hinj := injective_wallExponent_scaledMatrix hB
  obtain ⟨P₀, hP₀, hP₀pos⟩ := exists_isGenericOn_pos ex
  obtain ⟨P, hP, hsum⟩ := exists_finsupp_eq_prod hS (.refl _) hB ha h₀ hP₀
    (mem_chamberCone_single.2 hP₀pos)
  simp only [sum_smul_single] at hP
  refine ⟨P.mapRange (Nat.cast : ℕ → k) Nat.cast_zero, fun Q hQ hQpos b => ?_, ?_⟩
  · rw [← algebraMap_multiplierTheta h₀ h hinj hm hQ, multiplierTheta_congr h₀ hinj hm hQ hP₀
      fun ν => lineSum_eq_of_pos h₀ hP₀ hP₀pos hQ hQpos _ ν, ← hP, map_natCast,
      Finsupp.mapRange_apply]
  · rw [Finsupp.sum_mapRange_index fun b => by simp]
    simpa using hsum

end FurtherTheorems.ThetaBases
