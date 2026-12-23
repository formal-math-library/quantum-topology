/-
The pairing of the two-form of an operator with a form.
-/
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairForm
import Canon.Lemmas.Gauge.AxelrodSinger.Kernel.PairingAlgebra

/-!
# The pairing of the two-form of an operator

On the standard frame the pairing of the kernel with components `FormCoeff.pairForm A` with a form
is the inner product of `A` applied to the product of the covectors of the vectors at the first
point with the coefficients of the form.  So an operator acting on coefficients in orthonormal
frames is the kernel of its two-form.

## Main definitions

* `FormCoeff.vecProd v`: the product of the covectors of vectors.
* `FormCoeff.degreeCoeff a`: the coefficients of a form of one degree.

## Main results

* `Gauge.kernelPairing_eq_inner`.

This file contains lemmas and auxiliary definitions only.
-/

open Module
open scoped RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace FormCoeff

/-- The product of the covectors of some vectors. -/
def vecProd {k : ℕ} (v : Fin k → EuclideanSpace ℝ (Fin 3)) : Coeff 3 :=
  (List.ofFn v).foldr (fun a u => vecWedge a u) oneCoeff

/-- The coefficients of a form of one degree. -/
def degreeCoeff {k : ℕ} (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) : Coeff 3 :=
  WithLp.toLp 2 fun S => if h : S.card = k then a (stdBasis 3 ∘ S.orderEmbOfFin h) else 0

theorem degreeCoeff_apply {k : ℕ} (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ)
    (S : Finset (Fin 3)) : degreeCoeff a S =
      if h : S.card = k then a (stdBasis 3 ∘ S.orderEmbOfFin h) else 0 :=
  rfl

/-- The top coefficient of a product with the covector of an index. -/
theorem topCoeff_wedge (c : Fin 3) (X : Coeff 3) :
    topCoeff (wedge c X) = (-1 : ℝ) ^ (c : ℕ) * X (Finset.univ.erase c) := by
  show wedge c X (Finset.univ : Finset (Fin 3)) = _
  rw [wedge_apply, if_pos (Finset.mem_univ c), posSign_eq]
  congr 2
  revert c
  decide

/-- The covector of a basis vector. -/
theorem vecWedge_single (c : Fin 3) :
    vecWedge (EuclideanSpace.single c 1) = wedge c := by
  simp [vecWedge]

end FormCoeff

namespace Gauge

open FormCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {G : Type*} [TopologicalSpace G] [Group G] {M : Type*} [TopologicalSpace M]
  {P : PrincipalBundle G M}
  {L : P.E → P.E → (EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ]
    (E →L[ℝ] E →L[ℝ] ℝ)}

/-- The pairing with a scalar form times `ζ` as a function of the scalar form. -/
theorem kernelPairing_scalarTimes_sum {k : ℕ} (p q : P.E) (ξ ζ : E)
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (w : Fin 3 → EuclideanSpace ℝ (Fin 3))
    {ι : Type*} [Fintype ι] (c : ι → ℝ)
    (a : ι → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ) :
    kernelPairing L (fun _ => scalarTimes (∑ i, c i • a i) ζ) p q ξ v w =
      ∑ i, c i * kernelPairing L (fun _ => scalarTimes (a i) ζ) p q ξ v w := by
  simp only [kernelPairing, scalarTimes_apply, ContinuousAlternatingMap.sum_apply,
    ContinuousAlternatingMap.smul_apply, smul_eq_mul, map_smul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun σ _ => by ring

/-- The coefficients of a wedge of coordinates along an increasing enumeration. -/
theorem degreeCoeff_coordWedge {k : ℕ} (S : Finset (Fin 3)) (h : S.card = k) :
    degreeCoeff (coordWedge fun j => LinearMap.toContinuousLinearMap
      ((stdBasis 3).coord (S.orderEmbOfFin h j))) = EuclideanSpace.single S 1 := by
  ext T
  rw [degreeCoeff_apply, PiLp.single_apply]
  by_cases hT : T.card = k
  · rw [dif_pos hT, coordWedge_apply]
    by_cases hST : T = S
    · subst hST
      rw [if_pos rfl]
      convert Matrix.det_one (n := Fin k) (R := ℝ) using 2
      ext i j
      simp [Matrix.one_apply, eq_comm]
    · rw [if_neg hST]
      obtain ⟨x, hxT, hxS⟩ : ∃ x ∈ T, x ∉ S := Finset.not_subset.1 fun hsub =>
        hST (Finset.eq_of_subset_of_card_le hsub (by omega))
      obtain ⟨i, hi⟩ : x ∈ Set.range (T.orderEmbOfFin hT) := by
        rw [Finset.range_orderEmbOfFin]; exact hxT
      refine Matrix.det_eq_zero_of_row_eq_zero i fun j => ?_
      have hne : x ≠ S.orderEmbOfFin h j := fun he => hxS (he ▸ S.orderEmbOfFin_mem h j)
      simp [hi, Ne.symm hne]
  · rw [dif_neg hT, if_neg fun hST => hT (by rw [hST]; exact h)]

/-- A form is the combination of the wedges of coordinates along increasing enumerations. -/
theorem eq_sum_coordWedge {k : ℕ} (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ) :
    a = ∑ S : {S : Finset (Fin 3) // S.card = k},
      a (stdBasis 3 ∘ S.1.orderEmbOfFin S.2) • coordWedge fun j =>
        LinearMap.toContinuousLinearMap ((stdBasis 3).coord (S.1.orderEmbOfFin S.2 j)) := by
  refine ContinuousAlternatingMap.toAlternatingMap_injective
    ((stdBasis 3).ext_alternating fun f hf => ?_)
  set T := Finset.univ.image f with hT
  have hTk : T.card = k := by simp [hT, Finset.card_image_of_injective _ hf]
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin k), f = T.orderEmbOfFin hTk ∘ π := by
    have hr : ∀ i, f i ∈ Set.range (T.orderEmbOfFin hTk) := fun i => by
      rw [Finset.range_orderEmbOfFin]; simp [hT]
    choose g hg using hr
    exact ⟨Equiv.ofBijective g (Finite.injective_iff_bijective.1 fun i j hij => hf (by
      rw [← hg i, ← hg j, hij])), funext fun i => (hg i).symm⟩
  set b : EuclideanSpace ℝ (Fin 3) [⋀^Fin k]→L[ℝ] ℝ :=
    ∑ S : {S : Finset (Fin 3) // S.card = k},
      a (stdBasis 3 ∘ S.1.orderEmbOfFin S.2) • coordWedge fun j =>
        LinearMap.toContinuousLinearMap ((stdBasis 3).coord (S.1.orderEmbOfFin S.2 j))
  have key : b (stdBasis 3 ∘ T.orderEmbOfFin hTk) = a (stdBasis 3 ∘ T.orderEmbOfFin hTk) := by
    have hc : ∀ S : {S : Finset (Fin 3) // S.card = k},
        coordWedge (fun j => LinearMap.toContinuousLinearMap
          ((stdBasis 3).coord (S.1.orderEmbOfFin S.2 j))) (stdBasis 3 ∘ T.orderEmbOfFin hTk) =
          if T = S.1 then 1 else 0 := fun S => by
      have h := congrArg (fun u : Coeff 3 => u T) (degreeCoeff_coordWedge S.1 S.2)
      simpa [degreeCoeff_apply, hTk] using h
    simp only [b, ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, hc,
      smul_eq_mul, mul_ite, mul_one, mul_zero]
    exact (Finset.sum_eq_single (⟨T, hTk⟩ : {S : Finset (Fin 3) // S.card = k})
      (fun S _ hS => if_neg fun he => hS (Subtype.ext he.symm))
      (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos rfl)
  show a.toAlternatingMap (fun i => stdBasis 3 (f i)) = b.toAlternatingMap fun i => stdBasis 3 (f i)
  rw [show (fun i => stdBasis 3 (f i)) = (stdBasis 3 ∘ T.orderEmbOfFin hTk) ∘ π by rw [hπ]; rfl,
    AlternatingMap.map_perm, AlternatingMap.map_perm, ContinuousAlternatingMap.coe_toAlternatingMap,
    ContinuousAlternatingMap.coe_toAlternatingMap, key]

/-- The pairing with the wedge of coordinates of an increasing enumeration. -/
theorem kernelPairing_eq_inner_coordWedge (A : Coeff 3 →L[ℝ] Coeff 3) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin 3)) (S : {S : Finset (Fin 3) // S.card = k + 1})
    (p q : P.E) (ξ ζ : E) (hA : ∀ u, L p q u ξ ζ = pairForm A u) :
    kernelPairing L (fun _ => scalarTimes (coordWedge fun j =>
        LinearMap.toContinuousLinearMap ((stdBasis 3).coord (S.1.orderEmbOfFin S.2 j))) ζ)
        p q ξ v (stdBasis 3) = A (vecProd v) S.1 := by
  obtain ⟨S, hS⟩ := S
  rcases k with _ | _ | _ | n
  · obtain ⟨t, rfl⟩ := Finset.card_eq_one.1 hS
    obtain ⟨τ, ht⟩ : ∃ τ : Equiv.Perm (Fin 3), τ 2 = t := ⟨Equiv.swap 2 t, by simp⟩
    rw [kernelPairing_coordWedge (stdBasis 3) rfl τ _ (fun j => ?_) p q ξ ζ v _ rfl, hA]
    · have hu : (fun i => Fin.append (fun j => ((0 : EuclideanSpace ℝ (Fin 3)), stdBasis 3 j))
          (fun j => (v j, 0)) (Fin.cast rfl (τ (Fin.castAdd 1 i)))) =
          ![((0 : EuclideanSpace ℝ (Fin 3)), EuclideanSpace.single (τ 0) 1),
            (0, EuclideanSpace.single (τ 1) 1)] := by
        funext i
        fin_cases i <;> simp [Fin.append, Fin.addCases, Fin.castLT]
      rw [hu, pairForm_apply]
      simp only [vecWedge_single, map_zero, zero_apply, add_zero, sub_zero]
      have hv : vecProd v = oneCoeff := by simp [vecProd]
      have hperm : ∀ σ : Equiv.Perm (Fin 3), σ 1 ∈ Finset.univ.erase (σ 0) ∧
          (Equiv.Perm.sign σ : ℤ) * (-1) ^ (σ 0 : ℕ) *
            (-1) ^ ({x ∈ Finset.univ.erase (σ 0) | x < σ 1}).card = 1 ∧
          (Finset.univ.erase (σ 0)).erase (σ 1) = {σ 2} := by decide +kernel
      obtain ⟨hm, hs, he⟩ := hperm τ
      have hs' : ((Equiv.Perm.sign τ : ℤ) : ℝ) * (-1) ^ (τ 0 : ℕ) *
          (-1) ^ ({x ∈ Finset.univ.erase (τ 0) | x < τ 1}).card = 1 := mod_cast hs
      rw [hv, topCoeff_wedge, wedge_apply, posSign_eq, if_pos hm, he]
      subst ht
      rw [← mul_assoc, ← mul_assoc, hs', one_mul]
    · fin_cases j
      simp [ht]
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 3, S = Finset.univ.erase c := by
      revert hS; revert S; decide
    have hemb : ((Finset.univ.erase c).orderEmbOfFin hS : Fin 2 → Fin 3) = c.succAbove :=
      (Finset.orderEmbOfFin_unique hS (fun i => Finset.mem_erase.2
        ⟨Fin.succAbove_ne c i, Finset.mem_univ _⟩) (Fin.strictMono_succAbove c)).symm
    obtain ⟨τ, hτ0, hτ1, hτ2, hτ3, hsign⟩ : ∃ τ : Equiv.Perm (Fin 4), τ 0 = 3 ∧
        τ 1 = c.castSucc ∧ τ 2 = (c.succAbove 0).castSucc ∧ τ 3 = (c.succAbove 1).castSucc ∧
        Equiv.Perm.sign τ = -(-1 : ℤˣ) ^ (c : ℕ) := by
      clear * -
      revert c
      decide +kernel
    rw [kernelPairing_coordWedge (stdBasis 3) rfl τ _ (fun j => ?_) p q ξ ζ v _ rfl, hA]
    · have hu : (fun i => Fin.append (fun j => ((0 : EuclideanSpace ℝ (Fin 3)), stdBasis 3 j))
          (fun j => (v j, 0)) (Fin.cast rfl (τ (Fin.castAdd 2 i)))) =
          ![(v 0, (0 : EuclideanSpace ℝ (Fin 3))), (0, EuclideanSpace.single c 1)] := by
        funext i
        fin_cases i <;> simp [Fin.append, Fin.addCases, hτ0, hτ1]
      rw [hu, pairForm_apply]
      simp only [vecWedge_single, map_zero, zero_apply, add_zero, zero_sub,
        topCoeff_wedge, hsign]
      have hv : vecProd v = vecWedge (v 0) oneCoeff := by simp [vecProd]
      rw [hv]
      push_cast
      rw [neg_mul_neg, ← mul_assoc, ← mul_pow, neg_one_mul, neg_neg, one_pow, one_mul]
    · fin_cases j
      · exact hτ2.trans (congrArg Fin.castSucc (congrFun hemb 0).symm)
      · exact hτ3.trans (congrArg Fin.castSucc (congrFun hemb 1).symm)
  · obtain rfl : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hS)
    rw [kernelPairing_coordWedge (stdBasis 3) rfl (Equiv.addRight (3 : Fin 5)) _ (fun j => ?_)
      p q ξ ζ v _ rfl, hA]
    · have hu : (fun i => Fin.append (fun j => ((0 : EuclideanSpace ℝ (Fin 3)), stdBasis 3 j))
          (fun j => (v j, 0)) (Fin.cast rfl (Equiv.addRight (3 : Fin 5) (Fin.castAdd 3 i)))) =
          ![(v 0, (0 : EuclideanSpace ℝ (Fin 3))), (v 1, 0)] := by
        funext i
        fin_cases i <;> rfl
      rw [hu, pairForm_apply]
      simp only [map_zero, zero_apply, add_zero, zero_sub, zero_add, neg_zero]
      have hv : vecProd v = vecWedge (v 0) (vecWedge (v 1) oneCoeff) := by simp [vecProd]
      rw [hv, show Equiv.Perm.sign (Equiv.addRight (3 : Fin 5)) = 1 by decide +kernel]
      simp [topCoeff]
    · show _ = Fin.castAdd 2 ((Finset.univ : Finset (Fin 3)).orderEmbOfFin hS j)
      rw [← congrFun (Finset.orderEmbOfFin_unique hS (fun x => Finset.mem_univ (id x))
        (strictMono_id (α := Fin 3))) j]
      fin_cases j <;> rfl
  · have hle := S.card_le_univ
    simp [hS] at hle
    omega

/-- **On the standard frame the pairing with the two-form of an operator is an inner product.** -/
theorem kernelPairing_eq_inner (A : Coeff 3 →L[ℝ] Coeff 3) {k : ℕ}
    (v : Fin k → EuclideanSpace ℝ (Fin 3))
    (ψ : P.E → EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] E)
    (a : EuclideanSpace ℝ (Fin 3) [⋀^Fin (k + 1)]→L[ℝ] ℝ) (p q : P.E) (ξ ζ : E)
    (hA : ∀ u, L p q u ξ ζ = pairForm A u) (hψ : ψ q = scalarTimes a ζ) :
    kernelPairing L ψ p q ξ v (stdBasis 3) = ⟪A (vecProd v), degreeCoeff a⟫ := by
  have h1 : kernelPairing L ψ p q ξ v (stdBasis 3) =
      kernelPairing L (fun _ => scalarTimes a ζ) p q ξ v (stdBasis 3) := by
    simp only [kernelPairing, hψ]
  rw [h1]
  conv_lhs => rw [eq_sum_coordWedge a, kernelPairing_scalarTimes_sum]
  simp only [kernelPairing_eq_inner_coordWedge A v _ p q ξ ζ hA, PiLp.inner_apply,
    Real.inner_apply, degreeCoeff_apply, mul_dite, mul_zero]
  rw [Finset.sum_dite, Finset.sum_const_zero, add_zero]
  refine Finset.sum_bij' (fun S _ => ⟨S.1, Finset.mem_filter.2 ⟨Finset.mem_univ _, S.2⟩⟩)
    (fun S _ => ⟨S.1, (Finset.mem_filter.1 S.2).2⟩) (by simp) (by simp) (by simp) (by simp)
    fun S _ => by ring

end Gauge

end
