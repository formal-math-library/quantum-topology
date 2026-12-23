/-
The quantum loop algebra in its Chevalley generators.
-/
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Chevalley
import Canon.Lemmas.FurtherNotions.DrinfeldBeck.Injective
import Canon.Lemmas.QuantumAffine.DrinfeldJimboGeneration

/-!
# The quantum loop algebra in its Chevalley generators

Let `C` be an indecomposable Cartan datum of finite type and `q` not a root of unity.  The quantum
loop algebra of `C`, which is given in Drinfeld's new realisation, is isomorphic to the algebra on
the generators `e_i`, `f_i`, `k_i^{±1}`, for the nodes `i` of the affine diagram, with the
Drinfeld–Jimbo relations and `∏ k_i ^ a_i = 1` for the Kac labels `a_i`.

## Main definitions

* `FurtherNotions.kacLabel`: the Kac labels.

## Main statements

* `FurtherNotions.exists_chevalleyLoop_algEquiv`: the isomorphism, with its values on the generators.
* `FurtherNotions.nonempty_chevalleyLoop_algEquiv`: the algebras are isomorphic.
* `FurtherNotions.sum_cartan_mul_kacLabel`: the labels are a null vector of the affine Cartan matrix.
-/

open QuantumGroup QuantumGroup.QuantumAffine
open Finsupp (single)

namespace FurtherNotions

variable {I : Type} [Fintype I]

/-- The Kac labels: one at the node zero, and the coefficients of the highest root elsewhere. -/
noncomputable def kacLabel (C : CartanDatum I) (o : Option I) : ℕ :=
  o.elim 1 fun i => (C.highestRoot i).toNat

/-- A label of the finite diagram is a coefficient of the highest root. -/
theorem coe_kacLabel_some (C : CartanDatum I) (i : I) :
    (kacLabel C (some i) : ℤ) = C.highestRoot i :=
  Int.toNat_of_nonneg (C.highestRoot_nonneg i)

variable {C : CartanDatum I}

/-- The value of the vector of labels. -/
theorem sum_kacLabel_apply (o : Option I) :
    (∑ p, kacLabel C p • single p (1 : ℤ)) o = kacLabel C o := by
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single o] <;> simp +contextual

/-- The vector of labels has finite weight zero. -/
theorem finiteWeight_sum_kacLabel : C.finiteWeight (∑ p, kacLabel C p • single p 1) = 0 := by
  funext i
  rw [CartanDatum.finiteWeight_apply, sum_kacLabel_apply, sum_kacLabel_apply, coe_kacLabel_some]
  simp [kacLabel]

/-- The affine weights of finite weight zero are the multiples of the vector of labels. -/
theorem eq_smul_of_finiteWeight_eq_zero {μ : Option I →₀ ℤ} (hμ : C.finiteWeight μ = 0) :
    μ = μ none • ∑ p, kacLabel C p • single p 1 := by
  refine Finsupp.ext fun o => ?_
  rw [Finsupp.smul_apply, sum_kacLabel_apply]
  cases o with
  | none => simp [kacLabel]
  | some i =>
    have h := congrFun hμ i
    rw [CartanDatum.finiteWeight_apply] at h
    rw [coe_kacLabel_some, smul_eq_mul]
    exact sub_eq_zero.1 h

variable [DecidableEq I] (hC : C.IsFiniteType) (hind : C.IsIndecomposable)

/-- **The labels are a null vector of the affine Cartan matrix.** -/
theorem sum_cartan_mul_kacLabel (o : Option I) :
    ∑ p, (C.affineExtension hC hind).cartan o p * (kacLabel C p : ℤ) = 0 := by
  have hd := (C.affineExtension hC hind).d_pos o
  refine (mul_eq_zero_iff_left (Int.natCast_ne_zero.2 hd.ne')).1 ?_
  have h : (RootDatum.rootLattice (C.affineExtension hC hind)).pairing o
      (∑ p, kacLabel C p • single p 1) = 0 := by
    have h := CartanDatum.rootLattice_affineExtension_pairing hC hind
      (∑ p, kacLabel C p • single p 1)
    rw [finiteWeight_sum_kacLabel] at h
    cases o with
    | none => simpa using h.2
    | some i => simpa [C.toWeight_zero] using h.1 i
  rw [map_sum] at h
  rw [← h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [map_nsmul, nsmul_eq_mul]
  refine Eq.trans ?_ (congrArg _
    ((RootDatum.rootLattice (C.affineExtension hC hind)).pairing_root p o).symm)
  rw [← (C.affineExtension hC hind).symm, ← mul_assoc, mul_comm]

variable {q : ℂˣ} (hq : ¬ IsOfFinOrder q)
include hq

/-- **The Chevalley presentation of the quantum loop algebra.**  The generators `e_i`, `f_i`, `k_i`
of the nodes `i` of `C` go to `x⁺_{i,0}`, `x⁻_{i,0}`, `k_i`, and those of the node zero to the
iterated bracket along a path to the highest root `θ`, a multiple of its opposite, and `k_θ⁻¹`. -/
theorem exists_chevalleyLoop_algEquiv {l : List I} {j : I} (hpath : IsHighestRootPath C l j) :
    ∃ Φ : ChevalleyLoop (C.affineExtension hC hind) (kacLabel C) q ≃ₐ[ℂ] QuantumLoop C q,
      (∀ i, Φ (.of _ _ _ (.e (some i))) = toLoop C q (x C q 1 i 0)) ∧
      (∀ i, Φ (.of _ _ _ (.f (some i))) = toLoop C q (x C q (-1) i 0)) ∧
      (∀ i, Φ (.of _ _ _ (.k 1 (some i))) = toLoop C q (k C q 1 i)) ∧
      Φ (.of _ _ _ (.e none)) = toLoop C q (eZero C q l j) ∧
      Φ (.of _ _ _ (.k 1 none)) = toLoop C q (kTheta C q l j (-1)) ∧
      ∃ c : ℂ, c ≠ 0 ∧ Φ (.of _ _ _ (.f none)) = c • toLoop C q (fZero C q l j) := by
  have hq' : ∀ n : ℤ, q ^ n = 1 → n = 0 := fun n h => by
    by_contra hn
    exact hq (isOfFinOrder_iff_zpow_eq_one.2 ⟨n, hn, h⟩)
  obtain ⟨Ψ, hΨ⟩ := exists_isAffineHom hC hind hq hpath
  obtain ⟨Φ, hΦ⟩ := ChevalleyLoop.exists_comp_ofUq (a := kacLabel C) hq' Ψ (by
    rw [hΨ.map_K, finiteWeight_sum_kacLabel, kWeight_zero, Units.val_one, map_one])
  have hval : ∀ z, Φ (ChevalleyLoop.ofUq hq' z) = Ψ z := fun z => DFunLike.congr_fun hΦ z
  have hE : ∀ o, Φ (.of _ _ _ (.e o)) = Ψ (Uq.E ℂ q _ o) := fun o => by
    rw [← hval, ChevalleyLoop.ofUq_E]
  have hF : ∀ o, Φ (.of _ _ _ (.f o)) = Ψ (Uq.F ℂ q _ o) := fun o => by
    rw [← hval, ChevalleyLoop.ofUq_F]
  have hinj : Function.Injective Φ := by
    refine (injective_iff_map_eq_zero Φ).2 fun y hy => ?_
    obtain ⟨z, rfl⟩ := ChevalleyLoop.ofUq_surjective hq' y
    refine map_eq_zero_of_isAffineHom hq hΨ _ (fun μ hμ => ?_) ((hval z).symm.trans hy)
    rw [eq_smul_of_finiteWeight_eq_zero hμ, ChevalleyLoop.ofUq_K_smul]
  have hK : ∀ s i, Φ (.of _ _ _ (.k s (some i))) = toLoop C q (k C q s i) := fun s i => by
    rw [← ChevalleyLoop.ofUq_K_single hq', hval, hΨ.map_K]
    obtain rfl | rfl := Int.units_eq_one_or s
    · rw [Units.val_one, CartanDatum.finiteWeight_single_some, kWeight_single, zpow_one]
      rfl
    · rw [Units.val_neg, Units.val_one, Finsupp.single_neg, map_neg,
        CartanDatum.finiteWeight_single_some, ← Pi.single_neg, kWeight_single, zpow_neg_one]
      rfl
  have hK0 : Φ (.of _ _ _ (.k 1 none)) = toLoop C q (kTheta C q l j (-1)) := by
    rw [← ChevalleyLoop.ofUq_K_single hq', hval, hΨ.map_K, Units.val_one,
      CartanDatum.finiteWeight_single_none, kTheta_neg_one, hpath.2]
  obtain ⟨c, hc, hc'⟩ := hΨ.map_F_none
  have hsurj : Function.Surjective Φ := by
    intro y
    obtain ⟨w, rfl⟩ : ∃ w, toLoop C q w = y := RingQuot.mkAlgHom_surjective ℂ _ y
    refine (AlgHom.mem_range Φ).1 (map_mem_of_drinfeldJimbo (S := Φ.range)
      (CategoryO.toLoop_cHalf_one C q) hC hind (not_isOfFinOrder_qPow hq) hpath
      (fun s i => ⟨_, hK s i⟩) (fun s i => ?_) ⟨_, (hE none).trans hΨ.map_E_none⟩ ?_ w)
    · obtain rfl | rfl := Int.units_eq_one_or s
      exacts [⟨_, (hE _).trans (hΨ.map_E i)⟩, ⟨_, (hF _).trans (hΨ.map_F i)⟩]
    · rw [← inv_smul_smul₀ hc (toLoop C q (fZero C q l j)), ← hc']
      exact Φ.range.smul_mem ⟨_, hF none⟩ _
  exact ⟨AlgEquiv.ofBijective Φ ⟨hinj, hsurj⟩, fun i => (hE _).trans (hΨ.map_E i),
    fun i => (hF _).trans (hΨ.map_F i), hK 1, (hE _).trans hΨ.map_E_none, hK0, c, hc,
    (hF _).trans hc'⟩

/-- **The quantum loop algebra is given by its Chevalley presentation.** -/
theorem nonempty_chevalleyLoop_algEquiv :
    Nonempty (ChevalleyLoop (C.affineExtension hC hind) (kacLabel C) q ≃ₐ[ℂ] QuantumLoop C q) := by
  obtain ⟨l, j, -, -, hpath, -⟩ := exists_path_commutator.{0} hC hind (not_isOfFinOrder_qPow hq)
  exact ⟨(exists_chevalleyLoop_algEquiv hC hind hq hpath).choose⟩

end FurtherNotions
