/-
The towers of a complex that splits into classes with odd numbers of generators.
-/
import Canon.Lemmas.HeegaardFloer.FoldedInfinity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# One tower in each class from their total number

When no count joins two classes of generators the folded complex is the sum of those of the
classes.  A differential that squares to zero on an odd number of generators has non-zero
homology.  So if the whole folded homology has as many dimensions as there are classes, each of
them odd, then each class has one, and its `HF^∞` is a copy of the Laurent polynomials.

## Main results

* `FloerTheory.LargeSurgery.finrank_folded_sigma`: the dimensions add over the classes.
* `FloerTheory.LargeSurgery.add_card_le_finrank_ker`: at least one dimension for each odd class.
* `FloerTheory.LargeSurgery.finrank_folded_eq_one_of_sum`: one dimension in each odd class.
* `FloerTheory.LargeSurgery.nonempty_infinity_equiv_laurent_of_finrank`: the tower of one dimension.
-/

open scoped Polynomial LaurentPolynomial
open Polynomial Module HeegaardFloer FloerAnalysis FloerAnalysis.GradedTower

noncomputable section

namespace FloerTheory.LargeSurgery

variable {K : Type*} [Field K]

/-- The kernel and the image of the folded differential have the generators between them. -/
theorem finrank_folded_add {G : Type*} [Fintype G] (c : G → G → ℤ → K) :
    finrank K (LinearMap.range (foldedDifferential c)) +
        finrank K (LinearMap.ker (foldedDifferential c)) = Fintype.card G := by
  rw [(foldedDifferential c).finrank_range_add_finrank_ker, finrank_finsupp_self]

/-- An odd number of generators has folded homology. -/
theorem lt_finrank_ker_of_odd {G : Type*} [Finite G] (c : G → G → ℤ → K)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) (hodd : Odd (Nat.card G)) :
    finrank K (LinearMap.range (foldedDifferential c)) <
      finrank K (LinearMap.ker (foldedDifferential c)) := by
  have := Fintype.ofFinite G
  have hle := Submodule.finrank_mono
    (LinearMap.range_le_ker_iff.2 (LinearMap.ext hsq) :
      LinearMap.range (foldedDifferential c) ≤ LinearMap.ker (foldedDifferential c))
  have := finrank_folded_add c
  rw [Nat.card_eq_fintype_card] at hodd
  obtain ⟨k, hk⟩ := hodd
  omega

variable {G ι : Type*} [Finite G] [Fintype ι] {Gc : ι → Type*} [∀ i, Finite (Gc i)]
  {c : G → G → ℤ → K} {cc : ∀ i, Gc i → Gc i → ℤ → K}

/-- **The folded complex is the sum of those of the classes.** -/
theorem exists_folded_sigma_equiv (E : (Σ i, Gc i) ≃ G)
    (hc : ∀ i x y n, c (E ⟨i, x⟩) (E ⟨i, y⟩) n = cc i x y n)
    (hzero : ∀ i j x y n, i ≠ j → c (E ⟨i, x⟩) (E ⟨j, y⟩) n = 0) :
    ∃ Φ : (G →₀ K) ≃ₗ[K] ∀ i, Gc i →₀ K,
      ∀ v i, Φ (foldedDifferential c v) i = foldedDifferential (cc i) (Φ v i) := by
  classical
  let Φ : (G →₀ K) ≃ₗ[K] ∀ i, Gc i →₀ K :=
    (Finsupp.domLCongr E.symm).trans (Finsupp.sigmaFinsuppLEquivPiFinsupp K)
  have hΦ : ∀ v i x, Φ v i x = v (E ⟨i, x⟩) := fun v i x => by
    simp [Φ, Finsupp.sigmaFinsuppLEquivPiFinsupp_apply, Finsupp.equivMapDomain_apply]
  refine ⟨Φ, fun v i => ?_⟩
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, Pi.add_apply, ha, hb]
  | single p r =>
    obtain ⟨⟨j, z⟩, rfl⟩ := E.surjective p
    refine Finsupp.ext fun x => ?_
    rw [hΦ, foldedDifferential_single_apply]
    by_cases hij : j = i
    · subst hij
      rw [show Φ (Finsupp.single (E ⟨j, z⟩) r) j = Finsupp.single z r from
        Finsupp.ext fun y => by simp [hΦ, Finsupp.single_apply],
        foldedDifferential_single_apply]
      simp only [hc]
    · rw [show Φ (Finsupp.single (E ⟨j, z⟩) r) i = 0 from
        Finsupp.ext fun y => by simp [hΦ, hij], map_zero,
        Finsupp.zero_apply, finsum_eq_zero_of_forall_eq_zero fun n => hzero j i z x n hij,
        mul_zero]

/-- **The dimensions of the folded homology add over the classes.** -/
theorem finrank_folded_sigma (E : (Σ i, Gc i) ≃ G)
    (hc : ∀ i x y n, c (E ⟨i, x⟩) (E ⟨i, y⟩) n = cc i x y n)
    (hzero : ∀ i j x y n, i ≠ j → c (E ⟨i, x⟩) (E ⟨j, y⟩) n = 0) :
    finrank K (LinearMap.ker (foldedDifferential c)) =
        ∑ i, finrank K (LinearMap.ker (foldedDifferential (cc i))) ∧
      finrank K (LinearMap.range (foldedDifferential c)) =
        ∑ i, finrank K (LinearMap.range (foldedDifferential (cc i))) := by
  classical
  obtain ⟨Φ, hcomm⟩ := exists_folded_sigma_equiv E hc hzero
  have hmem : ∀ v, v ∈ LinearMap.ker (foldedDifferential c) ↔
      ∀ i, Φ v i ∈ LinearMap.ker (foldedDifferential (cc i)) := fun v => by
    simp only [LinearMap.mem_ker]
    rw [← map_eq_zero_iff Φ Φ.injective, funext_iff]
    simp [hcomm]
  let e : LinearMap.ker (foldedDifferential c) ≃ₗ[K]
      ∀ i, LinearMap.ker (foldedDifferential (cc i)) :=
    { toFun := fun v i => ⟨Φ v.1 i, (hmem v.1).1 v.2 i⟩
      map_add' := fun v w => funext fun i => Subtype.ext (by simp)
      map_smul' := fun r v => funext fun i => Subtype.ext (by simp)
      invFun := fun w => ⟨Φ.symm fun i => (w i).1,
        (hmem _).2 fun i => by rw [Φ.apply_symm_apply]; exact (w i).2⟩
      left_inv := fun v => Subtype.ext (Φ.symm_apply_apply v.1)
      right_inv := fun w => funext fun i => Subtype.ext (by simp) }
  have := fun i => Fintype.ofFinite (Gc i)
  have := Fintype.ofFinite G
  have hker : finrank K (LinearMap.ker (foldedDifferential c)) =
      ∑ i, finrank K (LinearMap.ker (foldedDifferential (cc i))) :=
    by
      have : ∀ i, Module.Free K (LinearMap.ker (foldedDifferential (cc i))) := fun i =>
        Module.Free.of_divisionRing K (LinearMap.ker (foldedDifferential (cc i)))
      exact e.finrank_eq.trans (finrank_pi_fintype K)
  refine ⟨hker, ?_⟩
  have hcard : Fintype.card G = ∑ i, Fintype.card (Gc i) := by
    rw [← Fintype.card_congr E, Fintype.card_sigma]
  have h := finrank_folded_add c
  have hi := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => finrank_folded_add (cc i)
  rw [Finset.sum_add_distrib, ← hcard, ← hker] at hi
  omega

/-- A class of a complex whose differential squares to zero has this property. -/
theorem folded_sigma_sq (E : (Σ i, Gc i) ≃ G)
    (hc : ∀ i x y n, c (E ⟨i, x⟩) (E ⟨i, y⟩) n = cc i x y n)
    (hzero : ∀ i j x y n, i ≠ j → c (E ⟨i, x⟩) (E ⟨j, y⟩) n = 0)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0) (i : ι) (v : Gc i →₀ K) :
    foldedDifferential (cc i) (foldedDifferential (cc i) v) = 0 := by
  classical
  obtain ⟨Φ, hcomm⟩ := exists_folded_sigma_equiv E hc hzero
  obtain ⟨w, hw⟩ := Φ.surjective (Pi.single i v)
  rw [show v = Φ w i by rw [hw, Pi.single_eq_same], ← hcomm, ← hcomm, hsq, map_zero]
  rfl

/-- **At least one dimension for each odd class.** -/
theorem add_card_le_finrank_ker (E : (Σ i, Gc i) ≃ G)
    (hc : ∀ i x y n, c (E ⟨i, x⟩) (E ⟨i, y⟩) n = cc i x y n)
    (hzero : ∀ i j x y n, i ≠ j → c (E ⟨i, x⟩) (E ⟨j, y⟩) n = 0)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (hodd : ∀ i, Odd (Nat.card (Gc i))) :
    finrank K (LinearMap.range (foldedDifferential c)) + Fintype.card ι ≤
      finrank K (LinearMap.ker (foldedDifferential c)) := by
  obtain ⟨hk, hr⟩ := finrank_folded_sigma E hc hzero
  have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    Nat.succ_le_of_lt (lt_finrank_ker_of_odd (cc j) (folded_sigma_sq E hc hzero hsq j) (hodd j))
  rw [hk, hr]
  simpa [Nat.succ_eq_add_one, Finset.sum_add_distrib] using h

/-- **One dimension in each odd class** when the total is the number of classes. -/
theorem finrank_folded_eq_one_of_sum (E : (Σ i, Gc i) ≃ G)
    (hc : ∀ i x y n, c (E ⟨i, x⟩) (E ⟨i, y⟩) n = cc i x y n)
    (hzero : ∀ i j x y n, i ≠ j → c (E ⟨i, x⟩) (E ⟨j, y⟩) n = 0)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (hodd : ∀ i, Odd (Nat.card (Gc i)))
    (htotal : finrank K (LinearMap.ker (foldedDifferential c)) =
      finrank K (LinearMap.range (foldedDifferential c)) + Fintype.card ι) (i : ι) :
    finrank K (LinearMap.ker (foldedDifferential (cc i))) =
      finrank K (LinearMap.range (foldedDifferential (cc i))) + 1 := by
  obtain ⟨hk, hr⟩ := finrank_folded_sigma E hc hzero
  classical
  have hone : ∀ j ∈ Finset.univ, finrank K (LinearMap.range (foldedDifferential (cc j))) + 1 ≤
      finrank K (LinearMap.ker (foldedDifferential (cc j))) := fun j _ =>
    lt_finrank_ker_of_odd (cc j) (folded_sigma_sq E hc hzero hsq j) (hodd j)
  refine ((Finset.sum_eq_sum_iff_of_le hone).1 ?_ i (Finset.mem_univ i)).symm
  rw [Finset.sum_add_distrib, ← hk, htotal, hr]
  simp

/-- **One dimension of folded homology over a field is one tower.** -/
theorem nonempty_infinity_equiv_laurent_of_finrank {M : G → ℤ} (H : IsGradedBy c M)
    (hsq : ∀ v, foldedDifferential c (foldedDifferential c v) = 0)
    (hone : finrank K (LinearMap.ker (foldedDifferential c)) =
      finrank K (LinearMap.range (foldedDifferential c)) + 1) :
    Nonempty (levelHomology c Flavour.infinity.levels ≃ₗ[K[X]] K[T;T⁻¹]) := by
  classical
  set d := foldedDifferential c
  have hle : LinearMap.range d ≤ LinearMap.ker d := LinearMap.range_le_ker_iff.2 (LinearMap.ext hsq)
  -- a cycle of one parity that is no boundary
  obtain ⟨p, v, hp, hv, hvr⟩ : ∃ p : ℤ, ∃ v, v ∈ Finsupp.supported K K {x | 2 ∣ p - M x} ∧
      d v = 0 ∧ v ∉ LinearMap.range d := by
    obtain ⟨u, hu, hur⟩ : ∃ u, d u = 0 ∧ u ∉ LinearMap.range d := by
      by_contra h
      push Not at h
      have := Submodule.finrank_mono (fun u hu => h u hu : LinearMap.ker d ≤ LinearMap.range d)
      omega
    have hpart : ∀ k : ℤ, d (u.filter fun x => 2 ∣ k - M x) = 0 := fun k => by
      rw [folded_filter H, hu, Finsupp.filter_zero]
    by_contra h
    push Not at h
    refine hur ?_
    have hsplit : u.filter (fun x => 2 ∣ 0 - M x) + u.filter (fun x => 2 ∣ 1 - M x) = u := by
      conv_rhs => rw [← Finsupp.filter_add_filter_not u fun x => 2 ∣ 0 - M x]
      congr 1
      ext x
      simp only [Finsupp.filter_apply]
      exact if_congr (by omega) rfl rfl
    rw [← hsplit]
    exact add_mem
      (h 0 _ ((Finsupp.mem_supported' K _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx) (hpart 0))
      (h 1 _ ((Finsupp.mem_supported' K _).2 fun x hx => Finsupp.filter_apply_neg _ _ hx) (hpart 1))
  refine nonempty_infinity_equiv_laurent H hp hv (fun r hr => ?_) fun w hw => ?_
  · by_contra hr0
    exact hvr (by simpa [smul_smul, inv_mul_cancel₀ hr0] using
      Submodule.smul_mem (LinearMap.range d) r⁻¹ hr)
  · have := Fintype.ofFinite G
    have hlt : LinearMap.range d < LinearMap.range d ⊔ K ∙ v := by
      refine lt_of_le_of_ne le_sup_left fun he => hvr ?_
      rw [he]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self v)
    have hsup : LinearMap.range d ⊔ K ∙ v = LinearMap.ker d := by
      refine Submodule.eq_of_le_of_finrank_le
        (sup_le hle ((Submodule.span_singleton_le_iff_mem _ _).2 hv)) ?_
      have := Submodule.finrank_lt_finrank_of_lt hlt
      omega
    have hw' : w ∈ LinearMap.range d ⊔ K ∙ v := hsup ▸ hw
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hw'
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hb
    exact ⟨r, by simpa using ha⟩

end FloerTheory.LargeSurgery

end
