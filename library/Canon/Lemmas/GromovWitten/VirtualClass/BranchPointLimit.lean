/-
The branch points of limits of stable maps.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.BranchForm

/-!
# Branch points of limits

An effective divisor on the sphere has unique points, and the space of these divisors is Hausdorff.
So if stable maps converge and their branch points are finite with converging power sums, then the
limits of the branch points are those of the limit.

## Main results

* `GromovWitten.FormSpace.injective_ofPoints`: the points of a divisor are unique.
* `GromovWitten.FixedMaps.StableMap.Moduli.branchPoints_eq_of_tendsto`: the points of a limit.
-/

open Filter Function OnePoint Polynomial Topology

noncomputable section

namespace GromovWitten

/-- The finite points are the zeros of the polynomial. -/
theorem exists_eq_map_roots_add (B : Multiset (OnePoint ℂ)) :
    ∃ k, B = (rootPolynomial B).roots.map (↑) + .replicate k ∞ := by
  induction B using Multiset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | cons b B ih =>
    obtain ⟨k, hk⟩ := ih
    rw [rootPolynomial_cons, roots_mul ((monic_rootFactor b).mul (monic_rootPolynomial B)).ne_zero,
      Multiset.map_add]
    induction b using OnePoint.rec with
    | infty => exact ⟨k + 1, by simpa [Multiset.replicate_succ] using hk⟩
    | coe z => exact ⟨k, by simpa using hk⟩

namespace FormSpace

variable {r : ℕ}

instance : T2Space (FormSpace r) := by
  refine (t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk).2 ?_
  have h : {p : NonzeroForm r × NonzeroForm r | mk p.1 = mk p.2} =
      {p | ∀ i j, p.1.1 i * p.2.1 j = p.1.1 j * p.2.1 i} := by
    ext ⟨a, b⟩
    refine ⟨fun h i j => ?_, fun h => ?_⟩
    · obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ a.1 b.1 a.2 b.2).1 h
      simp only [← hc, Pi.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨j, hj⟩ := Function.ne_iff.1 b.2
      refine mk_eq_mk_of_smul (c := a.1 j / b.1 j) (funext fun i => ?_)
      rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, ← h i j, mul_div_cancel_right₀ _ hj]
  have h₁ (i : Fin (r + 1)) : Continuous fun p : NonzeroForm r × NonzeroForm r => p.1.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
  have h₂ (i : Fin (r + 1)) : Continuous fun p : NonzeroForm r × NonzeroForm r => p.2.1 i :=
    (continuous_apply i).comp (continuous_subtype_val.comp continuous_snd)
  rw [h]
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_iInter fun j =>
    isClosed_eq ((h₁ i).mul (h₂ j)) ((h₁ j).mul (h₂ i))

/-- **The points of a divisor** are unique. -/
theorem injective_ofPoints : Injective (ofPoints (r := r)) := fun B B' h => by
  obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff' ℂ (coeffs B).1 (coeffs B').1 (coeffs B).2
    (coeffs B').2).1 h
  have hP : rootPolynomial B.1 = C c * rootPolynomial B'.1 := by
    ext j
    rw [coeff_C_mul]
    by_cases hj : j < r + 1
    · exact (congrFun hc ⟨j, hj⟩).symm
    · have hdeg (S : Sym (OnePoint ℂ) r) : (rootPolynomial S.1).natDegree < j :=
        (natDegree_rootPolynomial_le _).trans_lt (by rw [S.2]; omega)
      rw [coeff_eq_zero_of_natDegree_lt (hdeg B), coeff_eq_zero_of_natDegree_lt (hdeg B'), mul_zero]
  have hc1 : c = 1 := by
    have := congrArg leadingCoeff hP
    rwa [leadingCoeff_mul, leadingCoeff_C, monic_rootPolynomial, monic_rootPolynomial, mul_one,
      eq_comm] at this
  rw [hc1, C_1, one_mul] at hP
  obtain ⟨k, hk⟩ := exists_eq_map_roots_add B.1
  obtain ⟨k', hk'⟩ := exists_eq_map_roots_add B'.1
  have h1 := congrArg Multiset.card hk
  have h2 := congrArg Multiset.card hk'
  rw [B.2, Multiset.card_add, Multiset.card_replicate] at h1
  rw [B'.2, Multiset.card_add, Multiset.card_replicate, ← hP] at h2
  exact Subtype.ext (hk.trans (by rw [hk', hP, show k = k' by omega]))

end FormSpace

namespace FixedMaps.StableMap.Moduli

variable {g d : ℕ}

/-- **The branch points of a limit**: if stable maps converge and the power sums of their branch
points tend to those of finitely many numbers, then these are the branch points of the limit. -/
theorem branchPoints_eq_of_tendsto (hd : 0 < d) {α : Type*} {l : Filter α} [l.NeBot]
    {m : α → Moduli g 0 d} {m₀ : Moduli g 0 d} (hm : Tendsto m l (𝓝 m₀)) {B : α → Multiset ℂ}
    {B₀ : Multiset ℂ} (hB : ∀ᶠ a in l, (m a).branchPoints = (B a).map (↑))
    (hB₀ : Multiset.card B₀ + 2 = 2 * g + 2 * d)
    (h : ∀ k, Tendsto (fun a => powerSum k (B a)) l (𝓝 (powerSum k B₀))) :
    m₀.branchPoints = B₀.map (↑) := by
  classical
  set D : α → Multiset ℂ := fun a => if (m a).branchPoints = (B a).map (↑) then B a else B₀
  have hDB : D =ᶠ[l] B := hB.mono fun a ha => if_pos ha
  have hcard (a) : Multiset.card ((D a).map ((↑) : ℂ → OnePoint ℂ)) = Multiset.card B₀ := by
    have := (m a).card_branchPoints hd
    by_cases h : (m a).branchPoints = (B a).map (↑)
    · rw [show D a = B a from if_pos h, ← h]
      omega
    · rw [show D a = B₀ from if_neg h, Multiset.card_map]
  have key := FormSpace.tendsto_ofPoints 1 (B := fun a => ⟨(D a).map (↑), hcard a⟩)
    (B₀ := ⟨B₀.map (↑), Multiset.card_map _ _⟩) (D := D) (D₀ := B₀) (fun a => by simp) (by simp)
    fun k => (h k).congr' (hDB.mono fun a ha => congrArg (powerSum k) ha.symm)
  refine congrArg Subtype.val (FormSpace.injective_ofPoints (tendsto_nhds_unique
    (((continuous_branchForm hd hB₀).tendsto m₀).comp hm) (key.congr' ?_)))
  filter_upwards [hB, hDB] with a ha ha'
  exact congrArg FormSpace.ofPoints (Subtype.ext ((congrArg _ ha').trans ha.symm))

end FixedMaps.StableMap.Moduli

end GromovWitten
