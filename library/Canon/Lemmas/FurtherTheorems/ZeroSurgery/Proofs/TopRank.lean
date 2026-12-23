/-
The Alexander polynomial of a fibred zero surgery and the top level of the hat knot complex.
-/
import Canon.Lemmas.Checks.AlexanderZeroSurgery
import Canon.Lemmas.FloerAnalysis.Grid.GradedSymmetry
import Canon.Lemmas.GridConcordance.Algebra.Equivalence
import Canon.Lemmas.GridConcordance.EulerCharacteristic.Model
import Canon.Lemmas.KnotFloer.GenusDetection.Proofs.LevelBound
import Canon.Lemmas.LaurentPolynomial.OrderCharpoly
import Canon.Lemmas.LaurentPolynomial.TwoChart
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibreAlexander
import Canon.Lemmas.FurtherTheorems.ZeroSurgery.Proofs.FibreGenus
import Canon.Topology.FiberBundle.Classical.Widening.Agreement

/-!
# The top level of a knot whose zero surgery is fibred

Let the zero surgery `M` on a knot `K` of the 3-sphere be a bundle over the circle whose fibre is a
closed surface of genus `g`.  The Alexander polynomial of `K` is that of `M`, so it is monic of
degree `2 g` with a unit as constant coefficient; symmetrised, it has the coefficient `± 1` at `g`.
This coefficient is the Euler characteristic of the level `g` of the hat knot complex.  So the rank
of this level is odd, and `g` is the genus of `K`.

## Main results

* `FurtherTheorems.ZeroSurgery.intCast_coeff_eulerCharacteristic`
* `FurtherTheorems.ZeroSurgery.isUnit_coeff_of_associated`
* `FurtherTheorems.ZeroSurgery.exists_monic_of_isFiberBundle`
* `FurtherTheorems.ZeroSurgery.genus_eq_and_odd_levelRank`
-/

open GridConcordance FloerAnalysis FloerAnalysis.Grid Module LaurentPolynomial
open Metric (sphere)
open scoped Manifold ContDiff Polynomial

namespace FurtherTheorems.ZeroSurgery

/-- Modulo two the coefficients of the graded Euler characteristic are the ranks of the levels. -/
theorem intCast_coeff_eulerCharacteristic (C : GridConcordance.FilteredComplex) (a : ℤ) :
    ((C.eulerCharacteristic.coeff a : ℤ) : ZMod 2) = levelRank C a := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : Fintype C.Generator := Fintype.ofFinite _
  have hfin := finite_support_finrank_gradedPieceHomology C
  set r : ℤ × ℤ → ℕ := fun p =>
    finrank (ZMod 2) (GradedPieceHomology C.grading C.filtration C.d p.1 p.2) with hr'
  have hr : (Function.support r).Finite := by
    refine ((Set.finite_range C.level).biUnion fun s _ =>
      (hfin s).image fun e => (e, s)).subset fun p hp => Set.mem_biUnion
        (levelSupport_subset_range C ⟨p.1, ?_⟩) ⟨p.1, hp, rfl⟩
    exact Module.nontrivial_of_finrank_pos (R := ZMod 2) (Nat.pos_of_ne_zero hp)
  rw [← gradedEulerChar_pieceHomology_eq_eulerCharacteristic (d_mem_grading C)
    (FilteredHomotopyEquivalent.refl C.isComplex), gradedEulerChar,
    finsum_eq_sum_of_support_subset (s := hr.toFinset) _ fun p hp => hr.mem_toFinset.2 fun h =>
      hp (by rw [show finrank (ZMod 2) _ = 0 from h]; simp),
    AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Int.cast_sum, levelRank,
    finsum_eq_sum_of_support_subset (s := (hr.toFinset.filter fun p => p.2 = a).image Prod.fst) _
      fun e he => Finset.mem_coe.2 (Finset.mem_image.2 ⟨(e, a), Finset.mem_filter.2
        ⟨hr.mem_toFinset.2 he, rfl⟩, rfl⟩), Finset.sum_image fun p hp q hq h => Prod.ext h
          ((Finset.mem_filter.1 hp).2.trans (Finset.mem_filter.1 hq).2.symm), Nat.cast_sum,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs with h
  · rw [← h]
    rcases Int.units_eq_one_or p.1.negOnePow with h | h <;> simp [h, hr']
  · simp

/-- A symmetric Laurent polynomial that is, up to a unit, a monic polynomial of degree `2 * g` with
a unit as constant coefficient has a unit as coefficient at `g`. -/
theorem isUnit_coeff_of_associated {E : ℤ[T;T⁻¹]} (hE : invert E = E) {f : ℤ[X]} (hf : f.Monic)
    (h0 : IsUnit (f.coeff 0)) {g : ℕ} (hg : f.natDegree = 2 * g)
    (h : Associated E (Polynomial.toLaurent f)) : IsUnit (E.coeff g) := by
  obtain ⟨u, hu⟩ := h.symm
  have hs : ∀ k, E.coeff (-k) = E.coeff k := fun k => by rw [← invert_apply, hE]
  obtain ⟨m, ε, hε, hm⟩ : ∃ (m : ℤ) (ε : ℤ), IsUnit ε ∧ ∀ k, E.coeff k =
      ε * (Polynomial.toLaurent f).coeff (k - m) := by
    have h1 : ∀ n k : ℤ, (Polynomial.toLaurent f * T n).coeff k =
        (Polynomial.toLaurent f).coeff (k - n) := fun n k => by
      rw [← T_mul, T, show k = n + (k - n) by ring, AddMonoidAlgebra.coeff_single_mul_add, one_mul,
        add_sub_cancel_left]
    obtain ⟨n, h | h⟩ := int_isUnit_iff.1 u.isUnit
    · exact ⟨n, 1, isUnit_one, fun k => by rw [← hu, h, h1, one_mul]⟩
    · exact ⟨n, -1, isUnit_one.neg, fun k => by
        rw [← hu, h, mul_neg, AddMonoidAlgebra.coeff_neg, Finsupp.neg_apply, h1, neg_one_mul]⟩
  have hlow : ∀ k < m, E.coeff k = 0 := fun k hk => by
    rw [hm, coeff_toLaurent_of_neg f (by omega), mul_zero]
  have hhigh : ∀ k, m + 2 * g < k → E.coeff k = 0 := fun k hk => by
    obtain ⟨j, hj⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ k - m by omega)
    rw [hm, hj, coeff_toLaurent_natCast, Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      mul_zero]
  have hbot : E.coeff m ≠ 0 := by
    rw [hm, sub_self, ← Nat.cast_zero, coeff_toLaurent_natCast]
    exact (hε.mul h0).ne_zero
  have htop : IsUnit (E.coeff (m + 2 * g)) := by
    rw [hm, add_sub_cancel_left, show (2 * (g : ℤ)) = ((2 * g : ℕ) : ℤ) by simp,
      coeff_toLaurent_natCast, ← hg, hf.coeff_natDegree, mul_one]
    exact hε
  have h1 : m ≤ -(m + 2 * g) := not_lt.1 fun h =>
    htop.ne_zero ((hs _).symm.trans (hlow _ h))
  have h2 : -m ≤ m + 2 * g := not_lt.1 fun h => hbot ((hs _).symm.trans (hhigh _ h))
  rwa [show m + 2 * (g : ℤ) = g by omega] at htop

/-- **The Alexander polynomial of a surface bundle.**  An Alexander polynomial of a bundle over the
circle whose fibre is a closed surface of genus `g` is, up to a unit, monic of degree `2 * g` with a
unit as constant coefficient: the characteristic polynomial of the variable on the first homology of
the fibre. -/
theorem exists_monic_of_isFiberBundle {M F : Type*} [TopologicalSpace M] [TopologicalSpace F]
    {g : ℕ} (hF : Surface.IsOfType F g 0 0) {p : C(M, Circle)} (hp : Bundle.IsFiberBundle F p)
    {Δ : ℤ[T;T⁻¹]} (hΔ : Alexander.IsAlexanderPolynomial M Δ) :
    ∃ f : ℤ[X], f.Monic ∧ IsUnit (f.coeff 0) ∧ f.natDegree = 2 * g ∧
      Associated Δ (Polynomial.toLaurent f) := by
  obtain ⟨_, x, φ, hφ, hker, hΔ⟩ := hΔ
  obtain ⟨e⟩ := nonempty_addEquiv_abelianization_ker hF hp hφ hker
  let e' : Alexander.Module φ hφ ≃ₗ[ℤ] (Fin (2 * g) → ℤ) := AddEquiv.toIntLinearEquiv e
  have : Module.Finite ℤ (Alexander.Module φ hφ) := Module.Finite.equiv e'.symm
  have : Module.Free ℤ (Alexander.Module φ hφ) := Module.Free.of_equiv e'.symm
  have hcomp : mulT ℤ (Alexander.Module φ hφ) ∘ₗ
      Algebra.lsmul ℤ ℤ (Alexander.Module φ hφ) (T (-1) : ℤ[T;T⁻¹]) = LinearMap.id := by
    ext v
    change (T 1 : ℤ[T;T⁻¹]) • (T (-1) : ℤ[T;T⁻¹]) • v = v
    rw [smul_smul, ← T_add, add_neg_cancel, T_zero, one_smul]
  have hdet := congrArg LinearMap.det hcomp
  rw [LinearMap.det_comp, LinearMap.det_id, LinearMap.det_eq_sign_charpoly_coeff] at hdet
  refine ⟨(mulT ℤ (Alexander.Module φ hφ)).charpoly, LinearMap.charpoly_monic _,
    isUnit_of_mul_isUnit_right (IsUnit.of_mul_eq_one _ hdet), ?_,
    hΔ.associated (isOrder_toLaurent_charpoly_mulT ℤ _)⟩
  rw [LinearMap.charpoly_natDegree, e'.finrank_eq, finrank_fin_fun]

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}

/-- **The fibre of a fibred zero surgery.**  If the zero surgery on a knot is a bundle over the
circle, the genus of the fibre is the genus of the knot, and the top level of the hat knot complex
has odd rank. -/
theorem genus_eq_and_odd_levelRank (hz : T.IsZeroFramed)
    (hM : Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => 0)
      (fun _ => 1) oM) {F : Type*} [TopologicalSpace F] {g : ℕ} (hF : Surface.IsOfType F g 0 0)
    {p : C(M, Circle)} (hp : Bundle.IsFiberBundle F p) {H : GridConcordance.FilteredComplex}
    (hH : IsHatKnotComplex K H) :
    g = Knot.genus K ∧ Odd (levelRank H (Knot.genus K)) := by
  have hY : Manifold3.IsIntegralHomologySphere (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    have := EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
    ⟨by simp, inferInstance, inferInstance, inferInstance, inferInstance,
      Hurewicz.subsingleton_homology_one_of_simplyConnectedSpace ULift.moduleEquiv⟩
  obtain ⟨hΔ, hsymm, -⟩ := hH.isNormalizedAlexanderPolynomial
  have hΔM := (Checks.AlexanderZeroSurgery.isAlexanderPolynomial_iff hY hz hM _).2 hΔ
  obtain ⟨f, hf, h0, hg, hassoc⟩ := exists_monic_of_isFiberBundle hF hp hΔM
  have hodd : Odd (levelRank H g) := by
    rw [← Nat.not_even_iff_odd, ← ZMod.natCast_eq_zero_iff_even,
      ← intCast_coeff_eulerCharacteristic]
    rcases Int.isUnit_iff.1 (isUnit_coeff_of_associated hsymm hf h0 hg hassoc) with h | h <;>
      simp [h]
  have hle := genus_le_of_isFiberBundle hz
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hM) hF hp
  have hge := le_genus_of_mem_levelSupport hH (support_levelRank_subset H
    (show levelRank H g ≠ 0 from hodd.pos.ne'))
  obtain rfl : g = Knot.genus K := by omega
  exact ⟨rfl, hodd⟩

end FurtherTheorems.ZeroSurgery
