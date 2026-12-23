/-
Dualizable sectors of functions have bounded fibres.
-/
import Canon.Lemmas.FurtherNotions.ConformalNets.PointDualizable
import Canon.Lemmas.VonNeumann.AdjunctionExpectation
import Canon.Lemmas.VonNeumann.HyperfiniteUnique.Expectation

/-!
# The fibres of a dualizable sector of functions

An adjunction of bimodules gives expectations of the commutants of the two actions onto the algebras
of the other one, with the inequality of Pimsner and Popa. For functions acting on `ℓ²(W)` this
inequality, applied to the matrix units between points with the same character, bounds their number.
So the sectors of functions with bounded fibres are the only dualizable ones.

## Main results

* `FurtherNotions.ConformalNets.exists_card_le`: the bound for bimodules.
* `FurtherNotions.ConformalNets.isDualizable_pointSector_iff`: dualizable sectors of functions.
-/

open VonNeumannAlgebra VonNeumannAlgebra.EllTwo GroupVonNeumann ConformalNet CategoryTheory
open ConformalNet.BiInterval (standard isUpper_standard isLower_standard_reverse)
open scoped InnerProductSpace

noncomputable section

namespace FurtherNotions.ConformalNets

attribute [local instance] instElementsAddCommMonoid instElementsModule instElementsMul
  instElementsOne instElementsStar

/-- The inequality of Pimsner and Popa for an expectation onto an algebra that is diagonal on some
basis vectors bounds the number of these vectors, when the larger algebra has all their matrix
units. -/
theorem card_le_of_isExpectation {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [CompleteSpace V] {P Q : VonNeumannAlgebra V} {E : (V →L[ℂ] V) → V →L[ℂ] V} {C : ℝ}
    (hE : Subfactor.IsExpectation Q P E) (h0 : 0 < C)
    (hC : ∀ (n : ℕ) (a : Fin n → V →L[ℂ] V), (∀ i, a i ∈ P) → ∀ v : Fin n → V,
      ‖∑ i, a i (v i)‖ ^ 2 ≤ C * (∑ i, ∑ j, ⟪v i, E (star (a i) * a j) (v j)⟫_ℂ).re)
    {n : ℕ} {e : Fin n → V} (he : Orthonormal ℂ e)
    (hP : ∀ i j, InnerProductSpace.rankOne ℂ (e i) (e j) ∈ P)
    (hQ : ∀ z ∈ Q, ∀ i, Commute z (InnerProductSpace.rankOne ℂ (e i) (e i))) : (n : ℝ) ≤ C := by
  rcases n with _ | n
  · simpa using h0.le
  let r : Fin (n + 1) → Fin (n + 1) → V →L[ℂ] V := fun i j =>
    InnerProductSpace.rankOne ℂ (e i) (e j)
  have hr : ∀ i j, star (r 0 i) * r 0 j = r i j := fun i j => ContinuousLinearMap.ext fun v => by
    rw [ContinuousLinearMap.star_eq_adjoint, InnerProductSpace.adjoint_rankOne]
    show r i 0 (r 0 j v) = r i j v
    simp only [r, InnerProductSpace.rankOne_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, he.1 0]
    simp
  have h1 := hC (n + 1) (r 0) (hP 0) e
  have h2 : ∑ i, r 0 i (e i) = ((n + 1 : ℕ) : ℂ) • e 0 := by
    rw [Nat.cast_smul_eq_nsmul]
    simp [r, he.1]
  have h3 : ∀ i j, i ≠ j → ⟪e i, E (r i j) (e j)⟫_ℂ = 0 := fun i j hij => by
    have h := congrArg (fun T : V →L[ℂ] V => ⟪e i, T (e j)⟫_ℂ) (hQ _ (hE.2.1 _ (hP i j)) j).eq
    change ⟪e i, E (r i j) (r j j (e j))⟫_ℂ = ⟪e i, r j j (E (r i j) (e j))⟫_ℂ at h
    simpa [r, he.1, he.2 hij, inner_smul_right] using h
  have h4 : ∀ i, (⟪e i, E (r i i) (e i)⟫_ℂ).re ≤ 1 := fun i => by
    refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
    rw [he.1, one_mul]
    refine ((E (r i i)).le_opNorm _).trans ?_
    rw [he.1, mul_one]
    refine (hE.norm_map_le (hP i i)).trans ?_
    simp [he.1]
  simp only [hr] at h1
  rw [h2, Finset.sum_congr rfl fun i _ => Finset.sum_eq_single i (fun j _ hj => h3 i j hj.symm)
    fun h => (h (Finset.mem_univ i)).elim, norm_smul, he.1, mul_one, Complex.norm_natCast,
    Complex.re_sum, sq] at h1
  refine le_of_mul_le_mul_right (h1.trans (mul_le_mul_of_nonneg_left
    ((Finset.sum_le_sum fun i _ => h4 i).trans_eq ?_) h0.le)) (by positivity)
  simp

section Bimodules

variable {M N : VonNeumannAlgCat.{0}} {W : Type} {X : Bimodule M.alg N.alg}
  (c : BimoduleCoordinates X W)

/-- The vector of a point. -/
def basisVector (w : W) : X.space := c.unitary.symm (delta w)

/-- The vectors of the points are orthonormal. -/
theorem orthonormal_basisVector : Orthonormal ℂ (basisVector c) :=
  orthonormal_delta.comp_linearIsometryEquiv c.unitary.symm

/-- The coordinates of a vector. -/
theorem inner_basisVector (w : W) (v : X.space) : ⟪basisVector c w, v⟫_ℂ = c.unitary v w := by
  rw [← inner_delta_left, ← c.unitary.inner_map_map, basisVector,
    LinearIsometryEquiv.apply_symm_apply]

/-- Matrix units between points with the same character commute with the right action. -/
theorem rankOne_mem_rightCommutant {w u : W} (h : c.right w = c.right u) :
    InnerProductSpace.rankOne ℂ (basisVector c w) (basisVector c u) ∈ X.rightCommutant :=
  Bimodule.mem_rightCommutant.2 fun y => ContinuousLinearMap.ext fun v => c.unitary.injective <| by
    show c.unitary (⟪basisVector c u, (X.right y).unop v⟫_ℂ • basisVector c w) =
      c.unitary ((X.right y).unop (⟪basisVector c u, v⟫_ℂ • basisVector c w))
    rw [inner_basisVector, inner_basisVector, c.right_apply, c.right_apply, multiply_apply,
      map_smul, map_smul, map_smul, basisVector, LinearIsometryEquiv.apply_symm_apply,
      multiply_delta, h, smul_smul, mul_comm]

/-- Matrix units between points with the same character commute with the left action. -/
theorem rankOne_mem_leftCommutant {w u : W} (h : c.left w = c.left u) :
    InnerProductSpace.rankOne ℂ (basisVector c w) (basisVector c u) ∈ X.leftCommutant :=
  Bimodule.mem_leftCommutant.2 fun y => ContinuousLinearMap.ext fun v => c.unitary.injective <| by
    show c.unitary (⟪basisVector c u, X.left y v⟫_ℂ • basisVector c w) =
      c.unitary (X.left y (⟪basisVector c u, v⟫_ℂ • basisVector c w))
    rw [inner_basisVector, inner_basisVector, c.left_apply, c.left_apply, multiply_apply, map_smul,
      map_smul, map_smul, basisVector, LinearIsometryEquiv.apply_symm_apply, multiply_delta, h,
      smul_smul, mul_comm]

/-- **A dualizable bimodule has boundedly many points with the same character.** -/
theorem exists_card_le {S : StandardForm M.alg} {T : StandardForm N.alg} {Y : Bimodule N.alg M.alg}
    (a : Bimodule.Adjunction S T X Y) :
    ∃ n : ℕ, (∀ s : Finset W, (∀ w ∈ s, ∀ u ∈ s, c.left w = c.left u) → s.card ≤ n) ∧
      ∀ s : Finset W, (∀ w ∈ s, ∀ u ∈ s, c.right w = c.right u) → s.card ≤ n := by
  obtain ⟨E, C, hE, -, -, h0, hC⟩ := a.triangle.exists_expectation_leftImage
  obtain ⟨E', C', hE', -, -, h0', hC'⟩ := a.triangle.exists_expectation_rightImage
  have he : ∀ s : Finset W, Orthonormal ℂ fun i => basisVector c (s.equivFin.symm i) := fun s =>
    (orthonormal_basisVector c).comp _ (Subtype.val_injective.comp s.equivFin.symm.injective)
  refine ⟨⌈max C C'⌉₊, fun s hs => Nat.cast_le.1 ((card_le_of_isExpectation hE' h0' hC' (he s)
    (fun i j => rankOne_mem_leftCommutant c (hs _ (s.equivFin.symm i).2 _ (s.equivFin.symm j).2))
    fun z hz i => (mem_commutant_iff.1 hz _ (rankOne_mem_rightCommutant c rfl)).symm).trans
      ((le_max_right C C').trans (Nat.le_ceil _))), fun s hs => Nat.cast_le.1
    ((card_le_of_isExpectation hE h0 hC (he s)
    (fun i j => rankOne_mem_rightCommutant c (hs _ (s.equivFin.symm i).2 _ (s.equivFin.symm j).2))
    fun z hz i => ?_).trans ((le_max_left C C').trans (Nat.le_ceil _)))⟩
  obtain ⟨x, rfl⟩ := IsNormalMap.mem_range.1 hz
  exact (Bimodule.mem_leftCommutant.1 (rankOne_mem_leftCommutant c rfl) x).symm

end Bimodules

section Sectors

variable {A B : Net} {D E : BicolouredNet A B} {S T W : Type} {s : S → DefectPoint D}
  (hs : IsPointDefect s) {t : T → DefectPoint E} (ht : IsPointDefect t) {j : W → S} {k : W → T}

/-- A set is bounded when its finite subsets are. -/
theorem encard_le_of_card_le {V : Type} {A : Set V} {n : ℕ}
    (h : ∀ s : Finset V, ↑s ⊆ A → s.card ≤ n) : A.encard ≤ n := by
  by_contra hA
  obtain ⟨B, hB, hn⟩ := Set.exists_subset_encard_eq (Order.add_one_le_of_lt (not_le.1 hA))
  have hf : B.Finite := Set.finite_of_encard_eq_coe (k := n + 1) (by exact_mod_cast hn)
  have h1 := h hf.toFinset (by simpa using hB)
  rw [hf.encard_eq_coe_toFinset_card] at hn
  have h2 : hf.toFinset.card = n + 1 := by exact_mod_cast hn
  omega

include hs ht in
/-- **A sector of functions is dualizable exactly when its fibres are bounded.** -/
theorem isDualizable_pointSector_iff (hw : ∀ w, (s (j w)).white = (t (k w)).white)
    (hb : ∀ w, (s (j w)).black = (t (k w)).black) :
    (pointSector (fun w => s (j w)) (fun w => t (k w)) hw hb).IsDualizable ↔
      ∃ n : ℕ, (∀ x, (j ⁻¹' {x}).encard ≤ n) ∧ ∀ x, (k ⁻¹' {x}).encard ≤ n := by
  refine ⟨fun ⟨K, S, T, ⟨a⟩⟩ => ?_, fun ⟨n, hj, hk⟩ => isDualizable_pointSector hs ht hw hb hj hk⟩
  obtain ⟨n, hl, hr⟩ := exists_card_le (pointCoordinates _ _ hw hb) a
  exact ⟨n, fun x => encard_le_of_card_le fun u hu => hl u fun w hw v hv =>
    congrArg (fun y => (s y).character standard) ((hu hw).trans (hu hv).symm), fun x =>
    encard_le_of_card_le fun u hu => hr u fun w hw v hv =>
      congrArg (fun y => (t y).character standard) ((hu hw).trans (hu hv).symm)⟩

end Sectors

end FurtherNotions.ConformalNets
