/-
Surgeries on knots whose exterior is made of the pieces of a tree, and L-spaces.
-/
import Canon.Lemmas.Knot.Longitude
import Canon.Lemmas.LinkPoly.SymmetrizedAlexanderKnot
import Canon.Lemmas.Manifold3.OrientedSurgeryClosed
import Canon.Lemmas.Manifold3.SurgeryGroupLink
import Canon.Lemmas.Manifold3.SurgeryRationalHomologySphere
import Canon.Lemmas.Manifold3.TorusKnotSurgery.Bridge
import Canon.Lemmas.FurtherProofs.GraphManifold.CableExterior
import Canon.Lemmas.FurtherProofs.GraphManifold.LSpaceInvariance
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.CableDegree
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.KnotFillings
import Canon.Lemmas.FurtherProofs.GraphManifold.Proofs.NegativeSurgery

/-!
# L-space surgeries on knots whose exterior is a graph manifold

If some surgery on a knot with positive integral slope is an L-space, the degree of the Alexander
polynomial tells which of the other surgeries are.  For a knot whose exterior is made of the pieces
of a tree this is a statement about closed trees.

## Main results

* `GraphManifold.Code.IsKnotExterior.exists_surgery`: the surgery of a closed tree.
* `GraphManifold.Code.IsKnotExterior.exists_isRay`: the surgeries from the curves of the exterior.
* `GraphManifold.Code.IsKnotExterior.noLSpace_iff`: the closed trees that are no L-spaces.
-/

open HeegaardFloer
open scoped Manifold ContDiff LaurentPolynomial
open Metric (sphere)

namespace FurtherProofs.GraphManifold

/-- If the spaces of one closed tree are those of another one, both are L-spaces or none is. -/
theorem ClosedCode.noLSpace_congr {c c' : ClosedCode}
    (h : ∀ (Y : Type) [TopologicalSpace Y], c.Realises Y → c'.Realises Y) :
    c.NoLSpace ↔ c'.NoLSpace := by
  refine ⟨fun hN Y _ _ hY => ?_, fun hN Y _ _ hY => hN Y (h Y hY)⟩
  obtain ⟨Z, _, hZ⟩ := c.exists_realises
  obtain ⟨e⟩ := (h Z hZ).nonempty_homeomorph hY
  exact hN Y (hZ.congr e)

/-- The first column of a gluing may be any pair of coprime integers. -/
theorem Gluing.exists_of_isCoprime {a b : ℤ} (h : IsCoprime a b) :
    ∃ A : Gluing, A.1 0 0 = a ∧ A.1 1 0 = b := by
  obtain ⟨u, v, h⟩ := h
  refine ⟨⟨!![a, v; b, -u], ?_⟩, rfl, rfl⟩
  rw [Matrix.det_fin_two_of]
  linear_combination -h

variable {K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {c : Code}
  {D : Matrix (Fin 2) (Fin 2) ℤ}

/-- The numbers that a meridian winds along the knot and around it are coprime. -/
theorem Code.IsKnotExterior.isCoprime (h : c.IsKnotExterior D K) {a b : ℤ} {B : Gluing}
    (hB : D.mulVec (B.1.col 0) = ![b, a]) : IsCoprime a b := by
  have h1 : (D * B.1).det = -1 := by rw [Matrix.det_mul, h.1, B.2, one_mul]
  have h2 : (D * B.1) 0 0 = b := congrFun hB 0
  have h3 : (D * B.1) 1 0 = a := congrFun hB 1
  rw [Matrix.det_fin_two, h2, h3] at h1
  exact ⟨(D * B.1) 0 1, -(D * B.1) 1 1, by linear_combination -h1⟩

/-- The space of a tree with a solid torus is a surgery on the knot whose exterior is made of the
pieces of the tree. -/
theorem Code.IsKnotExterior.exists_surgery (h : c.IsKnotExterior D K) {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {a b : ℤ}
    {B : Gluing} (hB : D.mulVec (B.1.col 0) = ![b, a]) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y)
      (_ : IsManifold (𝓡 3) ∞ Y) (_ : T2Space Y) (o : Manifold.Orientation (𝓡 3) Y),
      Manifold3.IsOrientedDehnSurgery (Manifold.sphereOrientation 3) T (fun _ => a) (fun _ => b) o ∧
        ((⟨c, B, .solid⟩ : ClosedCode).NoLSpace ↔ ¬ IsLSpace Y) := by
  obtain ⟨Y, _, _, _, o, hY⟩ := Manifold3.exists_isOrientedDehnSurgery_sphere T hT'
    (p := fun _ => a) (q := fun _ => b) fun _ => h.isCoprime hB
  have := hY.1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hY.pathConnectedSpace
  exact ⟨Y, _, _, _, hY.1, o, hY, (h.realises hT hT'
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hY) hB).noLSpace_iff⟩

/-- **The surgeries on a knot from the curves of its exterior.** -/
theorem Code.IsKnotExterior.exists_isRay (h : c.IsKnotExterior D K) {T : Knot.Tube K}
    (hT : T.IsZeroFramed) (hT' : T.PreservesOrientation (Manifold.sphereOrientation 3)) {R : ℤ → ℕ}
    (hR : IsSurgeryRank T R) : ∃ M : SignedCurves, ∀ {a b : ℤ} {B : Gluing},
      D.mulVec (B.1.col 0) = ![b, a] → ∃ W : SignedCurves, W.IsRay ![-a, b] ∧
        ((M.cross W).natAbs : ℤ) = |a| ∧ (b = 1 → a ≠ 0 → R a = M.intersection W) ∧
          (a ≠ 0 → ((⟨c, B, .solid⟩ : ClosedCode).NoLSpace ↔ (M.intersection W : ℤ) ≠ |a|)) := by
  obtain ⟨M, hM⟩ := c.exists_curves h.1
  refine ⟨M, fun {a b B} hB => ?_⟩
  obtain ⟨W, hW, hW'⟩ := hM hB
  obtain ⟨Y, _, _, _, _, o, hY, hN⟩ := h.exists_surgery hT hT' hB
  have := hY.1
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have := hY.pathConnectedSpace
  obtain ⟨⟨V, _, _, hV, hfin⟩, hcard⟩ := hW' (h.realises hT hT'
    (Manifold3.TorusKnotSurgery.isDehnSurgery_of_isOrientedDehnSurgery hY) hB)
  have hone : Manifold3.firstHomologyOrder Y = a.natAbs := by
    rw [hY.firstHomologyOrder_eq_natAbs_det, Matrix.det_fin_one,
      Manifold3.surgeryRelationMatrix_apply, if_pos rfl, Knot.Link.linkingMatrix_apply_self,
      T.isZeroFramed_iff_corePair.1 hT 0, mul_zero, add_zero]
  refine ⟨W, hW, ?_, ?_, fun ha => ?_⟩
  · obtain ⟨y⟩ := (inferInstance : Nonempty Y)
    rw [← hcard y, ← firstHomologyOrder_eq_card Y y, hone, Int.natCast_natAbs]
  · rintro rfl ha
    obtain ⟨-, -, _, -, _, -⟩ := hY.isRationalHomologySphere hT ha
    rw [← hfin]
    exact (hR a Y o hY).unique (isHatRank_finrank o hV)
  · obtain ⟨-, -, _, -, _, -⟩ := hY.isRationalHomologySphere hT ha
    rw [hN, IsLSpace, hone, ← hfin, ← Int.natCast_natAbs, Ne, Nat.cast_inj]
    refine not_congr ⟨fun ⟨_, V', _, _, hV', h⟩ => ?_,
      fun h => ⟨Int.natAbs_pos.2 ha, V, _, _, hV, h⟩⟩
    exact ((isHatRank_finrank o hV).unique (isHatRank_finrank o hV')).trans h

/-- **L-space surgeries in terms of closed trees.**  Let the surgery with the integral slope `n ≥ 1`
be an L-space and let `g` be the degree of the Alexander polynomial of the knot.  Then the surgery
with the slope `a / b > 0` is no L-space exactly when `a / b < 2 g - 1`. -/
theorem Code.IsKnotExterior.noLSpace_iff (h : c.IsKnotExterior D K) {n : ℤ} (hn : 1 ≤ n)
    {N : Gluing} (hN : D.mulVec (N.1.col 0) = ![1, n])
    (hL : ¬ (⟨c, N, .solid⟩ : ClosedCode).NoLSpace) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) {g : ℤ}
    (hg : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) {B : Gluing}
    (hB : D.mulVec (B.1.col 0) = ![b, a]) :
    (⟨c, B, .solid⟩ : ClosedCode).NoLSpace ↔ a < (2 * g - 1) * b := by
  obtain ⟨T, hT, hT', -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  obtain ⟨R, hR, hstep⟩ := exists_isSurgeryRank hT'
  obtain ⟨M, hM⟩ := h.exists_isRay hT hT' hR
  have hcol : ∀ a b : ℤ, IsCoprime a b → ∃ B : Gluing, D.mulVec (B.1.col 0) = ![b, a] :=
    fun a b hab => by
    obtain ⟨A, h0, h1⟩ := Gluing.exists_of_isCoprime hab.symm
    refine ⟨⟨D.adjugate * A.1, by simp [Matrix.det_mul, Matrix.det_adjugate, h.1, A.2]⟩, ?_⟩
    have e : D.mulVec ((D.adjugate * A.1).col 0) = (D * (D.adjugate * A.1)).col 0 := rfl
    rw [e, ← Matrix.mul_assoc, Matrix.mul_adjugate, h.1, one_smul, one_mul, ← h0, ← h1]
    ext i
    fin_cases i <;> rfl
  have hn1 : ∀ m ≥ n, (R m : ℤ) ≤ m := fun m hm => by
    induction m, hm using Int.leInduction with
    | base =>
      obtain ⟨W, -, -, h1, h2⟩ := hM hN
      rw [h1 rfl (by omega), not_ne_iff.1 ((h2 (by omega)).not.1 hL), abs_of_pos (by omega)]
    | succ m hm ih =>
      have := (hstep m).1
      omega
  obtain ⟨r, hr⟩ := SignedCurves.exists_height (M := M) (fun a b hab => by
    obtain ⟨B, hB⟩ := hcol a b hab
    obtain ⟨W, h1, h2, -⟩ := hM hB
    exact ⟨W, h1, h2⟩) (n := n) (by omega) fun m hm => by
      obtain ⟨B, hB⟩ := hcol m 1 isCoprime_one_right
      obtain ⟨W, h1, -, h2, -⟩ := hM hB
      exact ⟨W, h1, h2 rfl (by omega) ▸ hn1 m hm⟩
  have hrg : (r : ℤ) = max (2 * g - 1) 0 := by
    obtain ⟨N₀, hN₀⟩ := hR.exists_forall_neg hT hT' (fun n => (hstep n).1) (hn1 n le_rfl) hΔ hg
    obtain ⟨q, hq, hq1, hq2⟩ : ∃ q ≥ N₀, (r : ℤ) ≤ q ∧ 0 < q :=
      ⟨max N₀ (r + 1), le_max_left _ _, by omega, by omega⟩
    obtain ⟨B₁, hB₁⟩ := hcol (-q) 1 isCoprime_one_right
    obtain ⟨W, h1, h2, h3, -⟩ := hM hB₁
    obtain ⟨h4, h5⟩ := (hr (-q) 1 W isCoprime_one_right h1 h2).2 (by omega) rfl
    rw [neg_neg, ← h3 rfl (by omega), hN₀ q hq] at h4 h5
    have h6 := h5 hq1
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · have := h4 h0
      omega
    obtain ⟨B₂, hB₂⟩ := hcol r 1 isCoprime_one_right
    obtain ⟨W, h1, h2, h3, -⟩ := hM hB₂
    have hdown : ∀ k : ℕ, (R (r - k) : ℤ) ≤ r + k := fun k => by
      induction k with
      | zero =>
        rw [Nat.cast_zero, sub_zero, add_zero, h3 rfl (by omega)]
        exact (((hr r 1 W isCoprime_one_right h1 h2).1 (by omega) one_pos).2 (by omega)).le
      | succ k ih =>
        have := (hstep (r - (k + 1 : ℕ))).2
        rw [show (r : ℤ) - (k + 1 : ℕ) + 1 = r - k by push_cast; ring] at this
        push_cast at this ⊢
        omega
    have h7 := hdown (r + q).toNat
    rw [Int.toNat_of_nonneg (by omega), sub_add_cancel_left, hN₀ q hq] at h7
    omega
  obtain ⟨W, h1, h2, -, h3⟩ := hM hB
  rw [h3 ha.ne', abs_of_pos ha, Ne, (hr a b W (h.isCoprime hB) h1 h2).1 ha hb, not_le, hrg]
  rcases le_total (2 * g - 1) 0 with h | h
  · rw [max_eq_right h, zero_mul]
    exact iff_of_false (by omega) (by nlinarith)
  · rw [max_eq_left h]

/-- The degree of the Alexander polynomial of the unknot. -/
theorem isGreatest_coeff_one : IsGreatest {j : ℤ | (1 : ℤ[T;T⁻¹]).coeff j ≠ 0} 0 := by
  have h (j : ℤ) : (1 : ℤ[T;T⁻¹]).coeff j = if 0 = j then 1 else 0 := by
    rw [← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply]
  refine ⟨by simp [h], fun j hj => ?_⟩
  by_contra h0
  refine hj ?_
  rw [h, if_neg (by omega)]

/-- **Cables** of a knot whose exterior is made of the pieces of a tree, with the degree of their
Alexander polynomial. -/
theorem Code.IsKnotExterior.exists_cable (h : c.IsKnotExterior D K) {Δ : ℤ[T;T⁻¹]}
    (hΔ : Alexander.IsNormalizedAlexanderPolynomial K.complement Δ) {g : ℤ}
    (hg : IsGreatest {j : ℤ | Δ.coeff j ≠ 0} g) {p q : ℕ} (hp : p ≠ 0) (hq : q ≠ 0) {u v : ℤ}
    (huv : q * v - p * u = 1) {A G : Gluing} (hA : A.1 0 0 = -q) (hA' : A.1 1 0 = -u)
    (hG : !![u, (q : ℤ); v, p] * G.1 = D) {g' : ℤ}
    (hg' : 2 * g' = 2 * q * g + (p - 1) * (q - 1)) :
    ∃ (C : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1) (Δ' : ℤ[T;T⁻¹]),
      (Code.node A .solid G c).IsKnotExterior !![0, 1; -1, (p * q : ℤ)] C ∧
        Alexander.IsNormalizedAlexanderPolynomial C.complement Δ' ∧
          IsGreatest {j : ℤ | Δ'.coeff j ≠ 0} g' := by
  obtain ⟨T, hT, hT', -⟩ :=
    Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ (Set.subset_univ _)
  have hpq : IsCoprime (p : ℤ) q := ⟨-u, v, by linear_combination huv⟩
  have hC : T.IsTorusCurve p q (T.torusKnot 0 p q 1 one_ne_zero hpq) := fun t => by
    rw [Knot.Tube.torusKnot_apply, one_mul]
  obtain ⟨Δ', hΔ', -⟩ := Alexander.existsUnique_isNormalizedAlexanderPolynomial_complement
    (T.torusKnot 0 p q 1 one_ne_zero hpq)
  exact ⟨_, Δ', h.cable ⟨T, hT, hT', _, hC, .refl _⟩ huv hA hA' hG, hΔ',
    isGreatest_coeff_of_isTorusCurve hT hp hq (Nat.isCoprime_iff_coprime.1 hpq) hC hΔ hΔ' hg hg'⟩

end FurtherProofs.GraphManifold
