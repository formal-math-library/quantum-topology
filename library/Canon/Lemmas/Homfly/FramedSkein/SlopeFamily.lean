/-
The elements `P_x` as a family, and the comparison with the elliptic Hall algebra.
-/
import Canon.Homfly.MortonSamuelson
import Canon.Lemmas.EllipticHall.Straightening
import Canon.Lemmas.Homfly.FramedSkein.Cables.Slopes
import Canon.Lemmas.Homfly.FramedSkein.HomologyGrading
import Canon.Lemmas.Homfly.FramedSkein.SlopePowerSums
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CurveRecursion

/-!
# The family of the elements `P_x` and the elliptic Hall algebra

For a parameter of infinite order every non-zero vector has exactly one element `P_x`.  If this
family, zero at the origin, satisfies the bracket of all pairs and its ordered products are
independent, the skein algebra of the torus is the specialised elliptic Hall algebra.

## Main results

* `Homfly.TorusAlgebra.exists_slopeFamily`, `eq_slopeFamily`: existence and uniqueness.
* `Homfly.TorusAlgebra.map_mappingClassMap_of_forall`: for a generic parameter an isomorphism
  which sends every `P_x` to `w_x` commutes with `SL₂(ℤ)`.
* `Homfly.TorusAlgebra.exists_algEquiv_w`: such an isomorphism, from bracket and independence.
* `Homfly.TorusAlgebra.exists_algEquiv_equivariant`: its inverse commutes with `SL₂(ℤ)`.
-/

noncomputable section

namespace Homfly.TorusAlgebra

open Matrix EllipticHall

variable {K : Type*} [Field K] {v s : Kˣ}

/-- Only non-zero vectors have an element `P_x`. -/
theorem ne_zero_of_isSlopePowerSum {x : ℤ × ℤ} {P : TorusAlgebra v s}
    (h : IsSlopePowerSum v s x P) : x ≠ 0 := by
  rintro rfl
  obtain ⟨-, γ, k, hk, hx, -⟩ := h
  have h0 : γ 0 0 = 0 := by simpa [hk.ne'] using (congrArg Prod.fst hx).symm
  have h1 : γ 1 0 = 0 := by simpa [hk.ne'] using (congrArg Prod.snd hx).symm
  have hdet := γ.det_coe
  rw [Matrix.det_fin_two, h0, h1] at hdet
  norm_num at hdet

/-- A vector has at most one element `P_x`. -/
theorem eq_of_isSlopePowerSum {x : ℤ × ℤ} {P Q : TorusAlgebra v s}
    (hP : IsSlopePowerSum v s x P) (hQ : IsSlopePowerSum v s x Q) : P = Q := by
  obtain ⟨-, γ, k, hk, rfl, rfl⟩ := hP
  obtain ⟨-, γ', k', -, hx, rfl⟩ := hQ
  obtain ⟨hx₀, hx₁⟩ := Prod.mk.inj hx
  obtain ⟨rfl, h₀, h₁⟩ := eq_of_mul_col_eq hk hx₀.symm hx₁.symm
  rw [decorate_congr h₀ h₁]

/-- Every non-zero vector has an element `P_x`, for a generic parameter. -/
theorem exists_isSlopePowerSum_of_generic (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) {x : ℤ × ℤ}
    (hx : x ≠ 0) : ∃ P : TorusAlgebra v s, IsSlopePowerSum v s x P := by
  obtain ⟨a, b, hab, ha, hb⟩ := Int.exists_gcd_one (deg_pos hx)
  obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.2 hab
  refine ⟨_, fun j hj _ h => ?_, ⟨!![a, -w; b, u], ?_⟩, Int.gcd x.1 x.2, deg_pos hx, ?_, rfl⟩
  · exact hs (2 * j : ℕ) (by omega) (Units.ext (by
      rw [zpow_natCast]; simpa using h))
  · rw [Matrix.det_fin_two_of]; linear_combination huw
  · exact Prod.ext (ha.trans (mul_comm _ _)) (hb.trans (mul_comm _ _))

/-- The family of the elements `P_x`, zero at the origin, exists. -/
theorem exists_slopeFamily (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) :
    ∃ P : ℤ × ℤ → TorusAlgebra v s, P 0 = 0 ∧ ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x) := by
  classical
  choose f hf using fun (x : ℤ × ℤ) (hx : x ≠ 0) =>
    exists_isSlopePowerSum_of_generic (v := v) hs hx
  exact ⟨fun x => if hx : x = 0 then 0 else f x hx, dif_pos rfl,
    fun x hx => by simpa [hx] using hf x hx⟩

/-- **For a generic parameter an isomorphism sending every `P_x` to `w_x` commutes with
`SL₂(ℤ)`.** -/
theorem map_mappingClassMap_of_forall [CharZero K]
    (hs : ∀ j : ℕ, 0 < j → (s : K) ^ (2 * j) ≠ 1)
    {Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s}
    (h : ∀ (x : ℤ × ℤ) (hx : x ≠ 0) (P : TorusAlgebra v s), IsSlopePowerSum v s x P →
      Φ P = DiagonalAlgebra.w s ⟨x, hx⟩) (γ : SpecialLinearGroup (Fin 2) ℤ)
    (P : TorusAlgebra v s) :
    Φ (mappingClassMap _ _ _ γ P) = DiagonalAlgebra.slAction s γ (Φ P) := by
  obtain ⟨ψ, hψ, hψP⟩ := exists_algEquiv_mappingClassMap (v := v) (s := s) γ
  suffices hA : AlgHom.equalizer (Φ.toAlgHom.comp ψ.toAlgHom)
      ((DiagonalAlgebra.slAction s γ).toAlgHom.comp Φ.toAlgHom) = ⊤ by
    rw [← hψ]
    exact (hA.ge trivial : P ∈ AlgHom.equalizer _ _)
  refine eq_top_of_isSlopePowerSum_mem hs fun x P hP => ?_
  show Φ (ψ P) = DiagonalAlgebra.slAction s γ (Φ P)
  have hx := ne_zero_of_isSlopePowerSum hP
  rw [h x hx P hP, h _ (moveVec_ne_zero γ hx) _ (hψP x P hP), DiagonalAlgebra.w, DiagonalAlgebra.w,
    map_smul, show DiagonalAlgebra.slAction s γ (DiagonalAlgebra.u s ⟨x, hx⟩) =
      DiagonalAlgebra.u s (moveIndex γ ⟨x, hx⟩) from moveHom_gen _ (moveFree_diagonalTerm s) γ _]
  have hd : (moveVec γ x).1.gcd (moveVec γ x).2 = x.1.gcd x.2 := deg_moveVec γ x
  rw [hd]
  rfl

variable {P : ℤ × ℤ → TorusAlgebra v s}

/-- The family is the only one. -/
theorem eq_slopeFamily (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x)) {x : ℤ × ℤ}
    {Q : TorusAlgebra v s} (h : IsSlopePowerSum v s x Q) : Q = P x :=
  eq_of_isSlopePowerSum h (hP x (ne_zero_of_isSlopePowerSum h))

/-- The bracket of any two of the elements, from that of the family. -/
theorem commutator_of_slopeFamily (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x))
    (hbr : ∀ x y, SatisfiesBracket s P x y) (x y : ℤ × ℤ) {A B : TorusAlgebra v s}
    (hA : IsSlopePowerSum v s x A) (hB : IsSlopePowerSum v s y B) :
    (x + y = 0 → A * B = B * A) ∧
      ∀ S : TorusAlgebra v s, IsSlopePowerSum v s (x + y) S →
        A * B - B * A =
          (((s ^ (x.1 * y.2 - x.2 * y.1) : Kˣ) : K) -
            ((s ^ (-(x.1 * y.2 - x.2 * y.1)) : Kˣ) : K)) • S := by
  rw [eq_slopeFamily hP hA, eq_slopeFamily hP hB]
  refine ⟨fun h => ?_, fun S hS => ?_⟩
  · have hd : EllipticHall.det x y = 0 := by
      obtain rfl : y = -x := eq_neg_of_add_eq_zero_right h
      simp [EllipticHall.det]
      ring
    have h' := hbr x y
    rw [SatisfiesBracket, hd, qDiff_zero, zero_smul] at h'
    exact sub_eq_zero.1 h'
  · rw [eq_slopeFamily hP hS]
    exact hbr x y

/-- The two rescalings of a generator agree. -/
theorem wVec_eq_w (x : Index) : DiagonalAlgebra.wVec s x = DiagonalAlgebra.w s x := by
  rw [DiagonalAlgebra.wVec, dif_neg x.2, DiagonalAlgebra.w, qDiff, neg_neg, deg,
    ← zpow_natCast, ← zpow_natCast, _root_.inv_zpow', Units.val_zpow_eq_zpow_val,
    Units.val_zpow_eq_zpow_val]

variable [CharZero K] (hs : ∀ n : ℤ, n ≠ 0 → (s ^ n : Kˣ) ≠ 1) (h0 : P 0 = 0)
  (hP : ∀ x, x ≠ 0 → IsSlopePowerSum v s x (P x)) (hbr : ∀ x y, SatisfiesBracket s P x y)
  (r : ℤ × ℤ → ℤ × ℤ → Prop) [DecidableRel r] [Std.Total r] [IsTrans (ℤ × ℤ) r]
  (hind : LinearIndependent K fun l : {l : List (ℤ × ℤ) // l.Pairwise r ∧ (0 : ℤ × ℤ) ∉ l} =>
    (l.1.map P).prod)

include hs hP in
/-- The family generates. -/
theorem adjoin_range_slopeFamily : Algebra.adjoin K (Set.range P) = ⊤ :=
  eq_top_of_isSlopePowerSum_mem
    (fun k hk h => hs (2 * k : ℕ) (by omega) (Units.ext (by
      rw [zpow_natCast]; simpa using h)))
    fun x Q hQ => eq_slopeFamily hP hQ ▸ Algebra.subset_adjoin ⟨x, rfl⟩

include hs h0 hP hbr hind in
/-- **The isomorphism sending every `P_x` to `w_x`**, from the bracket and independence. -/
theorem exists_algEquiv_w :
    ∃ Φ : TorusAlgebra v s ≃ₐ[K] DiagonalAlgebra s, ∀ (x : ℤ × ℤ) (hx : x ≠ 0)
      (Q : TorusAlgebra v s), IsSlopePowerSum v s x Q → Φ Q = DiagonalAlgebra.w s ⟨x, hx⟩ := by
  obtain ⟨e, he⟩ := DiagonalAlgebra.exists_algEquiv s hs P h0 hbr
    (adjoin_range_slopeFamily hs hP) r hind
  refine ⟨e.symm, fun x hx Q hQ => ?_⟩
  rw [eq_slopeFamily hP hQ, ← he x, AlgEquiv.symm_apply_apply]
  exact wVec_eq_w ⟨x, hx⟩

include hs h0 hP hbr hind in
/-- **The inverse of the isomorphism commutes with `SL₂(ℤ)`.** -/
theorem exists_algEquiv_equivariant :
    ∃ Φ : DiagonalAlgebra s ≃ₐ[K] TorusAlgebra v s,
      (∀ (x : ℤ × ℤ) (hx : x ≠ 0), ∃ c : K, c ≠ 0 ∧ ∀ Q : TorusAlgebra v s,
        IsSlopePowerSum v s x Q → Φ (DiagonalAlgebra.u s ⟨x, hx⟩) = c • Q) ∧
      ∀ (γ : SpecialLinearGroup (Fin 2) ℤ) (e : DiagonalAlgebra s),
        Φ (DiagonalAlgebra.slAction s γ e) = mappingClassMap _ _ _ γ (Φ e) := by
  obtain ⟨e, he⟩ := DiagonalAlgebra.exists_algEquiv s hs P h0 hbr
    (adjoin_range_slopeFamily hs hP) r hind
  have hu : ∀ (x : ℤ × ℤ) (hx : x ≠ 0),
      e (DiagonalAlgebra.u s ⟨x, hx⟩) = (qDiff s (-(deg x : ℤ)))⁻¹ • P x := fun x hx => by
    have hc : qDiff s (-(deg x : ℤ)) ≠ 0 :=
      qDiff_ne_zero s hs (by have := deg_pos hx; omega)
    rw [← he x, DiagonalAlgebra.wVec, dif_neg hx, map_smul, inv_smul_smul₀ hc]
  refine ⟨e, fun x hx => ⟨_, inv_ne_zero (qDiff_ne_zero s hs (by
    have := deg_pos hx; omega : (-(deg x : ℤ)) ≠ 0)), fun Q hQ => by
      rw [hu, eq_slopeFamily hP hQ]⟩, fun γ => ?_⟩
  obtain ⟨ψ, hψ, hψP⟩ := exists_algEquiv_mappingClassMap (v := v) (s := s) γ
  suffices h : (e.toAlgHom.comp (DiagonalAlgebra.slAction s γ).toAlgHom) =
      ψ.toAlgHom.comp e.toAlgHom from fun y => (DFunLike.congr_fun h y).trans (hψ _)
  refine RingQuot.ringQuot_ext' K _ _ (FreeAlgebra.hom_ext (funext fun x => ?_))
  show e (DiagonalAlgebra.slAction s γ (DiagonalAlgebra.u s x)) = ψ (e (DiagonalAlgebra.u s x))
  have hmove : DiagonalAlgebra.slAction s γ (DiagonalAlgebra.u s x) =
      DiagonalAlgebra.u s (moveIndex γ x) :=
    moveHom_gen _ (moveFree_diagonalTerm s) γ x
  rw [hmove, show moveIndex γ x = ⟨moveVec γ x, moveVec_ne_zero γ x.2⟩ from rfl, hu, deg_moveVec,
    show x = ⟨(x : ℤ × ℤ), x.2⟩ from rfl, hu, map_smul]
  exact congrArg _ (eq_slopeFamily hP (hψP _ _ (hP _ x.2))).symm

end Homfly.TorusAlgebra
