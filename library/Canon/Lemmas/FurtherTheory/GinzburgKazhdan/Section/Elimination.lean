/-
Elimination of homogeneous components by exponentials of elements of negative degree.
-/
import Canon.Lemmas.ClassicalLanglands.NilpotentCone.CartanConjugate
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.Grading
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Section.PolynomialMap
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.LinearAlgebra.Eigenspace.Zero

/-!
# Elimination by exponentials

Let a Lie algebra be graded by the bracket with an element and let a group act on it by
automorphisms that contain the exponentials of the homogeneous elements of degree not zero.  Given
a homogeneous element `a` and a linear way to write each component of lower degree as a bracket
with `a` up to a subspace `C`, exponentials of elements of negative degree carry every
`a + v`, `v` of lower degree, into `a + C`, and the result is polynomial in `v`.

## Main definitions

* `FurtherTheory.KostantSection.expAd y`: the exponential of a nilpotent bracket.

## Main results

* `FurtherTheory.KostantSection.exists_elimination`: the elimination.
-/

noncomputable section

open HopfAlgebra Module

namespace FurtherTheory.KostantSection

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k L : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L] [FiniteDimensional k L]

/-- The exponential of the bracket with an element, when that is nilpotent. -/
def expAd (y : L) : L →ₗ[k] L :=
  ∑ n ∈ Finset.range (finrank k L), (n.factorial : k)⁻¹ • LieAlgebra.ad k L y ^ n

omit [CharZero k] [FiniteDimensional k L] in
/-- The values of the exponential. -/
theorem expAd_apply (y x : L) : expAd (k := k) y x =
    ∑ n ∈ Finset.range (finrank k L), (n.factorial : k)⁻¹ • (LieAlgebra.ad k L y ^ n) x := by
  simp [expAd, LinearMap.sum_apply]

omit [CharZero k] in
/-- A nilpotent bracket vanishes at the power of the dimension. -/
theorem ad_pow_finrank_eq_zero {y : L} (hy : IsNilpotent (LieAlgebra.ad k L y)) :
    LieAlgebra.ad k L y ^ finrank k L = 0 := by
  have h := LinearMap.aeval_self_charpoly (LieAlgebra.ad k L y)
  rwa [hy.charpoly_eq_X_pow_finrank, map_pow, Polynomial.aeval_X] at h

omit [CharZero k] in
/-- The exponential may be summed further. -/
theorem expAd_eq_sum {y : L} {N : ℕ} (hN : LieAlgebra.ad k L y ^ N = 0) :
    expAd (k := k) y = ∑ n ∈ Finset.range N, (n.factorial : k)⁻¹ • LieAlgebra.ad k L y ^ n := by
  have h : ∀ M M' : ℕ, LieAlgebra.ad k L y ^ M = 0 → M ≤ M' →
      ∑ n ∈ Finset.range M', (n.factorial : k)⁻¹ • LieAlgebra.ad k L y ^ n =
        ∑ n ∈ Finset.range M, (n.factorial : k)⁻¹ • LieAlgebra.ad k L y ^ n := fun M M' hM hle ↦
    (Finset.sum_subset (Finset.range_subset_range.2 hle) fun n _ hn ↦ by
      rw [pow_eq_zero_of_le (by simpa using hn) hM, smul_zero]).symm
  have h1 := ad_pow_finrank_eq_zero ⟨N, hN⟩
  rw [expAd, ← h _ (max N (finrank k L)) h1 (le_max_right _ _),
    ← h _ (max N (finrank k L)) hN (le_max_left _ _)]

omit [CharZero k] in
/-- The exponential depends polynomially on its argument. -/
theorem isPolynomialMap_expAd {V : Type*} [AddCommGroup V] [Module k V] {y x : V → L}
    (hy : IsPolynomialMap k y) (hx : IsPolynomialMap k x) :
    IsPolynomialMap k fun v ↦ expAd (k := k) (y v) (x v) := by
  have hpow : ∀ n : ℕ, IsPolynomialMap k fun v ↦ (LieAlgebra.ad k L (y v) ^ n) (x v) := by
    intro n
    induction n with
    | zero => simpa using hx
    | succ n ih =>
      simp only [pow_succ', Module.End.mul_apply]
      exact hy.bilinear (LieAlgebra.ad k L).toLinearMap ih
  simp only [expAd_apply]
  exact IsPolynomialMap.sum _ fun n _ ↦ (hpow n).smul _

variable (d : L)

omit [CharZero k] [FiniteDimensional k L] in
/-- Iterated brackets with an element of bounded degree. -/
theorem ad_pow_mem_lowerPart {j : ℤ} {y : L} (hy : y ∈ lowerPart (k := k) d j) {m : ℤ} {x : L}
    (hx : x ∈ lowerPart (k := k) d m) (n : ℕ) :
    (LieAlgebra.ad k L y ^ n) x ∈ lowerPart (k := k) d (m + n * j) := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [pow_succ', Module.End.mul_apply, LieAlgebra.ad_apply,
      show m + ((n + 1 : ℕ) : ℤ) * j = j + (m + n * j) by push_cast; ring]
    exact lie_mem_lowerPart d hy ih

omit [CharZero k] in
/-- The exponential up to order one. -/
theorem expAd_sub_mem {j : ℤ} (hj : j ≤ 0) {y : L} (hy : y ∈ lowerPart (k := k) d j)
    (hnil : IsNilpotent (LieAlgebra.ad k L y)) {m : ℤ} {x : L} (hx : x ∈ lowerPart (k := k) d m) :
    expAd (k := k) y x - x - ⁅y, x⁆ ∈ lowerPart (k := k) d (m + 2 * j) := by
  have h2 : LieAlgebra.ad k L y ^ (2 + finrank k L) = 0 := by
    rw [pow_add, ad_pow_finrank_eq_zero hnil, mul_zero]
  rw [expAd_eq_sum h2, Finset.sum_range_add]
  have h3 : (∑ n ∈ Finset.range 2, ((n.factorial : k)⁻¹ • LieAlgebra.ad k L y ^ n)) x =
      x + ⁅y, x⁆ := by
    simp [Finset.sum_range_succ]
  have h4 : ∀ S : L, x + ⁅y, x⁆ + S - x - ⁅y, x⁆ = S := fun S ↦ by abel
  rw [LinearMap.add_apply, h3, LinearMap.sum_apply, h4]
  refine sum_mem fun n _ ↦ ?_
  refine Submodule.smul_mem _ _ (lowerPart_mono d ?_ (ad_pow_mem_lowerPart d hy hx (2 + n)))
  have : (n : ℤ) * j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg n) hj
  push_cast
  linarith

omit [CharZero k] in
/-- The exponential up to order zero. -/
theorem expAd_sub_self_mem {j : ℤ} (hj : j ≤ 0) {y : L} (hy : y ∈ lowerPart (k := k) d j)
    (hnil : IsNilpotent (LieAlgebra.ad k L y)) {m : ℤ} {x : L} (hx : x ∈ lowerPart (k := k) d m) :
    expAd (k := k) y x - x ∈ lowerPart (k := k) d (m + j) := by
  rw [← sub_add_cancel (expAd (k := k) y x - x) ⁅y, x⁆]
  refine add_mem (lowerPart_mono d (by linarith) (expAd_sub_mem d hj hy hnil hx)) ?_
  rw [add_comm]
  exact lie_mem_lowerPart d hy hx

variable {Γ : Type*} [Group Γ] {ρ : Representation k Γ L}

/-- An action with exponentials contains those of the homogeneous elements of degree not zero. -/
theorem exists_eq_expAd (hexp : LieAlgebra.HasExponentials ρ) {n : ℤ} (hn : n ≠ 0) {y : L}
    (hy : y ∈ weightPiece (k := k) d n) :
    IsNilpotent (LieAlgebra.ad k L y) ∧ ∃ g, ρ g = expAd (k := k) y := by
  obtain ⟨N, hN, hg⟩ := hexp d y n (Int.cast_ne_zero.2 hn) ((mem_weightPiece d).1 hy)
  obtain ⟨g, hg⟩ := hg 1
  exact ⟨⟨N, hN⟩, g, by rw [expAd_eq_sum hN, hg]; simp⟩

omit [CharZero k] in
/-- The inverse of a unipotent automorphism that lowers degrees does so. -/
theorem isShiftUnipotent_inv {g : Γ} (hg : IsShiftUnipotent d (Set.Iic (-1)) (ρ g)) :
    IsShiftUnipotent d (Set.Iic (-1)) (ρ g⁻¹) := by
  rw [isShiftUnipotent_Iic_iff] at hg ⊢
  have hlow : ∀ n, ∀ x ∈ lowerPart (k := k) d n, ρ g x - x ∈ lowerPart (k := k) d (n - 1) :=
    fun n x hx ↦ weightPart_induction d (k := k)
      (p := fun x ↦ ρ g x - x ∈ lowerPart (k := k) d (n - 1))
      (fun m hm x hx ↦ lowerPart_mono d (sub_le_sub_right hm 1) (hg m x hx)) (by simp)
      (fun x y h h' ↦ by rw [map_add, add_sub_add_comm]; exact add_mem h h') hx
  intro n x hx
  have hmaps : ∀ z ∈ lowerPart (k := k) d n, ρ g z ∈ lowerPart (k := k) d n := fun z hz ↦ by
    rw [← sub_add_cancel (ρ g z) z]
    exact add_mem (lowerPart_mono d (by omega) (hlow n z hz)) hz
  have hinj : Function.Injective ((ρ g).restrict hmaps) := fun a b hab ↦ Subtype.ext (by
    have h1 : ρ g (a : L) = ρ g (b : L) := congrArg Subtype.val hab
    rw [← Representation.inv_self_apply ρ g (a : L), h1, Representation.inv_self_apply])
  obtain ⟨z, hz⟩ := LinearMap.injective_iff_surjective.1 hinj
    ⟨x, weightPiece_le_lowerPart d le_rfl hx⟩
  have hz' : ρ g (z : L) = x := congrArg Subtype.val hz
  have h1 := neg_mem (hlow n z z.2)
  rw [neg_sub] at h1
  rwa [← hz', Representation.inv_self_apply]

variable (htop : ⨆ n, weightPiece (k := k) d n = ⊤)

include htop in
/-- **Elimination in a class of families.** Let `a` be homogeneous of degree `i` and let `Y` write
every homogeneous `w` of lower degree as `⁅a, Y w⁆` up to the subspace `C`.  Then a family that
carries `a + v` into `a + C`, for `v` of lower degree, lies in every class of families that is
closed under products and contains the exponentials of the polynomial families of homogeneous
elements of negative degree. -/
theorem exists_elimination_family {P : (L → Γ) → Prop} (h1 : P fun _ ↦ 1)
    (hmul : ∀ g g', P g → P g' → P fun v ↦ g v * g' v)
    (hexp : ∀ n < 0, ∀ y : L → L, IsPolynomialMap k y → (∀ v, y v ∈ weightPiece (k := k) d n) →
      ∃ g, P g ∧ ∀ v, IsNilpotent (LieAlgebra.ad k L (y v)) ∧ ρ (g v) = expAd (k := k) (y v))
    {a : L} {i : ℤ} (ha : a ∈ weightPiece (k := k) d i) {C : Submodule k L} (Y : L →ₗ[k] L)
    (hY : ∀ n < i, ∀ w ∈ weightPiece (k := k) d n,
      Y w ∈ weightPiece (k := k) d (n - i) ∧ w - ⁅a, Y w⁆ ∈ C) :
    ∃ (τ : L → L) (g : L → Γ), IsPolynomialMap k τ ∧ P g ∧
      ∀ v ∈ lowerPart (k := k) d (i - 1), τ v ∈ C ∧ τ v ∈ lowerPart (k := k) d (i - 1) ∧
        IsShiftUnipotent d (Set.Iic (-1)) (ρ (g v)) ∧ ρ (g v) (a + v) = a + τ v := by
  have key : ∀ m : ℕ, ∃ (σ r : L → L) (g : L → Γ), IsPolynomialMap k σ ∧ IsPolynomialMap k r ∧
      P g ∧ ∀ v ∈ lowerPart (k := k) d (i - 1), σ v ∈ C ∧ σ v ∈ lowerPart (k := k) d (i - 1) ∧
        r v ∈ lowerPart (k := k) d (i - 1 - m) ∧
          IsShiftUnipotent d (Set.Iic (-1)) (ρ (g v)) ∧ ρ (g v) (a + v) = a + σ v + r v := by
    intro m
    induction m with
    | zero =>
      refine ⟨fun _ ↦ 0, fun v ↦ v, fun _ ↦ 1, isPolynomialMap_const 0, isPolynomialMap_id, h1,
        fun v hv ↦ ⟨zero_mem _, zero_mem _, by simpa using hv, ?_, by simp⟩⟩
      intro n x _
      simp
    | succ m ih =>
      obtain ⟨σ, r, g, hσ, hr, hg, hv⟩ := ih
      set N : ℤ := i - 1 - m with hN
      let w : L → L := fun v ↦ component d htop N (r v)
      let y : L → L := fun v ↦ Y (w v)
      have hw : IsPolynomialMap k w := (isPolynomialMap_linear (component d htop N)).comp hr
      have hy : IsPolynomialMap k y := (isPolynomialMap_linear Y).comp hw
      have hwN : ∀ v, w v ∈ weightPiece (k := k) d N := fun v ↦ component_mem d htop N _
      obtain ⟨g', hg', hgy⟩ := hexp (N - i) (by omega) y hy fun v ↦ (hY N (by omega) _ (hwN v)).1
      let σ' : L → L := fun v ↦ σ v + (w v - ⁅a, y v⁆)
      have hσ' : IsPolynomialMap k σ' := hσ.add (hw.sub
        ((isPolynomialMap_linear (LieAlgebra.ad k L a)).comp hy))
      have hz : IsPolynomialMap k fun v ↦ a + σ v + r v := ((isPolynomialMap_const a).add hσ).add hr
      refine ⟨σ', fun v ↦ expAd (k := k) (y v) (a + σ v + r v) - a - σ' v, fun v ↦ g' v * g v, hσ',
        ((isPolynomialMap_expAd hy hz).sub (isPolynomialMap_const a)).sub hσ', hmul _ _ hg' hg,
        fun v hvl ↦ ?_⟩
      obtain ⟨h1, h2, h3, hg, hgv⟩ := hv v hvl
      obtain ⟨hyN, hwC⟩ := hY N (by omega) (w v) (hwN v)
      obtain ⟨hnil, hg'⟩ := hgy v
      have hyl : y v ∈ lowerPart (k := k) d (N - i) := weightPiece_le_lowerPart d le_rfl hyN
      have hbr : w v - ⁅a, y v⁆ ∈ lowerPart (k := k) d N := by
        refine sub_mem (weightPiece_le_lowerPart d le_rfl (hwN v))
          (weightPiece_le_lowerPart d (by omega) (lie_mem_weightPiece d ha hyN))
      refine ⟨add_mem h1 hwC, add_mem h2 (lowerPart_mono d (by omega) hbr), ?_, ?_, ?_⟩
      · have hsr : σ v + r v ∈ lowerPart (k := k) d (i - 1) :=
          add_mem h2 (lowerPart_mono d (by omega) h3)
        have hZ : a + σ v + r v ∈ lowerPart (k := k) d i := by
          rw [add_assoc]
          exact add_mem (weightPiece_le_lowerPart d le_rfl ha) (lowerPart_mono d (by omega) hsr)
        have e1 := expAd_sub_mem d (by omega) hyl hnil hZ
        have e2 := lie_mem_lowerPart d hyl hsr
        have e3 := sub_component_mem d htop h3
        have heq : expAd (k := k) (y v) (a + σ v + r v) - a - σ' v =
            (expAd (k := k) (y v) (a + σ v + r v) - (a + σ v + r v) - ⁅y v, a + σ v + r v⁆) +
              ⁅y v, σ v + r v⁆ + (r v - w v) := by
          simp only [σ', lie_add, ← lie_skew a (y v)]
          abel
        beta_reduce
        rw [heq, show i - 1 - ((m + 1 : ℕ) : ℤ) = N - 1 by push_cast; omega]
        exact add_mem (add_mem (lowerPart_mono d (by omega) e1) (lowerPart_mono d (by omega) e2)) e3
      · rw [map_mul, hg']
        refine IsShiftUnipotent.comp d (fun b hb c hc ↦ ?_) ((isShiftUnipotent_Iic_iff d).2
          fun n x hx ↦ lowerPart_mono d (by omega) (expAd_sub_self_mem d (by omega) hyl hnil
            (weightPiece_le_lowerPart d le_rfl hx))) hg
        simp only [Set.mem_Iic] at hb hc ⊢
        omega
      · rw [map_mul, Module.End.mul_apply, hgv, hg']
        beta_reduce
        rw [sub_sub, add_sub_cancel]
  obtain ⟨N, hN⟩ := exists_lowerPart_eq_bot d htop
  obtain ⟨σ, r, g, hσ, -, hg, hv⟩ := key (i - 1 - N).toNat
  refine ⟨σ, g, hσ, hg, fun v hvl ↦ ?_⟩
  obtain ⟨h1, h2, h3, hg, hgv⟩ := hv v hvl
  rw [hN _ (by have := Int.self_le_toNat (i - 1 - N); omega), Submodule.mem_bot] at h3
  exact ⟨h1, h2, hg, by rw [hgv, h3, add_zero]⟩

include htop in
/-- **Elimination.** Let `a` be homogeneous of degree `i` and let `Y` write every homogeneous `w`
of lower degree as `⁅a, Y w⁆` up to the subspace `C`.  Then products of exponentials of elements
of negative degree carry `a + v` into `a + C`, for `v` of lower degree, polynomially in `v`. -/
theorem exists_elimination (hexp : LieAlgebra.HasExponentials ρ) {a : L} {i : ℤ}
    (ha : a ∈ weightPiece (k := k) d i) {C : Submodule k L} (Y : L →ₗ[k] L)
    (hY : ∀ n < i, ∀ w ∈ weightPiece (k := k) d n,
      Y w ∈ weightPiece (k := k) d (n - i) ∧ w - ⁅a, Y w⁆ ∈ C) :
    ∃ τ : L → L, IsPolynomialMap k τ ∧ ∀ v ∈ lowerPart (k := k) d (i - 1),
      τ v ∈ C ∧ τ v ∈ lowerPart (k := k) d (i - 1) ∧
        ∃ g, IsShiftUnipotent d (Set.Iic (-1)) (ρ g) ∧ ρ g (a + v) = a + τ v := by
  obtain ⟨τ, g, hτ, -, h⟩ := exists_elimination_family d htop (ρ := ρ) (P := fun _ ↦ True) trivial
    (fun _ _ _ _ ↦ trivial) (fun n hn y _ hy ↦ by
      choose h g hg using fun v ↦ exists_eq_expAd d hexp hn.ne (hy v)
      exact ⟨g, trivial, fun v ↦ ⟨h v, hg v⟩⟩) ha Y hY
  exact ⟨τ, hτ, fun v hv ↦ ⟨(h v hv).1, (h v hv).2.1, g v, (h v hv).2.2⟩⟩

end FurtherTheory.KostantSection
