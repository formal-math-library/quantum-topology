/-
The Kirby colour of sl₂ on the connected sums of figure-eight knots.
-/
import Canon.Lemmas.Disproofs.LogarithmicGrowth.TreeSum
import Canon.Lemmas.FurtherProofs.FigureEightSurgery.Proofs.Value

/-!
# The Kirby colour on connected sums of figure-eight knots

The invariant of a connected sum of figure-eight knots with the Kirby colour of `sl₂`, evaluated at
a complex number, is the sum over the colours of the box of the coloured Jones polynomials, with the
quantum dimensions as weights.

## Main results

* `FurtherProofs.FigureEight.kirbyValue_sumWord`: the value of the Kirby colour.
-/

noncomputable section

namespace FurtherProofs.FigureEight

open QuantumGroup QuantumInvariant IsLinkValue LaurentPolynomial ColoredJones CartanDatum

/-- A homomorphism of rings after the substitution of a unit in an integral Laurent polynomial. -/
theorem map_eval₂_int {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B) (u : Aˣ)
    (P : ℤ[T;T⁻¹]) : φ (eval₂ (Int.castRingHom A) u P) =
      eval₂ (Int.castRingHom B) (Units.map (φ : A →* B) u) P := by
  induction P using LaurentPolynomial.induction_on' with
  | add P Q hP hQ => simp only [map_add, hP, hQ]
  | C_mul_T n a => simp [← map_zpow]

/-- The value at `ζ` of the rational function of an integral Laurent polynomial. -/
theorem eval_eval₂ {ζ : ℂ} (hζ : ζ ≠ 0) (P : ℤ[T;T⁻¹]) :
    RatFunc.eval (RingHom.id ℂ) ζ (eval₂ (Int.castRingHom (RatFunc ℂ)) WRT.Lie.ratParam P) =
      eval₂ (Int.castRingHom ℂ) (Units.mk0 ζ hζ) P := by
  have hX : ∀ n : ℤ, (RatFunc.X : RatFunc ℂ) ^ n ∈ laurentRing ℂ := zpow_mem_laurentRing
  let u : (↥(laurentRing ℂ))ˣ :=
    { val := ⟨RatFunc.X ^ (1 : ℤ), hX 1⟩
      inv := ⟨RatFunc.X ^ (-1 : ℤ), hX (-1)⟩
      val_inv := Subtype.ext (by
        rw [Subring.coe_mul, ← zpow_add₀ RatFunc.X_ne_zero]
        simp)
      inv_val := Subtype.ext (by
        rw [Subring.coe_mul, ← zpow_add₀ RatFunc.X_ne_zero]
        simp) }
  have h1 : Units.map ((laurentRing ℂ).subtype : ↥(laurentRing ℂ) →* RatFunc ℂ) u =
      WRT.Lie.ratParam := Units.ext (zpow_one _)
  have h2 : Units.map (laurentEval ζ hζ : ↥(laurentRing ℂ) →* ℂ) u = Units.mk0 ζ hζ := by
    refine Units.ext ?_
    change laurentEval ζ hζ ⟨RatFunc.X ^ (1 : ℤ), hX 1⟩ = ζ
    rw [laurentEval_apply]
    change RatFunc.eval _ _ (RatFunc.X ^ (1 : ℤ)) = ζ
    rw [zpow_one, RatFunc.eval_X]
  rw [← h1, ← map_eval₂_int, Subring.coe_subtype, ← laurentEval_apply ζ hζ, map_eval₂_int, h2]

open WRT.Lie WRT.Lie.IsStrongKirbyLevel in
/-- The Kirby colour of `sl₂` on the connected sum of `p` figure-eight knots. -/
theorem kirbyValue_sumWord {ζ : ℂ} {N : ℕ}
    {ρ : Uq (RatFunc ℂ) (ratParam ^ (typeA 1).index) (RootDatum.rootLattice (typeA 1))
      →ₐ[RatFunc ℂ] Matrix (Fin N) (Fin N) (RatFunc ℂ)}
    {col : Fin N → Fin 1 → ℤ} (hζ : ζ ≠ 0) (h : IsColourModule (typeA 1) ζ ρ col [0]) {p : ℕ}
    (hp : p ≠ 0) :
    kirbyValue (typeA 1) ζ ρ col (braiding (typeA 1) ratParam ρ ρ [0]) (sumWord p) =
      ∑ k ∈ Finset.range (4 * orderOf (ζ ^ 4)), eval₂ (Int.castRingHom ℂ) (Units.mk0 ζ hζ)
        ((∑ j ∈ Finset.range (k + 1), T (2 * (2 * (j : ℤ) - k))) *
          invert (framed (k + 1) (2 * p + 1) (sumWord p))) := by
  classical
  set m := 4 * orderOf (ζ ^ 4) with hm
  have hbox : ∀ k < m, (fun _ => (k : ℤ) : Fin 1 → ℤ) ∈ box (typeA 1) ζ := fun k hk =>
    (mem_box_typeA_one_iff ζ _).2 ⟨Int.natCast_nonneg k, by exact_mod_cast hk⟩
  let colour : ℕ → Fin 1 → ℤ := fun k _ => (k : ℤ)
  have hinj : Function.Injective colour := fun a b h => by
    have := congrFun h 0
    simpa [colour] using this
  have hsupp : ∀ μ, kirbyColor (typeA 1) ζ ρ col μ ≠ 0 → μ ∈ (Finset.range m).image colour := by
    intro μ hμ
    have hμb : μ ∈ box (typeA 1) ζ := by
      by_contra hb
      exact hμ (by rw [kirbyColor, if_neg hb])
    obtain ⟨h0, h1⟩ := (mem_box_typeA_one_iff ζ μ).1 hμb
    refine Finset.mem_image.2 ⟨(μ 0).toNat, Finset.mem_range.2 (by omega), funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    exact Int.toNat_of_nonneg h0
  have hs := injective_evalLaurent_ratParam_pow (typeA 1) isLongestWord_typeA_one.isFiniteType
  have hsub := subsingleton_component_sumWord p
  let c₀ := ReshetikhinTuraev.Component.mk (sumWord p) 0
  have key : braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ [0]) (sumWord p)
      (fun _ => kirbyColor (typeA 1) ζ ρ col) = eval₂ (Int.castRingHom (RatFunc ℂ)) ratParam
        (∑ k ∈ Finset.range m, (∑ j ∈ Finset.range (k + 1), T (2 * (2 * (j : ℤ) - k))) *
          invert (framed (k + 1) (2 * p + 1) (sumWord p))) := by
    rw [braidValue_eq_sum_piFinset (sumWord p) ρ col _ (fun _ => (Finset.range m).image colour) _
      fun _ => hsupp, map_sum]
    trans ∑ μ ∈ (Finset.range m).image colour, kirbyColor (typeA 1) ζ ρ col μ *
      braidValue (typeA 1) ratParam ρ col (braiding (typeA 1) ratParam ρ ρ [0]) (sumWord p)
        fun _ ν => if μ = ν then 1 else 0
    · refine Finset.sum_nbij' (fun G => G c₀) (fun μ _ => μ) (fun G hG => ?_) (fun μ hμ => ?_)
        (fun G _ => funext fun k => congrArg G (Subsingleton.elim _ _)) (fun _ _ => rfl)
        fun G _ => ?_
      · exact Fintype.mem_piFinset.1 hG c₀
      · exact Fintype.mem_piFinset.2 fun _ => hμ
      · rw [Fintype.prod_subsingleton _ c₀]
        congr 2
        funext k ν
        rw [Subsingleton.elim k c₀]
    · rw [Finset.sum_image fun a _ b _ h => hinj h]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk' := hbox k (Finset.mem_range.1 hk)
      rw [kirbyColor, if_pos hk', quantumDim_typeA_one ratParam not_isOfFinOrder_ratFuncX h.1 k
        (h.2.2 hk'), braidValue_sumWord hs h.1 hp k (h.2.2 hk'), map_mul, map_sum]
      simp only [eval₂_T]
  unfold kirbyValue WRT.Lie.IsStrongKirbyColor.value
  rw [key, eval_eval₂ hζ, map_sum]

end FurtherProofs.FigureEight
