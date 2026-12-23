/-
The ribbon element of Snyder and Tingley is determined by its action on irreducible modules.
-/
import Canon.Lemmas.FloerLinks.Webster.Colouring
import Canon.Lemmas.QuantumGroup.ReductiveTwoRho

/-!
# The ribbon element of Snyder and Tingley

The ribbon element acts on the irreducible module of highest weight `μ` by the scalar
`(-1) ^ 2ρ^∨(μ) q ^ (⟨μ, μ⟩ + 2 ⟨μ, ρ⟩)`, and the data `FoamCat.Webster.STData` are those of the only
ribbon structure with these scalars.

## Main result

* `FloerLinks.Webster.eq_datum_iff_forall_twist`: the values of the twist.
-/

universe u

open FoamCat.Webster KLR.CupCap QuantumGroup

open scoped LaurentPolynomial

noncomputable section

namespace FloerLinks.Webster

/-- The data of a ribbon structure are equal if their four components are. -/
theorem ribbonDatum_ext {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {k : Type*} [CommRing k] {q : kˣ}
    {D D' : RibbonDatum G k q} (h₁ : D.denom = D'.denom) (h₂ : D.form = D'.form)
    (h₃ : D.qRoot = D'.qRoot) (h₄ : D.parity = D'.parity) : D = D' := by
  cases D
  cases D'
  simp only at h₁ h₂ h₃ h₄
  subst h₁ h₂ h₃ h₄
  rfl

/-- The powers of the variable as a unit. -/
theorem val_zpow_of_eq_T {t : ℤ[T;T⁻¹]ˣ} (ht : (t : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) (n : ℤ) :
    ((t ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T n := by
  have hinv : ((t⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = LaurentPolynomial.T (-1) :=
    Units.inv_eq_of_mul_eq_one_right (by rw [ht, ← LaurentPolynomial.T_add]; simp)
  induction n with
  | zero => simp
  | succ n ih => rw [zpow_add_one, Units.val_mul, ih, ht, ← LaurentPolynomial.T_add]
  | pred n ih => rw [zpow_sub_one, Units.val_mul, ih, hinv, ← LaurentPolynomial.T_add]; rfl

variable {I : Type u} [Fintype I] [DecidableEq I] {C : CartanDatum I} {hC : C.IsFiniteType}
  {hN : C.IsNormalized} {w : List I}

/-- **The ribbon element of Snyder and Tingley acts on the irreducible module of highest weight
`μ` by `(-1) ^ 2ρ^∨(μ) q ^ (⟨μ, μ⟩ + 2 ⟨μ, ρ⟩)`, and this determines it**: among the ribbon
structures with the form of the root system and the root `T` of `q` it is the one whose twist takes
these values. -/
theorem eq_datum_iff_forall_twist (S : STData C hC hN w) (col : Colouring C hC hN S.q w)
    (D : RibbonDatum (ReductiveDatum.simplyConnected C hC hN) ℤ[T;T⁻¹] S.q)
    (hden : D.denom = C.index) (hform : ∀ x y, D.form x y = C.scaledWeightForm x y)
    (hroot : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    D = S.datum ↔ ∀ (μ : I → ℕ) (u : (col.obj μ).obj.V),
      ((D.laurentRibbon hroot).twist.hom.app (col.obj μ)).hom.1 u =
        ((-1) ^ twoRhoCheck C w μ * LaurentPolynomial.T
          (C.scaledWeightForm (fun i => μ i) fun i => μ i + 2) : ℤ[T;T⁻¹]) • u := by
  have key : ∀ (μ : I → ℕ) (u : (col.obj μ).obj.V),
      ((D.laurentRibbon hroot).twist.hom.app (col.obj μ)).hom.1 u =
        ((-1) ^ (D.parity fun i => μ i).val * LaurentPolynomial.T
          (C.scaledWeightForm (fun i => μ i) fun i => μ i + 2) : ℤ[T;T⁻¹]) • u := by
    intro μ u
    obtain ⟨a, rfl⟩ := col.generated μ u
    have h := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent
      hroot).exists.choose_spec.2.2 (col.obj μ) _ (col.vec μ) (col.vec_mem μ) (col.E_vec μ)
    have h2 : (fun i => (μ i : ℤ)) + (ReductiveDatum.simplyConnected C hC hN).twoRho =
        fun i => (μ i : ℤ) + 2 := funext fun j => congrArg ((μ j : ℤ) + ·)
      (ReductiveDatum.coroot_sum_twoRho_smul_root (ReductiveDatum.simplyConnected C hC hN) j)
    refine (LinearMap.congr_fun
      (((D.laurentRibbon hroot).twist.hom.app (col.obj μ)).hom.2.1 a) (col.vec μ)).trans ?_
    refine (congrArg ((col.obj μ).obj.ρ a) h).trans ?_
    rw [map_smul, h2, RibbonDatum.bicharacter, hform, Units.val_mul, val_zpow_of_eq_T hroot]
    simp
  constructor
  · rintro rfl μ u
    rw [key, S.parity_eq, ZMod.val_natCast, ← neg_one_pow_eq_pow_mod_two]
  · intro h
    refine ribbonDatum_ext (hden.trans S.denom_eq.symm)
      (AddMonoidHom.ext fun x => AddMonoidHom.ext fun y => (hform x y).trans (S.form_eq x y).symm)
      (Units.ext (hroot.trans S.qRoot_eq.symm)) (AddMonoidHom.ext fun x => ?_)
    have hμ : ∀ μ : I → ℕ, (D.parity fun i => μ i) = S.datum.parity fun i => μ i := fun μ => by
      have : Module.Free ℤ[T;T⁻¹] (col.obj μ).obj.V := (col.obj μ).property.2
      have h1 := smul_left_injective ℤ[T;T⁻¹] (col.vec_ne_zero μ)
        ((key μ (col.vec μ)).symm.trans (h μ (col.vec μ)))
      have h2 := mul_right_cancel₀ (LaurentPolynomial.isUnit_T _).ne_zero h1
      have h3 : (-1 : ℤ[T;T⁻¹]) ≠ 1 := fun h3 => absurd
        (Polynomial.toLaurent_injective (by simpa using h3) : (-1 : Polynomial ℤ) = 1)
        (neg_one_eq_one_iff.not.2 (by simp [ringChar.eq_zero]))
      rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := twoRhoCheck C w μ)] at h2
      rw [S.parity_eq, ← ZMod.natCast_zmod_val (D.parity _), ZMod.natCast_eq_natCast_iff']
      rcases Nat.mod_two_eq_zero_or_one (D.parity fun i => (μ i : ℤ)).val with h4 | h4 <;>
        rcases Nat.mod_two_eq_zero_or_one (twoRhoCheck C w μ) with h5 | h5 <;>
        simp_all [h3.symm]
    have hx : x = (fun i => ((x i).toNat : ℤ)) - fun i => ((-x i).toNat : ℤ) := by
      funext i
      simp only [Pi.sub_apply]
      omega
    rw [hx, map_sub, map_sub, hμ, hμ]

end FloerLinks.Webster

end
