import Canon.Lemmas.GroupRing.Expansion.Series
import Canon.Lemmas.SeibergWitten.TorsionSide.ClosedValue

/-!
# An expansion from its image in the series of one variable

Let `β : L → ℤ` be injective with `β t = 1` and let `a = x / s` be an expanded fraction on `L`.
A series `f` on `ℤ`, finite below, which in `T = t^{1/2}` satisfies the equation of `a` up to a
non-zero factor, a sign and a power of `T` is, up to that sign and a shift, the expansion of `a`
in `t`.

* `GroupRing.exists_eq_tExpansion_of_doubledSeries`: the comparison.
-/

open AddMonoidAlgebra

namespace GroupRing

variable {L : Type*} [AddCommGroup L]

/-- The group ring acts on the series read along a homomorphism to `ℤ` through the image. -/
theorem seriesAction_toRatAdditive_comp (β : L →+ ℤ) (s : MonoidAlgebra ℤ (Multiplicative L))
    (g : ℤ → ℤ) (h : Additive (Multiplicative L)) :
    seriesAction (toRatAdditive s) (fun h => (g (β h.toMul.toAdd) : ℚ)) h =
      (seriesAction (AddMonoidAlgebra.mapDomain β
        ((AddMonoidAlgebra.toMultiplicative ℤ L).symm s)) g (β h.toMul.toAdd) : ℚ) := by
  obtain ⟨p, rfl⟩ := (AddMonoidAlgebra.toMultiplicative ℤ L).surjective s
  rw [RingEquiv.symm_apply_apply]
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp [AddMonoidAlgebra.mapDomain]
  | add u v hu hv =>
    simp only [map_add, AddMonoidAlgebra.mapDomain_add, LinearMap.add_apply, Pi.add_apply, hu, hv]
    push_cast
    ring
  | single b r =>
    rw [AddMonoidAlgebra.toMultiplicative_single, AddMonoidAlgebra.mapDomain_single,
      seriesAction_single,
      show toRatAdditive (MonoidAlgebra.single (Multiplicative.ofAdd b) r) =
        AddMonoidAlgebra.single (Additive.ofMul (Multiplicative.ofAdd b)) (r : ℚ) by
          simp [toRatAdditive],
      seriesAction_single]
    simp [map_sub]

variable [_root_.Finite (CommGroup.torsion (Multiplicative L))]

open SeibergWitten.TorsionSide in
/-- **The expansion from the equation in `T = t^{1/2}`.** -/
theorem exists_eq_tExpansion_of_doubledSeries (β : L →+ ℤ) (hβ : Function.Injective β) {t : L}
    (ht : β t = 1) {f : ℤ → ℤ} (hf : IsFiniteBelow (AddMonoidHom.id ℤ) f)
    (a : expansionSubalgebra (Multiplicative L)) {s x : MonoidAlgebra ℤ (Multiplicative L)}
    (hs : s ∈ expansionDenominators (Multiplicative L))
    (ha : a * algebraMap (MonoidAlgebra ℤ (Multiplicative L))
        (expansionSubalgebra (Multiplicative L)) s =
      algebraMap (MonoidAlgebra ℤ (Multiplicative L)) (expansionSubalgebra (Multiplicative L)) x)
    {P : LaurentSeries ℤ} (hP : P ≠ 0) {k : ℤ} {σ : ℤˣ}
    (h : P * (doubleHom (AddMonoidAlgebra.mapDomain β
          ((AddMonoidAlgebra.toMultiplicative ℤ L).symm s)) * doubledSeries f) =
      HahnSeries.single k (σ : ℤ) * (P * doubleHom (AddMonoidAlgebra.mapDomain β
          ((AddMonoidAlgebra.toMultiplicative ℤ L).symm x)))) :
    ∃ (ε : ℤˣ) (m : ℤ), ∀ j : ℤ, (f j : ℚ) =
      ε * tExpansion (Multiplicative.ofAdd t) a (Multiplicative.ofAdd ((j - m) • t)) := by
  set πs := AddMonoidAlgebra.mapDomain β ((AddMonoidAlgebra.toMultiplicative ℤ L).symm s)
  set πx := AddMonoidAlgebra.mapDomain β ((AddMonoidAlgebra.toMultiplicative ℤ L).symm x)
    with hπx
  have h' : doubleHom πs * doubledSeries f = HahnSeries.single k (σ : ℤ) * doubleHom πx :=
    mul_left_cancel₀ hP (h.trans (mul_left_comm _ _ _))
  obtain ⟨m, hm⟩ : ∃ m : ℤ, seriesAction πs f = ⇑(single m (σ : ℤ) * πx).coeff := by
    rcases eq_or_ne πx 0 with hx0 | hx0
    · refine ⟨0, ?_⟩
      rw [hx0, map_zero, mul_zero, ← doubledSeries_seriesAction hf] at h'
      rw [hx0, mul_zero]
      funext n
      have hn := congrArg (fun p : LaurentSeries ℤ => p.coeff (2 * n)) h'
      rw [coeff_doubledSeries (hf.seriesAction _), if_pos (even_two_mul n),
        Int.mul_ediv_cancel_left _ two_ne_zero] at hn
      simpa using hn
    · obtain ⟨m, -, hm⟩ := exists_seriesAction_eq_of_doubledSeries hf πs hx0 h'
      exact ⟨m, hm⟩
  have hcomb : seriesAction πs (seriesAction (single (-m) (σ : ℤ)) f) = ⇑πx.coeff := by
    rw [← Module.End.mul_apply, ← map_mul, mul_comm, map_mul, Module.End.mul_apply, hm,
      seriesAction_coeff, ← mul_assoc, single_mul_single, neg_add_cancel,
      ← Units.val_mul, Int.units_mul_self, Units.val_one, ← one_def, one_mul]
  -- the series on `L`
  let ℓ : Additive (Multiplicative L) →+ ℤ := β.comp (AddEquiv.additiveMultiplicative L)
  have hℓinj : Function.Injective ℓ := hβ.comp (AddEquiv.additiveMultiplicative L).injective
  have hℓ : ∀ g, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g := fun g hg => by
    have hg1 : Additive.ofMul g = 0 := hℓinj (hg.trans (map_zero ℓ).symm)
    rw [show g = 1 from hg1]
    exact IsOfFinOrder.one
  set g := seriesAction (single (-m) (σ : ℤ)) f with hg
  have hF : IsFiniteBelow ℓ fun h : Additive (Multiplicative L) =>
      (g (β h.toMul.toAdd) : ℚ) := fun K => by
    refine ((hf.seriesAction (single (-m) (σ : ℤ)) K).preimage hℓinj.injOn).subset
      fun h hh => ⟨?_, hh.2⟩
    exact fun h0 => hh.1 (by
      show (g (ℓ h) : ℚ) = 0
      rw [hg, h0, Int.cast_zero])
  have hexp := tExpansionCoeff_eq_of_seriesAction_eq (t := Multiplicative.ofAdd t) (ℓ := ℓ) ht hℓ
    hs ha hF (funext fun h => by
      rw [seriesAction_toRatAdditive_comp, hcomb, coeff_toRatAdditive, hπx]
      norm_cast
      show (Finsupp.mapDomain β _ : ℤ →₀ ℤ) _ = _
      rw [Finsupp.mapDomain_apply hβ]
      obtain ⟨q, rfl⟩ := (AddMonoidAlgebra.toMultiplicative ℤ L).surjective x
      rw [RingEquiv.symm_apply_apply]
      simp)
  refine ⟨σ, m, fun j => ?_⟩
  have := congrFun hexp (Additive.ofMul (Multiplicative.ofAdd ((j - m) • t)))
  rw [tExpansionCoeff, toMul_ofMul] at this
  rw [this, toAdd_ofAdd, map_zsmul, ht, smul_eq_mul, mul_one, hg, seriesAction_single,
    sub_neg_eq_add, sub_add_cancel]
  push_cast
  rw [← mul_assoc, ← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one,
    Int.cast_one, one_mul]

end GroupRing
