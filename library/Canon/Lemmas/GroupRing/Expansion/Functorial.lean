import Canon.Lemmas.GroupRing.Expansion.Series
import Mathlib.Algebra.MonoidAlgebra.MapDomain

/-!
# Functoriality of `t`-expansions

The expansion of the image of a fraction under a homomorphism `φ` which respects the levels is
the push-forward of the expansion.  In particular the expansion with respect to `t⁻¹` at `h` is
that of the conjugate fraction with respect to `t` at `h⁻¹`, and the expansion in `H` modulo
torsion sums the coefficients over the classes.
-/

namespace GroupRing

variable {H H' : Type*} [CommGroup H] [CommGroup H']

theorem toRatAdditive_mapDomainRingHom (φ : H →* H') (x : MonoidAlgebra ℤ H) :
    toRatAdditive (MonoidAlgebra.mapDomainRingHom ℤ φ x) =
      AddMonoidAlgebra.mapDomainRingHom ℚ (MonoidHom.toAdditive φ) (toRatAdditive x) := by
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    rw [toRatAdditive_of, MonoidAlgebra.mapDomainRingHom_apply,
      AddMonoidAlgebra.mapDomainRingHom_apply, MonoidAlgebra.of_apply,
      MonoidAlgebra.mapDomain_single, ← MonoidAlgebra.of_apply, toRatAdditive_of,
      AddMonoidAlgebra.mapDomain_single]
    rfl
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul n x hx => simp only [map_zsmul, hx]

/-- A homomorphism which respects levels maps expansion denominators to expansion
denominators. -/
theorem map_mem_expansionDenominators {φ : H →* H'} {ℓ : Additive H →+ ℤ}
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) {ℓ' : Additive H' →+ ℤ}
    (hφ : ∀ g : H, ℓ' (Additive.ofMul (φ g)) = ℓ (Additive.ofMul g)) {s : MonoidAlgebra ℤ H}
    (hs : s ∈ expansionDenominators H) :
    MonoidAlgebra.mapDomainRingHom ℤ φ s ∈ expansionDenominators H' := by
  induction hs using Submonoid.closure_induction with
  | mem x hx =>
    refine Submonoid.subset_closure ?_
    rcases hx with ⟨n, hn, rfl⟩ | ⟨g, hg, rfl⟩
    · exact Or.inl ⟨n, hn, map_intCast _ n⟩
    · refine Or.inr ⟨φ g, fun hfin => hg (hℓ g ?_), ?_⟩
      swap
      · rw [map_sub, map_one]
        exact congrArg (· - 1) MonoidAlgebra.mapDomain_single
      obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 hfin
      have := congrArg (fun y : H' => ℓ' (Additive.ofMul y)) h1
      simp only [ofMul_pow, map_nsmul, hφ, ofMul_one, map_zero, nsmul_eq_mul, mul_eq_zero,
        Nat.cast_eq_zero] at this
      exact this.resolve_left hn.ne'
  | one => simp only [map_one, one_mem]
  | mul x y _ _ hx hy => simpa only [map_mul] using mul_mem hx hy

variable [Finite (CommGroup.torsion H)] [Finite (CommGroup.torsion H')]

/-- **The expansion of the image of a fraction is the push-forward of the expansion.** -/
theorem tExpansionCoeff_map {φ : H →* H'} {t : H} {ℓ : Additive H →+ ℤ}
    (hℓt : ℓ (Additive.ofMul t) = 1) (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g)
    {t' : H'} {ℓ' : Additive H' →+ ℤ} (hℓt' : ℓ' (Additive.ofMul t') = 1)
    (hℓ' : ∀ g : H', ℓ' (Additive.ofMul g) = 0 → IsOfFinOrder g)
    (hφ : ∀ g : H, ℓ' (Additive.ofMul (φ g)) = ℓ (Additive.ofMul g))
    {a : expansionSubalgebra H} {a' : expansionSubalgebra H'} {s x : MonoidAlgebra ℤ H}
    (hs : s ∈ expansionDenominators H)
    (ha : a * algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) s =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x)
    (ha' : a' * algebraMap (MonoidAlgebra ℤ H') (expansionSubalgebra H')
        (MonoidAlgebra.mapDomainRingHom ℤ φ s) =
      algebraMap (MonoidAlgebra ℤ H') (expansionSubalgebra H')
        (MonoidAlgebra.mapDomainRingHom ℤ φ x)) :
    tExpansionCoeff t' a' = mapSeries (MonoidHom.toAdditive φ) (tExpansionCoeff t a) := by
  have hcomp : ℓ'.comp (MonoidHom.toAdditive φ) = ℓ := AddMonoidHom.ext fun g => hφ g.toMul
  have hf : IsFiniteBelow (ℓ'.comp (MonoidHom.toAdditive φ)) (tExpansionCoeff t a) := by
    rw [hcomp]
    exact isFiniteBelow_tExpansionCoeff hℓt hℓ a
  refine tExpansionCoeff_eq_of_seriesAction_eq hℓt' hℓ'
    (map_mem_expansionDenominators hℓ hφ hs) ha'
    (IsFiniteBelow.mapSeries (π := MonoidHom.toAdditive φ) hf) ?_
  rw [toRatAdditive_mapDomainRingHom, toRatAdditive_mapDomainRingHom,
    AddMonoidAlgebra.mapDomainRingHom_apply, AddMonoidAlgebra.mapDomainRingHom_apply,
    ← mapSeries_seriesAction hf, seriesAction_tExpansionCoeff hℓt hℓ ha, mapSeries_coeff]

omit [Finite (CommGroup.torsion H')] in
/-- **Expansion with respect to `t⁻¹`**: if `b` is the image of `a` under `h ↦ h⁻¹`, the
coefficient of `h` in the expansion of `b` with respect to `t⁻¹` is that of `h⁻¹` in the
expansion of `a` with respect to `t`. -/
theorem tExpansion_inv {t : H} {ℓ : Additive H →+ ℤ} (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g)
    {a b : expansionSubalgebra H} {s x : MonoidAlgebra ℤ H} (hs : s ∈ expansionDenominators H)
    (ha : a * algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) s =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x)
    (hb : b * algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H)
        (MonoidAlgebra.mapDomain (fun g : H => g⁻¹) s) =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H)
        (MonoidAlgebra.mapDomain (fun g : H => g⁻¹) x)) (h : H) :
    tExpansion t⁻¹ b h = tExpansion t a h⁻¹ := by
  have hmap := tExpansionCoeff_map (φ := (MulEquiv.inv H).toMonoidHom) (t' := t⁻¹) (ℓ' := -ℓ)
    hℓt hℓ (by simp [hℓt]) (fun g hg => hℓ g (by simpa using hg)) (fun g => by simp) hs ha hb
  have hh : MonoidHom.toAdditive (MulEquiv.inv H).toMonoidHom (Additive.ofMul h⁻¹) =
      Additive.ofMul h := by simp
  refine (congrFun hmap (Additive.ofMul h)).trans ?_
  rw [← hh]
  refine mapSeries_eq_apply fun g _ hg => ?_
  simpa [neg_eq_iff_eq_neg] using hg

end GroupRing
