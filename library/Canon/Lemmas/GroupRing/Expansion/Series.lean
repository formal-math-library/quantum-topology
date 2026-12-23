import Canon.Lemmas.GroupRing.ConeSeries.Expansion
import Canon.Lemmas.GroupRing.Expansion
import Mathlib.Algebra.MonoidAlgebra.Lift
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# `t`-expansions as series which are finite below a level

Let `ℓ : H → ℤ` be a homomorphism with `ℓ t = 1` whose kernel is torsion, and suppose that the
torsion subgroup is finite.  The coefficients of the `t`-expansion of `a = x / s` form the unique
series `f` on `H`, finite below for `ℓ`, with `s f = x` for the translation action.
-/



namespace GroupRing

variable {H : Type*} [CommGroup H]

/-- The integral group ring of `H` inside the rational group algebra of `H` written
additively. -/
noncomputable def toRatAdditive : MonoidAlgebra ℤ H →+* AddMonoidAlgebra ℚ (Additive H) :=
  (MonoidAlgebra.lift ℤ (AddMonoidAlgebra ℚ (Additive H)) H
    { toFun := fun g => AddMonoidAlgebra.single (Additive.ofMul g) 1
      map_one' := rfl
      map_mul' := fun g h => by
        rw [AddMonoidAlgebra.single_mul_single, mul_one]
        rfl }).toRingHom

@[simp]
theorem toRatAdditive_of (g : H) :
    toRatAdditive (MonoidAlgebra.of ℤ H g) = AddMonoidAlgebra.single (Additive.ofMul g) 1 := by
  simp [toRatAdditive]

theorem coeff_toRatAdditive (x : MonoidAlgebra ℤ H) (h : Additive H) :
    (toRatAdditive x).coeff h = (x.coeff h.toMul : ℚ) := by
  classical
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp [hx, hy]
  | single g r =>
    simp [toRatAdditive, MonoidAlgebra.lift_single, Finsupp.single_apply,
      Additive.ofMul.eq_symm_apply.symm]

/-- The coefficients of the `t`-expansion of `a`, as a series on `H` written additively. -/
noncomputable def tExpansionCoeff (t : H) (a : expansionSubalgebra H) : Additive H → ℚ :=
  fun h => tExpansion t a h.toMul

section Level

variable {t : H} {ℓ : Additive H →+ ℤ}

theorem not_isOfFinOrder_of_level (hℓt : ℓ (Additive.ofMul t) = 1) : ¬ IsOfFinOrder t := by
  intro h
  obtain ⟨n, hn, h1⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have := congrArg (fun g : H => ℓ (Additive.ofMul g)) h1
  simp only [ofMul_pow, map_nsmul, hℓt, ofMul_one, map_zero, nsmul_eq_mul, mul_one] at this
  omega

theorem isOfFinOrder_div_zpow_level (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) (g : H) :
    IsOfFinOrder (g / t ^ ℓ (Additive.ofMul g)) :=
  hℓ _ (by simp [ofMul_div, ofMul_zpow, map_sub, map_zsmul, hℓt])

theorem exists_isOfFinOrder_div_zpow_of_level (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) (g : H) :
    ∃ K : ℤ, IsOfFinOrder (g / t ^ K) :=
  ⟨_, isOfFinOrder_div_zpow_level hℓt hℓ g⟩

variable [Finite (CommGroup.torsion H)]

/-- The `t`-expansion is finite below for the level. -/
theorem isFiniteBelow_tExpansionCoeff (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) (a : expansionSubalgebra H) :
    IsFiniteBelow ℓ (tExpansionCoeff t a) := by
  intro k
  have ht := not_isOfFinOrder_of_level hℓt
  refine (((finite_tExpansion_ne_zero_isTNegative ht a).union
    ((Finset.Icc (0 : ℤ) k).finite_toSet.biUnion fun K _ =>
      finite_setOf_isOfFinOrder_div_zpow t K)).image Additive.ofMul).subset ?_
  rintro h ⟨hne, hk⟩
  refine ⟨h.toMul, ?_, rfl⟩
  have hfin := isOfFinOrder_div_zpow_level hℓt hℓ h.toMul
  rcases lt_or_ge (ℓ h) 0 with hlt | hge
  · exact Or.inl ⟨hne, ℓ h, hlt, hfin⟩
  · exact Or.inr (Set.mem_biUnion (Finset.mem_coe.2 (Finset.mem_Icc.2 ⟨hge, hk⟩)) hfin)

omit [Finite (CommGroup.torsion H)] in
/-- Multiplication by an element of the group ring acts on expansions by translations. -/
theorem tExpansionCoeff_algebraMap_mul (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) (x : MonoidAlgebra ℤ H)
    (a : expansionSubalgebra H) :
    tExpansionCoeff t (algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x * a) =
      seriesAction (toRatAdditive x) (tExpansionCoeff t a) := by
  have ht := not_isOfFinOrder_of_level hℓt
  have hgen := exists_isOfFinOrder_div_zpow_of_level hℓt hℓ
  let F : expansionSubalgebra H →+ (Additive H → ℚ) :=
    AddMonoidHom.mk' (tExpansionCoeff t) fun a b => funext fun h => tExpansion_add ht hgen a b _
  change F _ = seriesAction _ (F a)
  induction x using MonoidAlgebra.induction_on with
  | of g =>
    funext h
    simp only [F, AddMonoidHom.mk'_apply, toRatAdditive_of, seriesAction_single, one_mul,
      tExpansionCoeff]
    rw [tExpansion_of_mul ht hgen, inv_mul_eq_div]
    rfl
  | add x y hx hy => rw [map_add, add_mul, map_add, hx, hy, map_add, map_add, LinearMap.add_apply]
  | smul n x hx =>
    rw [map_zsmul, smul_mul_assoc, map_zsmul, hx, map_zsmul, map_zsmul, LinearMap.smul_apply]

omit [Finite (CommGroup.torsion H)] in
/-- A series which is finite below and killed by a denominator of the expansion ring is
zero. -/
theorem eq_zero_of_seriesAction_expansionDenominators
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) {s : MonoidAlgebra ℤ H}
    (hs : s ∈ expansionDenominators H) {f : Additive H → ℚ} (hf : IsFiniteBelow ℓ f)
    (h : seriesAction (toRatAdditive s) f = 0) : f = 0 := by
  induction hs using Submonoid.closure_induction generalizing f with
  | mem x hx =>
    rcases hx with ⟨n, hn, rfl⟩ | ⟨g, hg, rfl⟩
    · rw [map_intCast, map_intCast] at h
      funext a
      have ha := congrFun h a
      simpa [hn] using ha
    · rw [map_sub, map_one, toRatAdditive_of] at h
      exact eq_zero_of_seriesAction_single_sub_one (fun h0 => hg (hℓ g h0)) hf h
  | one => simpa using h
  | mul x y _ _ hx hy =>
    rw [map_mul, map_mul, Module.End.mul_apply] at h
    exact hy hf (hx (hf.seriesAction _) h)

/-- **The `t`-expansion of a fraction is the solution of its equation**: if `a s = x`, the
series `f`, finite below for the level, with `s f = x` is the series of coefficients of the
expansion of `a`. -/
theorem tExpansionCoeff_eq_of_seriesAction_eq (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) {a : expansionSubalgebra H}
    {s x : MonoidAlgebra ℤ H} (hs : s ∈ expansionDenominators H)
    (ha : a * algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) s =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x)
    {f : Additive H → ℚ} (hf : IsFiniteBelow ℓ f)
    (hfx : seriesAction (toRatAdditive s) f = ⇑(toRatAdditive x).coeff) :
    tExpansionCoeff t a = f := by
  refine sub_eq_zero.1 (eq_zero_of_seriesAction_expansionDenominators hℓ hs
    ((isFiniteBelow_tExpansionCoeff hℓt hℓ a).sub hf) ?_)
  rw [map_sub, sub_eq_zero, hfx, ← tExpansionCoeff_algebraMap_mul hℓt hℓ, mul_comm, ha]
  funext h
  rw [tExpansionCoeff, tExpansion_algebraMap (not_isOfFinOrder_of_level hℓt)
    (exists_isOfFinOrder_div_zpow_of_level hℓt hℓ), coeff_toRatAdditive]

omit [Finite (CommGroup.torsion H)] in
/-- The equation satisfied by the coefficients of the expansion of `a = x / s`. -/
theorem seriesAction_tExpansionCoeff (hℓt : ℓ (Additive.ofMul t) = 1)
    (hℓ : ∀ g : H, ℓ (Additive.ofMul g) = 0 → IsOfFinOrder g) {a : expansionSubalgebra H}
    {s x : MonoidAlgebra ℤ H}
    (ha : a * algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) s =
      algebraMap (MonoidAlgebra ℤ H) (expansionSubalgebra H) x) :
    seriesAction (toRatAdditive s) (tExpansionCoeff t a) = ⇑(toRatAdditive x).coeff := by
  rw [← tExpansionCoeff_algebraMap_mul hℓt hℓ, mul_comm, ha]
  funext h
  rw [tExpansionCoeff, tExpansion_algebraMap (not_isOfFinOrder_of_level hℓt)
    (exists_isOfFinOrder_div_zpow_of_level hℓt hℓ), coeff_toRatAdditive]

end Level

end GroupRing
