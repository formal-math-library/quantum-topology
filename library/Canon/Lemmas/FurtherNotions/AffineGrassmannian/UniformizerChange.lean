import Canon.Lemmas.ClassicalLanglands.AffineGrassmannian.BeauvilleLaszlo
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Change of the uniformiser at a rational point

The expansion of a germ in powers of a uniformiser `s` is that in powers of another uniformiser `t`
with the expansion of `t` substituted for the variable. So the two families of discs at the point
differ by an automorphism of the disc, which restricts to one of the punctured disc.

## Main results

* `AlgebraicGeometry.IsUniformizerAt.expansion_eq_subst`
* `AlgebraicGeometry.IsUniformizerAt.exists_disc_iso`
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory IsLocalRing
open scoped PowerSeries

namespace AlgebraicGeometry.IsUniformizerAt

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X}
  {s t : X.left.presheaf.stalk (ratPointImage x)}

/-- A germ is its value plus a multiple of the uniformiser. -/
theorem exists_eq_add_mul (ht : IsUniformizerAt x t)
    (f : X.left.presheaf.stalk (ratPointImage x)) :
    ∃ (c : k) (g : X.left.presheaf.stalk (ratPointImage x)),
      f = (constantsToStalk X (ratPointImage x)).hom c + t * g := by
  have hc (c : k) : ht.expansion ((constantsToStalk X (ratPointImage x)).hom c) =
      PowerSeries.C c :=
    congrArg (fun φ => φ.hom c) ht.constantsToStalk_comp_expansion
  let c := PowerSeries.constantCoeff (ht.expansion f)
  obtain ⟨g, hg⟩ : t ∣ f - (constantsToStalk X (ratPointImage x)).hom c := by
    rw [← Ideal.mem_span_singleton, ht.span_eq, mem_maximalIdeal]
    intro hu
    have := (hu.map ht.expansion).map PowerSeries.constantCoeff
    rw [map_sub, hc, map_sub, PowerSeries.constantCoeff_C, sub_self] at this
    exact not_isUnit_zero this
  exact ⟨c, g, by rw [← hg, add_sub_cancel]⟩

/-- The expansion of a uniformiser in powers of another one has no constant term. -/
theorem constantCoeff_expansion (hs : IsUniformizerAt x s) (ht : IsUniformizerAt x t) :
    PowerSeries.constantCoeff (hs.expansion t) = 0 := by
  obtain ⟨a, rfl⟩ : s ∣ t := by
    rw [← Ideal.mem_span_singleton, hs.span_eq, ← ht.span_eq]
    exact Ideal.mem_span_singleton_self t
  rw [map_mul, hs.expansion_self, map_mul, PowerSeries.constantCoeff_X, zero_mul]

/-- **The expansion in powers of another uniformiser** arises by substitution. -/
theorem expansion_eq_subst (hs : IsUniformizerAt x s) (ht : IsUniformizerAt x t)
    (f : X.left.presheaf.stalk (ratPointImage x)) :
    hs.expansion f = (ht.expansion f).subst (hs.expansion t) := by
  have ha : PowerSeries.HasSubst (hs.expansion t) :=
    .of_constantCoeff_zero' (constantCoeff_expansion hs ht)
  have hc {r : X.left.presheaf.stalk (ratPointImage x)} (hr : IsUniformizerAt x r) (c : k) :
      hr.expansion ((constantsToStalk X (ratPointImage x)).hom c) = PowerSeries.C c :=
    congrArg (fun φ => φ.hom c) hr.constantsToStalk_comp_expansion
  rw [← sub_eq_zero]
  refine PowerSeries.ext fun m => ?_
  have key (n : ℕ) : ∀ f, PowerSeries.X ^ n ∣
      hs.expansion f - (ht.expansion f).subst (hs.expansion t) := by
    induction n with
    | zero => exact fun f => by simp
    | succ n ih =>
      intro f
      obtain ⟨c, g, rfl⟩ := ht.exists_eq_add_mul f
      have e : hs.expansion ((constantsToStalk X (ratPointImage x)).hom c + t * g) -
          (ht.expansion ((constantsToStalk X (ratPointImage x)).hom c + t * g)).subst
            (hs.expansion t) =
          hs.expansion t * (hs.expansion g - (ht.expansion g).subst (hs.expansion t)) := by
        rw [map_add, map_add, map_mul, map_mul, hc, hc, ht.expansion_self,
          PowerSeries.subst_add ha, PowerSeries.subst_mul ha, PowerSeries.subst_X ha,
          PowerSeries.subst_C]
        change PowerSeries.C c + _ - (PowerSeries.C c + _) = _
        ring
      rw [e, pow_succ']
      exact mul_dvd_mul (PowerSeries.X_dvd_iff.2 (constantCoeff_expansion hs ht)) (ih g)
  rw [map_zero]
  exact PowerSeries.X_pow_dvd_iff.1 (key (m + 1) f) m m.lt_succ_self

theorem hasSubst_map (hs : IsUniformizerAt x s) (ht : IsUniformizerAt x t) (R : Type u)
    [CommRing R] [Algebra k R] :
    PowerSeries.HasSubst (PowerSeries.map (algebraMap k R) (hs.expansion t)) :=
  .of_constantCoeff_zero' (by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
      PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_expansion hs ht, map_zero])

/-- Substitution of the expansion of `t` for the variable, with coefficients in an algebra. -/
def discChange (hs : IsUniformizerAt x s) (ht : IsUniformizerAt x t) (R : Type u) [CommRing R]
    [Algebra k R] : R⟦X⟧ →ₐ[k] R⟦X⟧ :=
  (PowerSeries.substAlgHom (hasSubst_map hs ht R)).restrictScalars k

variable (hs : IsUniformizerAt x s) (ht : IsUniformizerAt x t) (R : Type u) [CommRing R]
  [Algebra k R]

theorem discChange_apply (f : R⟦X⟧) : discChange hs ht R f =
    f.subst (PowerSeries.map (algebraMap k R) (hs.expansion t)) := by
  rw [← PowerSeries.coe_substAlgHom (hasSubst_map hs ht R)]
  rfl

/-- The substitution takes the expansion in powers of `t` to that in powers of `s`. -/
theorem discChange_map_expansion (f : X.left.presheaf.stalk (ratPointImage x)) :
    discChange hs ht R (PowerSeries.map (algebraMap k R) (ht.expansion f)) =
      PowerSeries.map (algebraMap k R) (hs.expansion f) := by
  rw [discChange_apply, expansion_eq_subst hs ht f]
  exact (PowerSeries.map_subst (a := hs.expansion t)
    (.of_constantCoeff_zero' (constantCoeff_expansion hs ht)) (ht.expansion f)).symm

theorem discChange_comp : (discChange ht hs R).comp (discChange hs ht R) = .id k _ := by
  refine AlgHom.ext fun f => ?_
  rw [AlgHom.comp_apply, discChange_apply hs ht, discChange_apply,
    PowerSeries.subst_comp_subst_apply (hasSubst_map hs ht R) (hasSubst_map ht hs R),
    ← discChange_apply ht hs R (PowerSeries.map (algebraMap k R) (hs.expansion t)),
    discChange_map_expansion, ht.expansion_self, PowerSeries.map_X, PowerSeries.X_subst]
  rfl

/-- The substitution carries the one family of discs to the other. -/
theorem algHomEquivSpec_discChange_comp :
    (algHomEquivSpec (discChange hs ht R) : discOver k R ⟶ discOver k R) ≫ discMapOver ht R =
      discMapOver hs R := by
  apply CartesianMonoidalCategory.hom_ext
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_fst _ _)).trans
      (Eq.trans (Over.OverMorphism.ext ?_) (lift_fst _ _).symm))
    change Spec.map _ ≫ Spec.map _ ≫ Spec.map _ ≫ _ = Spec.map _ ≫ Spec.map _ ≫ _
    rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
    exact congrArg (fun φ => Spec.map φ ≫ _)
      (CommRingCat.hom_ext (RingHom.ext (discChange_map_expansion hs ht R)))
  · refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (lift_snd _ _)).trans
      (Eq.trans (Over.OverMorphism.ext ?_) (lift_snd _ _).symm))
    change Spec.map _ ≫ Spec.map _ = Spec.map _
    rw [← Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun r =>
      AlgHom.commutes (PowerSeries.substAlgHom (R := R) (hasSubst_map hs ht R)) r))

/-- The variable stays invertible on the punctured disc. -/
theorem isUnit_discChange_X :
    IsUnit (((IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)).comp (discChange hs ht R))
      PowerSeries.X) := by
  obtain ⟨a, ha⟩ : t ∣ s := by
    rw [← Ideal.mem_span_singleton, ht.span_eq, ← hs.span_eq]
    exact Ideal.mem_span_singleton_self s
  have h : PowerSeries.X = hs.expansion t * hs.expansion a := by
    rw [← map_mul, ← ha, hs.expansion_self]
  have h' := congrArg (fun f => algebraMap R⟦X⟧ (LaurentSeries R)
    (PowerSeries.map (algebraMap k R) f)) h
  simp only [map_mul, PowerSeries.map_X] at h'
  have hX : IsUnit (algebraMap R⟦X⟧ (LaurentSeries R) PowerSeries.X) :=
    IsLocalization.map_units (LaurentSeries R)
      (⟨PowerSeries.X, 1, pow_one _⟩ : Submonoid.powers (PowerSeries.X : R⟦X⟧))
  rw [AlgHom.comp_apply, discChange_apply, PowerSeries.subst_X (hasSubst_map hs ht R)]
  exact isUnit_of_mul_isUnit_left (h' ▸ hX)

/-- **Two uniformisers at a point** give families of discs that differ by an automorphism of the
disc, which restricts to one of the punctured disc. -/
theorem exists_disc_iso :
    ∃ (e : discOver k R ≅ discOver k R) (e' : puncturedDiscOver k R ≅ puncturedDiscOver k R),
      e'.hom ≫ puncturedDiscInclusion k R = puncturedDiscInclusion k R ≫ e.hom ∧
        e.hom ≫ discMapOver ht R = discMapOver hs R := by
  obtain ⟨ψ, hψ⟩ := exists_algHom_away (K := LaurentSeries R) _ (isUnit_discChange_X hs ht R)
  obtain ⟨ψ', hψ'⟩ := exists_algHom_away (K := LaurentSeries R) _ (isUnit_discChange_X ht hs R)
  have hcomp {ψ ψ' : LaurentSeries R →ₐ[k] LaurentSeries R}
      {s t : X.left.presheaf.stalk (ratPointImage x)} (hs : IsUniformizerAt x s)
      (ht : IsUniformizerAt x t)
      (h : ψ.comp (IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)) =
        (IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)).comp (discChange hs ht R))
      (h' : ψ'.comp (IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)) =
        (IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)).comp (discChange ht hs R)) :
      ψ'.comp ψ = .id k _ := by
    have h₁ : (ψ'.comp ψ).comp (IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R)) =
        IsScalarTower.toAlgHom k R⟦X⟧ (LaurentSeries R) := by
      rw [AlgHom.comp_assoc, h, ← AlgHom.comp_assoc, h', AlgHom.comp_assoc, discChange_comp,
        AlgHom.comp_id]
    exact AlgHom.coe_ringHom_injective (IsLocalization.ringHom_ext
      (Submonoid.powers (PowerSeries.X : R⟦X⟧)) (congrArg AlgHom.toRingHom h₁))
  have hid {A : Type u} [CommRing A] [Algebra k A] {φ φ' : A →ₐ[k] A} (h : φ.comp φ' = .id k A) :
      algHomEquivSpec φ ≫ algHomEquivSpec φ' = 𝟙 _ := by
    rw [← algHomEquivSpec_comp, h, algHomEquivSpec_id]
  refine ⟨⟨algHomEquivSpec (discChange hs ht R), algHomEquivSpec (discChange ht hs R), ?_, ?_⟩,
    ⟨algHomEquivSpec ψ, algHomEquivSpec ψ', ?_, ?_⟩, ?_,
    algHomEquivSpec_discChange_comp hs ht R⟩
  · exact hid (discChange_comp ht hs R)
  · exact hid (discChange_comp hs ht R)
  · exact hid (hcomp ht hs hψ' hψ)
  · exact hid (hcomp hs ht hψ hψ')
  · exact (algHomEquivSpec_comp _ _).symm.trans
      ((congrArg algHomEquivSpec hψ).trans (algHomEquivSpec_comp _ _))

end AlgebraicGeometry.IsUniformizerAt
