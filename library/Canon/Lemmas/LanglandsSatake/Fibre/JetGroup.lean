import Canon.Lemmas.LanglandsSatake.Fibre.JetMultiplication
import Mathlib.RingTheory.HopfAlgebra.Convolution

/-!
# The jets form a group

A family of jets of order `m` is a point of the group in truncated series, and the product of two
families is their product as points.  So a family has an inverse, and the map of pairs of jets to
(product, second jet) is an automorphism.

## Main definitions

* `LanglandsSatake.jetHom`: the point in truncated series of a family of jets.

## Main results

* `LanglandsSatake.exists_pairShear`: the automorphism of the pairs of jets.
-/

noncomputable section

universe u

open AlgebraicGeometry TensorProduct WithConv

namespace LanglandsSatake

variable {k H : Type u} [CommRing k] [CommRing H] {m : ℕ} {C : Type u} [CommRing C] [Algebra k C]

/-- The truncated series over an algebra. -/
abbrev TruncatedSeries (C : Type u) [CommRing C] (m : ℕ) :=
  PowerSeries C ⧸ Ideal.span {(PowerSeries.X : PowerSeries C) ^ m}

/-- Truncated series are equal when the coefficients below the order are. -/
theorem mk_eq_mk_iff_coeff {f g : PowerSeries C} :
    (Ideal.Quotient.mk _ f : TruncatedSeries C m) = Ideal.Quotient.mk _ g ↔
      ∀ n < m, PowerSeries.coeff n f = PowerSeries.coeff n g := by
  rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, Ideal.mem_span_singleton, PowerSeries.X_pow_dvd_iff]
  simp [sub_eq_zero]

variable [Bialgebra k H]

/-- The point in truncated series of a family of jets. -/
def jetHom (φ : JetAlgebra k H m →ₐ[k] C) : H →ₐ[k] TruncatedSeries C m :=
  AlgHom.ofLinearMap ((Ideal.Quotient.mkₐ k _).toLinearMap ∘ₗ jetSeries φ)
    (by
      change _ = Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries C) ^ m}) 1
      exact mk_eq_mk_iff_coeff.2 fun n hn => by
        simp [jetSeries, JetAlgebra.coordinate_one hn, PowerSeries.coeff_one])
    fun a b => by
      change Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : PowerSeries C) ^ m})
        (jetSeries φ (a * b)) = Ideal.Quotient.mk _ (jetSeries φ a) * Ideal.Quotient.mk _
          (jetSeries φ b)
      rw [← map_mul]
      exact mk_eq_mk_iff_coeff.2 fun n hn => coeff_jetSeries_mul φ a b hn

theorem jetHom_apply (φ : JetAlgebra k H m →ₐ[k] C) (a : H) :
    jetHom φ a = Ideal.Quotient.mk _ (jetSeries φ a) :=
  rfl

/-- A family of jets is determined by its point. -/
theorem jetHom_injective :
    Function.Injective (jetHom : (JetAlgebra k H m →ₐ[k] C) → H →ₐ[k] TruncatedSeries C m) :=
  fun φ φ' h => JetAlgebra.algHom_ext fun a n hn => by
    simpa [jetSeries] using mk_eq_mk_iff_coeff.1 (DFunLike.congr_fun h a) n hn

/-- Every point is that of a family of jets. -/
theorem jetHom_surjective :
    Function.Surjective (jetHom : (JetAlgebra k H m →ₐ[k] C) → H →ₐ[k] TruncatedSeries C m) := by
  intro g
  choose Ψ hΨ using fun a => Ideal.Quotient.mk_surjective (g a)
  obtain ⟨φ, hφ⟩ := JetAlgebra.exists_of_truncated (m := m) Ψ
    (fun a b n hn => by
      rw [← map_add]
      exact mk_eq_mk_iff_coeff.1 (by rw [map_add, hΨ, hΨ, hΨ, map_add]) n hn)
    (fun (c : k) a n hn => by
      rw [Algebra.smul_def c (PowerSeries.coeff n _), ← PowerSeries.coeff_C_mul,
        ← PowerSeries.algebraMap_apply, ← Algebra.smul_def]
      refine mk_eq_mk_iff_coeff.1 ?_ n hn
      rw [hΨ, map_smul, ← hΨ a]
      rfl)
    (fun n hn => mk_eq_mk_iff_coeff.1 (by rw [hΨ, map_one, map_one]) n hn)
    (fun a b n hn => mk_eq_mk_iff_coeff.1 (by rw [hΨ, map_mul, map_mul, hΨ, hΨ]) n hn)
  refine ⟨φ, AlgHom.ext fun a => ?_⟩
  rw [jetHom_apply, ← hΨ a]
  exact mk_eq_mk_iff_coeff.2 fun n hn => by simp [jetSeries, hφ a n hn]

/-- The product of two points is the series product on the comultiplication. -/
theorem jetHom_mul_apply (φ₁ φ₂ : JetAlgebra k H m →ₐ[k] C) (a : H) :
    (toConv (jetHom φ₁) * toConv (jetHom φ₂)).ofConv a =
      Ideal.Quotient.mk _ (jetSeriesProduct φ₁ φ₂ (Coalgebra.comul (R := k) a)) := by
  rw [AlgHom.convMul_apply]
  induction Coalgebra.comul (R := k) a using TensorProduct.induction_on with
  | zero => simp
  | add u v hu hv => simp only [map_add, hu, hv]
  | tmul x y => simp [jetSeriesProduct, jetHom_apply]

/-- A family of jets is a product of two exactly when its point is. -/
theorem toConv_jetHom_eq_mul_iff (φ φ₁ φ₂ : JetAlgebra k H m →ₐ[k] C) :
    toConv (jetHom φ) = toConv (jetHom φ₁) * toConv (jetHom φ₂) ↔
      ∀ a, ∀ n < m, φ (JetAlgebra.coordinate a n) =
        PowerSeries.coeff n (jetSeriesProduct φ₁ φ₂ (Coalgebra.comul (R := k) a)) := by
  rw [← WithConv.ofConv_injective.eq_iff, AlgHom.ext_iff]
  refine forall_congr' fun a => ?_
  rw [jetHom_mul_apply, ofConv_toConv, jetHom_apply, mk_eq_mk_iff_coeff]
  simp [jetSeries]

section Hopf

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {m : ℕ} (N : ℕ)

/-- Points of families of jets can be divided. -/
theorem exists_toConv_jetHom_mul_eq {C : Type u} [CommRing C] [Algebra k C]
    (φ φ₂ : JetAlgebra k H m →ₐ[k] C) :
    IsUnit (toConv (jetHom φ₂)) ∧
      ∃ α, toConv (jetHom α) * toConv (jetHom φ₂) = toConv (jetHom φ) := by
  let u := HopfAlgebra.Points.ofAlgHom k H (jetHom φ₂ : H →ₐ[k] TruncatedSeries C m)
  have hu : u.val = toConv (jetHom φ₂) := rfl
  obtain ⟨α, hα⟩ := jetHom_surjective (toConv (jetHom φ) * (u⁻¹).val).ofConv
  refine ⟨hu ▸ u.isUnit, α, ?_⟩
  rw [← hu, hα, toConv_ofConv]
  exact Units.inv_mul_cancel_right _ u

/-- For a product `Δ` of `ι₁` and `ι₂` there is a family `α` such that maps moving `ι₁` to `Δ`,
or to `α`, and fixing `ι₂` undo each other on `ι₁`. -/
theorem exists_shear_inverse {C : Type u} [CommRing C] [Algebra k C]
    (ι₁ ι₂ Δ : JetAlgebra k H (2 * N) →ₐ[k] C)
    (hΔ : ∀ a, ∀ n < 2 * N, Δ (JetAlgebra.coordinate a n) = PowerSeries.coeff n
      (jetSeriesProduct ι₁ ι₂ (Coalgebra.comul (R := k) a))) :
    ∃ α : JetAlgebra k H (2 * N) →ₐ[k] C, ∀ s t : C →ₐ[k] C, s.comp ι₁ = Δ → s.comp ι₂ = ι₂ →
      t.comp ι₁ = α → t.comp ι₂ = ι₂ → t.comp Δ = ι₁ ∧ s.comp α = ι₁ := by
  obtain ⟨hu, α, hα'⟩ := exists_toConv_jetHom_mul_eq ι₁ ι₂
  refine ⟨α, fun s t hs₁ hs₂ ht₁ ht₂ => ⟨?_, ?_⟩⟩
  · refine jetHom_injective (congrArg ofConv (?_ :
      toConv (jetHom (t.comp Δ)) = toConv (jetHom ι₁)))
    rw [← hα', toConv_jetHom_eq_mul_iff]
    intro a n hn
    rw [AlgHom.comp_apply, hΔ a n hn, map_coeff_jetSeriesProduct N, ht₁, ht₂]
  · refine jetHom_injective (congrArg ofConv (?_ :
      toConv (jetHom (s.comp α)) = toConv (jetHom ι₁)))
    have h₁ : toConv (jetHom Δ) = toConv (jetHom (s.comp α)) * toConv (jetHom ι₂) := by
      rw [toConv_jetHom_eq_mul_iff]
      intro a n hn
      rw [← hs₁, AlgHom.comp_apply, (toConv_jetHom_eq_mul_iff ι₁ α ι₂).1 hα'.symm a n hn,
        map_coeff_jetSeriesProduct N, hs₂]
    exact hu.mul_left_injective (h₁.symm.trans ((toConv_jetHom_eq_mul_iff _ _ _).2 hΔ))

/-- **The shear of the pairs of jets**: with `Δ` the product of the two jets, an automorphism of
the pairs taking the first jet to `Δ`. -/
theorem exists_pairShear (Δ : JetAlgebra k H (2 * N) →ₐ[k]
      JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))
    (hΔ : ∀ a, ∀ n < 2 * N, Δ (JetAlgebra.coordinate a n) = PowerSeries.coeff n
      (jetSeriesProduct Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight
        (Coalgebra.comul (R := k) a))) :
    ∃ σ : (JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) ≃ₐ[k]
        JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N),
      σ.toAlgHom.comp Algebra.TensorProduct.includeLeft = Δ := by
  obtain ⟨α, hα⟩ := exists_shear_inverse N
    (C := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N))
    Algebra.TensorProduct.includeLeft Algebra.TensorProduct.includeRight Δ hΔ
  let s := Algebra.TensorProduct.lift Δ Algebra.TensorProduct.includeRight fun _ _ =>
    Commute.all (S := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) _ _
  let t := Algebra.TensorProduct.lift α Algebra.TensorProduct.includeRight fun _ _ =>
    Commute.all (S := JetAlgebra k H (2 * N) ⊗[k] JetAlgebra k H (2 * N)) _ _
  have hs : s.comp Algebra.TensorProduct.includeLeft = Δ := AlgHom.ext fun x => by simp [s]
  have ht : t.comp Algebra.TensorProduct.includeLeft = α := AlgHom.ext fun x => by simp [t]
  have hs₂ : s.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight :=
    AlgHom.ext fun x => by simp [s]
  have ht₂ : t.comp Algebra.TensorProduct.includeRight = Algebra.TensorProduct.includeRight :=
    AlgHom.ext fun x => by simp [t]
  obtain ⟨h₁, h₂⟩ := hα s t hs hs₂ ht ht₂
  refine ⟨AlgEquiv.ofAlgHom s t ?_ ?_, hs⟩
  · refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, ht, h₂]
      rfl
    · refine AlgHom.ext fun x => ?_
      exact (congrArg s (DFunLike.congr_fun ht₂ x)).trans (DFunLike.congr_fun hs₂ x)
  · refine Algebra.TensorProduct.ext ?_ ?_
    · rw [AlgHom.comp_assoc, hs, h₁]
      rfl
    · refine AlgHom.ext fun x => ?_
      exact (congrArg t (DFunLike.congr_fun hs₂ x)).trans (DFunLike.congr_fun ht₂ x)

end Hopf

end LanglandsSatake

end
