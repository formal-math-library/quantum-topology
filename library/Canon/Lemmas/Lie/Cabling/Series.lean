import Mathlib.RingTheory.PowerSeries.Inverse
import Canon.Lemmas.Lie.Cabling.Pull
import Canon.Lemmas.PowerSeries.EqBelow

/-!
# Cabling of series over the tensor powers of the universal enveloping algebra

The cabling maps `UniversalEnvelopingAlgebra.pull` act on the series with coefficients in the
tensor powers of `U(g)`, coefficient by coefficient.  This file transfers their calculus to
series: functoriality, locality and sliding, and the invariance of the coefficients of products,
inverses and cabled copies.  It then gives the first properties of the twist of a series of the
third tensor power by an invertible series of the tensor square: its image under a cabling map,
twisting by `1` and by a product, and the invariance of its coefficients.
-/

open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable (k : Type u) [CommRing k] (g : Type v) [LieRing g] [LieAlgebra k g]

section Series

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype μ]
  [DecidableEq μ]

/-- Cabling maps of series compose like the partial maps of index types. -/
theorem map_pull_map_pull (f : κ → Option ι) (e : μ → Option κ)
    (x : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g e).toRingHom (PowerSeries.map (pull k g f).toRingHom x) =
      PowerSeries.map (pull k g (fun c => (e c).bind f)).toRingHom x := by
  ext n
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact pull_pull k g f e _

/-- The cabling map of the identity is the identity on series. -/
theorem map_pull_some (x : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :
    PowerSeries.map (pull k g (some : ι → Option ι)).toRingHom x = x := by
  ext n
  rw [PowerSeries.coeff_map]
  exact pull_some k g _

/-- On a series fixed by the cabling map of `σ`, a cabling map may be composed with `σ`. -/
theorem map_pull_bind_of_map_pull_eq {σ : ι → Option ι}
    {x : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)}
    (h : PowerSeries.map (pull k g σ).toRingHom x = x) (e : κ → Option ι) :
    PowerSeries.map (pull k g (fun c => (e c).bind σ)).toRingHom x =
      PowerSeries.map (pull k g e).toRingHom x := by
  rw [← map_pull_map_pull, h]

/-- Locality for series: series cabled along partial maps with disjoint supports commute. -/
theorem commute_map_pull_map_pull_of_disjoint (f : μ → Option ι) (e : μ → Option κ)
    (h : ∀ a, f a = none ∨ e a = none)
    (y : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))
    (x : PowerSeries (⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g)) :
    Commute (PowerSeries.map (pull k g f).toRingHom y)
      (PowerSeries.map (pull k g e).toRingHom x) := by
  refine PowerSeries.commute_of_forall_commute_coeff fun i j => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact commute_pull_pull_of_disjoint k g f e h _ _

/-- Sliding for series: a series cabled along `f` commutes with every series with invariant
coefficients placed, along `e`, on factors that all lie over the one factor `j`. -/
theorem commute_map_pull_map_pull_of_fibre (f : μ → Option ι) (e : μ → Option κ) (j : ι)
    (h : ∀ a, e a ≠ none → f a = some j)
    (y : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))
    {x : PowerSeries (⨂[k] (_ : κ), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ n, PowerSeries.coeff n x ∈ invariantsOn k g κ) :
    Commute (PowerSeries.map (pull k g f).toRingHom y)
      (PowerSeries.map (pull k g e).toRingHom x) := by
  refine PowerSeries.commute_of_forall_commute_coeff fun i i' => ?_
  rw [PowerSeries.coeff_map, PowerSeries.coeff_map]
  exact commute_pull_pull_of_fibre k g f e j h _ (hx i')

/-- The cabling maps preserve the series with invariant coefficients. -/
theorem coeff_map_pull_mem_invariantsOn (f : κ → Option ι)
    {x : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ n, PowerSeries.coeff n x ∈ invariantsOn k g ι) (n : ℕ) :
    PowerSeries.coeff n (PowerSeries.map (pull k g f).toRingHom x) ∈ invariantsOn k g κ := by
  rw [PowerSeries.coeff_map]
  exact pull_mem_invariantsOn k g f (hx n)

/-- The product of two series with invariant coefficients has invariant coefficients. -/
theorem coeff_mul_mem_invariantsOn
    {x y : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ n, PowerSeries.coeff n x ∈ invariantsOn k g ι)
    (hy : ∀ n, PowerSeries.coeff n y ∈ invariantsOn k g ι) (n : ℕ) :
    PowerSeries.coeff n (x * y) ∈ invariantsOn k g ι :=
  PowerSeries.coeff_mul_mem (S := (invariantsOn k g ι).toSubring) hx hy n

/-- The inverse of an invertible series with invariant coefficients has invariant
coefficients. -/
theorem coeff_inv_mem_invariantsOn
    {F : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ}
    (hF : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) ∈ invariantsOn k g ι)
    (n : ℕ) :
    PowerSeries.coeff n
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g))ˣ) :
        PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) ∈ invariantsOn k g ι := by
  rw [invariantsOn, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨z, rfl⟩
  have h : Commute (PowerSeries.C (legSumOn k g ι Finset.univ z))
      (F : PowerSeries (⨂[k] (_ : ι), UniversalEnvelopingAlgebra k g)) :=
    PowerSeries.commute_C_iff_forall_coeff.mpr fun m =>
      commute_legSumOn_univ_of_mem_invariantsOn k g (hF m) z
  exact (PowerSeries.commute_C_iff_forall_coeff.mp h.units_inv_right n).eq

end Series

section Twist

/-- The twist by the inverse of `F` is `F₂₃ · (id ⊗ Δ)(F) · Φ · (Δ ⊗ id)(F)⁻¹ · F₁₂⁻¹`. -/
theorem twistedAssociator_inv
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g F⁻¹ Φ =
      PowerSeries.map (legs k g (Fin.succEmb 2)).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comulAt k g 1).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) * Φ *
        PowerSeries.map (comulAt k g 0).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (legs k g Fin.castSuccEmb).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  unfold twistedAssociator
  rw [inv_inv]

/-- The image of a twist under a cabling map is a product of five factors: images of the twisting
series and of its inverse under four cabling maps, around the image of the twisted series. -/
theorem map_pull_twistedAssociator {κ : Type*} [Fintype κ] [DecidableEq κ] (e : κ → Option (Fin 3))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g))
    {e₁ e₂ e₄ e₅ : κ → Option (Fin 2)}
    (h₁ : (fun c => (e c).bind (![none, some 0, some 1] : Fin 3 → Option (Fin 2))) = e₁)
    (h₂ : (fun c => (e c).bind (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))) = e₂)
    (h₄ : (fun c => (e c).bind (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))) = e₄)
    (h₅ : (fun c => (e c).bind (![some 0, some 1, none] : Fin 3 → Option (Fin 2))) = e₅) :
    PowerSeries.map (pull k g e).toRingHom (twistedAssociator k g F⁻¹ Φ) =
      PowerSeries.map (pull k g e₁).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (pull k g e₂).toRingHom
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (pull k g e).toRingHom Φ *
        PowerSeries.map (pull k g e₄).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (pull k g e₅).toRingHom
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
            PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  subst h₁ h₂ h₄ h₅
  rw [twistedAssociator_inv]
  rw [legs_succEmb_two, comulAt_one_two, comulAt_zero_two, legs_castSuccEmb_two, map_mul,
    map_mul, map_mul, map_mul, map_pull_map_pull, map_pull_map_pull, map_pull_map_pull,
    map_pull_map_pull]

/-- Twisting by `1` changes nothing. -/
theorem twistedAssociator_one (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g 1 Φ = Φ := by
  unfold twistedAssociator
  rw [inv_one, Units.val_one, map_one, map_one, map_one, map_one, one_mul, one_mul, mul_one,
    mul_one]

/-- Twisting by a product `G * F`, with `F` of invariant coefficients, is twisting by `F` and
then by `G`. -/
theorem twistedAssociator_mul
    (G F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (hF : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    (Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)) :
    twistedAssociator k g (G * F)⁻¹ Φ = twistedAssociator k g G⁻¹ (twistedAssociator k g F⁻¹ Φ) :=
        by
  have c1 : Commute
      (PowerSeries.map (pull k g (![some 0, some 1, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (G : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![none, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (1 : Fin 2) (by decide) _ hF
  have c2 : Commute
      (PowerSeries.map (pull k g (![some 0, some 0, some 1] : Fin 3 → Option (Fin 2))).toRingHom
        ((G⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
      (PowerSeries.map (pull k g (![some 0, some 1, none] : Fin 3 → Option (Fin 2))).toRingHom
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) :
          PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) :=
    commute_map_pull_map_pull_of_fibre k g _ _ (0 : Fin 2) (by decide) _
      (coeff_inv_mem_invariantsOn k g hF)
  simp only [twistedAssociator_inv]
  rw [legs_succEmb_two, comulAt_one_two, comulAt_zero_two, legs_castSuccEmb_two, mul_inv_rev,
    Units.val_mul, Units.val_mul, map_mul, map_mul, map_mul, map_mul]
  simp only [mul_assoc]
  rw [c1.symm.left_comm, c2.left_comm]

/-- The twist of a series with invariant coefficients by a series with invariant coefficients has
invariant coefficients. -/
theorem coeff_twistedAssociator_mem_invariants
    {F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ}
    (hF : ∀ n, PowerSeries.coeff n
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) ∈ invariants k g 2)
    {Φ : PowerSeries (⨂[k] (_ : Fin 3), UniversalEnvelopingAlgebra k g)}
    (hΦ : ∀ n, PowerSeries.coeff n Φ ∈ invariants k g 3) (n : ℕ) :
    PowerSeries.coeff n (twistedAssociator k g F⁻¹ Φ) ∈ invariants k g 3 := by
  have hF' := coeff_inv_mem_invariantsOn k g hF
  simp only [twistedAssociator_inv]
  rw [legs_succEmb_two, comulAt_one_two, comulAt_zero_two, legs_castSuccEmb_two]
  exact coeff_mul_mem_invariantsOn k g
    (coeff_mul_mem_invariantsOn k g
      (coeff_mul_mem_invariantsOn k g
        (coeff_mul_mem_invariantsOn k g (coeff_map_pull_mem_invariantsOn k g _ hF)
          (coeff_map_pull_mem_invariantsOn k g _ hF)) hΦ)
      (coeff_map_pull_mem_invariantsOn k g _ hF'))
    (coeff_map_pull_mem_invariantsOn k g _ hF') n

end Twist

end UniversalEnvelopingAlgebra
