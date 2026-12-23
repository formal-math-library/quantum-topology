import Canon.Hadic.Quasitriangular
import Canon.Lemmas.DrinfeldCategory.QuasitriangularTwist
import Canon.Lemmas.Hadic.TripleTensor
import Canon.Lemmas.PowerSeries.Conjugacy

/-!
# A deformed coproduct on `U(g)[[h]]` is a twist of the cocommutative coproduct

Let `g` be a Lie algebra over a commutative ring `k` such that every derivation of `g` into the
tensor square of `U = U(g)`, for the diagonal adjoint action, is inner (the first Whitehead
lemma).  Let `Δ'` be a coassociative coproduct on `U[[h]]` over `k⟦X⟧` that reduces to the
cocommutative coproduct `Δ` of `U` modulo `h` and has the counit of `U` as a counit.  Then there
is an invertible series `F` in `(U ⊗ U)[[h]]` with constant term `1`, sent to `1` by the counit
applied in either factor, such that `Δ'(x) = F Δ(x) F⁻¹`; and for a universal R-matrix `R` of
`Δ'` with constant term `1` the pair of `F` and `R` is a quasitriangular twist of `Δ`.

## Main results

* `UniversalEnvelopingAlgebra.exists_unit_comul_twist`: the twist `F`, for a deformation of
  the coproduct given on `U` as an algebra map into `(U ⊗ U)[[h]]`.
* `UniversalEnvelopingAlgebra.tensorSquare_comul_eq`: from `U` to `U[[h]]`.
* `UniversalEnvelopingAlgebra.exists_isQuasitriangularTwist`: the statement above, the counit
  condition being stated on the series of `Δ'(x)` for `x` in `g`.
-/

open PowerSeries
open scoped TensorProduct

namespace UniversalEnvelopingAlgebra

universe u v

variable {k : Type u} [CommRing k] {g : Type v} [LieRing g] [LieAlgebra k g]

/-- A series over the `n`-th tensor power with invariant coefficients, placed along a cabling
map on factors that all lie over one factor, is central. -/
private theorem commute_map_pull_of_invariant {m n : ℕ} (e : Fin n → Option (Fin m)) (j : Fin n)
    (h : ∀ a, e a ≠ none → a =
        j) {x : PowerSeries (⨂[k] (_ : Fin m), UniversalEnvelopingAlgebra k g)}
    (hx : ∀ d,
        PowerSeries.coeff d x ∈ invariants k g m) (y : PowerSeries
        (⨂[k] (_ : Fin n), UniversalEnvelopingAlgebra k g)) :
    Commute y (PowerSeries.map (pull k g e).toRingHom x) := by
  have := commute_map_pull_map_pull_of_fibre k g (some : Fin n → Option (Fin n)) e j
    (fun a ha => by rw [h a ha]) y hx
  rwa [map_pull_some] at this

/-- The counit applied in a factor sends a series that intertwines a deformation of the
coproduct with the coproduct to a series with invariant coefficients. -/
private theorem coeff_map_counitAt_mem_invariants (D :
    (UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries
    (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) (i : Fin 2)
    (hε : ∀ x : g, PowerSeries.map (counitAt k g i).toRingHom (D (ι k x)) =
      PowerSeries.C (counitAt k g i (diag k g 2 x)))
    (hF : ∀ x : g, D (ι k x) * F = F * PowerSeries.C (diag k g 2 x)) (d : ℕ) :
    PowerSeries.coeff d (PowerSeries.map (counitAt k g i).toRingHom F) ∈ invariants k g 1 := by
  rw [invariants, Subalgebra.mem_centralizer_iff]
  rintro _ ⟨x, rfl⟩
  have hd : counitAt k g i (diag k g 2 x) = diag k g 1 x := by
    rw [counitAt_eq_pull]
    exact pull_diag k g _ (fun a => Option.some_ne_none _) x
  have e := congrArg (PowerSeries.map (counitAt k g i).toRingHom) (hF x)
  rw [map_mul, map_mul, hε x, PowerSeries.map_C] at e
  change PowerSeries.C (counitAt k g i (diag k g 2 x)) * _ =
    _ * PowerSeries.C (counitAt k g i (diag k g 2 x)) at e
  rw [hd] at e
  exact (PowerSeries.commute_C_iff_forall_coeff.mp e d).eq

/-- **The coproduct twist.**  If every derivation of `g` into `U ⊗ U`, for the diagonal adjoint
action, is inner, then every algebra map `D : U → (U ⊗ U)[[h]]` that is the coproduct of `U`
modulo `h` and that the counit applied in either factor sends to the inclusion of `U` is
conjugate to the coproduct by an invertible series `F` with constant term `1` that the counit
applied in either factor sends to `1`. -/
theorem exists_unit_comul_twist
    (hW : ∀ δ : g →ₗ[k] (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      (∀ x y, δ ⁅x, y⁆ = (diag k g 2 x * δ y - δ y * diag k g 2 x) -
        (diag k g 2 y * δ x - δ x * diag k g 2 y)) →
        ∃ a : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g), ∀ x, δ x = diag k g 2 x * a - a *
            diag k g 2 x)
    (D : (UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (hD0 : ∀ x : g, PowerSeries.coeff 0 (D (ι k x)) = diag k g 2 x)
    (hε : ∀ (i : Fin 2) (x : g), PowerSeries.map (counitAt k g i).toRingHom (D (ι k x)) =
      PowerSeries.C (counitAt k g i (diag k g 2 x))) :
    ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
        PowerSeries.coeff 0 (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        1 ∧
      (∀ i : Fin 2,
          PowerSeries.map (counitAt k g i).toRingHom (F : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1) ∧
      ∀ a : (UniversalEnvelopingAlgebra k g), D a *
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
          (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (comul k g a) := by
  obtain ⟨F', hF'0, hF'⟩ := PowerSeries.exists_unit_algHom_mul_eq_mul_C_lift (diag k g 2) hW D hD0
  have hF'ι : ∀ x : g, D (ι k x) *
      (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (diag k g 2 x) := fun x => by
    have := hF' (ι k x)
    rwa [lift_ι_apply] at this
  -- the two partial counits of `F'` have invariant coefficients
  have hu0 :=
      coeff_map_counitAt_mem_invariants D (F' : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) 0 (hε 0) hF'ι
  have hu1 :=
      coeff_map_counitAt_mem_invariants D (F' : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) 1 (hε 1) hF'ι
  -- the three correcting series, as units
  let p0 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    PowerSeries.map (pull k g (![some 0, none] : Fin 2 → Option (Fin 2))).toRingHom
  let p1 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    PowerSeries.map (pull k g (![none, some 1] : Fin 2 → Option (Fin 2))).toRingHom
  let pc : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    PowerSeries.map (pull k g (![none, none] : Fin 2 → Option (Fin 2))).toRingHom
  -- they are central
  have hc0 : ∀ y : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      Commute y (p0 (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
    intro y
    have h := commute_map_pull_of_invariant (![some 0, none] : Fin 2 → Option (Fin 1)) 0
      (by decide) hu1 y
    rwa [counitAt_eq_pull, map_pull_map_pull,
      show (fun c => ((![some 0, none] : Fin 2 → Option (Fin 1)) c).bind
        fun a : Fin 1 => some ((1 : Fin 2).succAbove a)) =
          (![some 0, none] : Fin 2 → Option (Fin 2)) from by decide] at h
  have hc1 : ∀ y : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      Commute y (p1 (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
    intro y
    have h := commute_map_pull_of_invariant (![none, some 0] : Fin 2 → Option (Fin 1)) 1
      (by decide) hu0 y
    rwa [counitAt_eq_pull, map_pull_map_pull,
      show (fun c => ((![none, some 0] : Fin 2 → Option (Fin 1)) c).bind
        fun a : Fin 1 => some ((0 : Fin 2).succAbove a)) =
          (![none, some 1] : Fin 2 → Option (Fin 2)) from by decide] at h
  have hcc : ∀ y : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      Commute y (pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
    intro y
    have h := commute_map_pull_map_pull_of_disjoint k g (some : Fin 2 → Option (Fin 2))
      (![none, none] : Fin 2 →
          Option (Fin 2)) (by decide) y (F' : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    rwa [map_pull_some] at h
  let G0 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
      Units.map (p0 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) F'
  let G1 : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
      Units.map (p1 : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) F'
  let Cc : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ :=
      Units.map (pc : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →*
      PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) F'
  have hG0 : ((G0⁻¹ : (PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      p0 ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := rfl
  have hG1 : ((G1⁻¹ : (PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      p1 ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := rfl
  have hCc : (Cc : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := rfl
  have hval : ((F' * G0⁻¹ * G1⁻¹ *
      Cc : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p0 ((F'⁻¹ : (PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        p1 ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
            pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := rfl
  refine ⟨F' * G0⁻¹ * G1⁻¹ * Cc, ?_, ?_, ?_⟩
  · -- the constant term
    have h0 : PowerSeries.constantCoeff (F' : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, hF'0]
    have h0' : PowerSeries.constantCoeff ((F'⁻¹ : (PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) = 1 :=
      PowerSeries.constantCoeff_inv_of_constantCoeff_eq_one F' h0
    have hmap : ∀ (φ : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) →+*
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) (x : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)),
        PowerSeries.constantCoeff x = 1 → PowerSeries.constantCoeff (PowerSeries.map φ x) = 1 :=
      fun φ x hx => by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_map,
          PowerSeries.coeff_zero_eq_constantCoeff_apply, hx, map_one]
    rw [hval, PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, map_mul, map_mul, h0,
      hmap _ _ h0', hmap _ _ h0', hmap _ _ h0, mul_one, mul_one, mul_one]
  · -- the two counits
    have hcen : ∀ y : PowerSeries (⨂[k] (_ : Fin 1), UniversalEnvelopingAlgebra k g), Commute y
        (PowerSeries.map (counitAt k g 0).toRingHom (F' : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
      intro y
      have h := commute_map_pull_of_invariant (some : Fin 1 → Option (Fin 1)) 0
        (fun a _ => Subsingleton.elim a 0) hu0 y
      rwa [map_pull_some] at h
    intro i
    rw [hval, map_mul, map_mul, map_mul]
    fin_cases i
    · -- `(ε ⊗ id)`
      have e0 : PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom
          (p0 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
          PowerSeries.map (pull k g (![none] : Fin 1 → Option (Fin 2))).toRingHom
            ((F'⁻¹ : (PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        rw [counitAt_eq_pull, map_pull_map_pull]
        exact congrArg (fun e => PowerSeries.map (pull k g e).toRingHom
          ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (by decide)
      have e1 : PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom
          (p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
          PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom
            ((F'⁻¹ : (PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        rw [counitAt_eq_pull, map_pull_map_pull]
        exact congrArg (fun e => PowerSeries.map (pull k g e).toRingHom
          ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (by decide)
      have ec : PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom
          (pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
          PowerSeries.map (pull k g (![none] : Fin 1 → Option (Fin 2))).toRingHom
            (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        rw [counitAt_eq_pull, map_pull_map_pull]
        exact congrArg (fun e => PowerSeries.map (pull k g e).toRingHom
          (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (by decide)
      change PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom (F' : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom
          (p0 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom
          (p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (counitAt k g (0 : Fin 2)).toRingHom (pc (F' : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) = 1
      have hswap := (hcen (PowerSeries.map (pull k g (![none] : Fin 1 → Option (Fin 2))).toRingHom
        ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))).eq
      rw [e0, e1, ec, ← hswap, mul_assoc, mul_assoc, PowerSeries.map_mul_map_inv_mul,
        PowerSeries.map_inv_mul_map]
    · -- `(id ⊗ ε)`
      have e0 : PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom
          (p0 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
          PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom
            ((F'⁻¹ : (PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        rw [counitAt_eq_pull, map_pull_map_pull]
        exact congrArg (fun e => PowerSeries.map (pull k g e).toRingHom
          ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (by decide)
      have e1 : PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom
          (p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
          PowerSeries.map (pull k g (![none] : Fin 1 → Option (Fin 2))).toRingHom
            ((F'⁻¹ : (PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        rw [counitAt_eq_pull, map_pull_map_pull]
        exact congrArg (fun e => PowerSeries.map (pull k g e).toRingHom
          ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (by decide)
      have ec : PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom
          (pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) =
          PowerSeries.map (pull k g (![none] : Fin 1 → Option (Fin 2))).toRingHom
            (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
        rw [counitAt_eq_pull, map_pull_map_pull]
        exact congrArg (fun e => PowerSeries.map (pull k g e).toRingHom
          (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (by decide)
      change PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom (F' : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom
          (p0 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom
          (p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
        PowerSeries.map (counitAt k g (1 : Fin 2)).toRingHom (pc (F' : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) = 1
      rw [e0, e1, ec, PowerSeries.map_mul_map_inv, one_mul, PowerSeries.map_inv_mul_map]
  · -- the intertwining relation
    intro a
    have c0 : Commute (PowerSeries.C (comul k g a))
        (p0 ((F'⁻¹ : (PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
      have h : Commute (PowerSeries.C (comul k g a)) (G0 : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := hc0 _
      exact h.units_inv_right
    have c1 : Commute (PowerSeries.C (comul k g a))
        (p1 ((F'⁻¹ : (PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
      have h : Commute (PowerSeries.C (comul k g a)) (G1 : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := hc1 _
      exact h.units_inv_right
    have cc : Commute (PowerSeries.C (comul k g a)) (pc (F' : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := hcc _
    have hFa : D a * (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
        (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
            PowerSeries.C (comul k g a) := hF' a
    rw [hval]
    calc D a * ((F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        p0 ((F'⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
              pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)))
        = (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
            (PowerSeries.C (comul k g a) *
            p0 ((F'⁻¹ : (PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
                (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
          p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
              pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
          simp only [← mul_assoc]
          rw [hFa]
      _ = (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p0 ((F'⁻¹ : (PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          (PowerSeries.C (comul k g a) *
              p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) *
          pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
          rw [c0.eq]
          simp only [mul_assoc]
      _ = (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p0 ((F'⁻¹ : (PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          (PowerSeries.C (comul k g a) *
              pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) := by
          rw [c1.eq]
          simp only [mul_assoc]
      _ = (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p0 ((F'⁻¹ : (PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          p1 ((F'⁻¹ : (PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
              pc (F' : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (comul k g a) := by
          rw [cc.eq]
          simp only [mul_assoc]

/-- Conjugation by a unit of a ring, as a ring homomorphism. -/
private def conjRingHom {R : Type*} [Ring R] (F : Rˣ) : R →+* R where
  toFun y := (F : R) * y * ((F⁻¹ : Rˣ) : R)
  map_one' := by rw [mul_one, Units.mul_inv]
  map_mul' a b := by simp only [mul_assoc, Units.inv_mul_cancel_left]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' a b := by rw [mul_add, add_mul]

/-- A coproduct on `U[[h]]` over `k⟦X⟧` that is conjugate to the coproduct of `U` by `F` on the
constant series is conjugate to it by `F` on all series. -/
theorem tensorSquare_comul_eq (Δ' :
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ)
    (h : ∀ a : (UniversalEnvelopingAlgebra k g),
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)
        (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C a)))) *
            (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (comul k g a))
    (x : Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) :
    Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g) (Δ' x)) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
  -- the two sides as ring homomorphisms out of the power series ring over `U`
  let g₁ : PowerSeries (UniversalEnvelopingAlgebra k g) →+*
      Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    ((Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).toRingHom.comp
      Δ'.toRingHom).comp
        (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom
  let g₂ : PowerSeries (UniversalEnvelopingAlgebra k g) →+*
      Hadic.FormalSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) :=
    ((Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
        (conjRingHom F)).comp (PowerSeries.map (comul k g).toRingHom)
  -- the variable of `U[[h]]` is the scalar `X` times `1`
  have hX : ∀ (S : Type (max u v)) [Ring S] [Algebra k S],
      (Hadic.FormalSeries.toPowerSeries (S := S)).symm (X : PowerSeries S) =
        (X : k⟦X⟧) • (1 : Hadic.FormalSeries S) := by
    intro S _ _
    apply (Hadic.FormalSeries.toPowerSeries (S := S)).injective
    rw [RingEquiv.apply_symm_apply, Hadic.FormalSeries.toPowerSeries_smul, map_X, map_one,
      mul_one]
  have h₁ : g₁ X = (X : k⟦X⟧) • (1 : Hadic.FormalSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    change Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
      (Δ' ((Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm X)) = _
    rw [hX, map_smul, map_smul, map_one, map_one]
  have h₂ : g₂ X = (X : k⟦X⟧) • (1 : Hadic.FormalSeries
      (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := by
    change (Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).symm
        ((F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom X * ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)) = _
    rw [map_X, (PowerSeries.commute_X _).eq, mul_assoc, Units.mul_inv, mul_one, hX]
  have hC : ∀ a : UniversalEnvelopingAlgebra k g, g₁ (C a) = g₂ (C a) := by
    intro a
    apply (Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).injective
    change Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)
        (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C a)))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom (C a) * ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)
    rw [map_C]
    change _ = (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
      C (comul k g a) * ((F⁻¹ : (PowerSeries _)ˣ) : PowerSeries _)
    rw [← h a, mul_assoc, Units.mul_inv, mul_one]
  have key := Hadic.ringHom_ext_of_C_of_isHausdorff (X : k⟦X⟧) g₁ g₂ h₁ h₂ hC
  exact congrArg (Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))
    (RingHom.congr_fun key (Hadic.FormalSeries.toPowerSeries x))

/-- The restriction of a coproduct of `U[[h]]` to the constant series, as an algebra map from
`U` to the series over the tensor square of `U`. -/
private noncomputable def comulConst (Δ' :
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) :
    (UniversalEnvelopingAlgebra k g) →ₐ[k] PowerSeries
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g) where
  toRingHom := ((Hadic.FormalSeries.toPowerSeries
      (S := ⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)).toRingHom.comp
    ((Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)).toRingHom.comp
      Δ'.toRingHom)).comp
    ((Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm.toRingHom.comp
      (PowerSeries.C (R := UniversalEnvelopingAlgebra k g)))
  commutes' r := by
    have h1 : (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).symm
        (PowerSeries.C (algebraMap k (UniversalEnvelopingAlgebra k g) r)) =
        algebraMap k⟦X⟧ (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
          (PowerSeries.C r) := by
      apply (Hadic.FormalSeries.toPowerSeries (S := UniversalEnvelopingAlgebra k g)).injective
      rw [RingEquiv.apply_symm_apply, Hadic.FormalSeries.algebraMap_apply, PowerSeries.map_C]
    change Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
      (UniversalEnvelopingAlgebra k g) (Δ' ((Hadic.FormalSeries.toPowerSeries
        (S := UniversalEnvelopingAlgebra k g)).symm
          (PowerSeries.C (algebraMap k (UniversalEnvelopingAlgebra k g) r))))) = _
    rw [h1, AlgHom.commutes, AlgHom.commutes, Hadic.FormalSeries.algebraMap_apply,
      PowerSeries.map_C]
    exact (PowerSeries.algebraMap_apply (R := k) (A :=
        (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))).symm

private theorem comulConst_apply (Δ' :
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
    (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (a : (UniversalEnvelopingAlgebra k g)) :
    comulConst Δ' a =
        Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
        (UniversalEnvelopingAlgebra k g)
      (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C a)))) :=
  rfl

/-- **The coproduct of a deformation of `U(g)` is a twist of the cocommutative coproduct.**
If every derivation of `g` into `U ⊗ U`, for the diagonal adjoint action, is inner, then a
coassociative coproduct `Δ'` on `U[[h]]` over `k⟦X⟧` that is the coproduct of `U` modulo `h` on
`g` and that the counit of `U` applied in either factor sends to the identity on `g` has the
form `x ↦ F Δ(x) F⁻¹`, and for every universal R-matrix `R` of `Δ'` with constant term `1` the
pair of `F` and of the series of `R` is a quasitriangular twist. -/
theorem exists_isQuasitriangularTwist
    (hW : ∀ δ : g →ₗ[k] (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g),
      (∀ x y, δ ⁅x, y⁆ = (diag k g 2 x * δ y - δ y * diag k g 2 x) -
        (diag k g 2 y * δ x - δ x * diag k g 2 y)) →
        ∃ a : (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g), ∀ x, δ x = diag k g 2 x * a - a *
            diag k g 2 x)
    (Δ' : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) →ₐ[k⟦X⟧] Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))) (R : Hadic.completedTensor k
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g))
        (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)))
    (hΔ0 : ∀ x : g, PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g)
        (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))))) = diag k g 2 x)
    (hε : ∀ (i : Fin 2) (x : g), PowerSeries.map (counitAt k g i).toRingHom
      (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
          (UniversalEnvelopingAlgebra k g)
        (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))))) =
      PowerSeries.C (counitAt k g i (diag k g 2 x)))
    (hcoassoc : Hadic.IsCoassociative k (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)) Δ')
    (hR : Hadic.IsUniversalRMatrix k Δ' R)
    (hR0 : PowerSeries.coeff 0 (Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) R)) = 1) :
    ∃ F : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ,
      (∀ x : (Hadic.FormalSeries (UniversalEnvelopingAlgebra k g)),
          Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
          (UniversalEnvelopingAlgebra k g) (Δ' x)) =
        (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.map (comul k g).toRingHom (Hadic.FormalSeries.toPowerSeries x) *
          ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
              (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) ∧
      IsQuasitriangularTwist k g F
        (Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
            (UniversalEnvelopingAlgebra k g) R)) := by
  obtain ⟨F, hF0, hFε, hF⟩ := exists_unit_comul_twist hW (comulConst Δ') hΔ0 hε
  have hΔ := tensorSquare_comul_eq Δ' F hF
  -- the coproduct of the constant series of an element of `g`
  have hcomul : ∀ x : g, comul k g (ι k x) = diag k g 2 x := fun x => lift_ι_apply k _ x
  have hconst : ∀ x : g,
      Hadic.FormalSeries.toPowerSeries (Hadic.FormalSeries.tensorSquare k
      (UniversalEnvelopingAlgebra k g)
      (Δ' (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x))))) =
      (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
          PowerSeries.C (diag k g 2 x) *
        ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
            (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) := fun x => by
    rw [hΔ, RingEquiv.apply_symm_apply, PowerSeries.map_C]
    exact congrArg (fun d => (F : PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g)) *
        PowerSeries.C d *
      ((F⁻¹ : (PowerSeries (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))ˣ) : PowerSeries
          (⨂[k] (_ : Fin 2), UniversalEnvelopingAlgebra k g))) (hcomul x)
  have hd0 : ∀ x : g, comulAt k g 0 (diag k g 2 x) = diag k g 3 x := fun x => by
    rw [comulAt_zero_two]
    exact pull_diag k g _ (by decide) x
  have hd1 : ∀ x : g, comulAt k g 1 (diag k g 2 x) = diag k g 3 x := fun x => by
    rw [comulAt_one_two]
    exact pull_diag k g _ (by decide) x
  have hswap : legs k g (Equiv.swap (0 : Fin 2) 1).toEmbedding =
      tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2)) := by
    rw [tensorPowerMap_swap_two]
    exact legs_eq_pull k g _ _ (by decide)
  have hds : ∀ x : g, tensorPowerMap k g (![some 1, some 0] : Fin 2 → Option (Fin 2))
      (diag k g 2 x) = diag k g 2 x := fun x => by
    rw [tensorPowerMap_swap_two]
    exact pull_diag k g _ (by decide) x
  refine ⟨F, hΔ, hF0, hFε, hR0, ?_, ?_, ?_, ?_⟩
  · -- coassociativity gives the invariance of the associator
    refine coeff_twistAssociator_mem_invariants k g F fun x => ?_
    have e3 := map_comulAt_tensorSquare_of_isCoassociative Δ' F hΔ hcoassoc
      (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x)))
    rw [hconst x, map_mul, map_mul, map_mul, map_mul, PowerSeries.map_C, PowerSeries.map_C] at e3
    change _ * (_ * PowerSeries.C (comulAt k g 0 (diag k g 2 x)) * _) * _ =
      _ * (_ * PowerSeries.C (comulAt k g 1 (diag k g 2 x)) * _) * _ at e3
    rw [hd0, hd1] at e3
    simp only [mul_assoc] at e3 ⊢
    exact e3
  · -- the intertwining relation gives the invariance of the braiding
    refine coeff_twistBraiding_mem_invariants k g F _ fun x => ?_
    have e1 := congrArg (fun z => Hadic.FormalSeries.toPowerSeries
      (Hadic.FormalSeries.tensorSquare k (UniversalEnvelopingAlgebra k g) z))
      (hR.mul_comul (Hadic.FormalSeries.toPowerSeries.symm (PowerSeries.C (ι k x))))
    simp only [map_mul] at e1
    rw [tensorSquare_completedTensorComm, Hadic.FormalSeries.toPowerSeries_map, hconst x, hswap,
      map_mul, map_mul, PowerSeries.map_C] at e1
    change _ = _ * PowerSeries.C (tensorPowerMap k g
      (![some 1, some 0] : Fin 2 → Option (Fin 2)) (diag k g 2 x)) * _ * _ at e1
    rw [hds] at e1
    exact e1
  · -- `(Δ' ⊗ id)(R) = R₁₃ R₂₃`
    exact map_comulAt_zero_tensorSquare_of_isUniversalRMatrix Δ' F hΔ hR
  · -- `(id ⊗ Δ')(R) = R₁₃ R₁₂`
    exact map_comulAt_one_tensorSquare_of_isUniversalRMatrix Δ' F hΔ hR

end UniversalEnvelopingAlgebra
