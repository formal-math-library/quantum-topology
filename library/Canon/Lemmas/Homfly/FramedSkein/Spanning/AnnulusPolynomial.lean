/-
The skein of the solid torus as a polynomial algebra over a ring of coefficients.
-/
import Canon.Lemmas.Homfly.FramedSkein.Cables.Freeness
import Canon.Lemmas.Homfly.FramedSkein.Spanning.CurveAlgebra

/-!
# Polynomials in the closed curves of the annulus

Over every commutative ring with a unit `a` the framed HOMFLYPT skein of the thickened annulus is a
quotient of the polynomial algebra on the closed curves `A_m`, `m ≠ 0`.  Where the rational numbers
are scalars and `z = s - s⁻¹` for a unit `s` whose differences `s^n - s^(-n)` are units, it is this
polynomial algebra.

## Main results

* `Homfly.FramedAnnulus.exists_polynomialMap`: the curves generate.
* `Homfly.FramedAnnulus.injective_polynomialMap`: they satisfy no relation.
* `Homfly.FramedAnnulus.map_polynomialMap`: a map of the coefficients acts on the polynomials.
-/

open MvPolynomial
open EllipticHall (qDiff)
open scoped Manifold ContDiff

noncomputable section

namespace Homfly.FramedAnnulus

variable {R : Type*} [CommRing R] (a z δ : R)

/-- The curve `A_m` over any ring of coefficients. -/
def curveAround (m : {m : ℤ // m ≠ 0}) : FramedSkeinAlgebra Skein.annulusOrientation a z δ :=
  if 0 ≤ m.1 then closure a z δ (List.ofFn fun l : Fin (m.1.natAbs - 1) => (l, true))
  else closureReversed a z δ (List.ofFn fun l : Fin (m.1.natAbs - 1) => (l, true))

variable {a z δ}

/-- **The closed curves `A_m` generate the skein algebra of the annulus.** -/
theorem exists_polynomialMap (ha : IsUnit a) :
    ∃ Θ : MvPolynomial {m : ℤ // m ≠ 0} R →ₐ[R] FramedSkeinAlgebra Skein.annulusOrientation a z δ,
      (∀ m, Θ (X m) = curveAround a z δ m) ∧ Function.Surjective Θ := by
  let _ : CommRing (FramedSkeinAlgebra Skein.annulusOrientation a z δ) :=
    { (inferInstance : Ring (FramedSkeinAlgebra Skein.annulusOrientation a z δ)) with
      mul_comm := FramedSkeinAlgebra.mul_comm_annulus _ _ _ }
  refine ⟨aeval (curveAround a z δ), aeval_X _,
    AlgHom.range_eq_top _ |>.1 (eq_top_of_ascending_mem ha (fun m => ?_) fun m => ?_)⟩
  · refine ⟨X ⟨((m + 1 : ℕ) : ℤ), by omega⟩, (aeval_X _ _).trans ?_⟩
    rw [curveAround, if_pos (Int.natCast_nonneg _)]
    rfl
  · refine ⟨X ⟨-((m + 1 : ℕ) : ℤ), by omega⟩, (aeval_X _ _).trans ?_⟩
    rw [curveAround, if_neg (by simp only; omega)]
    rfl

section Extend

variable {S : Type*} [CommRing S] {f : R →+* S} {a' z' δ' : S}

/-- A map of the coefficients carries polynomials in the curves to polynomials in the curves. -/
theorem map_polynomialMap
    {Θ : MvPolynomial {m : ℤ // m ≠ 0} R →ₐ[R] FramedSkeinAlgebra Skein.annulusOrientation a z δ}
    (hΘ : ∀ m, Θ (X m) = curveAround a z δ m)
    {Θ' : MvPolynomial {m : ℤ // m ≠ 0} S →ₐ[S]
      FramedSkeinAlgebra Skein.annulusOrientation a' z' δ'}
    (hΘ' : ∀ m, Θ' (X m) = curveAround a' z' δ' m)
    {e : FramedSkeinAlgebra Skein.annulusOrientation a z δ →ₛₗ[f]
      FramedSkeinAlgebra Skein.annulusOrientation a' z' δ'}
    (he : ∀ (n : ℕ) (b : Fin n → ℝ × ℝ → (Circle × ℝ) × ℝ)
      (hb : Skein.IsBandFamily (((𝓡 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) b),
      e (FramedSkein.mk _ _ _ _ b hb) = FramedSkein.mk _ _ _ _ b hb)
    (hmul : ∀ x y, e (x * y) = e x * e y) (p : MvPolynomial {m : ℤ // m ≠ 0} R) :
    e (Θ p) = Θ' (map f p) := by
  have h1 : e 1 = 1 := he 0 Fin.elim0 (Skein.IsBandFamily.of_fin_zero _)
  let E : FramedSkeinAlgebra Skein.annulusOrientation a z δ →+*
      FramedSkeinAlgebra Skein.annulusOrientation a' z' δ' :=
    { toFun := e, map_one' := h1, map_mul' := hmul, map_zero' := map_zero e, map_add' := map_add e }
  refine RingHom.congr_fun (f := E.comp Θ.toRingHom) (g := Θ'.toRingHom.comp (map f))
    (ringHom_ext (fun r => ?_) fun m => ?_) p
  · refine (congrArg e (Θ.commutes r)).trans ?_
    rw [Algebra.algebraMap_eq_smul_one, map_smulₛₗ, h1, RingHom.comp_apply, map_C]
    exact (Algebra.algebraMap_eq_smul_one _).symm.trans (Θ'.commutes (f r)).symm
  · refine (congrArg e (hΘ m)).trans (Eq.trans ?_ ((congrArg Θ' (map_X f m)).trans (hΘ' m)).symm)
    rw [curveAround, curveAround]
    split_ifs <;> exact he _ _ _

end Extend

/-- **The curves `A_m`, `m ≠ 0`, satisfy no polynomial relation** where the rational numbers are
scalars and the differences `s^n - s^(-n)` are units. -/
theorem injective_polynomialMap [Algebra ℚ R] {s v : Rˣ} (hs : ∀ n : ℤ, n ≠ 0 → IsUnit (qDiff s n))
    (ha : a = ↑v⁻¹) (hz : z = (s : R) - ↑s⁻¹) (hδ : z * δ = ↑v⁻¹ - v)
    {Θ : MvPolynomial {m : ℤ // m ≠ 0} R →ₐ[R] FramedSkeinAlgebra Skein.annulusOrientation a z δ}
    (hΘ : ∀ m, Θ (X m) = curveAround a z δ m) : Function.Injective Θ := by
  obtain ⟨A, _, f, g, s₀, v₀, hg, hfs, hfv, hgs, hgv, hs₀, hk₀⟩ :=
    Supplements.exists_genericParameters (v := v) hs
  have hz₀ : IsUnit ((s₀ : A) - ↑s₀⁻¹) := by simpa [qDiff] using hs₀ 1 one_ne_zero
  set δ₀ : A := ↑hz₀.unit⁻¹ * (↑v₀⁻¹ - v₀) with hδ₀
  have hzδ : ((s₀ : A) - ↑s₀⁻¹) * δ₀ = ↑v₀⁻¹ - v₀ := by
    rw [hδ₀, ← mul_assoc, IsUnit.mul_val_inv, one_mul]
  obtain ⟨Θ₀, hΘ₀, hsurj⟩ := exists_polynomialMap (a := (↑v₀⁻¹ : A)) (z := (s₀ : A) - ↑s₀⁻¹)
    (δ := δ₀) v₀⁻¹.isUnit
  -- over the field of fractions
  have hinj : Function.Injective Θ₀ := by
    set K := FractionRing (MvPolynomial (Fin 2) ℚ)
    set t : Kˣ := Units.map (g : A →* K) s₀ with ht
    set u : Kˣ := Units.map (g : A →* K) v₀ with hu
    have hzK : (t : K) - ↑t⁻¹ = g ((s₀ : A) - ↑s₀⁻¹) := (map_sub g _ _).symm
    obtain ⟨e, he, hmul, -⟩ := FurtherTheory.FramedSkein.exists_extendScalars g
      Skein.annulusOrientation (a := (↑v₀⁻¹ : A)) (z := (s₀ : A) - ↑s₀⁻¹) (δ := δ₀)
      (a' := (↑u⁻¹ : K)) (z' := (t : K) - ↑t⁻¹) (δ' := ((↑u⁻¹ : K) - u) / ((t : K) - ↑t⁻¹))
      rfl hzK (by
        rw [hzK, div_eq_iff (hz₀.map g).ne_zero, ← map_mul, mul_comm, hzδ, map_sub]
        rfl)
    obtain ⟨Θ₁, hΘ₁, -⟩ := exists_polynomialMap (a := (↑u⁻¹ : K)) (z := (t : K) - ↑t⁻¹)
      (δ := ((↑u⁻¹ : K) - u) / ((t : K) - ↑t⁻¹)) u⁻¹.isUnit
    have h1 := injective_of_apply_X_windingClosure (v := u) (s := t) hgs hgv (Θ := Θ₁)
      fun m => hΘ₁ m
    intro p q hpq
    refine map_injective g hg (h1 ?_)
    rw [← map_polynomialMap hΘ₀ hΘ₁ he hmul, ← map_polynomialMap hΘ₀ hΘ₁ he hmul, hpq]
  -- over the given ring
  have hfa : f ↑v₀⁻¹ = a := by rw [ha, ← hfv]; rfl
  have hfz : f ((s₀ : A) - ↑s₀⁻¹) = z := by rw [hz, ← hfs, map_sub]; rfl
  have hfδ : f δ₀ = δ := by
    refine (hfz ▸ hz₀.map f : IsUnit z).mul_left_cancel ?_
    rw [hδ, ← hfz, ← map_mul, hzδ, map_sub, ← hfv]
    rfl
  subst hfa hfz hfδ
  let Ξ := AlgEquiv.ofBijective Θ₀ ⟨hinj, hsurj⟩
  let ψ : FramedSkeinAlgebra Skein.annulusOrientation (↑v₀⁻¹ : A) ((s₀ : A) - ↑s₀⁻¹) δ₀ →ₛₗ[f]
      MvPolynomial {m : ℤ // m ≠ 0} R :=
    { toFun := fun x => map f (Ξ.symm x)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun r x => by rw [map_smul, smul_eq_C_mul, map_mul, map_C, ← smul_eq_C_mul] }
  obtain ⟨G, hG, -⟩ := FurtherTheory.FramedSkein.existsUnique_extendScalars ψ
  have h1 : G.comp Θ.toLinearMap = LinearMap.id := linearMap_ext fun d => LinearMap.ext_ring <| by
    have h2 := map_polynomialMap hΘ₀ hΘ
      (fun _ => FurtherTheory.FramedSkein.extendScalars_mk f _ _ _ _)
      (FurtherTheory.FramedSkein.extendScalars_mul f _ _ _ _) (monomial d 1)
    rw [map_monomial, f.map_one] at h2
    refine (congrArg G h2.symm).trans ((hG _).trans ?_)
    change map f (Ξ.symm (Ξ _)) = _
    rw [AlgEquiv.symm_apply_apply, map_monomial, f.map_one]
    rfl
  exact Function.LeftInverse.injective (g := G) (LinearMap.congr_fun h1)

end Homfly.FramedAnnulus
