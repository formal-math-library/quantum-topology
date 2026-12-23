/-
The equivariant integral over a compact orbifold with an action of the multiplicative group.
-/
import Canon.Lemmas.GromovWitten.VirtualClass.ParameterMultiples
import Canon.Lemmas.SingularCohomology.TotallyDisconnected
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.CentreCocycle
import Canon.Lemmas.StableMappingClass.Recon.Pushforward.Finiteness

/-!
# The equivariant integral over a compact orbifold

Let the multiplicative group act on a compact orbifold `M` of dimension `r`.  There is no ordinary
cohomology above the degree `2 r`.  So the parameter maps the equivariant cohomology injectively
from the degree `2 r` on and surjectively to the degrees above `2 r`, and the integral over `M`
extends to a linear form with values in the polynomials in the parameter in exactly one way.

## Main definitions

* `StableMappingClass.Moduli.IsOrbifoldAtlas.equivariantIntegral`: the equivariant integral.

## Main results

* `IsOrbifoldAtlas.injective_cup_coordinateClass`, `IsOrbifoldAtlas.exists_cup_coordinateClass_eq`:
  multiplication by the parameter.
* `IsOrbifoldAtlas.existsUnique_equivariantIntegral`: existence and uniqueness.
-/

open AlgebraicTopology GromovWitten Polynomial StableMappingClass.Recon

noncomputable section

namespace StableMappingClass.Moduli.IsOrbifoldAtlas

attribute [local instance] nonzeroSeqAction

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {r : ℕ} {weight : M → ℕ}
  {chart : M → OrbifoldChart r M}

/-- There is no cohomology above the top degree, in any dimension. -/
theorem subsingleton_of_degree_lt (h : IsOrbifoldAtlas weight chart) {k : ℕ} (hk : 2 * r < k) :
    Subsingleton (singularCohomologyB ℂ M ℂ k) := by
  obtain rfl | hr := eq_or_ne r 0
  · have : DiscreteTopology M := discreteTopology_iff_isOpen_singleton.2 fun x => by
      have h1 := (chart x).isClopen_centre.isOpen
      rwa [show (chart x).map (chart x).centre = x from h.apply_zero x] at h1
    exact subsingleton_singularCohomology_of_totallyDisconnectedSpace ℂ M ℂ (by omega)
  · exact subsingleton_of_forall_eq 0 (h.eq_zero_of_degree_lt hr hk)

variable [MulAction (Unit → ℂˣ) M] [ContinuousSMul (Unit → ℂˣ) M]

/-- The parameter is injective from the top degree on. -/
theorem injective_cup_coordinateClass (h : IsOrbifoldAtlas weight chart) {k : ℕ} (hk : 2 * r ≤ k) :
    Function.Injective fun a : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ k =>
      cupProductB (LinearMap.mul ℂ ℂ) a (coordinateClass Unit M ℂ ()) := by
  have := h.subsingleton_of_degree_lt (Nat.lt_succ_of_le hk)
  have := (bijective_map_fst (ι := Unit) (P := M) ℂ (k + 1)).2.subsingleton
  exact (gysin_toHomotopyQuotient M).2.2 k fun a => ⟨0, Subsingleton.elim _ _⟩

/-- The parameter is surjective above the top degree. -/
theorem exists_cup_coordinateClass_eq (h : IsOrbifoldAtlas weight chart) {k : ℕ}
    (hk : 2 * r < k + 2) (b : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ (k + 2)) :
    ∃ a, cupProductB (LinearMap.mul ℂ ℂ) a (coordinateClass Unit M ℂ ()) = b := by
  have := h.subsingleton_of_degree_lt hk
  have := (bijective_map_fst (ι := Unit) (P := M) ℂ (k + 2)).2.subsingleton
  exact ((gysin_toHomotopyQuotient M).2.1 k b).1 (Subsingleton.elim _ _)

/-- **The integral extends to equivariant classes** in exactly one way. -/
theorem existsUnique_equivariantIntegral (h : IsOrbifoldAtlas weight chart) :
    ∃! c : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[X],
      (∀ x, c (x * borelParameter M) = X * c x) ∧
      (∀ x, (c x).coeff 0 = h.integral (ComplexCohomology.pullback (atBasic M) x)) ∧
      ∀ k n x, IsPureDegree k x → k ≠ 2 * (r + n) → (c x).coeff n = 0 := by
  let ρ := h.integral ∘ₗ (ComplexCohomology.pullback (atBasic M)).toLinearMap
  let V (n : ℕ) := {φ : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ //
    ∀ k a, k ≠ 2 * (r + n) → φ (ComplexCohomology.of k a) = 0}
  have hρ : ∀ k a, k ≠ 2 * r → ρ (ComplexCohomology.of k a) = 0 := fun k a hk =>
    (congrArg h.integral (singularCohomologyRingMap_of ..)).trans (h.integral_of_ne hk _)
  have step (n : ℕ) (φ : V n) : ∃ φ' : V (n + 1), ∀ x, φ'.1 (x * borelParameter M) = φ.1 x := by
    let m : singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ (2 * (r + n)) →ₗ[ℂ]
        singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ (2 * (r + n) + 2) :=
      (cupProductB (LinearMap.mul ℂ ℂ)).flip (coordinateClass Unit M ℂ ())
    have hm : Function.Bijective m := ⟨h.injective_cup_coordinateClass (by omega),
      h.exists_cup_coordinateClass_eq (by omega)⟩
    let e := LinearEquiv.ofBijective m hm
    let q := DirectSum.component ℂ ℕ (singularCohomologyB ℂ (HomotopyQuotient Unit M) ℂ)
      (2 * (r + n) + 2)
    have hq k (hk : k ≠ 2 * (r + n) + 2) a : q (ComplexCohomology.of k a) = 0 := by
      rw [DirectSum.component.of, dif_neg hk]
    let ψ := φ.1 ∘ₗ ComplexCohomology.of (2 * (r + n)) ∘ₗ e.symm.toLinearMap ∘ₗ q
    have hψ k (hk : k ≠ 2 * (r + n) + 2) a : ψ (ComplexCohomology.of k a) = 0 := by
      simp only [ψ, LinearMap.comp_apply, hq k hk, map_zero]
    refine ⟨⟨ψ, fun k a hk => hψ k hk a⟩, LinearMap.congr_fun
      (f := ψ ∘ₗ LinearMap.mulRight ℂ (borelParameter M)) (DirectSum.linearMap_ext ℂ fun k =>
        LinearMap.ext fun a => ?_)⟩
    change ψ (ComplexCohomology.of k a * borelParameter M) = φ.1 (ComplexCohomology.of k a)
    rw [borelParameter, of_mul_of_eq]
    obtain rfl | hk := eq_or_ne k (2 * (r + n))
    · exact congrArg (φ.1 ∘ₗ ComplexCohomology.of _) ((congrArg e.symm
        (DirectSum.component.lof_self ..)).trans (e.symm_apply_apply a))
    · rw [hψ _ (by omega), φ.2 k a hk]
  choose f hf using step
  let φ (n : ℕ) : V n := Nat.rec ⟨ρ, hρ⟩ f n
  let c : ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[X] := DirectSum.toModule ℂ ℕ _
    fun k => monomial (k / 2 - r) ∘ₗ (φ (k / 2 - r)).1 ∘ₗ ComplexCohomology.of k
  have hc n x : (c x).coeff n = (φ n).1 x := by
    refine LinearMap.congr_fun (f := lcoeff ℂ n ∘ₗ c) (DirectSum.linearMap_ext ℂ fun k =>
      LinearMap.ext fun a => ?_) x
    have h1 : c (ComplexCohomology.of k a) = monomial (k / 2 - r) ((φ (k / 2 - r)).1
      (ComplexCohomology.of k a)) := DirectSum.toModule_lof ℂ k a
    change (c (ComplexCohomology.of k a)).coeff n = (φ n).1 (ComplexCohomology.of k a)
    rw [h1, coeff_monomial]
    split_ifs with hn
    · rw [hn]
    · exact ((φ n).2 k a (by omega)).symm
  refine existsUnique_of_exists_of_unique ⟨c, fun x => ext fun n => ?_, hc 0, ?_⟩
    fun c c' hc hc' => DirectSum.linearMap_ext ℂ fun k => LinearMap.ext fun a => ?_
  · cases n with
    | zero =>
      rw [hc, mul_coeff_zero, coeff_X_zero, zero_mul]
      refine (congrArg h.integral ((map_mul (ComplexCohomology.pullback (atBasic M)) _ _).trans ?_)
        ).trans (map_zero _)
      rw [pullback_atBasic_borelParameter, mul_zero]
    | succ n =>
      rw [coeff_X_mul, hc, hc]
      exact hf n (φ n) x
  · rintro k n _ ⟨a, rfl⟩ hk
    rw [hc, (φ n).2 k a hk]
  · change c (ComplexCohomology.of k a) = c' (ComplexCohomology.of k a)
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    by_cases hk : 2 * r < k ∧ 2 ≤ k
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hk.2
      obtain ⟨b, rfl⟩ := h.exists_cup_coordinateClass_eq hk.1 a
      have h1 := of_mul_of_eq b (coordinateClass Unit M ℂ ())
      rw [← h1]
      exact (hc.1 _).trans ((congrArg _ (ih k (by omega) b)).trans (hc'.1 _).symm)
    · ext n
      obtain hn | hn := eq_or_ne k (2 * (r + n))
      · obtain rfl : n = 0 := by omega
        rw [hc.2.1, hc'.2.1]
      · rw [hc.2.2 k n _ ⟨a, rfl⟩ hn, hc'.2.2 k n _ ⟨a, rfl⟩ hn]

/-- The **equivariant integral** over a compact orbifold with an action of the multiplicative group:
the linear form on the equivariant cohomology with values in the polynomials in the parameter that
respects the parameter, lowers the degrees by twice the dimension and has the integral of the
restriction to the orbifold as constant coefficient. -/
def equivariantIntegral (h : IsOrbifoldAtlas weight chart) :
    ComplexCohomology (HomotopyQuotient Unit M) →ₗ[ℂ] ℂ[X] :=
  h.existsUnique_equivariantIntegral.choose

/-- The equivariant integral respects the parameter. -/
theorem equivariantIntegral_mul_borelParameter (h : IsOrbifoldAtlas weight chart)
    (x : ComplexCohomology (HomotopyQuotient Unit M)) :
    h.equivariantIntegral (x * borelParameter M) = X * h.equivariantIntegral x :=
  h.existsUnique_equivariantIntegral.choose_spec.1.1 x

/-- The constant coefficient is the integral of the restriction. -/
theorem coeff_zero_equivariantIntegral (h : IsOrbifoldAtlas weight chart)
    (x : ComplexCohomology (HomotopyQuotient Unit M)) :
    (h.equivariantIntegral x).coeff 0 = h.integral (ComplexCohomology.pullback (atBasic M) x) :=
  h.existsUnique_equivariantIntegral.choose_spec.1.2.1 x

/-- The equivariant integral lowers the degrees by twice the dimension. -/
theorem coeff_equivariantIntegral_eq_zero (h : IsOrbifoldAtlas weight chart) {k n : ℕ}
    {x : ComplexCohomology (HomotopyQuotient Unit M)} (hx : IsPureDegree k x)
    (hk : k ≠ 2 * (r + n)) : (h.equivariantIntegral x).coeff n = 0 :=
  h.existsUnique_equivariantIntegral.choose_spec.1.2.2 k n x hx hk

end StableMappingClass.Moduli.IsOrbifoldAtlas
