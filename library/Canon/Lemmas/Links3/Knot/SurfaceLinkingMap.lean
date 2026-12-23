/-
The homomorphism from the first homology of the complement of a set that is given by linking numbers
with curves in the set.
-/
import Canon.Lemmas.Links3.Knot.LinkingVector
import Mathlib.Algebra.Group.TypeTags.Hom

/-!
# Linking numbers with closed curves of a set

Let `F` be a subset of `ℝ³` and let `a i` be smooth closed curves in `F`.  The linking numbers of a
closed curve in the complement of `F` with the curves `a i` define a homomorphism from the first
homology of the complement to `ℤ^r` (`Published3.SurfaceLinking.exists_map`).  If `F` is closed,
only one homomorphism has these values on smooth closed curves
(`Published3.SurfaceLinking.map_unique`). -/

open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Published3.SurfaceLinking

variable {F : Set (EuclideanSpace ℝ (Fin 3))} {r : ℕ} (a : Fin r → ℝ → EuclideanSpace ℝ (Fin 3))

/-- Linking numbers with closed curves of `F` define a homomorphism from the first homology of the
complement of `F` to `ℤ^r`. -/
theorem exists_map (ha : ∀ i, ContDiff ℝ ∞ (a i))
    (hp : ∀ i, Function.Periodic (a i) (2 * Real.pi)) (haF : ∀ i t, a i t ∈ F) (x : ↥Fᶜ) :
    ∃ θ : Additive (Abelianization (FundamentalGroup ↥Fᶜ x)) →+ (Fin r → ℤ),
      ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
        Function.Periodic γ (2 * Real.pi) →
        (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
          θ (.ofMul (.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) =
            fun i => Knot.lk (a i) γ := by
  have ha1 : ∀ i, ContDiff ℝ 1 (a i) := fun i => (ha i).of_le (by exact_mod_cast le_top)
  let ι (i : Fin r) : C(↥Fᶜ, ↥(Set.range (a i))ᶜ) :=
    ⟨fun y => ⟨y, fun ⟨t, ht⟩ => y.2 (ht ▸ haF i t)⟩, by fun_prop⟩
  refine ⟨AddMonoidHom.pi fun i => MonoidHom.toAdditiveLeft (Abelianization.lift
    ((Knot.linkingHom (ha1 i) (hp i) (ι i x)).comp (FundamentalGroup.map (ι i) x))),
    fun γ ℓ hγ hγp hℓ => funext fun i => ?_⟩
  have hmem : ∀ t, γ t ∈ Fᶜ := fun t => by
    obtain ⟨s, ⟨hs0, hs1⟩, hs⟩ := hγp.exists_mem_Ico₀ Real.two_pi_pos t
    have h := (ℓ ⟨s / (2 * Real.pi), div_nonneg hs0 Real.two_pi_pos.le,
      (div_le_one Real.two_pi_pos).2 hs1.le⟩).2
    rw [hℓ] at h
    rw [hs]
    convert h using 2
    field_simp
  have key := Knot.toAdd_linkingHom_mul (ha1 i) (hp i) (hγ.of_le (by exact_mod_cast le_top))
    (fun u t h => hmem t (h ▸ haF i u)) (ℓ.map (ι i).continuous) hℓ
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Knot.lk, Knot.integral_det_eq_linkingIntegral, ← key, mul_div_cancel_right₀ _ hpi,
    round_intCast]
  rfl

/-- A homomorphism from the first homology of the complement of a closed set is determined by its
values on smooth closed curves. -/
theorem map_unique (hF : IsClosed F) {x : ↥Fᶜ}
    {θ θ' : Additive (Abelianization (FundamentalGroup ↥Fᶜ x)) →+ (Fin r → ℤ)}
    (h : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
      Function.Periodic γ (2 * Real.pi) →
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
        θ (.ofMul (.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) =
          fun i => Knot.lk (a i) γ)
    (h' : ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
      Function.Periodic γ (2 * Real.pi) →
      (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
        θ' (.ofMul (.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) =
          fun i => Knot.lk (a i) γ) : θ = θ' := by
  refine AddMonoidHom.ext fun y => ?_
  obtain ⟨g, rfl⟩ : ∃ g, Additive.ofMul (Abelianization.of g) = y :=
    QuotientGroup.mk_surjective (Additive.toMul y)
  obtain ⟨γ, ℓ, hγ, hp, hℓ, rfl⟩ := LinkingVector.exists_closedCurve ⟨Fᶜ, hF.isOpen_compl⟩ x g
  rw [h γ ℓ hγ hp hℓ, h' γ ℓ hγ hp hℓ]

/-- The circles `t ↦ (cos t, sin t, 0)` and `t ↦ (1 + cos t, 0, sin t)` have linking number `-1`. -/
theorem lk_hopf {A B : ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ∀ t, A t = !₂[Real.cos t, Real.sin t, 0])
    (hB : ∀ t, B t = !₂[1 + Real.cos t, 0, Real.sin t]) : Knot.lk A B = -1 := by
  have hpi : (4 * Real.pi : ℝ) ≠ 0 := by positivity
  rw [Knot.lk, Knot.integral_det_eq_of_eq_hopfCurve hA hB, neg_div, div_self hpi]
  exact_mod_cast round_intCast (-1)

/-- A constant curve has linking number `0` with every curve. -/
theorem lk_const {A : ℝ → EuclideanSpace ℝ (Fin 3)} (hA : ∀ s t, A s = A t)
    (B : ℝ → EuclideanSpace ℝ (Fin 3)) : Knot.lk A B = 0 := by
  have e : A = fun _ => A 0 := funext fun t => hA t 0
  generalize A 0 = p at e
  subst e
  have h : ∀ s t : ℝ, Matrix.det (Matrix.of ![⇑(p - B t), ⇑(deriv (fun _ : ℝ => p) s),
      ⇑(deriv B t)]) = 0 := fun s t => by
    rw [deriv_const]
    exact Matrix.det_eq_zero_of_row_eq_zero 1 fun j => rfl
  simp only [Knot.lk, h]
  simp

end Published3.SurfaceLinking
