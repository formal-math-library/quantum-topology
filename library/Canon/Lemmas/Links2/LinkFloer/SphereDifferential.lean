/-
The differential of the minus complex of the sphere with two great circles and two basepoints.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex

/-!
# The minus complex of two great circles

On the Riemann sphere the real circle and the unit circle cross at `1` and `-1`.  With one basepoint
in each of the two bigons from `-1` to `1`, the differential of `CF⁻` for the complex structure
sends the generator `-1` to `(U₀ + U₁)` times the generator `1`, and `1` to zero, as the two bigons
from `1` to `-1` cancel.

## Main result

* `Published2.LinkFloer.Sphere.minusDifferential_minus`,
  `Published2.LinkFloer.Sphere.minusDifferential_plus`
-/

open Set FloerAnalysis OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open FloerAnalysis.SpherePair
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace Published2.LinkFloer.Sphere

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- The condition on a class of discs to contribute `U^k` to the differential. -/
def Contributes {x y : Fin 1 → OnePoint ℂ} (k : Fin 2 →₀ ℕ)
    (φ : WhitneyClass (torus.model qS realCircle) (torus.model qS unitCircle) x y) : Prop :=
  (∀ μ, HasClassMaslovIndex qS realCircle unitCircle φ μ → μ = 1) ∧
    ∀ i n, HasClassMultiplicity qS realCircle unitCircle (SpherePair.basepoint i) φ n ↔ n = k i

/-- The class of a bigon contributes one monomial. -/
theorem contributes_bigonClass_iff {x y : Fin 1 → OnePoint ℂ} {i : Fin 4}
    (h : IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) x y (bigon i))
    (k : Fin 2 →₀ ℕ) : Contributes k (bigonClass i h) ↔
      ∀ m : Fin 2, k m = if ![0, 3] m = i then 1 else 0 := by
  have hm : ∀ (m : Fin 2) (n : ℤ), HasClassMultiplicity qS realCircle unitCircle
      (SpherePair.basepoint m) (bigonClass i h) n ↔ n = if ![0, 3] m = i then 1 else 0 := fun m n =>
    hasClassMultiplicity_bigonClass_iff h (im_regionPoint_ne_zero _) (norm_regionPoint_ne_one _)
      (sameRegion_regionPoint_iff.2 rfl) n
  constructor
  · intro hk m
    have h1 := (hk.2 m _).1 ((hm m _).2 rfl)
    split_ifs at h1 ⊢ <;> exact_mod_cast h1.symm
  · refine fun hk => ⟨fun μ hμ => (hasClassMaslovIndex_bigonClass_iff _ μ).1 hμ, fun m n => ?_⟩
    rw [hm, hk m]
    split_ifs <;> simp

open Classical in
/-- The discs from `-1` to `1` with the exponents `k`. -/
theorem diskCount_minus (k : Fin 2 →₀ ℕ) :
    diskCount qS realCircle unitCircle sphereJ (pt (-1)) (pt 1) (Contributes k) =
      MvPolynomial.coeff k (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2)) := by
  rw [diskCount_eq_add (i := 0) (j := 3) (by decide) (by simpa [corner] using isWhitneyDisk_bigon 0)
    (by simpa [corner] using isWhitneyDisk_bigon 3) (fun k hk => eq_or_eq_of_pt_corner hk.symm),
    MvPolynomial.coeff_add, MvPolynomial.coeff_X, MvPolynomial.coeff_X]
  refine congrArg₂ (· + ·) (if_congr ?_ rfl rfl) (if_congr ?_ rfl rfl)
  · rw [contributes_bigonClass_iff, Finsupp.ext_iff]
    refine forall_congr' fun m => ?_
    fin_cases m <;> simp [eq_comm]
  · rw [contributes_bigonClass_iff, Finsupp.ext_iff]
    refine forall_congr' fun m => ?_
    fin_cases m <;> simp [eq_comm]

/-- The discs from `1` to `-1` cancel. -/
theorem diskCount_plus (k : Fin 2 →₀ ℕ) :
    diskCount qS realCircle unitCircle sphereJ (pt 1) (pt (-1)) (Contributes k) = 0 := by
  classical
  rw [diskCount_eq_add (i := 1) (j := 2) (by decide) (show IsWhitneyDisk (torus.model qS realCircle)
      (torus.model qS unitCircle) (pt 1) (pt (-1)) (bigon 1) from isWhitneyDisk_bigon 1)
    (show IsWhitneyDisk (torus.model qS realCircle) (torus.model qS unitCircle) (pt 1) (pt (-1))
      (bigon 2) by simpa [corner] using isWhitneyDisk_bigon 2)
    (fun k hk => eq_or_eq_of_pt_corner_one hk.symm)]
  have h : ∀ i : Fin 4, (i = 1 ∨ i = 2) → ∀ m : Fin 2, (![0, 3] m : Fin 4) ≠ i := by decide
  have e : Contributes k (bigonClass 1 (show IsWhitneyDisk (torus.model qS realCircle)
      (torus.model qS unitCircle) (pt 1) (pt (-1)) (bigon 1) from isWhitneyDisk_bigon 1)) ↔
      Contributes k (bigonClass 2 (show IsWhitneyDisk (torus.model qS realCircle)
        (torus.model qS unitCircle) (pt 1) (pt (-1)) (bigon 2) by
          simpa [corner] using isWhitneyDisk_bigon 2)) := by
    rw [contributes_bigonClass_iff, contributes_bigonClass_iff]
    exact forall_congr' fun m => by rw [if_neg (h 1 (Or.inl rfl) m), if_neg (h 2 (Or.inr rfl) m)]
  rw [if_congr e rfl rfl]
  exact CharTwo.add_self_eq_zero _

/-- A polynomial is the sum of its monomials. -/
theorem finsum_monomial_coeff (p : MvPolynomial (Fin 2) (ZMod 2)) :
    ∑ᶠ k, MvPolynomial.monomial k (MvPolynomial.coeff k p) = p := by
  rw [finsum_eq_sum_of_support_subset (s := p.support), MvPolynomial.support_sum_monomial_coeff]
  intro k hk
  rw [Function.mem_support] at hk
  exact MvPolynomial.mem_support_iff.2 fun h => hk (by rw [h, map_zero])

/-- The differential in the first power of the sphere. -/
theorem minusDifferential_model
    (hp : pt 1 ∈ torus.model qS realCircle ∩ torus.model qS unitCircle)
    (hm : pt (-1) ∈ torus.model qS realCircle ∩ torus.model qS unitCircle) :
    minusDifferential.model qS realCircle unitCircle SpherePair.basepoint sphereJ
        (Finsupp.single ⟨pt (-1), hm⟩ 1) =
      Finsupp.single ⟨pt 1, hp⟩ (MvPolynomial.X 0 + MvPolynomial.X 1) ∧
    minusDifferential.model qS realCircle unitCircle SpherePair.basepoint sphereJ
        (Finsupp.single ⟨pt 1, hp⟩ 1) = 0 := by
  unfold minusDifferential.model
  rw [Finsupp.linearCombination_single, Finsupp.linearCombination_single, one_smul, one_smul]
  constructor
  · refine (finsum_eq_single _ (⟨pt 1, hp⟩ : ↥(torus.model qS realCircle ∩
      torus.model qS unitCircle)) fun y hy => ?_).trans (congrArg _ ?_)
    · have h : (y : Fin 1 → OnePoint ℂ) = pt (-1) :=
        (eq_plus_or_eq_minus y.2).resolve_left fun h => hy (Subtype.ext h)
      obtain ⟨y, hy'⟩ := y
      obtain rfl : y = pt (-1) := h
      simp only [diskCount_self, map_zero, finsum_zero, Finsupp.single_zero]
    · exact (finsum_congr fun k => congrArg (MvPolynomial.monomial k) (diskCount_minus k)).trans
        (finsum_monomial_coeff _)
  · refine finsum_eq_zero_of_forall_eq_zero fun y => ?_
    obtain ⟨y, hy⟩ := y
    rcases eq_plus_or_eq_minus hy with rfl | rfl
    · simp only [diskCount_self, map_zero, finsum_zero, Finsupp.single_zero]
    · refine (congrArg _ ((finsum_congr fun k => (congrArg (MvPolynomial.monomial k)
        (diskCount_plus k)).trans (map_zero _)).trans finsum_zero)).trans (Finsupp.single_zero _)

/-- The differential in the symmetric product. -/
theorem minusDifferential_sym {a b : Fin 1 → Set (OnePoint ℂ)} (ha : a = realCircle)
    (hb : b = unitCircle) (hp : plusPoint ∈ torus a ∩ torus b) (hm : minusPoint ∈ torus a ∩ torus b) :
    minusDifferential a b SpherePair.basepoint
        (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))
        (Finsupp.single ⟨minusPoint, hm⟩ 1) =
      Finsupp.single ⟨plusPoint, hp⟩ (MvPolynomial.X 0 + MvPolynomial.X 1) ∧
    minusDifferential a b SpherePair.basepoint
        (complexStructurePath (SymmetricProductSpace (OnePoint ℂ) 1))
        (Finsupp.single ⟨plusPoint, hp⟩ 1) = 0 := by
  subst ha hb
  have key := ComplexTransport.minusDifferential_model_domLCongr
    (FirstPower.symmDiffeomorph (OnePoint ℂ)) (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle
    (ModuliTransport.intertwines_smul_I _) SpherePair.basepoint
  have hmem : ∀ {x : Fin 1 → OnePoint ℂ}, SymmetricProductSpace.mk x ∈ torus realCircle ∩
      torus unitCircle → x ∈ torus.model qS realCircle ∩ torus.model qS unitCircle := by
    rintro x ⟨⟨y, hy, hyx⟩, z, hz, hzx⟩
    exact ⟨⟨y, hy, mk_injective hyx⟩, z, hz, mk_injective hzx⟩
  have he : ∀ {x : Fin 1 → OnePoint ℂ} (h : SymmetricProductSpace.mk x ∈ torus realCircle ∩
      torus unitCircle), ComplexTransport.generatorEquiv
      (FirstPower.symmDiffeomorph (OnePoint ℂ)).toEquiv
      (FirstPower.symmDiffeomorph_apply (S := OnePoint ℂ)) realCircle unitCircle ⟨x, hmem h⟩ =
        ⟨SymmetricProductSpace.mk x, h⟩ := fun h =>
    Subtype.ext (FirstPower.symmDiffeomorph_apply _)
  obtain ⟨h1, h2⟩ := minusDifferential_model (hmem hp) (hmem hm)
  constructor
  · have h := key (Finsupp.single ⟨_, hmem hm⟩ 1)
    rw [h1, Finsupp.domLCongr_single, Finsupp.domLCongr_single, he hm, he hp] at h
    exact h
  · have h := key (Finsupp.single ⟨_, hmem hp⟩ 1)
    rw [h2, Finsupp.domLCongr_single, he hp, map_zero] at h
    exact h

/-- The differential of the generator `-1`. -/
theorem minusDifferential_minus :
    minusDifferential (range ∘ diagram.lower) (range ∘ diagram.upper) diagram.w
      (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d))
      (Finsupp.single minus 1) =
        Finsupp.single plus ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) (ZMod 2))) :=
  (minusDifferential_sym curves_eq.1 curves_eq.2 plus.2 minus.2).1

/-- The differential of the generator `1`. -/
theorem minusDifferential_plus :
    minusDifferential (range ∘ diagram.lower) (range ∘ diagram.upper) diagram.w
      (complexStructurePath (SymmetricProductSpace diagram.Surface diagram.d))
      (Finsupp.single plus 1) = 0 :=
  (minusDifferential_sym curves_eq.1 curves_eq.2 plus.2 minus.2).2

end Published2.LinkFloer.Sphere
