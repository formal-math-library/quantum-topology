/-
The Laurent polynomials of surfaces in closed 3-manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GluedPolynomial
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.GradingLaws
import Canon.Lemmas.FurtherProofs.InstantonKnot.Independence.Moves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Algebra

/-!
# Laurent polynomials of surfaces

The generalised eigenspaces of the operator of a surface, on the part of the instanton homology of a
closed 3-manifold on which the operator of a point has the eigenvalue `2`, have Euler
characteristics.  They are the coefficients of a Laurent polynomial, which is multiplicative for
gluings along tori.

## Main definitions

* `InstantonKnot.Laws.fibreOperators`: the operators of a point and of one surface.

## Main results

* `InstantonKnot.Laws.euler_operators`: the polynomial of a marked torus.
* `InstantonKnot.Laws.euler_mul`: adding a torus on which the bundle is odd.
* `InstantonKnot.Laws.euler_of_diffeomorph`: diffeomorphic manifolds.
* `InstantonKnot.Laws.exists_euler_eq_mul`: gluings.
-/

open scoped Manifold ContDiff LaurentPolynomial TensorProduct
open Set Module InstantonFloer.Admissible LaurentPolynomial
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

attribute [local instance] Marked.finiteDimensional_homology

/-- The polynomial only depends on the summands. -/
theorem GradedOperators.euler_congr {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {G G' : GradedOperators V} {g g' : ℤ} (hp : G.part = G'.part)
    (h : ∀ i, G.summand g i = G'.summand g' i) : G.euler g = G'.euler g' :=
  LaurentPolynomial.ext fun i => by rw [coeff_euler, coeff_euler, hp, h]

namespace Laws

variable (L : Laws) {A B P : Marked} {a : FloerData A.orientation A.curve} (d : OrientationData a)
  {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) {θ : A.Y → ℂ} (hθ : IsCircleMap θ)

/-- The instanton homology of a manifold with the operators of a point and of the surface dual to
the map `θ`. -/
def fibreOperators : GradedOperators d.homology where
  part := d.degreePart ε
  isCompl := L.isCompl_parityPart d hε
  surface := 0
  point := d.muPoint
  grading := d.muOfMap θ
  commute_surface_point := Commute.zero_left _
  commute_surface_grading := Commute.zero_left _
  commute_point_grading := (L.commute_muPoint d hθ).symm
  surface_mem _ _ _ := zero_mem _
  point_mem := L.muPoint_mem_parityPart d hε
  grading_mem := L.mu_mem_parityPart d hε hθ

theorem topEigenspace_fibreOperators : topEigenspace (L.fibreOperators d hε hθ).surface
    (L.fibreOperators d hε hθ).point 1 = End.maxGenEigenspace d.muPoint 2 := by
  refine inf_eq_right.2 fun x _ => (End.mem_maxGenEigenspace _ _ _).2 ⟨1, ?_⟩
  simp [fibreOperators]

theorem summand_fibreOperators (i : ℤ) : (L.fibreOperators d hε hθ).summand 1 i =
    jointEigenspace (d.muOfMap θ) d.muPoint (2 * i) 2 := by
  rw [GradedOperators.summand, doubledEigenPart, topEigenspace_fibreOperators, inf_comm]
  rfl

/-- **The polynomial of a marked torus** is that of its second surface. -/
theorem euler_operators (hA : IsOddSurface A.curve A.surface 1) :
    (Marked.operators L d hε).euler 1 = (L.fibreOperators d hε A.isCircleMap_grading).euler 1 := by
  refine GradedOperators.euler_congr rfl fun i => ?_
  rw [summand_fibreOperators, GradedOperators.summand, doubledEigenPart, jointEigenspace, inf_comm]
  refine congrArg _ (inf_eq_right.2 (le_of_le_of_eq
    ((IsNull.mk hA.toIsCircleMap (.inr hA)).maxGenEigenspace_le L d) (congrArg _ ?_)))
  norm_num

/-- A torus on which the bundle is odd does not change the polynomial of a surface. -/
theorem euler_mul {τ : A.Y → ℂ} (hτ : IsNull A.curve τ) :
    (L.fibreOperators d hε (hθ.mul hτ.toIsCircleMap)).euler 1 =
      (L.fibreOperators d hε hθ).euler 1 := by
  refine GradedOperators.euler_congr rfl fun i => ?_
  rw [summand_fibreOperators, summand_fibreOperators,
    (L.isAdditive_mu d).mul hθ hτ.toIsCircleMap]
  exact jointEigenspace_add (L.commute_mu d hθ hτ.toIsCircleMap) (hτ.maxGenEigenspace_le L d) _

/-- The polynomials of diffeomorphic manifolds, for the canonical grading. -/
theorem euler_of_diffeomorph (G : GradingLaws) (f : A.Y ≃ₘ⟮𝓡 3, 𝓡 3⟯ B.Y)
    (hf : A.orientation.Preserves B.orientation f)
    (hw : BoundsModTwo (symmDiff (f '' A.curve) B.curve)) {b : FloerData B.orientation B.curve}
    (d' : OrientationData b) {ε' : b.CriticalClass → ZMod 2} (hε' : d'.IsParity ε')
    (hc : GaugeAnalysis.IsCanonicalParity d ε) (hc' : GaugeAnalysis.IsCanonicalParity d' ε') {η : B.Y → ℂ}
    (hη : IsCircleMap η) (h : SameClassOn univ θ (η ∘ f)) :
    (L.fibreOperators d hε hθ).euler 1 = (L.fibreOperators d' hε' hη).euler 1 := by
  obtain ⟨e, he, hpt, hpar⟩ := G.exists_equiv_of_diffeomorph f hf hw d d'
  have h1 := GradedOperators.euler_eq_of_equiv (G := L.fibreOperators d hε hθ)
    (G' := L.fibreOperators d' hε' hη) (g := 1) (α := 0) e
    ⟨fun q x hx => by rw [add_zero]; exact hpar _ _ hc hc' q x hx, fun x => map_zero e, hpt,
      fun x => ?_⟩
  · rw [h1, ZMod.val_zero, pow_zero, one_mul]
  · have h2 := he η hη x
    rwa [(L.isAdditive_mu d).eq_of_sameClassOn hθ
      ⟨hη.contMDiff.comp f.contMDiff, fun y => hη.norm_eq_one (f y)⟩ h] at h2

/-- **The polynomial of a gluing along tori** is a product, up to one sign. -/
theorem exists_euler_eq_mul (E : Excision A P B) (hE : E.genus = 1)
    {p : FloerData P.orientation P.curve} (dP : OrientationData p) {εP : p.CriticalClass → ZMod 2}
    (hεP : dP.IsParity εP) {b : FloerData B.orientation B.curve} (dB : OrientationData b)
    {εB : b.CriticalClass → ZMod 2} (hεB : dB.IsParity εB) {θP : P.Y → ℂ} (hθP : IsCircleMap θP)
    {θB : B.Y → ℂ} (hθB : IsCircleMap θB) (hfit : E.Fits θ θP θB)
    (hv : ∀ z, jointEigenspace (d.muOfMap θ) d.muPoint z 2 ≠ ⊥ → ∃ k : ℤ, z = 2 * k)
    (hvP : ∀ z, jointEigenspace (dP.muOfMap θP) dP.muPoint z 2 ≠ ⊥ → ∃ k : ℤ, z = 2 * k) :
    ∃ s : ZMod 2, (L.fibreOperators dB hεB hθB).euler 1 = (-1 : ℤ) ^ s.val •
      ((L.fibreOperators d hε hθ).euler 1 * (L.fibreOperators dP hεP hθP).euler 1) := by
  obtain ⟨e, hmu, hb, hpar⟩ := L.excision E d dP dB
  obtain ⟨s, hs⟩ := hpar _ _ _ hε hεP hεB
  have htop {N : Marked} {θ : N.Y → ℂ} (hθ : IsOddSurface N.curve θ E.genus)
      {n : FloerData N.orientation N.curve} (dN : OrientationData n) :
      topEigenspace (dN.muOfMap θ) dN.muPoint E.genus = End.maxGenEigenspace dN.muPoint 2 := by
    rw [hE] at hθ ⊢
    rw [topEigenspace, Nat.cast_one, Int.cast_one, mul_one, sub_self]
    exact inf_eq_right.2 ((IsNull.mk hθ.toIsCircleMap (.inr hθ)).maxGenEigenspace_le L dN)
  rw [htop E.isOddSurface_left, htop E.isOddSurface_right, htop E.isOddSurface] at hb
  refine ⟨s, GradedOperators.euler_eq_mul (e := e) hs (hmu hθ hθP hθB hfit) ?_ ?_ ?_⟩
  · rwa [topEigenspace_fibreOperators, topEigenspace_fibreOperators, topEigenspace_fibreOperators]
  · rw [topEigenspace_fibreOperators]
    exact fun z hz => hv z (by rwa [jointEigenspace, inf_comm])
  · rw [topEigenspace_fibreOperators]
    exact fun z hz => hvP z (by rwa [jointEigenspace, inf_comm])

end Laws

end FurtherProofs.InstantonKnot
