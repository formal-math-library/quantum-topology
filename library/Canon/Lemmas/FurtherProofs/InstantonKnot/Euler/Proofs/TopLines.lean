/-
The parity of the top lines of products.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Euler.Proofs.TwistedPolynomial

/-!
# The top lines of products

The product of a surface and the circle and the product with a bundle that is odd on a torus of
orbits are joined by two surgery triangles.  The other terms have no top part, so the top lines of
both products have the same parity for the canonical grading.

## Main results

* `InstantonKnot.Laws.euler_of_isTriangle`: the polynomials of the surfaces in a triangle.
* `InstantonKnot.ValueLaws.topEigenspace_le`: if the top line of one product is odd, then so are
  those of all products with a twisted bundle.
-/

open scoped Manifold ContDiff LaurentPolynomial
open Set Module InstantonFloer.Admissible LaurentPolynomial
open FurtherProofs.PropertyP (IsCircleMap)

noncomputable section

namespace FurtherProofs.InstantonKnot

open GradedOperators Marked

attribute [local instance] Marked.finiteDimensional_homology

/-- **The polynomials of the surfaces in a surgery triangle** in which the first Betti number of the
first or of the second manifold is larger than the others. -/
theorem Laws.euler_of_isTriangle (L : Laws) (hT : TriangleLaw) {A B C : Marked}
    (h : A.IsTriangle B C) {a : FloerData A.orientation A.curve} (d : OrientationData a)
    {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε) (hc : GaugeAnalysis.IsCanonicalParity d ε)
    {b : FloerData B.orientation B.curve} (d' : OrientationData b) {ε' : b.CriticalClass → ZMod 2}
    (hε' : d'.IsParity ε') (hc' : GaugeAnalysis.IsCanonicalParity d' ε')
    {c : FloerData C.orientation C.curve} (d'' : OrientationData c) {ε'' : c.CriticalClass → ZMod 2}
    (hε'' : d''.IsParity ε'') (hc'' : GaugeAnalysis.IsCanonicalParity d'' ε'') :
    (A.betti = B.betti + 1 → (L.fibreOperators d' hε' B.isCircleMap_surface).euler 1 -
      (L.fibreOperators d'' hε'' C.isCircleMap_surface).euler 1 =
        (L.fibreOperators d hε A.isCircleMap_surface).euler 1) ∧
    (B.betti = A.betti + 1 → (L.fibreOperators d'' hε'' C.isCircleMap_surface).euler 1 -
      (L.fibreOperators d hε A.isCircleMap_surface).euler 1 =
        (L.fibreOperators d' hε' B.isCircleMap_surface).euler 1) := by
  obtain ⟨κ, f, ν, f', ν', h, h', hB, hC⟩ := h
  obtain ⟨t⟩ := hT h h' hB hC d d' d''
  have hs := h'.surface
  rw [solidTorus_turnedTube] at hs
  obtain ⟨s, s', s''⟩ := t.mu A.isCircleMap_surface B.isCircleMap_surface C.isCircleMap_surface
    h.surface hs
  have h1 : IsHom (L.fibreOperators d hε A.isCircleMap_surface)
      (L.fibreOperators d' hε' B.isCircleMap_surface) t.fst (t.degree 0) :=
    ⟨fun p => (t.mem_parityPart hc hc' hc'' p).1, fun _ => map_zero _, t.fst_muPoint, s⟩
  have h2 : IsHom (L.fibreOperators d' hε' B.isCircleMap_surface)
      (L.fibreOperators d'' hε'' C.isCircleMap_surface) t.snd (t.degree 1) :=
    ⟨fun p => (t.mem_parityPart hc hc' hc'' p).2.1, fun _ => map_zero _, t.snd_muPoint, s'⟩
  have h3 : IsHom (L.fibreOperators d'' hε'' C.isCircleMap_surface)
      (L.fibreOperators d hε A.isCircleMap_surface) t.thd (t.degree 2) :=
    ⟨fun p => (t.mem_parityPart hc hc' hc'' p).2.2, fun _ => map_zero _, t.thd_muPoint, s''⟩
  refine ⟨fun hb => ?_, fun hb => ?_⟩
  · rw [t.degree_of_betti_fst hb] at h1 h2 h3
    exact euler_sub_euler t.range_snd t.range_thd t.range_fst h2 h3 h1
  · rw [t.degree_of_betti_snd hb] at h1 h2 h3
    exact euler_sub_euler t.range_thd t.range_fst t.range_snd h3 h1 h2

/-- **The top line of a twisted product is odd** for the canonical grading if that of one product of
the same genus is. -/
theorem ValueLaws.topEigenspace_le (V : ValueLaws) (G : GradingLaws) {A B : Marked} {g : ℕ}
    (hg : 0 < g) (hA : A.IsProductOf g) {a : FloerData A.orientation A.curve}
    (d : OrientationData a) {ε : a.CriticalClass → ZMod 2} (hc : GaugeAnalysis.IsCanonicalParity d ε)
    (ht : topEigenspace (d.muOfMap A.surface) d.muPoint g ≤
        d.degreePart ε 1) (hB : B.IsTwistedProduct g)
    {b : FloerData B.orientation B.curve} (d' : OrientationData b) {ε' : b.CriticalClass → ZMod 2}
    (hc' : GaugeAnalysis.IsCanonicalParity d' ε') :
    topEigenspace (d'.muOfMap B.surface) d'.muPoint g ≤ d'.degreePart ε' 1 := by
  have htop {N : Marked} {n : FloerData N.orientation N.curve} (dN : OrientationData n) :
      topEigenspace (dN.muOfMap N.surface) dN.muPoint g =
        jointEigenspace (dN.muOfMap N.surface) dN.muPoint (2 * ((g - 1 : ℤ) : ℂ)) 2 := by
    rw [topEigenspace_natCast]
    push_cast
    ring_nf
  have h1 : ((V.laws.fibreOperators d (G.isParity d hc) A.isCircleMap_surface).euler 1).coeff
      (g - 1) = -1 := by
    rw [V.laws.coeff_euler_fibreOperators, ← htop,
      gradedDifference_of_le (V.laws.isCompl_parityPart d (G.isParity d hc)).disjoint ht,
      V.finrank_topEigenspace_of_isProductOf hg hA d, Nat.cast_one]
  have h2 : ((V.laws.fibreOperators d' (G.isParity d' hc') B.isCircleMap_surface).euler 1).coeff
      (g - 1) = -1 := by
    by_cases hA' : A.IsTwistedProduct g
    · rwa [← V.laws.euler_of_isSimilar G (hA'.isSimilar hB) d hc d' hc']
    have h2 : 2 ≤ g := (Nat.succ_le_of_lt hg).lt_of_ne fun h => hA' <| by
      subst h
      exact hA.isTwistedProduct
    let A₁ : Marked := { A with
      grading := fun _ => 1
      contMDiff_grading := contMDiff_const
      norm_grading := fun _ => norm_one }
    have h₁ : A₁.IsProductOf g :=
      ⟨hA.1, hA.2.imp fun _ h => ⟨h.toIsFreeCircleAction, h.surface_act⟩⟩
    obtain ⟨M, C, P, N, hM, hP, hP', hM', hN', hbM, hbP⟩ := h₁.exists_isTriangle h2
      (fun h => hA' ⟨h.1, h.2.imp fun _ h => ⟨⟨h.1.toIsFreeCircleAction, h.1.surface_act⟩, h.2⟩⟩)
      fun _ => rfl
    obtain ⟨m, ⟨dM⟩⟩ := V.exists_data M
    obtain ⟨c, ⟨dC⟩⟩ := V.exists_data C
    obtain ⟨p, ⟨dP⟩⟩ := V.exists_data P
    obtain ⟨n, ⟨dN⟩⟩ := V.exists_data N
    obtain ⟨εM, hcM⟩ := G.exists_isCanonicalParity dM
    obtain ⟨εC, hcC⟩ := G.exists_isCanonicalParity dC
    obtain ⟨εP, hcP⟩ := G.exists_isCanonicalParity dP
    obtain ⟨εN, hcN⟩ := G.exists_isCanonicalParity dN
    have h3 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (g - 1))
      ((V.laws.euler_of_isTriangle V.triangle hM (a := a) d (G.isParity d hc) hc dM
        (G.isParity dM hcM) hcM dC (G.isParity dC hcC) hcC).1 hbM)
    have h4 := congrArg (fun p : ℤ[T;T⁻¹] => p.coeff (g - 1))
      ((V.laws.euler_of_isTriangle V.triangle hP dC (G.isParity dC hcC) hcC dP
        (G.isParity dP hcP) hcP dN (G.isParity dN hcN) hcN).2 hbP)
    have h5 {N : Marked} (hN : N.HasSurface (g - 1)) {n : FloerData N.orientation N.curve}
        (dN : OrientationData n) {ε : n.CriticalClass → ZMod 2} (hε : dN.IsParity ε) :
        ((V.laws.fibreOperators dN hε N.isCircleMap_surface).euler 1).coeff (g - 1) = 0 := by
      have h0 : jointEigenspace (dN.muOfMap N.surface) dN.muPoint
          (2 * ((g - 1 : ℤ) : ℂ)) 2 = ⊥ := by
        by_contra h0
        obtain ⟨k, hk, h⟩ := (V.hasValues_of_hasSurface (fun h _ d => V.hasValues h d) hN
          dN).exists_eq_two_mul h0
        obtain rfl : (g - 1 : ℤ) = k := by exact_mod_cast mul_left_cancel₀ two_ne_zero h
        have h1 := le_abs_self (g - 1 : ℤ)
        omega
      rw [V.laws.coeff_euler_fibreOperators, h0, gradedDifference, bot_inf_eq, bot_inf_eq, sub_self]
    have h6 := h5 hM' dM (G.isParity dM hcM)
    have h7 := h5 hN' dN (G.isParity dN hcN)
    rw [← V.laws.euler_of_isSimilar G (hP'.isSimilar hB) dP hcP d' hc']
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h6, zero_sub] at h3
    rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, h7, zero_sub] at h4
    exact h4.symm.trans (h3.trans h1)
  rw [V.laws.coeff_euler_fibreOperators, ← htop, gradedDifference] at h2
  have h3 := (V.hasValues_of_isTwistedProduct hg hB d').2
  refine inf_eq_left.1 (Submodule.eq_of_le_of_finrank_le inf_le_left ?_)
  omega

end FurtherProofs.InstantonKnot
