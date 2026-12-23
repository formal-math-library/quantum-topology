/-
The indecomposable 1-morphisms of the completed 2-category of Khovanov and Lauda have self-dual
shifts and are determined by their classes.
-/
import Canon.Lemmas.Bicategory.ShiftedSelfDual
import Canon.Lemmas.KacMoody.Canonical.LocalIdempotent

/-!
# Self-dual shifts of the indecomposable 1-morphisms

Let a reflection of the 2-morphisms act on the classes of the split Grothendieck group
semilinearly for `T ↦ T⁻¹` and fix a set of generators. Then every indecomposable 1-morphism of
`U̇(λ, μ)` is a shift of the image of a self-dual local idempotent, and the class of the latter
is fixed. Indecomposable 1-morphisms with the same class are isomorphic.

* `KacMoody.U.exists_selfDual_localIdem`: the self-dual shift.
* `KacMoody.U.nonempty_iso_of_splitK0_eq`: equal classes.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents GradedPieces

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hQsymm ht in
/-- Every indecomposable object of `U̇(λ, μ)` is a shift of the image of a self-dual local
idempotent, whose class is fixed by the reflection. -/
theorem U.exists_selfDual_localIdem {lam mu : X}
    (dual : ∀ f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu, (f ⟶ f) →+ (f ⟶ f))
    (hcomp : ∀ f (x y : f ⟶ f), dual f (x ≫ y) = dual f y ≫ dual f x)
    (hinvol : ∀ f (x : f ⟶ f), dual f (dual f x) = x)
    (hmem : ∀ f (n : ℤ), ∀ x ∈ U.degreeSubmodule C hα hQ0 hQ f f n,
      dual f x ∈ U.degreeSubmodule C hα hQ0 hQ f f n)
    (r : letI := U.grading k α h Q c C hα hQ0 hQ
      ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))) →+
      ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))))
    (hr : ∀ (n : ℤ) x, r ((LaurentPolynomial.T n : LaurentPolynomial ℤ) • x) =
      (LaurentPolynomial.T (-n) : LaurentPolynomial ℤ) • r x)
    (hr' : letI := U.grading k α h Q c C hα hQ0 hQ
      ∀ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (t : ℤ) (e : f ⟶ f) (he : e ≫ e = e)
        (hd : e ∈ Grading.deg f f 0) (he' : dual f e ≫ dual f e = dual f e)
        (hd' : dual f e ∈ Grading.deg f f 0),
        r (SplitGrothendieck.classOfShiftedIdem f t e he hd) =
          SplitGrothendieck.classOfShiftedIdem f (-t) (dual f e) he' hd')
    {S : letI := U.grading k α h Q c C hα hQ0 hQ
      Set ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
          SplitGrothendieck (Shifted (U k α h Q c))) ⟶
        SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu)))}
    (hS : letI := U.grading k α h Q c C hα hQ0 hQ; Submodule.span (LaurentPolynomial ℤ) S = ⊤)
    (hfix : ∀ x ∈ S, r x = x)
    (P : U.completedHom k α h Q c C hα hQ0 hQ lam mu) (hP : Indecomposable P) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (e : f ⟶ f) (he : e ≫ e = e)
      (hd : e ∈ Grading.deg f f 0) (s t : ℤ),
      IsLocalIdem k (U.degreeSubmodule C hα hQ0 hQ) e ∧
      IsSelfDual k (U.degreeSubmodule C hα hQ0 hQ) (dual f) e s ∧
      r (SplitGrothendieck.classOfShiftedIdem f s e he hd) =
        SplitGrothendieck.classOfShiftedIdem f s e he hd ∧
      Nonempty ((show Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
          Shifted.mk (U.obj k α h Q c mu))) from P) ≅ Shifted.idemObj f (s + t) e he hd) := by
  let := U.grading k α h Q c C hα hQ0 hQ
  obtain ⟨f, t, e, E, hE, hE1, hloc, ⟨φ⟩⟩ :=
    U.exists_isLocalIdem_of_indecomposable C hα hQ0 hQ hQsymm ht P hP
  subst hE1
  have he : E.1 ≫ E.1 = E.1 := congrArg Subtype.val hE
  have hd : E.1 ∈ Grading.deg f f 0 := Grading.mem_of_eq (sub_self t) E.2
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  obtain ⟨s, hs, hs'⟩ := Shifted.exists_isSelfDual k (U.smul_mem_grading_deg C hα hQ0 hQ) hfd.1
    hfd.2
    (D := U.degreeSubmodule C hα hQ0 hQ) (fun _ _ _ _ => Iff.rfl) (dual f) (hcomp f) (hinvol f)
    (hmem f) r hr (hr' f) hS hfix hloc he hd
  exact ⟨f, E.1, he, hd, s, t - s, hloc, hs, hs',
    ⟨φ ≪≫ eqToIso (by rw [add_sub_cancel]; rfl)⟩⟩

include hQsymm ht in
/-- Indecomposable objects of `U̇(λ, μ)` with the same class are isomorphic. -/
theorem U.nonempty_iso_of_splitK0_eq {lam mu : X}
    (P P' : U.completedHom k α h Q c C hα hQ0 hQ lam mu) (hP : Indecomposable P)
    (hP' : Indecomposable P') (hcl : KTheory.SplitK0.of P = KTheory.SplitK0.of P') :
    Nonempty (P ≅ P') := by
  let := U.grading k α h Q c C hα hQ0 hQ
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  have hdec := fun R => Shifted.exists_iso_biproduct_isLocalRing_end k
    (a := Shifted.mk (U.obj k α h Q c lam)) (b := Shifted.mk (U.obj k α h Q c mu))
    (U.smul_mem_grading_deg C hα hQ0 hQ) hfd.1 hfd.2 R
  have hloc : ∀ R : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable R →
      IsLocalRing (End (show Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
        Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu))) from R)) := fun R hR => by
    obtain ⟨f, t, e, E, hE, hE1, hl, ⟨φ⟩⟩ :=
      U.exists_isLocalIdem_of_indecomposable C hα hQ0 hQ hQsymm ht R hR
    subst hE1
    exact isLocalRing_end_of_iso φ (Shifted.isLocalRing_end_idemObj k
      (D := U.degreeSubmodule C hα hQ0 hQ) (fun _ _ _ _ => Iff.rfl) hl t
      (congrArg Subtype.val hE) (Grading.mem_of_eq (sub_self t) E.2))
  exact KTheory.SplitK0.nonempty_iso_of_of_eq hdec (hloc P hP) (hloc P' hP') hcl

end KacMoody
