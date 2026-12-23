/-
The classes of the self-dual indecomposable 1-morphisms as elements of the integral idempotented
quantum group.
-/
import Canon.Lemmas.KacMoody.Canonical.GammaBar
import Canon.Lemmas.Bicategory.Indecomposable
import Canon.Lemmas.KacMoody.Canonical.Triangular.SelfDual
import Mathlib.CategoryTheory.Idempotents.Biproducts

/-!
# The family of self-dual indecomposable classes

Let `γ` be a bijective linear map from a weight space of the integral form to the classes of the
1-morphisms that sends products of divided powers to their classes. The elements sent to the
classes of self-dual shifts of local idempotents are fixed by bar, every indecomposable class is
the class of a shift of one of them, and every class is a sum of such shifts.

* `KacMoody.U.exists_selfDual_family`: the family.
* `KacMoody.U.existsUnique_shift_of_bar_fixed`: the shift of an indecomposable 1-morphism is
  unique, and so is the 1-morphism with a given class.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents GradedPieces
open QuantumGroup

namespace CategoryTheory

/-- An object with local endomorphisms is indecomposable. -/
theorem indecomposable_of_isLocalRing_endRing {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] (P : C) [IsLocalRing (End P)] : Indecomposable P := by
  refine indecomposable_of_forall_idempotent P (one_ne_zero (α := End P)) fun e he => ?_
  have hi : IsIdempotentElem (show End P from e) := he
  rcases IsLocalRing.isUnit_or_isUnit_of_add_one (R := End P) (a := (show End P from e))
    (b := 1 - (show End P from e)) (add_sub_cancel _ _) with hu | hu
  · exact Or.inr ((IsIdempotentElem.iff_eq_one_of_isUnit hu).1 hi)
  · exact Or.inl (sub_eq_self.1 ((IsIdempotentElem.iff_eq_one_of_isUnit hu).1 hi.one_sub))

end CategoryTheory

namespace KTheory.SplitK0

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

/-- The class of an object with local endomorphisms is not zero. -/
theorem of_ne_zero_of_isLocalRing {C : Type u} [Category.{v} C] [Preadditive C]
    [HasFiniteBiproducts C] (hdec : ∀ X : C, ∃ (n : ℕ) (S : Fin n → C),
      (∀ i, IsLocalRing (End (S i))) ∧ Nonempty (X ≅ ⨁ S))
    {P : C} (hP : IsLocalRing (End P)) : of P ≠ 0 := by
  obtain ⟨φ, hφ⟩ := exists_count hdec (fun X => Nonempty (P ≅ X))
    (fun _ _ ⟨e⟩ ⟨e'⟩ => ⟨e' ≪≫ e⟩)
  intro h
  have h1 := (hφ P hP).1 ⟨Iso.refl P⟩
  rw [h, map_zero] at h1
  exact zero_ne_one h1

end KTheory.SplitK0

namespace KacMoody

attribute [local instance] hasBinaryBiproducts_of_finite_biproducts

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  (C : CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))
  (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
  (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))

include hQsymm ht in
/-- A family in a weight space of the integral form consisting of the preimages of the classes of
self-dual local idempotents: its members are fixed by bar, every indecomposable class is the
class of a shift of a member and conversely, and products of divided powers are sums of shifts
of members. -/
theorem U.exists_selfDual_family (lam mu : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ (γ : AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
          SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu)))),
      Function.Bijective γ →
      (∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu),
        γ (AUdot.divWord C α h w lam mu hw) = U.divClass k α h Q c C hα hQ0 hQ w lam mu hw) →
      ∃ B : Set (AUdot.Hom C α h lam mu),
        (∀ b ∈ B, Udot.bar C α h lam mu b.1 = b.1) ∧
        Submodule.span (LaurentPolynomial ℤ) B = ⊤ ∧
        (∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu),
          AUdot.divWord C α h w lam mu hw ∈ AddSubmonoid.closure
            {x | ∃ b ∈ B, ∃ s : ℤ, x = (LaurentPolynomial.T s : LaurentPolynomial ℤ) • b}) ∧
        (∀ b ∈ B, ∃ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (e : f ⟶ f) (he : e ≫ e = e)
          (hd : e ∈ Grading.deg f f 0) (s : ℤ),
          IsLocalIdem k (U.degreeSubmodule C hα hQ0 hQ) e ∧
          IsSelfDual k (U.degreeSubmodule C hα hQ0 hQ) U.reflect e s ∧
          γ b = SplitGrothendieck.classOfShiftedIdem f s e he hd) ∧
        (∀ b ∈ B, ∃ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu,
          Indecomposable P ∧ γ b = KTheory.SplitK0.of P) ∧
        ∀ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P →
          ∃ b ∈ B, ∃ s : ℤ,
            γ ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P := by
  let := U.grading k α h Q c C hα hQ0 hQ
  intro γ hγ hγd
  let r := U.k0Reflect (c := c) C hα hQ0 hQ lam mu
  have hrγ := U.k0Reflect_gamma C hα hQ0 hQ lam mu γ hγd
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  have hdec := fun R => Shifted.exists_iso_biproduct_isLocalRing_end k
    (a := Shifted.mk (U.obj k α h Q c lam)) (b := Shifted.mk (U.obj k α h Q c mu))
    (U.smul_mem_grading_deg C hα hQ0 hQ) hfd.1 hfd.2 R
  let S : Set ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
          SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu))) :=
    {x | ∃ w hw, x = U.divClass k α h Q c C hα hQ0 hQ w lam mu hw}
  have hS : Submodule.span (LaurentPolynomial ℤ) S = ⊤ := by
    suffices hspan : ∀ y, γ y ∈ Submodule.span (LaurentPolynomial ℤ) S from
      eq_top_iff.2 fun x _ => (hγ.2 x).choose_spec ▸ hspan _
    intro y
    induction y using AUdot.induction_on with
    | divWord w hw => exact Submodule.subset_span ⟨w, hw, hγd w hw⟩
    | zero => rw [map_zero]; exact zero_mem _
    | add y z hy hz => rw [map_add]; exact add_mem hy hz
    | smul p y hy => rw [map_smul]; exact Submodule.smul_mem _ _ hy
  have hfix : ∀ x ∈ S, r x = x := by
    rintro x ⟨w, hw, rfl⟩
    exact U.k0Reflect_divClass C hα hQ0 hQ w lam mu hw
  refine ⟨{b | ∃ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (e : f ⟶ f) (he : e ≫ e = e)
    (hd : e ∈ Grading.deg f f 0) (s : ℤ),
    IsLocalIdem k (U.degreeSubmodule C hα hQ0 hQ) e ∧
    IsSelfDual k (U.degreeSubmodule C hα hQ0 hQ) U.reflect e s ∧
    γ b = SplitGrothendieck.classOfShiftedIdem f s e he hd ∧ r (γ b) = γ b}, ?_⟩
  set B := {b | ∃ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (e : f ⟶ f) (he : e ≫ e = e)
    (hd : e ∈ Grading.deg f f 0) (s : ℤ),
    IsLocalIdem k (U.degreeSubmodule C hα hQ0 hQ) e ∧
    IsSelfDual k (U.degreeSubmodule C hα hQ0 hQ) U.reflect e s ∧
    γ b = SplitGrothendieck.classOfShiftedIdem f s e he hd ∧ r (γ b) = γ b}
  have hind : ∀ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P →
      ∃ b ∈ B, ∃ s : ℤ,
        γ ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P := by
    intro P hP
    obtain ⟨f, e, he, hd, s, t, hl, hsd, hr, ⟨φ⟩⟩ := U.exists_selfDual_localIdem C hα hQ0 hQ
      hQsymm ht (fun f => U.reflect) (fun _ => U.reflect_comp) (fun _ => U.reflect_reflect)
      (fun _ _ _ hx => U.reflect_mem_degreeSubmodule C hα hQ0 hQ hx) r
      (U.k0Reflect_T_smul C hα hQ0 hQ lam mu)
      (fun f t e he hd he' hd' => U.k0Reflect_classOfShiftedIdem C hα hQ0 hQ f t e he hd)
      hS hfix P hP
    obtain ⟨b, hb⟩ := hγ.2 (SplitGrothendieck.classOfShiftedIdem f s e he hd)
    refine ⟨b, ⟨f, e, he, hd, s, hl, hsd, hb, by rw [hb]; exact hr⟩, t, ?_⟩
    rw [map_smul, hb, SplitGrothendieck.T_smul_classOfShiftedIdem]
    exact (KTheory.SplitK0.of_iso φ).symm
  have hloc : ∀ R : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
      Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu))), IsLocalRing (End R) →
      Indecomposable (C := U.completedHom k α h Q c C hα hQ0 hQ lam mu) R := by
    intro R hR
    exact indecomposable_of_isLocalRing_endRing R
  have hsum : ∀ R : Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) :
      Shifted (U k α h Q c)) ⟶ Shifted.mk (U.obj k α h Q c mu))),
      ∃ x ∈ AddSubmonoid.closure
          {x | ∃ b ∈ B, ∃ s : ℤ, x = (LaurentPolynomial.T s : LaurentPolynomial ℤ) • b},
        γ x = KTheory.SplitK0.of R := by
    intro R
    obtain ⟨n, T, hT, ⟨φ⟩⟩ := hdec R
    choose b hb s hs using fun i => hind (T i) (hloc _ (hT i))
    refine ⟨∑ i, (LaurentPolynomial.T (s i) : LaurentPolynomial ℤ) • b i,
      sum_mem fun i _ => AddSubmonoid.subset_closure ⟨b i, hb i, s i, rfl⟩, ?_⟩
    rw [KTheory.SplitK0.of_iso φ, KTheory.SplitK0.of_biproduct, map_sum]
    exact Finset.sum_congr rfl fun i _ => hs i
  have hpos : ∀ (w : List (ℤˣ × I × ℕ)) (hw : lam + Udot.wtDiv α w = mu),
      AUdot.divWord C α h w lam mu hw ∈ AddSubmonoid.closure
        {x | ∃ b ∈ B, ∃ s : ℤ, x = (LaurentPolynomial.T s : LaurentPolynomial ℤ) • b} := by
    intro w hw
    obtain ⟨x, hx, he⟩ := hsum (Shifted.idemObj (word k α h Q c w lam mu hw) (divShift C w)
      (divIdem k α h Q c w lam mu hw) (divIdem_comp_self k α h Q c hQ0 w lam mu hw)
      (divIdem_mem_deg k α h Q c C hα hQ0 hQ w lam mu hw))
    rwa [← hγ.1 (he.trans (hγd w hw).symm)]
  refine ⟨?_, ?_, hpos, ?_, ?_, hind⟩
  · intro b hb
    obtain ⟨_, _, _, _, _, _, _, _, hr⟩ := hb
    exact congrArg Subtype.val (hγ.1 ((hrγ b).symm.trans hr))
  · refine eq_top_iff.2 ?_
    rintro x -
    have hcl : AddSubmonoid.closure
        {x | ∃ b ∈ B, ∃ s : ℤ, x = (LaurentPolynomial.T s : LaurentPolynomial ℤ) • b} ≤
        (Submodule.span (LaurentPolynomial ℤ) B).toAddSubmonoid :=
      AddSubmonoid.closure_le.2 fun x ⟨b, hb, s, hx⟩ =>
        hx ▸ Submodule.smul_mem _ _ (Submodule.subset_span hb)
    induction x using AUdot.induction_on with
    | divWord w hw => exact hcl (hpos w hw)
    | zero => exact zero_mem _
    | add y z hy hz => exact add_mem hy hz
    | smul p y hy => exact Submodule.smul_mem _ _ hy
  · intro b hb
    obtain ⟨f, e, he, hd, s, hl, hsd, hbe, -⟩ := hb
    exact ⟨f, e, he, hd, s, hl, hsd, hbe⟩
  · intro b hb
    obtain ⟨f, e, he, hd, s, hl, -, hbe, -⟩ := hb
    have hR := hloc _ (Shifted.isLocalRing_end_idemObj k
      (D := U.degreeSubmodule C hα hQ0 hQ) (fun _ _ _ _ => Iff.rfl) hl s he hd)
    refine ⟨Shifted.idemObj f s e he hd, hR, ?_⟩
    rw [hbe]
    unfold SplitGrothendieck.classOfShiftedIdem SplitGrothendieck.classOfIdem Shifted.idemObj
    rfl

include hQsymm ht in
/-- If a set of elements fixed by bar contains, up to one shift, a preimage of every
indecomposable class and consists of such preimages, the shift is unique and each of its
elements determines the indecomposable 1-morphism up to isomorphism. -/
theorem U.existsUnique_shift_of_bar_fixed (lam mu : X) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∀ (γ : AUdot.Hom C α h lam mu →ₗ[LaurentPolynomial ℤ]
      ((SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)) :
        SplitGrothendieck (Shifted (U k α h Q c))) ⟶
          SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu)))),
      Function.Injective γ →
      ∀ B : Set (AUdot.Hom C α h lam mu), (∀ b ∈ B, Udot.bar C α h lam mu b.1 = b.1) →
      (∀ b ∈ B, ∃ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu,
          Indecomposable P ∧ γ b = KTheory.SplitK0.of P) →
      (∀ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P →
          ∃ b ∈ B, ∃ s : ℤ,
            γ ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P) →
      (∀ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P →
          ∃! s : ℤ, ∃ b ∈ B,
            γ ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • b) = KTheory.SplitK0.of P) ∧
        ∀ b ∈ B, ∃ P : U.completedHom k α h Q c C hα hQ0 hQ lam mu,
          Indecomposable P ∧ γ b = KTheory.SplitK0.of P ∧
          ∀ P' : U.completedHom k α h Q c C hα hQ0 hQ lam mu, Indecomposable P' →
            γ b = KTheory.SplitK0.of P' → Nonempty (P ≅ P') := by
  let := U.grading k α h Q c C hα hQ0 hQ
  intro γ hγ B hbar hcls hall
  refine ⟨fun P hP => ?_, fun b hb => ?_⟩
  · obtain ⟨b, hb, s, hs⟩ := hall P hP
    refine ⟨s, ⟨b, hb, hs⟩, fun s' ⟨b', hb', hs'⟩ => ?_⟩
    have h1 := hγ (hs'.trans hs.symm)
    have h2 : (LaurentPolynomial.T (-s') : LaurentPolynomial ℤ) • b' =
        (LaurentPolynomial.T (-s) : LaurentPolynomial ℤ) • b := by
      have h3 := congrArg (fun x : AUdot.Hom C α h lam mu => Udot.bar C α h lam mu x.1) h1
      simp only [AUdot.bar_val_smul, hbar b hb, hbar b' hb', LaurentPolynomial.invert_T] at h3
      exact Subtype.ext h3
    have h5 : (LaurentPolynomial.T (2 * s' - s) - LaurentPolynomial.T s :
        LaurentPolynomial ℤ) • γ b = 0 := by
      have h4 := congrArg (fun x => (LaurentPolynomial.T (2 * s') : LaurentPolynomial ℤ) • γ x) h2
      simp only [map_smul, smul_smul, ← LaurentPolynomial.T_add] at h4
      rw [sub_smul, sub_eq_zero, sub_eq_add_neg, ← h4, show 2 * s' + -s' = s' by ring, ← map_smul,
        h1, map_smul]
    have := U.free_laurent_hom_of_symm (c := c) C hα hQ0 hQ hQsymm ht
      (SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c lam)))
      (SplitGrothendieck.mk (Shifted.mk (U.obj k α h Q c mu)))
    obtain ⟨R, hR, hbR⟩ := hcls b hb
    have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
      hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
        U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
          (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
    have hne : γ b ≠ 0 := by
      obtain ⟨f, t, e, E, hE, hE1, hl, ⟨φ⟩⟩ :=
        U.exists_isLocalIdem_of_indecomposable C hα hQ0 hQ hQsymm ht R hR
      subst hE1
      rw [hbR]
      exact KTheory.SplitK0.of_ne_zero_of_isLocalRing
        (fun R => Shifted.exists_iso_biproduct_isLocalRing_end k
          (U.smul_mem_grading_deg C hα hQ0 hQ) hfd.1 hfd.2 R)
        (isLocalRing_end_of_iso φ (Shifted.isLocalRing_end_idemObj k
          (D := U.degreeSubmodule C hα hQ0 hQ) (fun _ _ _ _ => Iff.rfl) hl t
          (congrArg Subtype.val hE) (Grading.mem_of_eq (sub_self t) E.2)))
    have h7 := (smul_eq_zero.1 h5).resolve_right hne
    rw [sub_eq_zero] at h7
    by_contra hne'
    have h8 := congrArg (fun p : LaurentPolynomial ℤ => p.coeff s) h7
    simp [show 2 * s' - s ≠ s by omega] at h8
  · obtain ⟨P, hP, hbP⟩ := hcls b hb
    exact ⟨P, hP, hbP, fun P' hP' hbP' =>
      U.nonempty_iso_of_splitK0_eq C hα hQ0 hQ hQsymm ht P P' hP hP' (hbP.symm.trans hbP')⟩

end KacMoody
