/-
The indecomposable 1-morphisms of the idempotent completion of the 2-category of Khovanov and
Lauda are cut out of shifted words by local idempotents.
-/
import Canon.Aliases.CategoryD
import Canon.KacMoody.IdempotentCompletion
import Canon.Lemmas.CategoryTheory.KrullSchmidt.LocalSummand
import Canon.Lemmas.CategoryTheory.PositiveEvaluation
import Canon.Lemmas.KacMoody.Canonical.HomCategory

/-!
# Indecomposable 1-morphisms are cut out of shifted words

* `KacMoody.U.exists_isLocalIdem_of_indecomposable`: an indecomposable object of `U̇(λ, μ)` is
  the image of an idempotent of degree zero on one shifted 1-morphism of `U` whose corner in
  degree zero is local.
-/

universe u v w

open CategoryTheory CategoryTheory.Bicategory CategoryTheory.Limits Idempotents

namespace CategoryTheory.Bicategory.Shifted

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)] [Grading B]
  (k : Type*) [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- An indecomposable direct summand of a formal sum of shifted 1-morphisms is the image of an
idempotent of degree zero on one of them with local corner. -/
theorem exists_isLocal_idempotent_of_indecomposable
    (hdeg : ∀ {a b : B} {f g : a ⟶ b} {n : ℤ} (r : k) {x : f ⟶ g},
      x ∈ Grading.deg f g n → r • x ∈ Grading.deg f g n)
    (hbdd : ∀ {a b : B} (f g : a ⟶ b), ∃ N : ℤ, ∀ n < N, Grading.deg f g n = ⊥)
    (hfin : ∀ {a b : B} (f g : a ⟶ b) (n : ℤ), ∃ S : Finset (f ⟶ g),
      ∀ x ∈ Grading.deg f g n, ∃ y ∈ Submodule.span k (S : Set (f ⟶ g)),
        x - y ∈ AddSubgroup.closure {z : f ⟶ g | ∃ (m : ℤ) (π : 𝟙 a ⟶ 𝟙 a) (η : f ⟶ g),
          0 < m ∧ π ∈ Grading.deg (𝟙 a) (𝟙 a) m ∧
            z = (λ_ f).inv ≫ π ▷ f ≫ (λ_ f).hom ≫ η})
    {a b : Shifted B} (P : Karoubi (Mat_ (a ⟶ b)))
    (hP : ¬IsZero P ∧ ∀ p : P ⟶ P, p ≫ p = p → p = 0 ∨ p = 𝟙 P) :
    ∃ (f : a.as ⟶ b.as) (t : ℤ) (e : f ⟶ f) (E : (Hom.mk f t : Hom a b) ⟶ Hom.mk f t)
      (hE : E ≫ E = E), E.1 = e ∧ e ∈ Grading.deg f f 0 ∧ e ≫ e = e ∧ e ≠ 0 ∧
      (∀ x ∈ Grading.deg f f 0, e ≫ x ≫ e = x →
        (∃ y ∈ Grading.deg f f 0, e ≫ y ≫ e = y ∧ x ≫ y = e ∧ y ≫ x = e) ∨
          ∃ y ∈ Grading.deg f f 0, e ≫ y ≫ e = y ∧ (e - x) ≫ y = e ∧ y ≫ (e - x) = e) ∧
      Nonempty (P ≅ ⟨(Mat_.embedding _).obj (Hom.mk f t), (Mat_.embedding _).map E, by
        rw [← Functor.map_comp, hE]⟩) := by
  let : ∀ a b : Shifted B, Linear k (a ⟶ b) := homLinear hdeg
  let : Linear k (Karoubi (Mat_ (a ⟶ b))) := Karoubi.linear k
  obtain ⟨J, hJc, hJn, hJf⟩ := exists_nil_submodule_end k hdeg hbdd (fun f g n => by
    obtain ⟨S, hS⟩ := hfin f g n
    exact Grading.exists_finset_sub_mem_divisible hdeg S hS) P
  have : Nontrivial (End P) := ⟨⟨1, 0, fun h10 => hP.1 ((IsZero.iff_id_eq_zero P).2 h10)⟩⟩
  have hloc : IsLocalRing (End P) :=
    @FiniteDimensional.isLocalRing_of_forall_idempotent_of_nil k _ (End P) _ _ J hJf _
      (fun a x hx => (hJc x hx a).2) (fun a x hx => (hJc x hx a).1) hJn
      fun e he => hP.2 e he
  obtain ⟨j, E, hE, hE0, hEloc, hiso⟩ := exists_isLocal_idempotent_of_isLocalRing_end P hloc
  refine ⟨(P.X.X j).hom, (P.X.X j).shift, E.1, E, hE, rfl, Grading.mem_of_eq (sub_self _) E.2,
    congrArg Subtype.val hE, fun h0 => hE0 (Subtype.ext h0), fun x hx hxE => ?_, hiso⟩
  rcases hEloc ⟨x, Grading.mem_of_eq (sub_self _).symm hx⟩ (Subtype.ext hxE) with
    ⟨y, hy, h1, h2⟩ | ⟨y, hy, h1, h2⟩
  · exact Or.inl ⟨y.1, Grading.mem_of_eq (sub_self _) y.2, congrArg Subtype.val hy,
      congrArg Subtype.val h1, congrArg Subtype.val h2⟩
  · exact Or.inr ⟨y.1, Grading.mem_of_eq (sub_self _) y.2, congrArg Subtype.val hy,
      congrArg Subtype.val h1, congrArg Subtype.val h2⟩

end CategoryTheory.Bicategory.Shifted

namespace KacMoody

variable {I : Type u} {X : Type v} [AddCommGroup X] {k : Type w} [Field k] {α : I → X}
  {h : I → X →+ ℤ} {Q : I → I → MvPolynomial (Fin 2) k} {c : X → I → kˣ}
  [Fact (IsBubbleCompatible α h Q c)]
  (C : QuantumGroup.CartanDatum I) (hα : ∀ i j, h i (α j) = C.cartan i j) (hQ0 : ∀ i, Q i i = 0)
  (hQ : ∀ i j, i ≠ j → MvPolynomial.IsWeightedHomogeneous ![C.pairing i i, C.pairing j j]
    (Q i j) (-(2 * C.pairing i j)))

/-- An indecomposable object of `U̇(λ, μ)` is isomorphic to the image of an idempotent of
degree zero on one shifted 1-morphism of `U`, whose corner in degree zero is local. -/
theorem U.exists_isLocalIdem_of_indecomposable
    (hQsymm : ∀ i j, Q i j = MvPolynomial.rename (Equiv.swap (0 : Fin 2) 1) (Q j i))
    (ht : ∀ i j, i ≠ j → IsUnit ((Q i j).coeff (Finsupp.single 0 (-C.cartan i j).toNat)))
    {lam mu : X} (P : U.completedHom k α h Q c C hα hQ0 hQ lam mu) (hP : Indecomposable P) :
    letI := U.grading k α h Q c C hα hQ0 hQ
    ∃ (f : U.obj k α h Q c lam ⟶ U.obj k α h Q c mu) (t : ℤ) (e : f ⟶ f)
      (E : (Shifted.Hom.mk f t : Shifted.Hom (Shifted.mk (U.obj k α h Q c lam))
        (Shifted.mk (U.obj k α h Q c mu))) ⟶ Shifted.Hom.mk f t) (hE : E ≫ E = E),
      E.1 = e ∧ GradedPieces.IsLocalIdem k (U.degreeSubmodule C hα hQ0 hQ) e ∧
      Nonempty ((show Karoubi (Mat_ ((Shifted.mk (U.obj k α h Q c lam) : Shifted (U k α h Q c)) ⟶
          Shifted.mk (U.obj k α h Q c mu))) from P) ≅
        ⟨(Mat_.embedding _).obj (Shifted.Hom.mk f t), (Mat_.embedding _).map E, by
          rw [← Functor.map_comp, hE]⟩) := by
  letI := U.grading k α h Q c C hα hQ0 hQ
  have hfd := U.hbdd_hfin_of_endoFD (k := k) (α := α) (h := h) (Q := Q) (c := c) C hα hQ0
    hQ (U.endoFD_of_normallyOrdered C hα hQ0 hQ fun a br x hw =>
      U.endoFD_normallyOrdered_of_star C hα hQ0 hQ (fun s t => hQsymm t s)
        (U.star c C hα hQ0 hQ hQsymm ht) a br x hw)
  obtain ⟨f, t, e, E, hE, h1, h2, h3, h4, h5, h6⟩ :=
    Shifted.exists_isLocal_idempotent_of_indecomposable k (U.smul_mem_grading_deg C hα hQ0 hQ)
      hfd.1 hfd.2 (a := Shifted.mk (U.obj k α h Q c lam)) (b := Shifted.mk (U.obj k α h Q c mu)) P
      (haveI : IsIdempotentComplete (U.completedHom k α h Q c C hα hQ0 hQ lam mu) := by
        delta U.completedHom; exact inferInstanceAs (IsIdempotentComplete (Karoubi _))
      (Aliases.CategoryD.indecomposable_iff_idempotents P).2.1 hP)
  exact ⟨f, t, e, E, hE, h1, ⟨h2, h3, h4, h5⟩, h6⟩

end KacMoody
