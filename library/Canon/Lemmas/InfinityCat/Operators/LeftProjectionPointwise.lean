import Canon.Lemmas.CategoryTheory.Monoidal.LeftProjectionFormula
import Canon.Lemmas.InfinityCat.Operators.BraidedFunctor
import Canon.Lemmas.InfinityCat.Operators.LeftProjectionMap
import Canon.Lemmas.InfinityCat.Operators.StrictSquareBaseChange

/-!
# The left projection formula tested on a family of squares

Let `f` be a symmetric monoidal functor with a left adjoint, and for each index let a commutative
square of symmetric monoidal functors compare it with another one, `f'`.  If the functors out of
the source of `f` jointly reflect isomorphisms, universal arrows of `f` are pushed to universal
ones, and each `f'` has universal arrows tensored with its values universal, then the left
projection formula holds for `f`.

See more: Gaitsgory, *Contractibility of the space of rational maps*, Section 1.5.

## Main results

* `InfinityCat.Operators.satisfiesLeftProjectionFormula_of_pointwise`: the criterion.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory Functor.LaxMonoidal

namespace InfinityCat

namespace Operators

open SymmetricMonoidalInfinityCategory

variable {C D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
  (hf : IsSymmetricMonoidalFunctor C D f) {L : underlyingQCat D ⟶ underlyingQCat C}
  (adj : Adjunction L (underlyingFunctor hf))

/-- **The left projection formula from a family of squares.** -/
theorem satisfiesLeftProjectionFormula_of_pointwise {ι : Type*}
    {C' D' : ι → SymmetricMonoidalInfinityCategory.{u}}
    {p : ∀ i, C.total ⟶ (C' i).total} (hp : ∀ i, IsSymmetricMonoidalFunctor C (C' i) (p i))
    {p' : ∀ i, D.total ⟶ (D' i).total} (hp' : ∀ i, IsSymmetricMonoidalFunctor D (D' i) (p' i))
    {f' : ∀ i, (C' i).total ⟶ (D' i).total}
    (hf' : ∀ i, IsSymmetricMonoidalFunctor (C' i) (D' i) (f' i))
    (hsq : ∀ i, p i ≫ f' i = f ≫ p' i)
    (hcons : ∀ {M N : ((truncation 2).obj (underlyingQCat C).obj).HomotopyCategory} (d : M ⟶ N),
      (∀ i, IsIso ((HoCat.functor (underlyingFunctor (hp i))).map d)) → IsIso d)
    (hpush : ∀ (i : ι) (M : ((truncation 2).obj (underlyingQCat D).obj).HomotopyCategory) (N : ((truncation 2).obj (underlyingQCat C).obj).HomotopyCategory)
      (η : M ⟶ (HoCat.functor (underlyingFunctor hf)).obj N),
      (HoCat.functor (underlyingFunctor hf)).IsUniversalArrowTo η →
      ∀ h : (HoCat.functor (underlyingFunctor (hp' i))).obj
          ((HoCat.functor (underlyingFunctor hf)).obj N) =
        (HoCat.functor (underlyingFunctor (hf' i))).obj
          ((HoCat.functor (underlyingFunctor (hp i))).obj N),
      (HoCat.functor (underlyingFunctor (hf' i))).IsUniversalArrowTo
        ((HoCat.functor (underlyingFunctor (hp' i))).map η ≫ eqToHom h))
    (hloc : ∀ (i : ι) (A : Colours (isOperatorCategory_homotopyIndex (D' i)))
      (R B : Colours (isOperatorCategory_homotopyIndex (C' i)))
      (v : A ⟶ (colourMap (hf' i)).obj R), (colourMap (hf' i)).IsUniversalArrowTo v →
      (colourMap (hf' i)).IsUniversalArrowTo
        (v ▷ (colourMap (hf' i)).obj B ≫ μ (colourMap (hf' i)) R B)) :
    SatisfiesLeftProjectionFormula hf adj := by
  choose e hmon he using fun i => exists_strictColourSquare hf (hp i) (hp' i) (hf' i) (hsq i)
  have := hmon
  have := isEquivalence_underlyingToColours C
  have := isEquivalence_underlyingToColours D
  have hsurj : ∀ (E : SymmetricMonoidalInfinityCategory.{u})
      (x : Colours (isOperatorCategory_homotopyIndex E)),
      ∃ n : ((truncation 2).obj (underlyingQCat E).obj).HomotopyCategory, (underlyingToColours E).obj n = x := fun E x =>
    let ⟨n, hn⟩ := exists_fibreObj_eq E x.1 x.2
    ⟨_, (Subtype.ext hn : colourAt E n = x)⟩
  refine satisfiesLeftProjectionFormula_of_isUniversalArrowTo hf adj fun a r b v hv => ?_
  obtain ⟨R', u', hu'⟩ : ∃ (R' : _) (u' : a ⊗ (colourMap hf).obj b ⟶ (colourMap hf).obj R'),
      (colourMap hf).IsUniversalArrowTo u' := by
    obtain ⟨M, hM⟩ := hsurj D (a ⊗ (colourMap hf).obj b)
    obtain ⟨M, rfl⟩ := Truncated.HomotopyCategory.mk_surjective M
    rw [← hM]
    exact ⟨_, _, isUniversalArrowTo_colourUnit hf adj M⟩
  refine Functor.IsUniversalArrowTo.whiskerRight_of_pointwise (Φ := colourMap hf) e ?_ ?_
    (fun i {A R} u hu B => hloc i A R B u hu) hv hu'
  · intro x y d hd
    obtain ⟨n, rfl⟩ := hsurj C x
    obtain ⟨n', rfl⟩ := hsurj C y
    obtain ⟨d, rfl⟩ := (underlyingToColours C).map_surjective d
    suffices IsIso d from Functor.map_isIso _ _
    refine hcons d fun i => ?_
    have h₁ : IsIso ((underlyingToColours (C' i)).map
        ((HoCat.functor (underlyingFunctor (hp i))).map d)) :=
      (NatIso.isIso_map_iff (underlyingToColoursIso (hp i)) d).1 (hd i)
    have := isEquivalence_underlyingToColours (C' i)
    exact isIso_of_reflects_iso _ (underlyingToColours (C' i))
  · intro i x y u hu
    obtain ⟨m, rfl⟩ := hsurj D x
    obtain ⟨n, rfl⟩ := hsurj C y
    obtain ⟨η, hη⟩ := (underlyingToColours D).map_surjective
      (u ≫ (underlyingToColoursIso hf).hom.app n)
    obtain rfl : u = (underlyingToColours D).map η ≫ (underlyingToColoursIso hf).inv.app n := by
      rw [hη, Category.assoc, Iso.hom_inv_id_app]
      exact (Category.comp_id u).symm
    have hη' := (Functor.IsUniversalArrowTo.map_equivalence_iff
      (underlyingToColoursIso hf).symm η).1 hu
    have hs : (HoCat.functor (underlyingFunctor (hp' i))).obj
          ((HoCat.functor (underlyingFunctor hf)).obj n) =
        (HoCat.functor (underlyingFunctor (hf' i))).obj
          ((HoCat.functor (underlyingFunctor (hp i))).obj n) :=
      congrArg (fun w : underlyingQCat C ⟶ underlyingQCat (D' i) => (HoCat.functor w).obj n)
        (underlyingFunctor_square hf (hp i) (hp' i) (hf' i) (hsq i)).symm
    have := isEquivalence_underlyingToColours (C' i)
    have := isEquivalence_underlyingToColours (D' i)
    have hk := (Functor.IsUniversalArrowTo.map_equivalence_iff
      (underlyingToColoursIso (hf' i)).symm _).2 (hpush i _ _ η hη' hs)
    refine (congrArg _ ?_).mp hk
    obtain ⟨q, hq⟩ := he i ((underlyingToColours C).obj n)
    have hinv : (e i).inv.app ((underlyingToColours C).obj n) = eqToHom q.symm := by
      rw [← cancel_epi ((e i).hom.app ((underlyingToColours C).obj n)), Iso.hom_inv_id_app, hq,
        eqToHom_trans, eqToHom_refl]
    have hnat := (underlyingToColoursIso (hp' i)).hom.naturality η
    simp only [Iso.symm_hom, hinv, Functor.map_comp, eqToHom_map, Category.assoc]
    have hnat' : (colourMap (hp' i)).map ((underlyingToColours D).map η) =
        (underlyingToColours (D' i)).map ((HoCat.functor (underlyingFunctor (hp' i))).map η) :=
      (Category.comp_id _).symm.trans (hnat.trans (Category.id_comp _))
    have key : ∀ {T T' T'' : Colours (isOperatorCategory_homotopyIndex (D' i))} (g : T ⟶ T')
        (h₁ : T' = T'') (h₂ : T' = T'') (f₁ : T'' ⟶ T'') (f₂ : T' ⟶ T'),
        f₁ = 𝟙 _ → f₂ = 𝟙 _ → g ≫ eqToHom h₁ ≫ f₁ = g ≫ f₂ ≫ eqToHom h₂ := by
      rintro T T' T'' g h₁ h₂ f₁ f₂ rfl rfl
      simp
    rw [hnat']
    exact key _ _ _ _ _ rfl ((colourMap (hp' i)).map_id _)

end Operators

end InfinityCat
