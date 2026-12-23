/-
Laws that hold in the universal category.
-/
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.CoPoissonReduction
import Canon.Lemmas.FurtherTheorems.EtingofKazhdan.Universal

/-!
# Structure maps that satisfy the laws of the universal category

Maps like those of a Hopf monoid satisfy the laws of the universal deformed cocommutative Hopf
monoid if terms that agree in the universal category have the same values.  Then they are the
structure maps of a Hopf monoid.  If even terms that agree modulo `h` have the same values, the
Hopf monoid is cocommutative and carries a co-Poisson bracket.

## Main definitions

* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsModel`: the laws of the universal category hold.
* `FurtherTheorems.EtingofKazhdan.HopfMaps.IsClassical`: the laws modulo `h` hold.
-/

noncomputable section

universe w v u

open CategoryTheory MonoidalCategory
open scoped MonObj ComonObj HopfObj

namespace FurtherTheorems.EtingofKazhdan

/-- The tensor product of two terms. -/
def HopfTerm.tensorHom {R : Type} {a b c d : Word} (f : HopfTerm.{w} R a b)
    (g : HopfTerm.{w} R c d) : HopfTerm.{w} R (.tensor a c) (.tensor b d) :=
  .comp (.whiskerRight f c) (.whiskerLeft b g)

/-- The exchange of the two middle factors of four letters. -/
def HopfTerm.exchange (R : Type) :
    HopfTerm.{w} R (.tensor (.tensor .letter .letter) (.tensor .letter .letter))
      (.tensor (.tensor .letter .letter) (.tensor .letter .letter)) :=
  .comp (.associator .letter .letter (.tensor .letter .letter))
    (.comp (.whiskerLeft .letter (.associatorInv .letter .letter .letter))
      (.comp (.whiskerLeft .letter (.whiskerRight (.braiding .letter .letter) .letter))
        (.comp (.whiskerLeft .letter (.associator .letter .letter .letter))
          (.associatorInv .letter .letter (.tensor .letter .letter)))))

/-- The exchange of the first two of three letters. -/
def HopfTerm.swapLeft (R : Type) : HopfTerm.{w} R (.tensor .letter (.tensor .letter .letter))
    (.tensor .letter (.tensor .letter .letter)) :=
  .comp (.associatorInv .letter .letter .letter)
    (.comp (.whiskerRight (.braiding .letter .letter) .letter)
      (.associator .letter .letter .letter))

namespace HopfMaps

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {B : C} (D : HopfMaps B)
  {R : Type} {S : Type*} [CommRing R] [CommRing S] [Preadditive C] [Linear S C]
  [SymmetricCategory C] (ρ : R →+* S) (h : R)

/-- Terms that agree in the universal category have the same values. -/
def IsModel : Prop :=
  ∀ ⦃a b : Word⦄ (s t : HopfTerm.{w} R a b),
    (Universal.ofTerm s : (⟨a⟩ : Universal.{w} h) ⟶ ⟨b⟩) = Universal.ofTerm t →
      D.eval ρ s = D.eval ρ t

/-- Terms that agree in the universal category modulo `h` have the same values. -/
def IsClassical : Prop :=
  ∀ ⦃a b : Word⦄ (s t : HopfTerm.{w} R a b),
    Reduction.red h (Universal.ofTerm s : (⟨a⟩ : Universal.{w} h) ⟶ ⟨b⟩) =
      Reduction.red h (Universal.ofTerm t) →
      D.eval ρ s = D.eval ρ t

variable {D ρ h}

theorem IsClassical.isModel (H : IsClassical.{w} D ρ h) : IsModel.{w} D ρ h :=
  fun _ _ s t hst => H s t (congrArg (Reduction.red h) hst)

/-- The Hopf monoid of structure maps that satisfy the laws of the universal category. -/
@[instance_reducible]
def IsModel.hopfObj (H : IsModel.{w} D ρ h) : HopfObj B where
  one := D.one
  mul := D.mul
  counit := D.counit
  comul := D.comul
  antipode := D.antipode
  one_mul := H (.comp (.whiskerRight .one .letter) .mul) (.leftUnitor .letter)
    (MonObj.one_mul (⟨.letter⟩ : Universal.{w} h))
  mul_one := H (.comp (.whiskerLeft .letter .one) .mul) (.rightUnitor .letter)
    (MonObj.mul_one (⟨.letter⟩ : Universal.{w} h))
  mul_assoc := H (.comp (.whiskerRight .mul .letter) .mul)
    (.comp (.associator .letter .letter .letter) (.comp (.whiskerLeft .letter .mul) .mul))
    (MonObj.mul_assoc (⟨.letter⟩ : Universal.{w} h))
  counit_comul := H (.comp .comul (.whiskerRight .counit .letter)) (.leftUnitorInv .letter)
    (ComonObj.counit_comul (⟨.letter⟩ : Universal.{w} h))
  comul_counit := H (.comp .comul (.whiskerLeft .letter .counit)) (.rightUnitorInv .letter)
    (ComonObj.comul_counit (⟨.letter⟩ : Universal.{w} h))
  comul_assoc := H (.comp .comul (.whiskerLeft .letter .comul))
    (.comp .comul (.comp (.whiskerRight .comul .letter) (.associator .letter .letter .letter)))
    (ComonObj.comul_assoc (⟨.letter⟩ : Universal.{w} h))
  mul_comul := by
    simp only [MonoidalCategory.tensorHom_def]
    exact H (.comp .mul .comul) (.comp (.tensorHom .comul .comul)
      (.comp (.exchange R) (.tensorHom .mul .mul)))
      (BimonObj.mul_comul (⟨.letter⟩ : Universal.{w} h))
  one_comul := by
    simp only [MonObj.tensorObj.one_def, MonoidalCategory.tensorHom_def]
    exact H (.comp .one .comul) (.comp (.leftUnitorInv .unit) (.tensorHom .one .one))
      (BimonObj.one_comul (⟨.letter⟩ : Universal.{w} h))
  mul_counit := by
    simp only [Comon.tensorObj_counit, MonoidalCategory.tensorHom_def]
    exact H (.comp .mul .counit) (.comp (.tensorHom .counit .counit) (.leftUnitor .unit))
      (BimonObj.mul_counit (⟨.letter⟩ : Universal.{w} h))
  one_counit := H (.comp .one .counit) (.id .unit)
    (BimonObj.one_counit (⟨.letter⟩ : Universal.{w} h))
  antipode_left := H (.comp .comul (.comp (.whiskerRight .antipode .letter) .mul))
    (.comp .counit .one) (HopfObj.antipode_left (⟨.letter⟩ : Universal.{w} h))
  antipode_right := H (.comp .comul (.comp (.whiskerLeft .letter .antipode) .mul))
    (.comp .counit .one) (HopfObj.antipode_right (⟨.letter⟩ : Universal.{w} h))

/-- Structure maps that satisfy the laws modulo `h` are cocommutative. -/
theorem IsClassical.isCommComonObj (H : IsClassical.{w} D ρ h) :
    letI := H.isModel.hopfObj
    IsCommComonObj B :=
  letI := H.isModel.hopfObj
  { comul_comm := H (.comp .comul (.braiding .letter .letter)) .comul
      (Reduction.isCommComonObj (universalModel.{w} h).smul_d).comul_comm }

/-- Structure maps that satisfy the laws modulo `h` have a co-Poisson bracket. -/
@[instance_reducible]
def IsClassical.coPoissonObj (H : IsClassical.{w} D ρ h) :
    letI := H.isModel.hopfObj
    CoPoissonObj B :=
  letI := H.isModel.hopfObj
  letI E := Reduction.coPoissonObj (universalModel.{w} h).eq_zero_of_smul
    (universalModel.{w} h).smul_d
  { cobracket := D.cobracket
    cobracket_symm := (H (.comp .cobracket (.braiding .letter .letter)) (.smul (-1) .cobracket)
      E.cobracket_symm).trans <| by
        change ρ (-1) • D.cobracket = _
        rw [map_neg, map_one, neg_smul, one_smul]
    coleibniz := H (.comp .cobracket (.whiskerLeft .letter .cobracket))
      (.add (.comp .cobracket (.comp (.whiskerRight .cobracket .letter)
        (.associator .letter .letter .letter)))
        (.comp .cobracket (.comp (.whiskerLeft .letter .cobracket) (.swapLeft R))))
      E.coleibniz
    cobracket_comul := H (.comp .cobracket (.whiskerLeft .letter .comul))
      (.add (.comp .comul (.comp (.whiskerRight .cobracket .letter)
        (.associator .letter .letter .letter)))
        (.comp .comul (.comp (.whiskerLeft .letter .cobracket) (.swapLeft R))))
      E.cobracket_comul
    mul_cobracket := by
      simp only [MonoidalCategory.tensorHom_def]
      exact H (.comp .mul .cobracket) (.comp (.add (.tensorHom .cobracket .comul)
        (.tensorHom .comul .cobracket)) (.comp (.exchange R) (.tensorHom .mul .mul)))
        E.mul_cobracket }

end HopfMaps

/-- The structure maps of a model satisfy the laws of the universal category. -/
theorem Model.isModel_maps {R : Type} [CommRing R] {h : R} (M : Model.{w} h) :
    HopfMaps.IsModel.{w} M.maps (RingHom.id R) h :=
  fun _ _ _ _ H => congrArg M.functor.map H

end FurtherTheorems.EtingofKazhdan
