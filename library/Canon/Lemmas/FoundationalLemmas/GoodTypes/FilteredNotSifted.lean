import Canon.InfinityCat.Good
import Canon.Lemmas.FoundationalLemmas.GoodTypes.InvolFamilies
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.ColimitIso
import Canon.Lemmas.InfinityCat.NerveEquivalent
import Canon.Lemmas.InfinityCat.TensorColimitsComm
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Filtered.Connected
import Mathlib.CategoryTheory.Limits.Connected

/-!
# Compatibility with filtered colimits does not give sifted ones

Types with an involution without fixed point, with disjoint union as tensor product, are
compatible with the colimits of the nerve of every small filtered category: the disjoint union
of a tuple is a left adjoint, and a tuple that varies in one place preserves colimits of
connected shape.  They lack the colimit of a small sifted shape.

## Main results

* `FoundationalLemmas.GoodTypes.isCompatible_invol_of_isFiltered`: the compatibility.
* `FoundationalLemmas.GoodTypes.not_hasColimitsOfShape_underlying_invol`: the missing colimit.
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat

namespace FoundationalLemmas.GoodTypes

namespace InvolFam

/-- The disjoint union of a tuple is left adjoint to the diagonal. -/
def sigmaAdjunction (n : ℕ) :
    sigmaFunctor n ⊣ (Functor.pi' fun _ : Fin n => 𝟭 FreeInvol) :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun _ _ =>
        { toFun := fun f i => ⟨fun a => f.1 ⟨i, a⟩, fun a => f.2 ⟨i, a⟩⟩
          invFun := fun g => ⟨fun x => (g x.1).1 x.2, fun x => (g x.1).2 x.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

end InvolFam

variable {J : Type 1} [Category.{0} J]

/-- A functor to tuples whose members preserve the colimits of a shape preserves them. -/
theorem preservesColimitsOfShape_of_eval {A : Type 1} [Category.{0} A] {n : ℕ}
    (G : A ⥤ (Fin n → FreeInvol))
    (h : ∀ i, Limits.PreservesColimitsOfShape J (G ⋙ Pi.eval (fun _ : Fin n => FreeInvol) i)) :
    Limits.PreservesColimitsOfShape J G where
  preservesColimit {F} := ⟨fun {c} hc => by
    have hi := fun i => ((h i).preservesColimit (K := F)).preserves hc
    let part (s : Limits.Cocone (F ⋙ G)) (i : Fin n) :
        Limits.Cocone (F ⋙ G ⋙ Pi.eval (fun _ : Fin n => FreeInvol) i) :=
      { pt := s.pt i
        ι := { app := fun j => s.ι.app j i
               naturality := fun _ _ f => congrFun (s.ι.naturality f) i } }
    exact ⟨{ desc := fun s i => (hi i).some.desc (part s i)
             fac := fun s j => funext fun i => (hi i).some.fac (part s i) j
             uniq := fun s m w => funext fun i =>
               (hi i).some.uniq (part s i) (m i) fun j => congrFun (w j) i }⟩⟩

/-- A constant functor preserves the colimits of connected shape. -/
theorem preservesColimitsOfShape_const [IsConnected J] {A : Type 1} [Category.{0} A]
    {D : Type 1} [Category.{0} D] (X : D) :
    Limits.PreservesColimitsOfShape J ((Functor.const A).obj X) where
  preservesColimit := ⟨fun _ =>
    ⟨(Limits.isColimitConstCocone J X).ofIsoColimit
      (Limits.Cocone.ext (Iso.refl X) (fun _ => Category.comp_id _))⟩⟩

/-- Involutions without fixed point, with disjoint union, are compatible with the colimits of the
nerve of every small filtered category. -/
theorem isCompatible_invol_of_isFiltered (J : Type 1) [Category.{0} J] [Small.{0} J]
    [IsFiltered J] : IsCompatibleWithColimitsOfShape (nerve J) (𝟙 _) InvolFam.proj := by
  refine (isCompatibleWithColimitsOfShape_id_iff (nerve J) InvolFam.proj).2
    ⟨(hasColimitsOfShape_nerve_freeInvol J).of_iso InvolFam.underlyingIso, fun n i V G hG => ?_⟩
  have := IsFiltered.isConnected J
  obtain ⟨F, T, L, hF, hT, rfl, hi, hj⟩ := hG
  obtain ⟨ΦT, ⟨eT⟩, rfl⟩ := InvolFam.exists_iso_sigma_of_isAssociatedFunctor n hT
  have hΦ := fun j => InvolFam.exists_iso_eval_of_isAssociatedFunctor n j (hF j)
  choose Φ eΦ hΦ using hΦ
  have hΛ := nerveMap_functorOfNerveMap
    (InvolFam.underlyingIso.hom ≫ L ≫ (InvolFam.fibreIso n).inv)
  generalize functorOfNerveMap
    (InvolFam.underlyingIso.hom ≫ L ≫ (InvolFam.fibreIso n).inv) = Λ at hΛ
  have key : ∀ j, nerveMap (Λ ⋙ Φ j) =
      (InvolFam.underlyingIso.hom ≫ L ≫ F j) ≫ InvolFam.underlyingIso.inv := by
    intro j
    rw [nerveMap_comp', hΛ, hΦ j]
    simp
  have hpi : Limits.PreservesColimitsOfShape J Λ := by
    refine preservesColimitsOfShape_of_eval Λ fun k => ?_
    have hk : Limits.PreservesColimitsOfShape J (Λ ⋙ Φ k) := by
      by_cases h : k = i
      · subst h
        obtain ⟨a⟩ : Nonempty (Λ ⋙ Φ k ≅ 𝟭 FreeInvol) := by
          refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
          rw [key k]
          have h1 := (hi.comp_left InvolFam.underlyingIso.hom).comp_right InvolFam.underlyingIso.inv
          have h2 : (InvolFam.underlyingIso.hom ≫ 𝟙 (underlying InvolFam.proj : SSet.{1})) ≫
              InvolFam.underlyingIso.inv = nerveMap (𝟭 FreeInvol) := by
            rw [Category.comp_id, Iso.hom_inv_id]
            rfl
          rwa [h2] at h1
        exact Limits.preservesColimitsOfShape_of_natIso a.symm
      · let X : FreeInvol := nerveEquiv (InvolFam.underlyingIso.inv.app _ (V ⟨k, h⟩))
        obtain ⟨a⟩ : Nonempty (Λ ⋙ Φ k ≅ (Functor.const FreeInvol).obj X) := by
          refine nonempty_iso_of_areNaturallyEquivalent_nerveMap ?_
          rw [key k]
          have h1 := ((hj ⟨k, h⟩).comp_left InvolFam.underlyingIso.hom).comp_right
            InvolFam.underlyingIso.inv
          have h2 : (InvolFam.underlyingIso.hom ≫ SSet.const (V ⟨k, h⟩)) ≫
              InvolFam.underlyingIso.inv = nerveMap ((Functor.const FreeInvol).obj X) := by
            rw [comp_const, const_comp]
            exact ((nerveMap_const _).trans
              (congrArg SSet.const (Equiv.symm_apply_apply nerveEquiv _))).symm
          rwa [h2] at h1
        have := preservesColimitsOfShape_const (J := J) (A := FreeInvol) X
        exact Limits.preservesColimitsOfShape_of_natIso a.symm
    exact Limits.preservesColimitsOfShape_of_natIso (Functor.isoWhiskerLeft Λ (eΦ k).some)
  have hsigma : Limits.PreservesColimitsOfShape J ΦT := by
    have := (InvolFam.sigmaAdjunction n).leftAdjoint_preservesColimits
    exact Limits.preservesColimitsOfShape_of_natIso eT.symm
  have h : InfinityCat.PreservesColimitsOfShape (nerve J) (nerveMap (Λ ⋙ ΦT)) :=
    (preservesColimitsOfShape_nerve_nerveMap_iff (J := J) (Λ ⋙ ΦT)).2
      (Limits.comp_preservesColimitsOfShape Λ ΦT)
  have e : L ≫ (InvolFam.fibreIso n).inv ≫ nerveMap ΦT ≫ InvolFam.underlyingIso.hom =
      InvolFam.underlyingIso.inv ≫ nerveMap (Λ ⋙ ΦT) ≫ InvolFam.underlyingIso.hom := by
    rw [nerveMap_comp', hΛ]
    simp
  rw [e]
  exact h.iso_comp_iso InvolFam.underlyingIso.symm InvolFam.underlyingIso

/-- The underlying infinity-category of the involutions lacks the colimits of the small sifted
shape. -/
theorem not_hasColimitsOfShape_underlying_invol :
    ¬ InfinityCat.HasColimitsOfShape (nerve InvolShape) (underlying InvolFam.proj : SSet.{1}) :=
  fun h => not_hasColimitsOfShape_nerve_freeInvol (h.of_iso InvolFam.underlyingIso.symm)

end FoundationalLemmas.GoodTypes
