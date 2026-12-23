/-
Kirby-coloured homology as a sum of colimits of symmetrised cable homologies.
-/
import Canon.FoamCategories.Kirby.ColouredHomology
import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Canon.Lemmas.FoamCategories.Kirby.KirbyValue.Systems
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Kirby-coloured homology of a framed link in closed form

The Kirby colour is the sum of its two halves, so in each bidegree the Kirby-coloured homology of
a link is the product over the parities of the components of the colimits of the symmetrised
values of the cabling functor. In particular it depends on that functor alone, and it exists as
soon as a cabling functor exists.

## Main results

* `FoamCat.KirbyColour.nonempty_kirbyValue_iso`: the value at the Kirby colour.
* `FoamCat.KirbyColour.isKirbyColouredKhR_iff_colimit`: Kirby-coloured homology in closed form.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped Manifold

attribute [local instance] FoamCat.Indization.preadditive PrTensorLemmas.gradedObjectPreadditive

namespace FoamCat.KirbyColour

variable {n : ℕ} {k : Type} [Field k] {Φ : MultilinearFunctor k n}
  {Ψ : (Fin n → AnnularColour k) ⥤ GradedObject (ℤ × ℤ) (ModuleCat.{0} k)}

/-- The extension in one bidegree is additive in each variable. -/
theorem additiveInEach_value (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ) :
    AdditiveInEach (Ψ ⋙ GradedObject.eval p) := by
  have := GradedModuleObject.hasFiniteBiproducts (k := k) (I := ℤ × ℤ)
  have : HasFiniteCoproducts (AnnularColour k) := hasFiniteCoproducts_of_hasCoproducts.{0} _
  have : HasFiniteBiproducts (AnnularColour k) := HasFiniteBiproducts.of_hasFiniteCoproducts
  intro A B f i g h
  simp only [Functor.comp_map,
    additiveInEach_of_preservesFiniteCoproducts hΨ.preservesFiniteCoproducts f i g h,
    Functor.map_add]

variable [CharZero k]

/-- The half of the Kirby colour of a parity. -/
abbrev half (k : Type) [Field k] [CharZero k] (b : Fin 2) : AnnularColour k :=
  kirbyColourPart k b

/-- The inclusion of a half. -/
def halfIncl : ∀ b : Fin 2, half k b ⟶ kirbyColour k
  | 0 => coprod.inl
  | 1 => coprod.inr

/-- The projection to a half. -/
def halfProj : ∀ b : Fin 2, kirbyColour k ⟶ half k b
  | 0 => coprod.desc (𝟙 _) 0
  | 1 => coprod.desc 0 (𝟙 _)

/-- A half is a retract. -/
theorem halfIncl_halfProj (b : Fin 2) : halfIncl (k := k) b ≫ halfProj b = 𝟙 _ := by
  fin_cases b
  · exact coprod.inl_desc _ _
  · exact coprod.inr_desc _ _

/-- Different halves are orthogonal. -/
theorem halfIncl_halfProj_ne {b c : Fin 2} (h : b ≠ c) :
    halfIncl (k := k) b ≫ halfProj c = 0 := by
  fin_cases b <;> fin_cases c
  · exact absurd rfl h
  · exact coprod.inl_desc _ _
  · exact coprod.inr_desc _ _
  · exact absurd rfl h

/-- The halves make up the Kirby colour. -/
theorem sum_halfProj_halfIncl :
    ∑ b : Fin 2, halfProj (k := k) b ≫ halfIncl b = 𝟙 (kirbyColour k) := by
  rw [Fin.sum_univ_two]
  refine coprod.hom_ext ?_ ?_
  · exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (CategoryStruct.comp · _) (coprod.inl_desc _ _)).trans (Category.id_comp _)))
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (CategoryStruct.comp · _) (coprod.inl_desc _ _)).trans zero_comp))).trans
      ((add_zero _).trans (Category.comp_id _).symm))
  · exact (Preadditive.comp_add _ _ _ _ _ _).trans ((congrArg₂ (· + ·)
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (CategoryStruct.comp · _) (coprod.inr_desc _ _)).trans zero_comp))
      ((Category.assoc _ _ _).symm.trans
        ((congrArg (CategoryStruct.comp · _) (coprod.inr_desc _ _)).trans (Category.id_comp _)))).trans
      ((zero_add _).trans (Category.comp_id _).symm))

variable (hΨ : IsColourExtension Φ.toFunctor Ψ) (p : ℤ × ℤ)

/-- The values at tuples of halves, with the value at the Kirby colour, as a bicone. -/
def halvesBicone : Bicone fun a : Fin n → Fin 2 =>
    (Ψ ⋙ GradedObject.eval p).obj fun l => half k (a l) where
  pt := (Ψ ⋙ GradedObject.eval p).obj fun _ => kirbyColour k
  π a := (Ψ ⋙ GradedObject.eval p).map fun l => halfProj (a l)
  ι a := (Ψ ⋙ GradedObject.eval p).map fun l => halfIncl (a l)
  ι_π a b := by
    split_ifs with h
    · subst h
      rw [eqToHom_refl]
      exact ((Ψ ⋙ GradedObject.eval p).map_comp _ _).symm.trans ((congrArg (Ψ ⋙ GradedObject.eval p).map
        (funext fun l => halfIncl_halfProj (a l) : _ = 𝟙 (fun l => half k (a l)))).trans
          ((Ψ ⋙ GradedObject.eval p).map_id _))
    · obtain ⟨l, hl⟩ := Function.ne_iff.1 h
      rw [← Functor.map_comp]
      exact (additiveInEach_value hΨ p).map_eq_zero _ l (halfIncl_halfProj_ne hl)

include hΨ in
/-- The bicone is a biproduct. -/
theorem sum_halvesBicone :
    ∑ a, (halvesBicone hΨ p).π a ≫ (halvesBicone hΨ p).ι a = 𝟙 (halvesBicone hΨ p).pt := by
  simp only [halvesBicone, ← Functor.map_comp]
  refine ((additiveInEach_value hΨ p).map_sum (A := fun _ : Fin n => kirbyColour k)
    (B := fun _ : Fin n => kirbyColour k)
    fun _ b => halfProj (k := k) b ≫ halfIncl b).symm.trans ?_
  exact (congrArg _ (funext fun _ => sum_halfProj_halfIncl)).trans
    ((Ψ ⋙ GradedObject.eval p).map_id _)

include hΨ in
/-- **The value at the Kirby colour on every component** is the product over the parities of the
colimits of the symmetrised systems. -/
theorem nonempty_kirbyValue_iso :
    Nonempty ((Ψ ⋙ GradedObject.eval p).obj (fun _ => kirbyColour k) ≅
      ModuleCat.of k (∀ a : Fin n → Fin 2,
        ↑(colimit (symmetrizedSystem Φ p fun l => (a l).val)))) := by
  have hb := isBilimitOfTotal (halvesBicone hΨ p) (sum_halvesBicone hΨ p)
  let f : (Fin n → Fin 2) → ModuleCat.{0} k :=
    fun a => (Ψ ⋙ GradedObject.eval p).obj fun l => half k (a l)
  let g : (Fin n → Fin 2) → ModuleCat.{0} k :=
    fun a => colimit (symmetrizedSystem Φ p fun l => (a l).val)
  let e : ∀ a, f a ≅ g a := fun a => (nonempty_partsValue_iso hΨ p fun l => (a l).val).some
  let e₁ : (halvesBicone hΨ p).pt ≅ ⨁ f := biproduct.uniqueUpToIso f hb
  exact ⟨e₁ ≪≫ biproduct.mapIso e ≪≫ ModuleCat.biproductIsoPi g⟩

/-- **Kirby-coloured homology in closed form**: a space is the Kirby-coloured homology of a link
exactly when, for a cabling functor along some tube that frames it, it is in each bidegree the
product over the parities of the components of the colimits of symmetrised cable homologies. -/
theorem isKirbyColouredKhR_iff_colimit {A : Lasagna.Theory.{0} k 2}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {H : GradedObject (ℤ × ℤ) (ModuleCat.{0} k)} {d : (Fin n → ZMod 2) → ℤ × ℤ} :
    IsKirbyColouredKhR A L H (d := d) ↔
      ∃ (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n) (T : Knot.Tube K)
        (Φ : MultilinearFunctor k n),
        K.toSphere.IsotopicB L.toLink ∧ (∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) ∧
        IsCablingFunctor A T Φ d ∧ ∀ p, Nonempty (H p ≅ ModuleCat.of k (∀ a : Fin n → Fin 2,
          ↑(colimit (symmetrizedSystem Φ p fun l => (a l).val)))) := by
  constructor
  · rintro ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, hH⟩
    refine ⟨K, T, Φ, hK, hf, hΦ, fun p => ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte] at hH
    exact ⟨(hH p).some ≪≫ (nonempty_kirbyValue_iso hΨ p).some⟩
  · rintro ⟨K, T, Φ, hK, hf, hΦ, hH⟩
    obtain ⟨Ψ, hΨ⟩ := exists_isColourExtension_multilinear Φ
    refine ⟨K, T, hK, hf, Φ, hΦ, Ψ, hΨ, fun p => ?_⟩
    simp only [Finset.notMem_empty, ↓reduceIte]
    exact ⟨(hH p).some ≪≫ (nonempty_kirbyValue_iso hΨ p).some.symm⟩

/-- A link has a Kirby-coloured homology as soon as some tube that frames it has a cabling
functor. -/
theorem exists_isKirbyColouredKhR_of_cablingFunctor {A : Lasagna.Theory.{0} k 2}
    {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n}
    {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {T : Knot.Tube K}
    {Φ : MultilinearFunctor k n} (hK : K.toSphere.IsotopicB L.toLink)
    (hf : ∀ i, (T.corePair i).linkingNumber 0 1 = L.framing i) {d : (Fin n → ZMod 2) → ℤ × ℤ}
    (hΦ : IsCablingFunctor A T Φ d) : ∃ H, IsKirbyColouredKhR A L H (d := d) :=
  ⟨fun p => ModuleCat.of k (∀ a : Fin n → Fin 2,
      ↑(colimit (symmetrizedSystem Φ p fun l => (a l).val))),
    isKirbyColouredKhR_iff_colimit.2 ⟨K, T, Φ, hK, hf, hΦ, fun _ => ⟨Iso.refl _⟩⟩⟩

end FoamCat.KirbyColour

end
