/-
A slide along a sum of shifts of one 1-morphism gives the slide along that 1-morphism.
-/
import Canon.Lemmas.FoamCategories.Complexes.InvertibleComplex
import Canon.Lemmas.FoamCategories.Invariance.CommutingComplexes

/-!
# Cancellation in slides

Let `W` be a sum of shifts `Z u^{m j}` of a 1-morphism `Z`, `W'` the same sum of shifts of a
member `Z' 0` of a triangular family, and let the shifts `u`, `u'` pass a complex `Y`.  If `W`
slides through `Y` into `W'` after an invertible complex `X`, then `Z` slides through `Y` into
`Z' 0`: conjugating by the inverse of `X` carries the slide to an equivalence of two sums of
shifts, which cancels.

## Main results

* `FoamCat.nonempty_slide_of_multiples`: the cancellation.
-/

open CategoryTheory CategoryTheory.Bicategory Limits HomologicalComplex

universe w v u

noncomputable section

namespace FoamCat

variable {B : Type u} [Bicategory.{w, v} B] [∀ a b : B, Preadditive (a ⟶ b)]
  [∀ a b : B, HasFiniteBiproducts (a ⟶ b)] [LocallyPreadditive B] {a b a' b' : B}

/-- The map of horizontal composites is additive in the second factor. -/
theorem hcompComplexMap_add_right {c : B} {K K' : BoundedHomComplex a b}
    {L L' : BoundedHomComplex b c} (f : K.1 ⟶ K'.1) (g g' : L.1 ⟶ L'.1) :
    hcompComplexMap f (g + g') = hcompComplexMap f g + hcompComplexMap f g' := by
  have := precomposing_additive a b c
  have : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
  refine (ι_mapBifunctorMap f (g + g') (precomposing a b c) (ComplexShape.up ℤ) p q n h).trans
    (Eq.trans ?_ (Eq.trans
      (congrArg₂ (· + ·) (ι_mapBifunctorMap f g (precomposing a b c) (ComplexShape.up ℤ) p q n h)
        (ι_mapBifunctorMap f g' (precomposing a b c) (ComplexShape.up ℤ) p q n h)).symm
      (Preadditive.comp_add _ _ _ _ _ _).symm))
  simp [Functor.map_add]
  exact Preadditive.comp_add _ _ _ _ _ _

/-- The map of horizontal composites is additive in the first factor. -/
theorem hcompComplexMap_add_left {c : B} {K K' : BoundedHomComplex a b}
    {L L' : BoundedHomComplex b c} (f f' : K.1 ⟶ K'.1) (g : L.1 ⟶ L'.1) :
    hcompComplexMap (f + f') g = hcompComplexMap f g + hcompComplexMap f' g := by
  have := precomposing_additive a b c
  have : ∀ x : a ⟶ b, ((precomposing a b c).obj x).Additive := precomposing_obj_additive a b c
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K.2 L.2
  have := hasMapBifunctor_of_isBounded (precomposing a b c) K'.2 L'.2
  refine HomologicalComplex.hom_ext _ _ fun n => mapBifunctor.hom_ext fun p q h => ?_
  refine (ι_mapBifunctorMap (f + f') g (precomposing a b c) (ComplexShape.up ℤ) p q n h).trans
    (Eq.trans ?_ (Eq.trans
      (congrArg₂ (· + ·) (ι_mapBifunctorMap f g (precomposing a b c) (ComplexShape.up ℤ) p q n h)
        (ι_mapBifunctorMap f' g (precomposing a b c) (ComplexShape.up ℤ) p q n h)).symm
      (Preadditive.comp_add _ _ _ _ _ _).symm))
  simp [Functor.map_add]
  exact Preadditive.add_comp _ _ _ _ _ _

/-- The complex of a 1-morphism between fixed complexes, up to homotopy, as a functor. -/
def conjugateFunctor (X' : BoundedHomComplex b a) (Y : BoundedHomComplex a' b') :
    (a ⟶ a') ⥤ HomotopyCategory (b ⟶ b') (ComplexShape.up ℤ) :=
  haveI : HasZeroObject (a ⟶ a') := hasZeroObject_of_hasFiniteBiproducts _
  { obj := fun f => (HomotopyCategory.quotient _ _).obj
      (hcompComplex X' (hcompComplex (singleComplex f) Y)).1
    map := fun {f g} η => (HomotopyCategory.quotient _ _).map
      (hcompComplexMap (𝟙 X'.1) (hcompComplexMap
        (((single (a ⟶ a') (ComplexShape.up ℤ) 0).map η) :
          (singleComplex f).1 ⟶ (singleComplex g).1) (𝟙 Y.1)))
    map_id := fun f => by
      rw [← CategoryTheory.Functor.map_id]
      congr 1
      rw [← hcompComplexMap_id X' (hcompComplex (singleComplex f) Y),
        ← hcompComplexMap_id (singleComplex f) Y, CategoryTheory.Functor.map_id]
      rfl
    map_comp := fun {f g h} η θ => by
      refine Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient _ _).map_comp _ _)
      refine Eq.trans ?_ (hcompComplexMap_comp _ _ _ _)
      refine congrArg₂ hcompComplexMap (Category.comp_id _).symm ?_
      refine Eq.trans ?_ (hcompComplexMap_comp _ _ _ _)
      exact congrArg₂ hcompComplexMap ((single _ (ComplexShape.up ℤ) 0).map_comp η θ)
        (Category.comp_id _).symm }

/-- It is additive. -/
theorem conjugateFunctor_additive (X' : BoundedHomComplex b a) (Y : BoundedHomComplex a' b') :
    (conjugateFunctor X' Y).Additive := ⟨fun {f g η θ} => by
  show (HomotopyCategory.quotient _ _).map _ = _ + _
  have : HasZeroObject (a ⟶ a') := hasZeroObject_of_hasFiniteBiproducts _
  refine Eq.trans (congrArg _ ?_) ((HomotopyCategory.quotient _ _).map_add)
  refine Eq.trans ?_ (hcompComplexMap_add_right _ _ _)
  refine congrArg (hcompComplexMap (𝟙 X'.1)) (Eq.trans ?_ (hcompComplexMap_add_left _ _ _))
  exact congrArg (fun φ => hcompComplexMap φ (𝟙 Y.1))
    ((single (a ⟶ a') (ComplexShape.up ℤ) 0).map_add)⟩

variable {k : Type*} [Field k] [∀ a b : B, Linear k (a ⟶ b)]

/-- **Cancellation in a slide.**  If a sum of shifts of `Z` slides through `Y` into the same sum
of shifts of `Z' 0` after an invertible `X`, so does `Z`. -/
theorem nonempty_slide_of_multiples {X : BoundedHomComplex a b} {X' : BoundedHomComplex b a}
    {Y : BoundedHomComplex a' b'}
    (hXX' : Nonempty (HomotopyEquiv (hcompComplex X X').1 (identityComplex a).1))
    (hX'X : Nonempty (HomotopyEquiv (hcompComplex X' X).1 (identityComplex b).1))
    {u : ℤ → (a' ⟶ a')} {u' : ℤ → (b' ⟶ b')}
    (hu : ∀ s, Nonempty (HomotopyEquiv (hcompComplex (singleComplex (u s)) Y).1
      (hcompComplex Y (singleComplex (u' s))).1))
    (eu : ∀ s t, u' t ≫ u' s ≅ u' (s + t)) (e₀ : u' 0 ≅ 𝟙 b')
    {Z' : ℤ → (b ⟶ b')} (hZ' : IsTriangular k Z') (eZ : ∀ s t, Z' t ≫ u' s ≅ Z' (s + t))
    {Z : a ⟶ a'} {W : a ⟶ a'} {W' : b ⟶ b'}
    {M : Type} [Fintype M] [DecidableEq M] [Nonempty M] (m : M → ℤ)
    (D : Decomposition Finset.univ (fun j => Z ≫ u (m j)) (𝟙 W))
    (D' : Decomposition Finset.univ (fun j => Z' (m j)) (𝟙 W'))
    (hW : Nonempty (HomotopyEquiv (hcompComplex (singleComplex W) Y).1
      (hcompComplex X (singleComplex W')).1)) :
    Nonempty (HomotopyEquiv (hcompComplex (singleComplex Z) Y).1
      (hcompComplex X (singleComplex (Z' 0))).1) := by
  obtain ⟨hXX'⟩ := hXX'
  obtain ⟨hX'X⟩ := hX'X
  obtain ⟨hW⟩ := hW
  have : HasZeroObject (b ⟶ b') := hasZeroObject_of_hasFiniteBiproducts _
  have : ∀ s, ((postcomposing b b' b').obj (u' s)).Additive :=
    fun s => ⟨LocallyPreadditive.add_whiskerRight _ _ _⟩
  have := conjugateFunctor_additive X' Y
  let C := hcompComplex X' (hcompComplex (singleComplex Z) Y)
  -- the shifts of the conjugate
  have eC : ∀ s, Nonempty (HomotopyEquiv
      (hcompComplex X' (hcompComplex (singleComplex (Z ≫ u s)) Y)).1
      ((((postcomposing b b' b').obj (u' s)).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        C.1)) := fun s => by
    obtain ⟨e₁⟩ := nonempty_hcompComplex_singleComplex Z (u s)
    obtain ⟨e₂⟩ := hu s
    exact ⟨(((hcompComplexHomotopyEquiv (.refl _)
      ((hcompComplexHomotopyEquiv e₁.symm (.refl _)).trans
        ((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _)).trans
          ((hcompComplexHomotopyEquiv (.refl _) e₂).trans
            (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm))))).trans
      (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm)).trans
      (HomotopyEquiv.ofIso (hcompComplexSingleIso C (u' s))))⟩
  -- the conjugate of the sum
  let eW : (conjugateFunctor X' Y).obj W ≅
      (single (b ⟶ b') (ComplexShape.up ℤ) 0 ⋙ HomotopyCategory.quotient _ _).obj W' :=
    HomotopyCategory.isoOfHomotopyEquiv
      ((hcompComplexHomotopyEquiv (.refl _) hW).trans
        ((HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _).symm).trans
          ((hcompComplexHomotopyEquiv hX'X (.refl _)).trans
            (HomotopyEquiv.ofIso (hcompComplexLeftUnitor _)))))
  let DX := (D.mapId (conjugateFunctor X' Y)).congrObj fun j =>
    HomotopyCategory.isoOfHomotopyEquiv (eC (m j)).some
  let DY := D'.mapId (single (b ⟶ b') (ComplexShape.up ℤ) 0 ⋙ HomotopyCategory.quotient _ _)
  obtain ⟨e⟩ := nonempty_homotopyEquiv_single_of_multiples (k := k) (Y := Z')
    (fun s => (postcomposing b b' b').obj (u' s)) hZ' (fun s t => eZ s t)
    (fun s t => NatIso.ofComponents (fun V => α_ V (u' t) (u' s) ≪≫ whiskerLeftIso V (eu s t))
      (fun {V V'} η => by
        show η ▷ u' t ▷ u' s ≫ (α_ V' (u' t) (u' s)).hom ≫ V' ◁ (eu s t).hom =
          ((α_ V (u' t) (u' s)).hom ≫ V ◁ (eu s t).hom) ≫ η ▷ u' (s + t)
        rw [Category.assoc, associator_naturality_left_assoc, ← whisker_exchange]))
    (NatIso.ofComponents (fun V => whiskerLeftIso V e₀ ≪≫ ρ_ V)
      (fun {V V'} η => by
        show η ▷ u' 0 ≫ V' ◁ e₀.hom ≫ (ρ_ V').hom = (V ◁ e₀.hom ≫ (ρ_ V).hom) ≫ η
        rw [Category.assoc, ← whisker_exchange_assoc, rightUnitor_naturality]))
    C.1 m DX
    { incl := fun j => DY.incl j ≫ eW.inv
      proj := fun j => eW.hom ≫ DY.proj j
      incl_proj_self := fun j hj => by simp [DY.incl_proj_self j hj]
      incl_proj_of_ne := fun i hi j hj hij => by simp [DY.incl_proj_of_ne i hi j hj hij]
      sum_proj_incl := by
        simp only [Category.assoc, ← Preadditive.comp_sum]
        simp only [← Category.assoc (DY.proj _), ← Preadditive.sum_comp, DY.sum_proj_incl]
        simp }
  refine ⟨(HomotopyEquiv.ofIso (hcompComplexLeftUnitor _).symm).trans
    (((hcompComplexHomotopyEquiv hXX'.symm (.refl _)).trans
      (HomotopyEquiv.ofIso (hcompComplexAssociator _ _ _))).trans
        (hcompComplexHomotopyEquiv (L' := singleComplex (Z' 0)) (.refl _) e))⟩

end FoamCat

end
