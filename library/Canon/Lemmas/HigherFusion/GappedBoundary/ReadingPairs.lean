/-
Maps of readings into and out of products of readings.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingCalculus
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Maps of readings and products

Maps of readings pair, the projections of a product of readings are maps of readings, maps over
the identity functor can be reversed, and for a strong monoidal functor the comparisons of units
follow from those of composites.

* `HigherFusion.IsReadingMap.prod'`, `fst`, `snd`, `symm`, `of_tensor`.
* `HigherFusion.constUnitMonoidal`: the constant functor at the unit.
-/

universe u v w v' w' v'' w''

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']
  {B'' : Type w''} [Category.{v''} B''] [MonoidalCategory B'']

section Functors

variable (B B')

/-- The first projection is monoidal. -/
@[instance_reducible]
def prodFstMonoidal : (CategoryTheory.Prod.fst B B').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- The second projection is monoidal. -/
@[instance_reducible]
def prodSndMonoidal : (CategoryTheory.Prod.snd B B').Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _ }

/-- The constant functor at the unit is monoidal. -/
@[instance_reducible]
def constUnitMonoidal : ((Functor.const B).obj (𝟙_ B')).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl _
      μIso := fun _ _ => λ_ (𝟙_ B')
      associativity := fun _ _ _ => by simp [unitors_equal]
      left_unitality := fun _ => by simp
      right_unitality := fun _ => by simp [unitors_equal] }

end Functors

section Symm

variable {R R' : EndReading Y y B} {α : R.realize ⋙ 𝟭 B ≅ R'.realize}

/-- The reverse of a comparison over the identity functor. -/
def readingSymmIso (α : R.realize ⋙ 𝟭 B ≅ R'.realize) : R'.realize ⋙ 𝟭 B ≅ R.realize :=
  Functor.rightUnitor _ ≪≫ α.symm ≪≫ Functor.rightUnitor _

/-- The reverse of a comparison over the identity functor, at an arrow. -/
theorem readingApp_readingSymmIso (p : hoCat (Y.homSpace y y)) :
    (readingApp R' R (readingSymmIso α) p).hom = (readingApp R R' α p).inv := by
  simp [readingSymmIso, readingApp]

/-- Maps of readings over the identity functor can be reversed. -/
theorem IsReadingMap.symm (h : IsReadingMap R R' (𝟭 B) α) :
    IsReadingMap R' R (𝟭 B) (readingSymmIso α) where
  tensor T := by
    have e := h.tensor T
    rw [readingApp_readingSymmIso, readingApp_readingSymmIso, readingApp_readingSymmIso]
    simp only [Functor.LaxMonoidal.id_μ, Functor.id_map] at e ⊢
    replace e := (Category.id_comp _).symm.trans e
    refine (Category.id_comp _).trans ?_
    rw [← cancel_mono (readingApp R R' α _).hom, Category.assoc, Category.assoc, e]
    simp [tensorHom_comp_tensorHom_assoc]
  unit T := by
    have e := h.unit T
    rw [readingApp_readingSymmIso]
    simp only [Functor.LaxMonoidal.id_ε, Functor.id_map] at e ⊢
    replace e := (Category.id_comp _).symm.trans e
    refine (Category.id_comp _).trans ?_
    rw [← cancel_mono (readingApp R R' α _).hom, Category.assoc, e]
    simp

end Symm

section Pairs

variable {R₀ : EndReading Y y B} {R : EndReading Y y B'} {R' : EndReading Y y B''}
  {H : B ⥤ B'} {K : B ⥤ B''}

/-- The comparisons of composites of a pair of readings, componentwise. -/
theorem prod_tensorCell_hom (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    ((R.prod R').tensorCell T).hom = Prod.mkHom (R.tensorCell T).hom (R'.tensorCell T).hom :=
  rfl

/-- The comparisons of units of a pair of readings, componentwise. -/
theorem prod_unitCell_hom (T : hoCat (endChainSpace Y y ⦋0⦌)) :
    ((R.prod R').unitCell T).hom = Prod.mkHom (R.unitCell T).hom (R'.unitCell T).hom :=
  rfl

/-- The comparison of a pair of maps of readings. -/
def readingPairIso (α : R₀.realize ⋙ H ≅ R.realize) (β : R₀.realize ⋙ K ≅ R'.realize) :
    R₀.realize ⋙ H.prod' K ≅ (R.prod R').realize :=
  NatIso.ofComponents (fun p => Iso.prod (readingApp R₀ R α p) (readingApp R₀ R' β p))
    fun f => Prod.ext (α.hom.naturality f) (β.hom.naturality f)

/-- The comparison of a pair of maps of readings, at an arrow. -/
theorem readingApp_readingPairIso (α : R₀.realize ⋙ H ≅ R.realize)
    (β : R₀.realize ⋙ K ≅ R'.realize) (p : hoCat (Y.homSpace y y)) :
    (readingApp R₀ (R.prod R') (readingPairIso α β) p).hom =
      Prod.mkHom (readingApp R₀ R α p).hom (readingApp R₀ R' β p).hom :=
  rfl

/-- Maps of readings pair. -/
theorem IsReadingMap.prod' [H.LaxMonoidal] [K.LaxMonoidal] {α : R₀.realize ⋙ H ≅ R.realize}
    {β : R₀.realize ⋙ K ≅ R'.realize} (hH : IsReadingMap R₀ R H α)
    (hK : IsReadingMap R₀ R' K β) :
    IsReadingMap R₀ (R.prod R') (H.prod' K) (readingPairIso α β) where
  tensor T := by
    rw [prod_tensorCell_hom, readingApp_readingPairIso, readingApp_readingPairIso,
      readingApp_readingPairIso]
    refine Prod.ext ?_ ?_
    · simp only [prod_comp_fst, Functor.prod'_μ_fst]
      exact hH.tensor T
    · simp only [prod_comp_snd, Functor.prod'_μ_snd]
      exact hK.tensor T
  unit T := by
    rw [prod_unitCell_hom, readingApp_readingPairIso]
    refine Prod.ext ?_ ?_
    · simp only [prod_comp_fst, Functor.prod'_ε_fst]
      exact hH.unit T
    · simp only [prod_comp_snd, Functor.prod'_ε_snd]
      exact hK.unit T

variable (R R')

/-- The first component of a pair of readings. -/
def readingFstIso : (R.prod R').realize ⋙ CategoryTheory.Prod.fst B' B'' ≅ R.realize :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- The second component of a pair of readings. -/
def readingSndIso : (R.prod R').realize ⋙ CategoryTheory.Prod.snd B' B'' ≅ R'.realize :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

attribute [local instance] prodFstMonoidal prodSndMonoidal

/-- The first projection is a map of readings. -/
theorem IsReadingMap.fst :
    IsReadingMap (R.prod R') R (CategoryTheory.Prod.fst B' B'') (readingFstIso R R') where
  tensor T := by
    rw [prod_tensorCell_hom]
    change 𝟙 _ ≫ (R.tensorCell T).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (R.tensorCell T).hom
    simp
  unit T := by
    rw [prod_unitCell_hom]
    change 𝟙 _ ≫ (R.unitCell T).hom ≫ 𝟙 _ = (R.unitCell T).hom
    simp

/-- The second projection is a map of readings. -/
theorem IsReadingMap.snd :
    IsReadingMap (R.prod R') R' (CategoryTheory.Prod.snd B' B'') (readingSndIso R R') where
  tensor T := by
    rw [prod_tensorCell_hom]
    change 𝟙 _ ≫ (R'.tensorCell T).hom ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ (R'.tensorCell T).hom
    simp
  unit T := by
    rw [prod_unitCell_hom]
    change 𝟙 _ ≫ (R'.unitCell T).hom ≫ 𝟙 _ = (R'.unitCell T).hom
    simp

end Pairs

section OfTensor

variable {R₀ : EndReading Y y B} {R : EndReading Y y B'} {H : B ⥤ B'} [H.Monoidal]
  {α : R₀.realize ⋙ H ≅ R.realize}

/-- For a strong monoidal functor the comparisons of units follow from those of composites. -/
theorem IsReadingMap.of_tensor
    (h : ∀ T : hoCat (endChainSpace Y y ⦋2⦌),
      μ H _ _ ≫ H.map (R₀.tensorCell T).hom ≫ (readingApp R₀ R α _).hom =
        ((readingApp R₀ R α _).hom ⊗ₘ (readingApp R₀ R α _).hom) ≫ (R.tensorCell T).hom) :
    IsReadingMap R₀ R H α := by
  refine ⟨h, fun Z => ?_⟩
  let T := (hoCat.map (endChainsMap y (SimplexCategory.σ (0 : Fin 1)))).obj Z
  have hz : (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T = Z := by
    have e : endChainsMap y (SimplexCategory.σ (0 : Fin 1)) ≫
        endChainsMap y (SimplexCategory.δ (0 : Fin 2)) = 𝟙 (endChainSpace Y y ⦋0⦌) := by
      refine ((endChains Y y).map_comp (SimplexCategory.σ (0 : Fin 1)).op
        (SimplexCategory.δ (0 : Fin 2)).op).symm.trans ?_
      rw [← op_comp, show SimplexCategory.δ (0 : Fin 2) ≫ SimplexCategory.σ (0 : Fin 1) =
        𝟙 _ from Subsingleton.elim _ _, op_id, (endChains Y y).map_id]
      rfl
    have h' := congrArg (fun φ => (hoCat.map φ).obj Z) e
    simp only [hoCat.map_comp, hoCat.map_id] at h'
    exact h'
  -- compare the two left unitors at the chain of the identity
  have h₀ := R₀.leftUnitor_cell T
  have h₁ := R.leftUnitor_cell T
  have hc := IsReadingMap.cellAt h (SimplexCategory.σ (1 : Fin 2))
    (p := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
    (q := 𝟙 ⦋1⦌) (r := 𝟙 ⦋1⦌)
    (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
    (by ext i; fin_cases i <;> rfl) T
  let Z' := (hoCat.map (endChainsMap y (SimplexCategory.δ (0 : Fin 2)))).obj T
  let e := edgeArrow_obj_map (y := y) (SimplexCategory.δ (0 : Fin 2)) (f := SimplexCategory.σ 0)
    rfl T
  have hu : (ε H ≫ H.map (R₀.unitCell Z').hom ≫ (readingApp R₀ R α _).hom ≫
        R.realize.map (eqToHom e.symm)) ▷ R.realize.obj ((edgeArrow Y y (𝟙 ⦋1⦌)).obj T) =
      ((R.unitCell Z').hom ≫ R.realize.map (eqToHom e.symm)) ▷
        R.realize.obj ((edgeArrow Y y (𝟙 ⦋1⦌)).obj T) := by
    refine (cancel_mono (R.cellAt (SimplexCategory.σ (1 : Fin 2))
      (p := SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.δ (0 : Fin 2))
      (q := 𝟙 ⦋1⦌) (r := 𝟙 ⦋1⦌)
      (by ext i; fin_cases i <;> rfl) (by ext i; fin_cases i <;> rfl)
      (by ext i; fin_cases i <;> rfl) T).hom).1 ?_
    rw [← h₁,
      ← cancel_epi (𝟙_ B' ◁ (readingApp R₀ R α _).hom), leftUnitor_naturality,
      Functor.LaxMonoidal.left_unitality H, h₀, H.map_comp, Category.assoc, Category.assoc,
      Category.assoc, ← μ_natural_left_assoc, hc, tensorHom_def, Category.assoc,
      whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, H.map_comp,
      Category.assoc, Category.assoc, readingApp_naturality]
  let u : R.realize.obj ((edgeArrow Y y (𝟙 ⦋1⦌)).obj T) ≅ 𝟙_ B' :=
    eqToIso (congrArg R.realize.obj ((edgeArrow_obj_map (y := y)
      (SimplexCategory.σ (0 : Fin 1)) (f := 𝟙 ⦋1⦌) (Category.id_comp _) Z).symm)) ≪≫
      (R.unitCell Z).symm
  replace hu := congrArg (· ≫ _ ◁ u.hom) hu
  rw [← whisker_exchange, ← whisker_exchange, cancel_epi,
    MonoidalCategory.whiskerRight_id, MonoidalCategory.whiskerRight_id, cancel_epi,
    cancel_mono] at hu
  -- transport to the given chain
  have key : ∀ Z'' (_ : Z'' = Z), ε H ≫ H.map (R₀.unitCell Z'').hom ≫
      (readingApp R₀ R α _).hom = (R.unitCell Z'').hom →
      ε H ≫ H.map (R₀.unitCell Z).hom ≫ (readingApp R₀ R α _).hom = (R.unitCell Z).hom := by
    rintro Z'' rfl h
    exact h
  refine key Z' hz ?_
  rw [← cancel_mono (R.realize.map (eqToHom e.symm)), Category.assoc, Category.assoc, hu]

end OfTensor

end HigherFusion
