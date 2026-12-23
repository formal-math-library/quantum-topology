/-
Comparisons of double loops carried along braided equivalences.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.EndPush
import Canon.Lemmas.FurtherNotions.LoopUnits.Interchange

/-!
# Loop comparisons along braided equivalences

A category of double loops is determined up to braided equivalence: comparisons with `B` followed
by such an equivalence `H : B ⥤ B'` are comparisons with `B'`, the comparisons of endomorphisms
being those of `HigherFusion.EndComparisons.push`.

* `HigherFusion.GridComparisons.push`: the comparisons.
-/

universe u v w v' w'

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

variable {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B'] (H : B ⥤ B') [H.Monoidal]

section Generic

variable {A : Type*} [Category A]

/-- A comparison with the tensor product, followed by a monoidal functor. -/
def transferTensorIso {P Q R : A ⥤ B} (τ : P.prod' Q ⋙ tensor B ≅ R) :
    (P ⋙ H).prod' (Q ⋙ H) ⋙ tensor B' ≅ R ⋙ H :=
  NatIso.ofComponents (fun T => Functor.Monoidal.μIso H _ _ ≪≫ H.mapIso (τ.app T)) fun f => by
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.Monoidal.μIso_hom, Functor.comp_map]
    exact (μ_natural_assoc H _ _ _).trans
      ((congrArg (μ H _ _ ≫ ·) ((H.map_comp _ _).symm.trans
        ((congrArg H.map (τ.hom.naturality f)).trans (H.map_comp _ _)))).trans
          (Category.assoc _ _ _).symm)

/-- A comparison with the unit, followed by a monoidal functor. -/
def transferUnitIso {R : A ⥤ B} (u : (Functor.const A).obj (𝟙_ B) ≅ R) :
    (Functor.const A).obj (𝟙_ B') ≅ R ⋙ H :=
  NatIso.ofComponents (fun T => Functor.Monoidal.εIso H ≪≫ H.mapIso (u.app T)) fun {T T'} f => by
    have h : u.hom.app T ≫ R.map f = u.hom.app T' :=
      (u.hom.naturality f).symm.trans (Category.id_comp (u.hom.app T'))
    simp only [Iso.trans_hom, Functor.mapIso_hom, Functor.const_obj_map, Functor.comp_map,
      Iso.app_hom]
    rw [Category.assoc, ← H.map_comp, h]
    exact Category.id_comp _

/-- Transported comparisons, after the functor. -/
theorem transfer_conj {a b r a' b' r' : B} (ea : a = a') (eb : b = b') (er : r' = r)
    {K : a' ⊗ b' ⟶ r'} {ea' : H.obj a = H.obj a'} {eb' : H.obj b = H.obj b'}
    {er' : H.obj r' = H.obj r} :
    (eqToHom ea' ⊗ₘ eqToHom eb') ≫ (μ H a' b' ≫ H.map K) ≫ eqToHom er' =
      μ H a b ≫ H.map ((eqToHom ea ⊗ₘ eqToHom eb) ≫ K ≫ eqToHom er) := by
  subst ea eb er
  simp

/-- The left unit law, after the functor. -/
theorem transfer_leftUnitor {a z z' : B} {U : 𝟙_ B ⟶ z'} {ez : z' = z} {c : z ⊗ a ⟶ a}
    {ez' : H.obj z' = H.obj z} (h : (λ_ a).hom = (U ≫ eqToHom ez) ▷ a ≫ c) :
    (λ_ (H.obj a)).hom =
      ((ε H ≫ H.map U) ≫ eqToHom ez') ▷ H.obj a ≫ (μ H z a ≫ H.map c) := by
  subst ez
  rw [eqToHom_refl, Category.comp_id] at h ⊢
  rw [comp_whiskerRight, Category.assoc, μ_natural_left_assoc, ← H.map_comp, ← h]
  exact Functor.LaxMonoidal.left_unitality H a

/-- The right unit law, after the functor. -/
theorem transfer_rightUnitor {a z z' : B} {U : 𝟙_ B ⟶ z'} {ez : z' = z} {c : a ⊗ z ⟶ a}
    {ez' : H.obj z' = H.obj z} (h : (ρ_ a).hom = a ◁ (U ≫ eqToHom ez) ≫ c) :
    (ρ_ (H.obj a)).hom =
      H.obj a ◁ ((ε H ≫ H.map U) ≫ eqToHom ez') ≫ (μ H a z ≫ H.map c) := by
  subst ez
  rw [eqToHom_refl, Category.comp_id] at h ⊢
  rw [whiskerLeft_comp, Category.assoc, μ_natural_right_assoc, ← H.map_comp, ← h]
  exact Functor.LaxMonoidal.right_unitality H a

end Generic

section Loops

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 3)} {x : X.Obj}
  (G : hoCat ((X.homSpace x x).homSpace (X.idHom x) (X.idHom x)) ⥤ B)
  (η : (cellFunctor X x G (SimplexCategory.δ (2 : Fin 3)) (𝟙 ⦋1⦌)).prod'
      (cellFunctor X x G (SimplexCategory.δ (0 : Fin 3)) (𝟙 ⦋1⦌)) ⋙ tensor B ≅
    cellFunctor X x G (SimplexCategory.δ (1 : Fin 3)) (𝟙 ⦋1⦌))

/-- The comparisons along `x`, after the functor. -/
theorem horizontalIsoAt_transfer {a b : SimplexCategory} (φ : ⦋2⦌ ⟶ a) (g : ⦋1⦌ ⟶ b)
    {p q r : ⦋1⦌ ⟶ a} (hp : SimplexCategory.δ (2 : Fin 3) ≫ φ = p)
    (hq : SimplexCategory.δ (0 : Fin 3) ≫ φ = q) (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r)
    (T : hoCat (gridSpace X x a b)) :
    (horizontalIsoAt X x (G ⋙ H) (transferTensorIso H η) φ g hp hq hr T).hom =
      μ H _ _ ≫ H.map (horizontalIsoAt X x G η φ g hp hq hr T).hom := by
  simp only [horizontalIsoAt, cellCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv]
  exact transfer_conj H _ _ _

/-- The interchange law, after a braided functor. -/
theorem transfer_interchange [BraidedCategory B] [BraidedCategory B'] (F : B ⥤ B') [F.LaxBraided]
    {a b c d p q t m m' : B} {h₁ : a ⊗ b ⟶ p} {h₂ : c ⊗ d ⟶ q} {V : p ⊗ q ⟶ t}
    {V₁ : a ⊗ c ⟶ m} {V₂ : b ⊗ d ⟶ m'} {W : m ⊗ m' ⟶ t}
    (h : (h₁ ⊗ₘ h₂) ≫ V = tensorμ a b c d ≫ (V₁ ⊗ₘ V₂) ≫ W) :
    ((μ F a b ≫ F.map h₁) ⊗ₘ (μ F c d ≫ F.map h₂)) ≫ (μ F p q ≫ F.map V) =
      tensorμ (F.obj a) (F.obj b) (F.obj c) (F.obj d) ≫
        ((μ F a c ≫ F.map V₁) ⊗ₘ (μ F b d ≫ F.map V₂)) ≫ (μ F m m' ≫ F.map W) := by
  simp only [← tensorHom_comp_tensorHom, Category.assoc, μ_natural_assoc, ← F.map_comp]
  rw [h, reassoc_of% (tensorμ_comp_μ_tensorHom_μ_comp_μ F a b c d), F.map_comp]

variable [BraidedCategory B] {B'' : Type w'} [Category.{v'} B''] [MonoidalCategory B'']
  [BraidedCategory B''] (K : B ⥤ B'') [K.Braided] [K.IsEquivalence]

/-- Comparisons with `B` followed by a braided equivalence are comparisons with its target. -/
def GridComparisons.push (c : GridComparisons X x B) : GridComparisons X x B'' :=
  FurtherNotions.LoopUnits.ofInterchange (c.toEndComparisons.push K)
    (transferTensorIso K c.horizontalIso) (transferUnitIso K c.horizontalUnitIso)
    (horizontalLeftUnitor_eq := fun T => by
      have h := c.horizontalLeftUnitor_eq T
      dsimp only [EndComparisons.push]
      simp only [horizontalIsoAt_transfer]
      simp only [cellCompIso, eqToIso.inv] at h ⊢
      exact transfer_leftUnitor K h)
    (horizontalRightUnitor_eq := fun T => by
      have h := c.horizontalRightUnitor_eq T
      dsimp only [EndComparisons.push]
      simp only [horizontalIsoAt_transfer]
      simp only [cellCompIso, eqToIso.inv] at h ⊢
      exact transfer_rightUnitor K h)
    (horizontalAssociator_eq := fun T => by
      dsimp only [EndComparisons.push]
      simp only [horizontalIsoAt_transfer]
      exact map_associator_law K _ _ _ _ (c.horizontalAssociator_eq T))
    (interchange_eq := fun T => by
      dsimp only [EndComparisons.push]
      simp only [← compositeIsoAt_id, horizontalIsoAt_transfer, compositeIsoAt_pushTensorIso]
      simp only [compositeIsoAt_id]
      exact transfer_interchange K (c.interchange_eq T))

end Loops

end HigherFusion
