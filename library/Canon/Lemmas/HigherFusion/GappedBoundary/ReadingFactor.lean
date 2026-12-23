/-
Functors that carry one reading of endomorphisms to another, without chosen comparisons.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingPairs

/-!
# Factorisations of readings

A functor carries a reading to another when some comparison makes it a map of readings. This
relation is closed under composition, pairing and pulling back, ignores changes of the readings
by maps over the identity, and determines a functor out of comparisons up to a monoidal
isomorphism.

* `HigherFusion.IsReadingFactor`: the relation.
* `HigherFusion.IsReadingFactor.exists_iso`: uniqueness.
-/

universe u v w v' w' v'' w''

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace
open Functor.LaxMonoidal

noncomputable section

namespace HigherFusion

variable {n : ℕ} {Y Y' : NUpleSimplicialSpace.{u} (n + 2)} {y : Y.Obj} {y' : Y'.Obj}
  {B : Type w} [Category.{v} B] [MonoidalCategory B]
  {B' : Type w'} [Category.{v'} B'] [MonoidalCategory B']
  {B'' : Type w''} [Category.{v''} B''] [MonoidalCategory B'']

/-- Some comparison makes `H` a map of readings. -/
def IsReadingFactor (R₀ : EndReading Y y B) (R : EndReading Y y B') (H : B ⥤ B')
    [H.LaxMonoidal] : Prop :=
  ∃ α : R₀.realize ⋙ H ≅ R.realize, IsReadingMap R₀ R H α

variable {R₀ R₀' : EndReading Y y B} {R R' : EndReading Y y B'} {R₂ : EndReading Y y B''}
  {H : B ⥤ B'} [H.LaxMonoidal]

theorem IsReadingFactor.comp {K : B' ⥤ B''} [K.LaxMonoidal] (hH : IsReadingFactor R₀ R H)
    (hK : IsReadingFactor R R₂ K) : IsReadingFactor R₀ R₂ (H ⋙ K) :=
  let ⟨α, hα⟩ := hH
  let ⟨β, hβ⟩ := hK
  ⟨readingCompIso α β, hα.comp hβ⟩

theorem IsReadingFactor.id (R : EndReading Y y B) : IsReadingFactor R R (𝟭 B) :=
  ⟨_, IsReadingMap.id R⟩

theorem IsReadingFactor.symm (h : IsReadingFactor R R' (𝟭 B')) :
    IsReadingFactor R' R (𝟭 B') :=
  let ⟨_, hα⟩ := h
  ⟨_, hα.symm⟩

/-- The target may be changed along a map over the identity. -/
theorem IsReadingFactor.trans_target (hH : IsReadingFactor R₀ R H)
    (hs : IsReadingFactor R R' (𝟭 B')) : IsReadingFactor R₀ R' H := by
  obtain ⟨α, hα⟩ := hH
  obtain ⟨s, hs⟩ := hs
  have e := hα.comp hs
  refine ⟨Functor.isoWhiskerLeft _ (Functor.rightUnitor H).symm ≪≫ readingCompIso α s, ?_, ?_⟩
  · intro T
    simpa [readingApp, readingCompIso, Functor.LaxMonoidal.comp_μ] using e.tensor T
  · intro T
    simpa [readingApp, readingCompIso, Functor.LaxMonoidal.comp_ε] using e.unit T

/-- The source may be changed along a map over the identity. -/
theorem IsReadingFactor.trans_source (hs : IsReadingFactor R₀' R₀ (𝟭 B))
    (hH : IsReadingFactor R₀ R H) : IsReadingFactor R₀' R H := by
  obtain ⟨α, hα⟩ := hH
  obtain ⟨s, hs⟩ := hs
  have e := hs.comp hα
  refine ⟨Functor.isoWhiskerLeft _ (Functor.leftUnitor H).symm ≪≫ readingCompIso s α, ?_, ?_⟩
  · intro T
    simpa [readingApp, readingCompIso, Functor.LaxMonoidal.comp_μ] using e.tensor T
  · intro T
    simpa [readingApp, readingCompIso, Functor.LaxMonoidal.comp_ε] using e.unit T

theorem IsReadingFactor.prod' {K : B ⥤ B''} [K.LaxMonoidal] (hH : IsReadingFactor R₀ R H)
    (hK : IsReadingFactor R₀ R₂ K) : IsReadingFactor R₀ (R.prod R₂) (H.prod' K) :=
  let ⟨α, hα⟩ := hH
  let ⟨β, hβ⟩ := hK
  ⟨readingPairIso α β, hα.prod' hβ⟩

attribute [local instance] prodFstMonoidal prodSndMonoidal

theorem IsReadingFactor.fst (R : EndReading Y y B) (R' : EndReading Y y B') :
    IsReadingFactor (R.prod R') R (CategoryTheory.Prod.fst B B') :=
  ⟨_, IsReadingMap.fst R R'⟩

theorem IsReadingFactor.snd (R : EndReading Y y B) (R' : EndReading Y y B') :
    IsReadingFactor (R.prod R') R' (CategoryTheory.Prod.snd B B') :=
  ⟨_, IsReadingMap.snd R R'⟩

variable (g : Y ⟶ Y') (h : objMap g y = y')

theorem IsReadingFactor.pull {S₀ : EndReading Y' y' B} {S : EndReading Y' y' B'}
    (hH : IsReadingFactor S₀ S H) : IsReadingFactor (S₀.pull g h) (S.pull g h) H :=
  let ⟨α, hα⟩ := hH
  ⟨readingPullIso g h α, hα.pull g h⟩

/-- Pulling back along equal composites gives readings related over the identity. -/
theorem IsReadingFactor.pull_eq {Z Z' : NUpleSimplicialSpace.{u} (n + 2)} {z : Z.Obj}
    {z' : Z'.Obj} {g' : Y' ⟶ Z'} {h' : objMap g' y' = z'} {k : Y ⟶ Z} {k' : Z ⟶ Z'}
    (hk : objMap k y = z) (hk' : objMap k' z = z') (e : g ≫ g' = k ≫ k')
    (S : EndReading Z' z' B) :
    IsReadingFactor ((S.pull g' h').pull g h) ((S.pull k' hk').pull k hk) (𝟭 B) :=
  have h'' : objMap (g ≫ g') y = z' := by subst h h'; rfl
  IsReadingFactor.trans_target
    ⟨_, IsReadingMap.pull_comp g h g' h' (g ≫ g') h'' rfl S⟩
    (IsReadingFactor.symm ⟨_, IsReadingMap.pull_comp k hk k' hk' (g ≫ g') h'' e.symm S⟩)

/-- Pulling back along equal maps gives readings related over the identity. -/
theorem IsReadingFactor.pull_congr {g₁ : Y ⟶ Y'} (h₁ : objMap g₁ y = y') (e : g = g₁)
    (S : EndReading Y' y' B) : IsReadingFactor (S.pull g h) (S.pull g₁ h₁) (𝟭 B) := by
  subst e
  exact IsReadingFactor.id _

/-- Pulling back twice is pulling back along the composite. -/
theorem IsReadingFactor.pull_comp {Z : NUpleSimplicialSpace.{u} (n + 2)} {z : Z.Obj}
    (g' : Y' ⟶ Z) (h' : objMap g' y' = z) {k : Y ⟶ Z} (hk : objMap k y = z)
    (e : g ≫ g' = k) (S : EndReading Z z B) :
    IsReadingFactor ((S.pull g' h').pull g h) (S.pull k hk) (𝟭 B) :=
  ⟨_, IsReadingMap.pull_comp g h g' h' k hk e S⟩

omit g h

/-- The comparison of a pair of pulled-back readings with the pulled-back pair. -/
def pullProdIso (g : Y ⟶ Y') (h : objMap g y = y') (S : EndReading Y' y' B)
    (S' : EndReading Y' y' B') :
    ((S.pull g h).prod (S'.pull g h)).realize ⋙ 𝟭 (B × B') ≅ ((S.prod S').pull g h).realize :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ =>
    (Category.comp_id _).trans (Category.id_comp _).symm

/-- A pair of pulled-back readings is the pulled-back pair. -/
theorem IsReadingFactor.pull_prod (g : Y ⟶ Y') (h : objMap g y = y') (S : EndReading Y' y' B)
    (S' : EndReading Y' y' B') :
    IsReadingFactor ((S.pull g h).prod (S'.pull g h)) ((S.prod S').pull g h) (𝟭 _) := by
  refine ⟨pullProdIso g h S S', IsReadingMap.of_tensor fun T => ?_⟩
  rw [prod_tensorCell_hom, pull_tensorCell g h (S.prod S'), prod_tensorCell_hom,
    pull_tensorCell, pull_tensorCell]
  change 𝟙 _ ≫ _ ≫ 𝟙 _ = (𝟙 _ ⊗ₘ 𝟙 _) ≫ _
  simp only [id_tensorHom_id, Category.id_comp]
  refine (Category.comp_id _).trans ((Category.id_comp _).trans ?_).symm
  exact eqToHom_prod_transport _ _ _

section Point

/-- A left unitor determines the comparison of two units transported along equalities. -/
theorem unitCell_transport {z a₀ a b c p q r : B} {U : 𝟙_ B ⟶ z} {cell : a ⊗ b ⟶ c} {i : z = p}
    {j : p = a} {k : a₀ = b} {l : c = a₀}
    (h : (λ_ a₀).hom = (U ≫ eqToHom i) ▷ a₀ ≫ (eqToHom j ⊗ₘ eqToHom k) ≫ cell ≫ eqToHom l)
    (e₀ : z = q) (e₀' : q = a) (e₂ : z = r) (e₂' : r = b) {c' : B} (e₁ : c = c') (e₁' : z = c') :
    (λ_ (𝟙_ B)).hom ≫ U ≫ eqToHom e₁' = ((U ≫ eqToHom e₀) ⊗ₘ (U ≫ eqToHom e₂)) ≫
      (eqToHom e₀' ⊗ₘ eqToHom e₂') ≫ cell ≫ eqToHom e₁ := by
  subst i j k l e₀ e₂ e₁ e₂'
  simp only [eqToHom_refl, id_tensorHom_id, Category.comp_id, Category.id_comp] at h ⊢
  rw [tensorHom_def', Category.assoc, ← h, leftUnitor_naturality]

attribute [local instance] constUnitMonoidal

variable {W : NUpleSimplicialSpace.{u} (n + 2)} {z : W.Obj} (S : EndReading W z B')
  [hobj : Subsingleton (hoCat (W.homSpace z z))]

/-- Where there is one arrow, every value is the unit. -/
def unitValueIso (p : hoCat (W.homSpace z z)) : 𝟙_ B' ≅ S.realize.obj p :=
  S.unitCell (hoCat.mk (idChain W z ⦋0⦌)) ≪≫
    eqToIso (congrArg S.realize.obj (Subsingleton.elim _ _))

variable [hhom : ∀ p q : hoCat (W.homSpace z z), Subsingleton (p ⟶ q)]

/-- Into a reading pulled back from a space with one arrow, the constant functor at the unit is
a map of readings. -/
theorem IsReadingFactor.const [Subsingleton (hoCat (endChainSpace W z ⦋0⦌))]
    [Subsingleton (hoCat (endChainSpace W z ⦋2⦌))]
    (R₀ : EndReading Y y B) (g : Y ⟶ W) (h : objMap g y = z) :
    IsReadingFactor R₀ (S.pull g h) ((Functor.const B).obj (𝟙_ B')) := by
  refine ⟨NatIso.ofComponents (fun p => unitValueIso S ((pushArrow g h).obj p)) fun {p q} φ => ?_,
    IsReadingMap.of_tensor fun T => ?_⟩
  · change 𝟙 _ ≫ (unitValueIso S _).hom =
      (unitValueIso S _).hom ≫ S.realize.map ((pushArrow g h).map φ)
    rw [Subsingleton.elim ((pushArrow g h).map φ) (eqToHom (Subsingleton.elim _ _)), eqToHom_map]
    simp [unitValueIso]
  · let T₁ := (hoCat.map (endChainsMap z (SimplexCategory.σ (0 : Fin 1)))).obj
      (hoCat.mk (idChain W z ⦋0⦌))
    have hu := S.leftUnitor_cell T₁
    rw [S.cellAt_hom, S.tensorCell_congr (Subsingleton.elim _ ((pushChain g h ⦋2⦌).obj T)),
      S.unitCell_congr (Subsingleton.elim _ (hoCat.mk (idChain W z ⦋0⦌)))] at hu
    simp only [eqToHom_map, Category.assoc, eqToHom_trans, tensorHom_comp_tensorHom_assoc] at hu
    rw [pull_tensorCell]
    change (λ_ (𝟙_ B')).hom ≫ 𝟙 _ ≫ (unitValueIso S _).hom =
      ((unitValueIso S _).hom ⊗ₘ (unitValueIso S _).hom) ≫ _
    simp only [Category.id_comp, unitValueIso, Iso.trans_hom, eqToIso.hom]
    exact unitCell_transport hu _ _ _ _ _ _

end Point

/-- Two factorisations through comparisons differ by a monoidal isomorphism. -/
theorem IsReadingFactor.exists_iso [R₀.realize.IsEquivalence] {H' : B ⥤ B'} [H'.LaxMonoidal]
    (hS : IsSegalChains Y y) (hH : IsReadingFactor R₀ R H) (hH' : IsReadingFactor R₀ R H') :
    ∃ θ : H ≅ H', NatTrans.IsMonoidal θ.hom :=
  let ⟨α, hα⟩ := hH
  let ⟨α', hα'⟩ := hH'
  ⟨readingMapIso α α', isMonoidal_readingMapIso hS hα hα'⟩

end HigherFusion

end
