/-
The calculus of maps of readings of endomorphisms.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.ReadingPush

/-!
# Maps of readings

Maps of readings compose, pull back along maps of fold spaces and pair; pulling back along a
composite is pulling back twice. Two maps out of the comparisons of a category of endomorphisms
into the same reading differ by a unique monoidal isomorphism, so functors between such
categories that agree on spaces agree as monoidal functors.

* `HigherFusion.IsReadingMap.id`, `comp`, `pull`, `pull_comp`, `pull_id`.
* `HigherFusion.EndReading.prod`: readings in a product.
* `HigherFusion.IsReadingMap.iso`: the comparison of two maps.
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

/-- Comparisons of readings at equal arrows. -/
theorem readingApp_eqToHom {R₀ : EndReading Y y B} {R : EndReading Y y B'} {H : B ⥤ B'}
    (α : R₀.realize ⋙ H ≅ R.realize) {p q : hoCat (Y.homSpace y y)} (e : p = q) :
    H.map (eqToHom (congrArg R₀.realize.obj e)) ≫ (readingApp R₀ R α q).hom =
      (readingApp R₀ R α p).hom ≫ eqToHom (congrArg R.realize.obj e) := by
  subst e; simp

/-- The identity is a map of readings. -/
theorem IsReadingMap.id (R : EndReading Y y B) :
    IsReadingMap R R (𝟭 B) (Functor.rightUnitor _) where
  tensor T := by simp [readingApp]
  unit T := by simp [readingApp]

section PullCells

variable (g : Y ⟶ Y') (h : objMap g y = y') (R : EndReading Y' y' B)

/-- The comparisons of composites of a pulled-back reading. -/
theorem pull_tensorCell (T : hoCat (endChainSpace Y y ⦋2⦌)) :
    ((R.pull g h).tensorCell T).hom =
      (eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h _ T).symm) ⊗ₘ
          eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h _ T).symm)) ≫
        (R.tensorCell ((pushChain g h ⦋2⦌).obj T)).hom ≫
          eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h _ T)) := by
  have e : (R.pull g h).tensorCell T = EndReading.pullTensorApp g h R T := rfl
  rw [e, EndReading.pullTensorApp, Iso.trans_hom, Iso.trans_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.hom, eqToIso.hom]

/-- The comparisons of units of a pulled-back reading. -/
theorem pull_unitCell (T : hoCat (endChainSpace Y y ⦋0⦌)) :
    ((R.pull g h).unitCell T).hom = (R.unitCell ((pushChain g h ⦋0⦌).obj T)).hom ≫
      eqToHom (congrArg R.realize.obj (edgeArrow_obj_push g h _ T)) := by
  have e : (R.pull g h).unitCell T = EndReading.pullUnitApp g h R T := rfl
  rw [e, EndReading.pullUnitApp, Iso.trans_hom, eqToIso.hom]

end PullCells

section Transport

/-- Comparisons transported twice agree with comparisons transported once. -/
theorem eqToHom_tensor_twice {a b c a' b' c' a₁ b₁ c₁ a₂ b₂ c₂ d₁ d₂ d₃ : B}
    {cell : a ⊗ b ⟶ c} {cell' : a' ⊗ b' ⟶ c'} {ea : a = a'} {eb : b = b'} {ec : c' = c}
    (e : cell = (eqToHom ea ⊗ₘ eqToHom eb) ≫ cell' ≫ eqToHom ec) (pa : a₁ = a₂) (pa' : a₂ = a)
    (pb : b₁ = b₂) (pb' : b₂ = b) (pc : c = c₂) (pc' : c₂ = c₁) (pc'' : c₁ = d₃)
    (qa : a₁ = d₁) (qa' : d₁ = a') (qb : b₁ = d₂) (qb' : d₂ = b') (qc : c' = d₃) :
    ((eqToHom pa ⊗ₘ eqToHom pb) ≫ ((eqToHom pa' ⊗ₘ eqToHom pb') ≫ cell ≫ eqToHom pc) ≫
        eqToHom pc') ≫ eqToHom pc'' =
      (eqToHom qa ⊗ₘ eqToHom qb) ≫ (eqToHom qa' ⊗ₘ eqToHom qb') ≫ cell' ≫ eqToHom qc := by
  subst ea eb ec e pa pa' pb pb' pc pc' pc'' qa qb; simp

/-- Comparisons of units transported twice agree with those transported once. -/
theorem eqToHom_unit_twice {z z' z₁ z₂ z₃ : B} {U : 𝟙_ B ⟶ z} {U' : 𝟙_ B ⟶ z'} {r : z' = z}
    (e : U = U' ≫ eqToHom r) (p : z = z₁) (p' : z₁ = z₂) (p'' : z₂ = z₃) (q : z' = z₃) :
    ((U ≫ eqToHom p) ≫ eqToHom p') ≫ eqToHom p'' = U' ≫ eqToHom q := by
  subst r e p p' p''; simp

/-- Transported comparisons at equal chains. -/
theorem eqToHom_tensor_once {a b c a' b' c' a₁ b₁ c₁ : B}
    {cell : a ⊗ b ⟶ c} {cell' : a' ⊗ b' ⟶ c'} {ea : a = a'} {eb : b = b'} {ec : c' = c}
    (e : cell = (eqToHom ea ⊗ₘ eqToHom eb) ≫ cell' ≫ eqToHom ec) (pa : a₁ = a) (pb : b₁ = b)
    (pc : c = c₁) (pc' : c₁ = c') (qa : a₁ = a') (qb : b₁ = b') :
    ((eqToHom pa ⊗ₘ eqToHom pb) ≫ cell ≫ eqToHom pc) ≫ eqToHom pc' =
      (eqToHom qa ⊗ₘ eqToHom qb) ≫ cell' := by
  subst ea eb ec e pa pb pc; simp

/-- Transported comparisons of units at equal chains. -/
theorem eqToHom_unit_once {z z' z₁ : B} {U : 𝟙_ B ⟶ z} {U' : 𝟙_ B ⟶ z'} {r : z' = z}
    (e : U = U' ≫ eqToHom r) (p : z = z₁) (p' : z₁ = z') :
    (U ≫ eqToHom p) ≫ eqToHom p' = U' := by
  subst r e p; simp

end Transport

section Comp

variable {R₀ : EndReading Y y B} {R₁ : EndReading Y y B'} {R₂ : EndReading Y y B''}
  {H : B ⥤ B'} [H.LaxMonoidal] {K : B' ⥤ B''} [K.LaxMonoidal]
  {α : R₀.realize ⋙ H ≅ R₁.realize} {β : R₁.realize ⋙ K ≅ R₂.realize}

/-- The comparison of a composite of maps of readings. -/
def readingCompIso (α : R₀.realize ⋙ H ≅ R₁.realize) (β : R₁.realize ⋙ K ≅ R₂.realize) :
    R₀.realize ⋙ (H ⋙ K) ≅ R₂.realize :=
  NatIso.ofComponents
    (fun p => K.mapIso (readingApp R₀ R₁ α p) ≪≫ readingApp R₁ R₂ β p)
    fun {p q} f => by
      simp only [Functor.comp_map, Iso.trans_hom, Functor.mapIso_hom, Category.assoc]
      rw [← K.map_comp_assoc, readingApp_naturality, K.map_comp_assoc, readingApp_naturality]

/-- Maps of readings compose. -/
theorem IsReadingMap.comp (hH : IsReadingMap R₀ R₁ H α) (hK : IsReadingMap R₁ R₂ K β) :
    IsReadingMap R₀ R₂ (H ⋙ K) (readingCompIso α β) where
  tensor T := by
    change (μ K _ _ ≫ K.map (μ H _ _)) ≫ K.map (H.map (R₀.tensorCell T).hom) ≫
      K.map (readingApp R₀ R₁ α _).hom ≫ (readingApp R₁ R₂ β _).hom =
        ((K.map (readingApp R₀ R₁ α _).hom ≫ (readingApp R₁ R₂ β _).hom) ⊗ₘ
          (K.map (readingApp R₀ R₁ α _).hom ≫ (readingApp R₁ R₂ β _).hom)) ≫
            (R₂.tensorCell T).hom
    rw [Category.assoc, ← K.map_comp_assoc, ← K.map_comp_assoc, Category.assoc, hH.tensor T,
      K.map_comp, Category.assoc, ← μ_natural_assoc, hK.tensor T, tensorHom_comp_tensorHom_assoc]
  unit T := by
    change (ε K ≫ K.map (ε H)) ≫ K.map (H.map (R₀.unitCell T).hom) ≫
      K.map (readingApp R₀ R₁ α _).hom ≫ (readingApp R₁ R₂ β _).hom = (R₂.unitCell T).hom
    rw [Category.assoc, ← K.map_comp_assoc, ← K.map_comp_assoc, Category.assoc, hH.unit T,
      hK.unit T]

end Comp

section Pull

variable (g : Y ⟶ Y') (h : objMap g y = y') {R₀ : EndReading Y' y' B} {R : EndReading Y' y' B'}
  {H : B ⥤ B'}

/-- The comparison of a pulled-back map of readings. -/
def readingPullIso (α : R₀.realize ⋙ H ≅ R.realize) :
    (R₀.pull g h).realize ⋙ H ≅ (R.pull g h).realize :=
  NatIso.ofComponents (fun p => readingApp R₀ R α ((pushArrow g h).obj p))
    fun f => α.hom.naturality ((pushArrow g h).map f)

/-- Maps of readings pull back. -/
theorem IsReadingMap.pull [H.LaxMonoidal] {α : R₀.realize ⋙ H ≅ R.realize}
    (hH : IsReadingMap R₀ R H α) :
    IsReadingMap (R₀.pull g h) (R.pull g h) H (readingPullIso g h α) where
  tensor T := by
    change μ H _ _ ≫ H.map (EndReading.pullTensorApp g h R₀ T).hom ≫
        (readingApp R₀ R α _).hom =
      ((readingApp R₀ R α _).hom ⊗ₘ (readingApp R₀ R α _).hom) ≫
        (EndReading.pullTensorApp g h R T).hom
    simp only [EndReading.pullTensorApp, Iso.trans_hom, MonoidalCategory.tensorIso_hom,
      eqToIso.hom]
    rw [H.map_comp, H.map_comp, Category.assoc, Category.assoc,
      readingApp_eqToHom α (edgeArrow_obj_push g h (SimplexCategory.δ (1 : Fin 3)) T),
      ← μ_natural_assoc, reassoc_of% (hH.tensor), tensorHom_comp_tensorHom_assoc,
      readingApp_eqToHom α (edgeArrow_obj_push g h (SimplexCategory.δ (0 : Fin 3)) T).symm,
      readingApp_eqToHom α (edgeArrow_obj_push g h (SimplexCategory.δ (2 : Fin 3)) T).symm,
      tensorHom_comp_tensorHom_assoc]
  unit T := by
    change ε H ≫ H.map (EndReading.pullUnitApp g h R₀ T).hom ≫ (readingApp R₀ R α _).hom =
      (EndReading.pullUnitApp g h R T).hom
    simp only [EndReading.pullUnitApp, Iso.trans_hom, eqToIso.hom]
    rw [H.map_comp, Category.assoc, readingApp_eqToHom α (edgeArrow_obj_push g h _ T),
      reassoc_of% (hH.unit)]

variable {Y'' : NUpleSimplicialSpace.{u} (n + 2)} {y'' : Y''.Obj} (g' : Y' ⟶ Y'')
  (h' : objMap g' y' = y'') (g'' : Y ⟶ Y'') (h'' : objMap g'' y = y'') (e : g ≫ g' = g'')

include e in
/-- Pushing arrows along a composite. -/
theorem pushArrow_comp : pushArrow g h ⋙ pushArrow g' h' = pushArrow g'' h'' := by
  subst e
  rw [pushArrow, pushArrow, pushArrow, ← hoCat.map_comp, ← homSpaceMapOfEq_comp]

include e in
/-- Pushing chains along a composite. -/
theorem pushChain_comp (a : SimplexCategory) :
    pushChain g h a ⋙ pushChain g' h' a = pushChain g'' h'' a := by
  subst e
  rw [pushChain, pushChain, pushChain, ← hoCat.map_comp, endChainsPush_comp]

variable (R'' : EndReading Y'' y'' B)

include e in
/-- Values at arrows pushed twice. -/
theorem realize_obj_pushArrow_comp (p : hoCat (Y.homSpace y y)) :
    R''.realize.obj ((pushArrow g' h').obj ((pushArrow g h).obj p)) =
      R''.realize.obj ((pushArrow g'' h'').obj p) :=
  congrArg R''.realize.obj (Functor.congr_obj (pushArrow_comp g h g' h' g'' h'' e) p)

/-- Pulling back twice, on values. -/
def pullCompIso : ((R''.pull g' h').pull g h).realize ⋙ 𝟭 B ≅ (R''.pull g'' h'').realize :=
  NatIso.ofComponents
    (fun p => eqToIso (realize_obj_pushArrow_comp g h g' h' g'' h'' e R'' p))
    fun {p q} f => by
      change R''.realize.map ((pushArrow g' h').map ((pushArrow g h).map f)) ≫
        eqToHom (realize_obj_pushArrow_comp g h g' h' g'' h'' e R'' _) =
        eqToHom (realize_obj_pushArrow_comp g h g' h' g'' h'' e R'' _) ≫ R''.realize.map
            ((pushArrow g'' h'').map f)
      have hf := Functor.congr_hom
        (congrArg (· ⋙ R''.realize) (pushArrow_comp g h g' h' g'' h'' e)) f
      simp only [Functor.comp_map] at hf
      rw [hf]
      simp

/-- The comparison of pulling back twice, at an arrow. -/
theorem readingApp_pullCompIso (p : hoCat (Y.homSpace y y)) :
    (readingApp ((R''.pull g' h').pull g h) (R''.pull g'' h'')
        (pullCompIso g h g' h' g'' h'' e R'') p).hom =
      eqToHom (realize_obj_pushArrow_comp g h g' h' g'' h'' e R'' p) :=
  rfl

/-- Pulling back twice is pulling back along the composite. -/
theorem IsReadingMap.pull_comp :
    IsReadingMap ((R''.pull g' h').pull g h) (R''.pull g'' h'') (𝟭 B)
      (pullCompIso g h g' h' g'' h'' e R'') where
  tensor T := by
    rw [pull_tensorCell g h (R''.pull g' h') T, pull_tensorCell g' h' R'',
      pull_tensorCell g'' h'' R'' T, readingApp_pullCompIso, readingApp_pullCompIso,
      readingApp_pullCompIso]
    refine (Category.id_comp _).trans ?_
    exact eqToHom_tensor_twice
      (R''.tensorCell_congr (Functor.congr_obj (pushChain_comp g h g' h' g'' h'' e _) T))
      _ _ _ _ _ _ _ _ _ _ _ _
  unit T := by
    rw [pull_unitCell g h (R''.pull g' h') T, pull_unitCell g' h' R'',
      pull_unitCell g'' h'' R'' T, readingApp_pullCompIso]
    refine (Category.id_comp _).trans ?_
    exact eqToHom_unit_twice
      (R''.unitCell_congr (Functor.congr_obj (pushChain_comp g h g' h' g'' h'' e _) T)) _ _ _ _

end Pull

section PullId

variable (R : EndReading Y y B) (h : objMap (𝟙 Y) y = y)

/-- Pushing arrows along the identity. -/
theorem pushArrow_id : pushArrow (𝟙 Y) h = 𝟭 _ := by
  rw [pushArrow, homSpaceMapOfEq_id, hoCat.map_id]

/-- Pushing chains along the identity. -/
theorem pushChain_id (a : SimplexCategory) : pushChain (𝟙 Y) h a = 𝟭 _ := by
  have e : endChainsPush (𝟙 Y) h a = 𝟙 _ := by
    ext K : 2
    refine Eq.trans ?_ (hoPullback.map_id _ _)
    dsimp only [endChainsPush, hoPullbackFunctor.map, endChainSpace, hoPullbackFunctor]
    have hc : (Limits.Pi.lift fun i => Limits.Pi.π (fun _ : Fin (a.len + 1) =>
        Y.curry.obj (op ⦋0⦌)) i ≫ (curryMap (𝟙 Y)).app (op ⦋0⦌)) = 𝟙 _ := by
      rw [curryMap_id]
      exact Limits.Pi.hom_ext _ _ fun i => by simp
    congr 1
    exact congrArg (fun t => NatTrans.app t K) hc
  rw [pushChain, e, hoCat.map_id]

/-- The values of arrows pushed along the identity. -/
theorem realize_obj_pushArrow_id (p : hoCat (Y.homSpace y y)) :
    R.realize.obj ((pushArrow (𝟙 Y) h).obj p) = R.realize.obj p :=
  congrArg R.realize.obj (Functor.congr_obj (pushArrow_id h) p)

/-- Pulling back along the identity, on values. -/
def pullIdIso : (R.pull (𝟙 Y) h).realize ⋙ 𝟭 B ≅ R.realize :=
  NatIso.ofComponents (fun p => eqToIso (realize_obj_pushArrow_id R h p))
    fun {p q} f => by
      change R.realize.map ((pushArrow (𝟙 Y) h).map f) ≫
          eqToHom (realize_obj_pushArrow_id R h q) =
        eqToHom (realize_obj_pushArrow_id R h p) ≫ R.realize.map f
      have hf := Functor.congr_hom (congrArg (· ⋙ R.realize) (pushArrow_id (y := y) h)) f
      simp only [Functor.comp_map, Functor.id_map] at hf
      rw [hf]
      simp

/-- The comparison of pulling back along the identity, at an arrow. -/
theorem readingApp_pullIdIso (p : hoCat (Y.homSpace y y)) :
    (readingApp (R.pull (𝟙 Y) h) R (pullIdIso R h) p).hom =
      eqToHom (realize_obj_pushArrow_id R h p) :=
  rfl

/-- Pulling back along the identity does nothing. -/
theorem IsReadingMap.pull_id : IsReadingMap (R.pull (𝟙 Y) h) R (𝟭 B) (pullIdIso R h) where
  tensor T := by
    rw [pull_tensorCell, readingApp_pullIdIso, readingApp_pullIdIso, readingApp_pullIdIso]
    refine (Category.id_comp _).trans ?_
    exact eqToHom_tensor_once (R.tensorCell_congr (Functor.congr_obj (pushChain_id h _) T))
      _ _ _ _ _ _
  unit T := by
    rw [pull_unitCell, readingApp_pullIdIso]
    refine (Category.id_comp _).trans ?_
    exact eqToHom_unit_once (R.unitCell_congr (Functor.congr_obj (pushChain_id h _) T)) _ _

end PullId

section Prod

/-- Pairs of morphisms transported along equalities. -/
theorem eqToHom_prod_transport {a b c a' b' c' : B} {x z w x' z' w' : B'}
    {cell : a ⊗ b ⟶ c} {cell' : x ⊗ z ⟶ w} (pa : ((a', x') : B × B') = (a, x))
    (pb : ((b', z') : B × B') = (b, z)) (pc : ((c, w) : B × B') = (c', w')) :
    (eqToHom pa ⊗ₘ eqToHom pb) ≫ (Prod.mkHom cell cell' : (a, x) ⊗ (b, z) ⟶ (c, w)) ≫
        eqToHom pc =
      Prod.mkHom ((eqToHom (congrArg Prod.fst pa) ⊗ₘ eqToHom (congrArg Prod.fst pb)) ≫ cell ≫
          eqToHom (congrArg Prod.fst pc))
        ((eqToHom (congrArg Prod.snd pa) ⊗ₘ eqToHom (congrArg Prod.snd pb)) ≫ cell' ≫
          eqToHom (congrArg Prod.snd pc)) := by
  cases pa; cases pb; cases pc; simp

/-- A left unitor law in a product, from those of the factors. -/
theorem leftUnitor_prod {a z z' : B} {x w w' : B'} {U : 𝟙_ B ⟶ z'} {U' : 𝟙_ B' ⟶ w'}
    {cell : z ⊗ a ⟶ a} {cell' : w ⊗ x ⟶ x} (p : ((z', w') : B × B') = (z, w))
    (h₁ : (λ_ a).hom = (U ≫ eqToHom (congrArg Prod.fst p)) ▷ a ≫ cell)
    (h₂ : (λ_ x).hom = (U' ≫ eqToHom (congrArg Prod.snd p)) ▷ x ≫ cell') :
    (λ_ ((a, x) : B × B')).hom =
      ((Prod.mkHom U U' : 𝟙_ (B × B') ⟶ (z', w')) ≫ eqToHom p) ▷ ((a, x) : B × B') ≫
        (Prod.mkHom cell cell' : (z, w) ⊗ (a, x) ⟶ (a, x)) := by
  cases p
  rw [eqToHom_refl, Category.comp_id] at h₁ h₂ ⊢
  exact Prod.ext h₁ h₂

/-- A right unitor law in a product, from those of the factors. -/
theorem rightUnitor_prod {a z z' : B} {x w w' : B'} {U : 𝟙_ B ⟶ z'} {U' : 𝟙_ B' ⟶ w'}
    {cell : a ⊗ z ⟶ a} {cell' : x ⊗ w ⟶ x} (p : ((z', w') : B × B') = (z, w))
    (h₁ : (ρ_ a).hom = a ◁ (U ≫ eqToHom (congrArg Prod.fst p)) ≫ cell)
    (h₂ : (ρ_ x).hom = x ◁ (U' ≫ eqToHom (congrArg Prod.snd p)) ≫ cell') :
    (ρ_ ((a, x) : B × B')).hom =
      ((a, x) : B × B') ◁ ((Prod.mkHom U U' : 𝟙_ (B × B') ⟶ (z', w')) ≫ eqToHom p) ≫
        (Prod.mkHom cell cell' : (a, x) ⊗ (z, w) ⟶ (a, x)) := by
  cases p
  rw [eqToHom_refl, Category.comp_id] at h₁ h₂ ⊢
  exact Prod.ext h₁ h₂

variable (R : EndReading Y y B) (R' : EndReading Y y B')

/-- The comparison of composites of a pair of readings. -/
def EndReading.prodTensor :
    (edgeFunctor Y y (R.realize.prod' R'.realize) (SimplexCategory.δ (0 : Fin 3))).prod'
        (edgeFunctor Y y (R.realize.prod' R'.realize) (SimplexCategory.δ (2 : Fin 3))) ⋙
          tensor (B × B') ≅
      edgeFunctor Y y (R.realize.prod' R'.realize) (SimplexCategory.δ (1 : Fin 3)) :=
  NatIso.ofComponents (fun T => Iso.prod (R.tensorIso.app T) (R'.tensorIso.app T))
    fun f => Prod.ext (R.tensorIso.hom.naturality f) (R'.tensorIso.hom.naturality f)

/-- The comparison of units of a pair of readings. -/
def EndReading.prodUnit : (Functor.const (hoCat (endChainSpace Y y ⦋0⦌))).obj (𝟙_ (B × B')) ≅
    edgeFunctor Y y (R.realize.prod' R'.realize) (SimplexCategory.σ (0 : Fin 1)) :=
  NatIso.ofComponents (fun T => Iso.prod (R.unitIso.app T) (R'.unitIso.app T))
    fun f => Prod.ext (R.unitIso.hom.naturality f) (R'.unitIso.hom.naturality f)

/-- The comparisons of a pair of readings at a triangle. -/
theorem EndReading.prod_cellAt {a : SimplexCategory} (φ : ⦋2⦌ ⟶ a) {p q r : ⦋1⦌ ⟶ a}
    (hp : SimplexCategory.δ (0 : Fin 3) ≫ φ = p) (hq : SimplexCategory.δ (2 : Fin 3) ≫ φ = q)
    (hr : SimplexCategory.δ (1 : Fin 3) ≫ φ = r) (T : hoCat (endChainSpace Y y a)) :
    (compositeIsoAt Y y (R.realize.prod' R'.realize) (EndReading.prodTensor R R')
        φ hp hq hr T).hom =
      Prod.mkHom (R.cellAt φ hp hq hr T).hom (R'.cellAt φ hp hq hr T).hom := by
  rw [R.cellAt_hom, R'.cellAt_hom]
  simp only [compositeIsoAt, edgeCompIso, Iso.trans_hom, Iso.symm_hom,
    MonoidalCategory.tensorIso_hom, eqToIso.hom, eqToIso.inv, eqToHom_map]
  exact eqToHom_prod_transport _ _ _

/-- A pair of readings is a reading in the product. -/
def EndReading.prod : EndReading Y y (B × B') where
  realize := R.realize.prod' R'.realize
  tensorIso := EndReading.prodTensor R R'
  unitIso := EndReading.prodUnit R R'
  associator_eq T := by
    simp only [EndReading.prod_cellAt]
    exact Prod.ext (R.associator_eq T) (R'.associator_eq T)
  leftUnitor_eq T := by
    have h₁ := R.leftUnitor_cell T
    have h₂ := R'.leftUnitor_cell T
    rw [eqToHom_map] at h₁ h₂
    simp only [EndReading.prod_cellAt, edgeCompIso, eqToIso.inv]
    exact leftUnitor_prod _ h₁ h₂
  rightUnitor_eq T := by
    have h₁ := R.rightUnitor_cell T
    have h₂ := R'.rightUnitor_cell T
    rw [eqToHom_map] at h₁ h₂
    simp only [EndReading.prod_cellAt, edgeCompIso, eqToIso.inv]
    exact rightUnitor_prod _ h₁ h₂

end Prod

section Iso

variable {R₀ : EndReading Y y B} {R : EndReading Y y B'} [R₀.realize.IsEquivalence]
  {H H' : B ⥤ B'} [H.LaxMonoidal] [H'.LaxMonoidal]
  {α : R₀.realize ⋙ H ≅ R.realize} {α' : R₀.realize ⋙ H' ≅ R.realize}

/-- The comparison of two maps of readings out of comparisons. -/
def readingMapIso (α : R₀.realize ⋙ H ≅ R.realize) (α' : R₀.realize ⋙ H' ≅ R.realize) : H ≅ H' :=
  ((Functor.whiskeringLeft _ _ B').obj R₀.realize).preimageIso (α ≪≫ α'.symm)

omit [H.LaxMonoidal] [H'.LaxMonoidal] in
/-- The comparison of two maps matches their values. -/
theorem readingMapIso_app (p : hoCat (Y.homSpace y y)) :
    (readingMapIso α α').hom.app (R₀.realize.obj p) ≫ (readingApp R₀ R α' p).hom =
      (readingApp R₀ R α p).hom := by
  have h := congrArg (fun t : R₀.realize ⋙ H ⟶ R₀.realize ⋙ H' => t.app p)
    (((Functor.whiskeringLeft _ _ B').obj R₀.realize).map_preimage (α ≪≫ α'.symm).hom)
  change (readingMapIso α α').hom.app (R₀.realize.obj p) = α.hom.app p ≫ α'.inv.app p at h
  rw [h, Category.assoc]
  change _ ≫ α'.inv.app p ≫ α'.hom.app p = _
  rw [Iso.inv_hom_id_app, Category.comp_id]
  rfl

/-- The comparison of two maps of readings is monoidal. -/
theorem isMonoidal_readingMapIso (hS : IsSegalChains Y y) (hH : IsReadingMap R₀ R H α)
    (hH' : IsReadingMap R₀ R H' α') : NatTrans.IsMonoidal (readingMapIso α α').hom :=
  isMonoidal_of_isReadingMap hS hH hH' _ readingMapIso_app

end Iso

end HigherFusion
