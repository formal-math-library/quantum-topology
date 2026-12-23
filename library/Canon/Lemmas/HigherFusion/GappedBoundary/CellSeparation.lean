/-
Homotopy categories of 2-morphisms seen through families of maps and through closed cells.
-/
import Canon.Lemmas.HigherCat.ClosedCells
import Canon.Lemmas.HigherCat.ContractibleBase
import Canon.Lemmas.HigherCat.DiscreteSegal
import Canon.Lemmas.HigherCat.EquivalentObj
import Canon.Lemmas.HigherCat.HoCat
import Canon.Lemmas.HigherCat.HoCatSegalFunctor
import Canon.Lemmas.HigherCat.HoCatSegalSpace
import Canon.Lemmas.HigherCat.HomSpaceSegal
import Canon.Lemmas.HigherCat.LoopingCell
import Canon.Lemmas.HigherCat.LoopingPi

/-!
# Separating morphisms of homotopy categories

* `HigherFusion.CellSeparation.eq_of_forall_map_eq`: maps of Segal spaces that together are a weak
  equivalence into a product separate the morphisms of the homotopy category.
* `HigherFusion.CellSeparation.exists_forall_map_eq`: they reach every family of morphisms between
  two images.
* `HigherFusion.CellSeparation.faithful_hoCatMap`: so does one levelwise weak equivalence.
* `HigherFusion.CellSeparation.isNFoldSegal_relHom`: arrows with ends in a source are Segal.
* `HigherFusion.CellSeparation.subsingleton_hom_of_contractible`: over weakly contractible levels
  there is one morphism between two objects.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
  HigherCat.NUpleSimplicialSpace

noncomputable section

namespace HigherFusion.CellSeparation

variable {n : ℕ}

/-- The levels of a fold Segal space in a positive number of directions are Kan complexes. -/
theorem kanComplex_obj {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X)
    (M : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : SSet.KanComplex (X.obj M) :=
  hX.1.kanComplex_obj 0 M.unop

/-- The levels `X_{m, 0, …, 0}` of a fold Segal space form a Segal space. -/
theorem isSegalSpace_zeroSlice {X : NUpleSimplicialSpace.{u} (n + 1)} (hX : IsNFoldSegal X) :
    IsSegalSpace X.zeroSlice := by
  rw [← slice_first_eq_zeroSlice]
  exact hX.1 0 _

/-- The arrows with ends in the source of a map of fold Segal spaces form a fold Segal space. -/
theorem isNFoldSegal_relHom {U X : NUpleSimplicialSpace.{u} (n + 1)} (u : U ⟶ X)
    (hU : IsNFoldSegal U) (hX : IsNFoldSegal X) : IsNFoldSegal (relHom u) :=
  isNFoldSegal_hoPullbackFunctor _ _ (hX.curry_obj ⦋1⦌)
    (isNFoldSegal_tensor (hX.curry_obj ⦋0⦌) (hX.curry_obj ⦋0⦌))
    (isNFoldSegal_tensor (hU.curry_obj ⦋0⦌) (hU.curry_obj ⦋0⦌))

/-- The maps of arrows of a family of maps that together are a levelwise weak equivalence into a
product are again such a family. -/
theorem isWeakEquivalence_pi_lift_homSpaceMapOfEq {ι : Type} [Finite ι]
    {X : NUpleSimplicialSpace.{u} (n + 1)} {Y : ι → NUpleSimplicialSpace.{u} (n + 1)}
    (f : ∀ i, X ⟶ Y i) {x x' : X.Obj} {y y' : ∀ i, (Y i).Obj} (hx : ∀ i, objMap (f i) x = y i)
    (hx' : ∀ i, objMap (f i) x' = y' i) (hX : IsNFoldSegal X) (hY : ∀ i, IsNFoldSegal (Y i))
    (h : ∀ M, IsWeakEquivalence (Pi.lift fun i => (f i).app M))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (Pi.lift fun i => (homSpaceMapOfEq (f i) (hx i) (hx' i)).app K) :=
  isWeakEquivalence_pi_lift_homSpaceMapOfEq_app f hx hx' (kanComplex_obj hX)
    (fun i => kanComplex_obj (hY i)) h K

/-- Maps of Segal spaces that together are a levelwise weak equivalence into a product separate
the morphisms of the homotopy category. -/
theorem eq_of_forall_map_eq {ι : Type} [Finite ι] {X : NUpleSimplicialSpace.{u} 1}
    {Y : ι → NUpleSimplicialSpace.{u} 1} (f : ∀ i, X ⟶ Y i) (hX : IsNFoldSegal X)
    (hY : ∀ i, IsNFoldSegal (Y i)) (h : ∀ M, IsWeakEquivalence (Pi.lift fun i => (f i).app M))
    {p q : hoCat X} {g₁ g₂ : p ⟶ q}
    (hg : ∀ i, (hoCat.map (f i)).map g₁ = (hoCat.map (f i)).map g₂) : g₁ = g₂ := by
  obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨c₁, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) g₁
  obtain ⟨c₂, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) g₂
  have hπ := isWeakEquivalence_pi_lift_homSpaceMapOfEq (x := a) (x' := b) f (fun _ => rfl)
    (fun _ => rfl) hX hY h (op (zeroIndex 0))
  refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq
    ((bijective_π₀_of_pi_lift _ hπ).1 (funext fun i => ?_)))
  exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq (isSegalSpace_zeroSlice (hY i))
    ((hoCat.map_map_homMk (f i) c₁).symm.trans
      ((hg i).trans (hoCat.map_map_homMk (f i) c₂)))).trans (SSet.mapπ₀_mk _ _).symm)

/-- Maps of Segal spaces that together are a weak equivalence into a product reach every family of
morphisms between two images. -/
theorem exists_forall_map_eq {ι : Type} [Finite ι] {X : NUpleSimplicialSpace.{u} 1}
    {Y : ι → NUpleSimplicialSpace.{u} 1} (f : ∀ i, X ⟶ Y i) (hX : IsNFoldSegal X)
    (hY : ∀ i, IsNFoldSegal (Y i)) (h : ∀ M, IsWeakEquivalence (Pi.lift fun i => (f i).app M))
    {p q : hoCat X} (t : ∀ i, (hoCat.map (f i)).obj p ⟶ (hoCat.map (f i)).obj q) :
    ∃ g : p ⟶ q, ∀ i, (hoCat.map (f i)).map g = t i := by
  obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
  choose c hc using fun i => hoCat.exists_homMk_eq (isSegalSpace_zeroSlice (hY i))
    (x := objMap (f i) a) (y := objMap (f i) b) (t i)
  have hπ := isWeakEquivalence_pi_lift_homSpaceMapOfEq (x := a) (x' := b) f (fun _ => rfl)
    (fun _ => rfl) hX hY h (op (zeroIndex 0))
  obtain ⟨w, hw⟩ := (bijective_π₀_of_pi_lift _ hπ).2 fun i => SSet.π₀.mk (c i)
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective w
  refine ⟨hoCat.homMk w, fun i => ?_⟩
  have hi : SSet.π₀.mk (objMap (homSpaceMapOfEq (f i) (x := a) (y := b) rfl rfl) w) =
      SSet.π₀.mk (c i) := (SSet.mapπ₀_mk _ _).symm.trans (congrFun hw i)
  have h₁ := hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq hi)
  rw [homSpaceMapOfEq_rfl] at h₁
  exact (hoCat.map_map_homMk (f i) w).trans (h₁.trans (hc i))

/-- Two maps of Segal spaces that together are a weak equivalence into a product reach every pair of
morphisms between two images. -/
theorem exists_map_eq_pair {X : NUpleSimplicialSpace.{u} 1}
    {Y : Fin 2 → NUpleSimplicialSpace.{u} 1} (f : ∀ i, X ⟶ Y i) (hX : IsNFoldSegal X)
    (hY : ∀ i, IsNFoldSegal (Y i)) (h : ∀ M, IsWeakEquivalence (Pi.lift fun i => (f i).app M))
    {p q : hoCat X} (t₀ : (hoCat.map (f 0)).obj p ⟶ (hoCat.map (f 0)).obj q)
    (t₁ : (hoCat.map (f 1)).obj p ⟶ (hoCat.map (f 1)).obj q) :
    ∃ g : p ⟶ q, (hoCat.map (f 0)).map g = t₀ ∧ (hoCat.map (f 1)).map g = t₁ := by
  obtain ⟨g, hg⟩ := exists_forall_map_eq f hX hY h
    (Fin.cases t₀ (Fin.cases t₁ fun i => i.elim0))
  exact ⟨g, hg 0, hg 1⟩

/-- A map of Segal spaces that is a levelwise weak equivalence is faithful on homotopy
categories. -/
theorem faithful_hoCatMap {X Y : NUpleSimplicialSpace.{u} 1} (f : X ⟶ Y) (hX : IsNFoldSegal X)
    (hY : IsNFoldSegal Y) (h : ∀ M, IsWeakEquivalence (f.app M)) : (hoCat.map f).Faithful where
  map_injective {p q g₁ g₂} hg := by
    obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
    obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
    obtain ⟨c₁, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) g₁
    obtain ⟨c₂, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) g₂
    have hw : IsWeakEquivalence ((homSpaceMap f a b).app (op (zeroIndex 0))) :=
      homSpaceMapOfEq_rfl f a b ▸ isWeakEquivalence_homSpaceMapOfEq_app f (x := a) (x' := b) rfl rfl
        (kanComplex_obj hX) (kanComplex_obj hY) h _
    refine hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (hw.bijective_mapπ₀.1 ?_))
    exact (SSet.mapπ₀_mk _ _).trans ((hoCat.π₀_mk_eq_of_homMk_eq (isSegalSpace_zeroSlice hY)
      ((hoCat.map_map_homMk f c₁).symm.trans (hg.trans (hoCat.map_map_homMk f c₂)))).trans
        (SSet.mapπ₀_mk _ _).symm)

/-- Over weakly contractible levels there is at most one morphism between two objects. -/
theorem subsingleton_hom_of_contractible {X : NUpleSimplicialSpace.{u} 1} (hX : IsNFoldSegal X)
    (hc : ∀ M, IsWeakEquivalence (toUnit (X.obj M))) (p q : hoCat X) : Subsingleton (p ⟶ q) := by
  refine ⟨fun g₁ g₂ => ?_⟩
  obtain ⟨a, rfl⟩ := hoCat.mk_bijective.2 p
  obtain ⟨b, rfl⟩ := hoCat.mk_bijective.2 q
  obtain ⟨c₁, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) g₁
  obtain ⟨c₂, rfl⟩ := hoCat.exists_homMk_eq (isSegalSpace_zeroSlice hX) g₂
  exact hoCat.homMk_congr (hoCat.class_eq_of_π₀_mk_eq (π₀_mk_eq_of_isWeakEquivalence_toUnit
    (isWeakEquivalence_toUnit_homSpace_obj (kanComplex_obj hX) a b (zeroIndex 0) (hc _) (hc _))
    c₁ c₂))

/-- Over weakly contractible levels any two objects are equivalent. -/
theorem isEquivalentObj_of_contractible :
    ∀ {n : ℕ} {X : NUpleSimplicialSpace.{u} n}, (∀ M, SSet.KanComplex (X.obj M)) →
      (∀ M, IsWeakEquivalence (toUnit (X.obj M))) → ∀ a b : X.Obj, IsEquivalentObj X a b
  | n, X, kX, hc, a, b => by
    have := kX (op (zeroIndex n))
    exact isEquivalentObj_of_nonempty_edge X
      (nonempty_edge_of_π₀_mk_eq _ (π₀_mk_eq_of_isWeakEquivalence_toUnit (hc _) a b))

/-- The arrows with ends in the source of the identity of a weakly contractible diagram with Kan
levels have weakly contractible levels. -/
theorem isWeakEquivalence_toUnit_relHom_id {U : NUpleSimplicialSpace.{u} (n + 1)} (e : U.Obj)
    (kU : ∀ M, SSet.KanComplex (U.obj M)) (cU : ∀ M, IsWeakEquivalence (toUnit (U.obj M)))
    (K : (Fin n → SimplexCategory)ᵒᵖ) :
    IsWeakEquivalence (toUnit ((relHom (𝟙 U)).obj K)) :=
  (isWeakEquivalence_toUnit_iff
    (isWeakEquivalence_homSpaceToRelHom_app (𝟙 U) e e kU kU cU K)).1
    (isWeakEquivalence_toUnit_homSpace_obj kU e e K.unop (cU _) (cU _))

/-- A diagram with Kan levels and a levelwise weak equivalence to a fold Segal space is a fold
Segal space. -/
theorem isNFoldSegal_of_levelwise {n : ℕ} {X Y : NUpleSimplicialSpace.{u} n} (ε : Y ⟶ X)
    (kY : ∀ M, SSet.KanComplex (Y.obj M)) (hw : ∀ M, IsWeakEquivalence (ε.app M))
    (hX : IsNFoldSegal X) : IsNFoldSegal Y := by
  refine ⟨fun i K => ⟨fun m => kY _, fun a b => ?_⟩, fun i k l => ?_⟩
  · have h := (hX.1 i K).2 a b
    exact (isHomotopyPullback_iff_of_isWeakEquivalence (hw _) (hw _) (hw _) (hw _)
      (ε.naturality _) (ε.naturality _) (ε.naturality _) (ε.naturality _)
      (map_subinterval_comp_map_const (Y.slice i K) a b)
      h.w).2 h
  · have e := ε.naturality ((freezeFunctor i k).map (toZero l)).op
    exact IsWeakEquivalence.of_comp_right (hw _) (e ▸ (hw _).comp (hX.2 i k l))

end HigherFusion.CellSeparation
