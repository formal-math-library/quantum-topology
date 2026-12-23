import Canon.Lemmas.Links3.Proofs.HigherCat.MappingSpace
import Canon.Lemmas.Links3.Proofs.HigherCategory.StrictLooping

/-!
# Loops as iterated mapping spaces

The `k`-fold loops at an object of a multi-simplicial space, which a proof of the library defines by
their faces, are the official mapping space from the object to itself, taken `k` times at the
successive identities. The maps of loops and of mapping spaces that a map of spaces induces
correspond.

## Main definitions and results

* `Published3.Links.MappingLoops.mappingLoops`: the mapping spaces taken `k` times.
* `Published3.Links.MappingLoops.loopsIso`: they are the loops.
* `Published3.Links.MappingLoops.loopsMapTo_comp_loopsIso`: the induced maps agree.
* `Published3.Links.MappingLoops.loopsMapTo_one`: for `k = 1` they are the official maps of mapping
  spaces.
-/

universe u

open CategoryTheory Opposite HigherCat HigherCat.Bridge HigherCat.NUpleSimplicialSpace
open Canon.MultiSimplicialSpace (Hom identity mapHom loops loopsMapTo)

namespace Published3.Links.MappingLoops

open SegalSpace StrictLooping

/-! ### Strict loopings and maps -/

/-- The maps of strict loopings respect composition. -/
theorem strictLoopingMap_comp : ∀ (k : ℕ) {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + k)}
    (F : X ⟶ Y) (G : Y ⟶ Z) {x : X.Obj} {y : Y.Obj} {z : Z.Obj} (hF : objMap F x = y)
    (hG : objMap G y = z) (hFG : objMap (F ≫ G) x = z),
    strictLoopingMap k (F ≫ G) hFG = strictLoopingMap k F hF ≫ strictLoopingMap k G hG
  | 0, _, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | k + 1, _, _, _, _, F, G, _, _, _, hF, hG, _ =>
    strictLoopingMap_comp k (mapHomOfEq F hF) (mapHomOfEq G hG) _ _ _

/-- The identity induces the identity of the strict loopings. -/
theorem strictLoopingMap_id : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k)) (x : X.Obj)
    (h : objMap (𝟙 X) x = x), strictLoopingMap k (𝟙 X) h = 𝟙 _
  | 0, _, _, _, _ => rfl
  | k + 1, _, X, x, _ => strictLoopingMap_id k (Hom (X := X) x x) (identity (X := X) x) _

/-- Maps of strict loopings induced by equal maps are equal. -/
theorem strictLoopingMap_congr (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}
    {F G : X ⟶ Y} (e : F = G) {x : X.Obj} {y : Y.Obj} (hF : objMap F x = y)
    (hG : objMap G x = y) : strictLoopingMap k F hF = strictLoopingMap k G hG := by
  subst e
  rfl

/-- An isomorphism of spaces induces an isomorphism of the strict loopings. -/
theorem isIso_strictLoopingMap (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}
    (e : X ≅ Y) {x : X.Obj} {y : Y.Obj} (h : objMap e.hom x = y) :
    IsIso (strictLoopingMap k e.hom h) := by
  have h' : objMap e.inv y = x := by
    rw [← h]
    exact congrArg (fun F => objMap F x) e.hom_inv_id
  refine ⟨strictLoopingMap k e.inv h', ?_, ?_⟩
  · have h1 : objMap (e.hom ≫ e.inv) x = x := congrArg (fun F => objMap F x) e.hom_inv_id
    exact (strictLoopingMap_comp k _ _ h h' h1).symm.trans
      ((strictLoopingMap_congr k e.hom_inv_id h1 rfl).trans (strictLoopingMap_id k X x _))
  · have h1 : objMap (e.inv ≫ e.hom) y = y := congrArg (fun F => objMap F y) e.inv_hom_id
    exact (strictLoopingMap_comp k _ _ h' h h1).symm.trans
      ((strictLoopingMap_congr k e.inv_hom_id h1 rfl).trans (strictLoopingMap_id k Y y _))

/-! ### Iterated mapping spaces -/

/-- The official mapping space from an object to itself, taken `k` times at the successive
identities. -/
def mappingLoops : (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → X.Obj →
    NUpleSimplicialSpace.{u} n
  | 0, _, X, _ => X
  | k + 1, _, X, c => mappingLoops k (mappingSpace X c c) (mappingSpace.id X c)

/-- A map that carries `c` to `c'` carries `c` and `c` to `c'` and `c'`. -/
theorem objMap_pair {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} {F : X ⟶ Y} {c : X.Obj}
    {c' : Y.Obj} (h : objMap F c = c') (i : Fin 2) : objMap F (![c, c] i) = ![c', c'] i := by
  fin_cases i <;> exact h

/-- The maps of endomorphisms are the official maps of mapping spaces. -/
theorem mapHomOfEq_comp_homIso {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y)
    {c : X.Obj} {c' : Y.Obj} (h : objMap F c = c') :
    mapHomOfEq F h ≫ (MappingSpace.homIso c' c').hom =
      (MappingSpace.homIso c c).hom ≫ chainSpace.map F (objMap_pair h) := by
  subst h
  exact MappingSpace.mapHom_comp_homIso F c c

/-- The maps of mapping spaces carry identities to identities. -/
theorem objMap_map_id {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 1)} (F : X ⟶ Y)
    {c : X.Obj} {c' : Y.Obj} (h : objMap F c = c') :
    objMap (chainSpace.map F (objMap_pair h)) (mappingSpace.id X c) = mappingSpace.id Y c' := by
  rw [← MappingSpace.objMap_homIso_identity, ← MappingSpace.objMap_homIso_identity,
    ← objMap_mapHomOfEq F h]
  exact (congrArg (fun G => objMap G (identity (X := X) c)) (mapHomOfEq_comp_homIso F h)).symm

/-- The map of iterated mapping spaces induced by a map that carries `c` to `c'`. -/
def mappingLoopsMap : (k : ℕ) → {n : ℕ} → {X Y : NUpleSimplicialSpace.{u} (n + k)} →
    (F : X ⟶ Y) → {c : X.Obj} → {c' : Y.Obj} → objMap F c = c' →
      (mappingLoops k X c ⟶ mappingLoops k Y c')
  | 0, _, _, _, F, _, _, _ => F
  | k + 1, _, _, _, F, _, _, h => mappingLoopsMap k (chainSpace.map F (objMap_pair h))
      (objMap_map_id F h)

/-- The strict endomorphisms taken `k` times as iterated mapping spaces. -/
def toMappingLoops : (k : ℕ) → {n : ℕ} → (X : NUpleSimplicialSpace.{u} (n + k)) → (c : X.Obj) →
    (strictLooping k X c ⟶ mappingLoops k X c)
  | 0, _, X, _ => 𝟙 X
  | k + 1, _, X, c => strictLoopingMap k (MappingSpace.homIso c c).hom
      (MappingSpace.objMap_homIso_identity c) ≫
        toMappingLoops k (mappingSpace X c c) (mappingSpace.id X c)

/-- The strict endomorphisms taken `k` times are the iterated mapping spaces. -/
theorem isIso_toMappingLoops : ∀ (k : ℕ) {n : ℕ} (X : NUpleSimplicialSpace.{u} (n + k))
    (c : X.Obj), IsIso (toMappingLoops k X c)
  | 0, _, X, _ => inferInstanceAs (IsIso (𝟙 X))
  | k + 1, _, X, c => IsIso.comp_isIso'
    (isIso_strictLoopingMap k (MappingSpace.homIso c c) (MappingSpace.objMap_homIso_identity c))
    (isIso_toMappingLoops k (mappingSpace X c c) (mappingSpace.id X c))

/-- The maps of strict loopings and of iterated mapping spaces correspond. -/
theorem toMappingLoops_naturality : ∀ (k : ℕ) {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + k)}
    (F : X ⟶ Y) {c : X.Obj} {c' : Y.Obj} (h : objMap F c = c'),
    strictLoopingMap k F h ≫ toMappingLoops k Y c' = toMappingLoops k X c ≫ mappingLoopsMap k F h
  | 0, _, _, _, F, _, _, _ => (Category.comp_id F).trans (Category.id_comp F).symm
  | k + 1, _, X, Y, F, c, c', h => by
    have ih := toMappingLoops_naturality k (chainSpace.map F (objMap_pair h)) (objMap_map_id F h)
    have h1 : objMap (mapHomOfEq F h ≫ (MappingSpace.homIso c' c').hom) (identity (X := X) c) =
        mappingSpace.id Y c' :=
      (congrArg (objMap (MappingSpace.homIso c' c').hom) (objMap_mapHomOfEq F h)).trans
        (MappingSpace.objMap_homIso_identity c')
    have h2 := strictLoopingMap_comp k (mapHomOfEq F h) (MappingSpace.homIso c' c').hom
      (objMap_mapHomOfEq F h) (MappingSpace.objMap_homIso_identity c') h1
    have h3 := strictLoopingMap_comp k (MappingSpace.homIso c c).hom
      (chainSpace.map F (objMap_pair h)) (MappingSpace.objMap_homIso_identity c)
      (objMap_map_id F h) (mapHomOfEq_comp_homIso F h ▸ h1)
    have h4 := strictLoopingMap_congr k (mapHomOfEq_comp_homIso F h) h1
      (mapHomOfEq_comp_homIso F h ▸ h1)
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (h2.symm.trans
      (h4.trans h3))).trans ?_)
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ih).trans (Category.assoc _ _ _).symm)

/-! ### Loops -/

section Loops

variable {k n : ℕ} {X X' : Canon.MultiSimplicialSpace.{u} (k + n)}

/-- **The loops.** The `k`-fold loops at an object are the official mapping space from the object to
itself, taken `k` times at the successive identities. -/
noncomputable def loopsIso (c : X.Object) : loops X c ≅ mappingLoops k (renamed X) c :=
  have := isIso_toLoops X c
  have := isIso_toMappingLoops k (renamed X) c
  (asIso (toLoops X c)).symm ≪≫ asIso (toMappingLoops k (renamed X) c)

/-- **The induced maps.** The map of loops induced by a map of spaces is the map of iterated mapping
spaces. -/
theorem loopsMapTo_comp_loopsIso (F : X ⟶ X') {c : X.Object} {c' : X'.Object}
    (h : objMap F c = c') :
    loopsMapTo F h ≫ (loopsIso c').hom =
      (loopsIso c).hom ≫ mappingLoopsMap k ((castIndex (Nat.add_comm k n)).map F) h := by
  have := isIso_toLoops X c
  have := isIso_toLoops X' c'
  have w : loopsMapTo F h ≫ inv (toLoops X' c') =
      inv (toLoops X c) ≫ strictLoopingMap k ((castIndex (Nat.add_comm k n)).map F) h := by
    rw [IsIso.comp_inv_eq, Category.assoc, toLoops_naturality F h, IsIso.inv_hom_id_assoc]
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) w).trans ?_)
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toMappingLoops_naturality k _ h)).trans
    (Category.assoc _ _ _).symm)

end Loops

/-- **One-fold loops.** The map of loops induced by a map of spaces is the official map of mapping
spaces. -/
theorem loopsMapTo_one {n : ℕ} {X X' : Canon.MultiSimplicialSpace.{u} (1 + n)} (F : X ⟶ X')
    {c : X.Object} {c' : X'.Object} (h : objMap F c = c') :
    loopsMapTo F h ≫ (loopsIso c').hom =
      (loopsIso c).hom ≫ chainSpace.map ((castIndex (Nat.add_comm 1 n)).map F) (objMap_pair h) :=
  loopsMapTo_comp_loopsIso F h

end Published3.Links.MappingLoops
