/-
Symmetric monoidal categories whose morphisms are equivalence classes of cells.
-/
import Canon.Lemmas.FurtherTheorems.SymmetricCentre.ProductSystem

/-!
# Categories of equivalence classes with composites and products given by relations

* `FurtherTheorems.CellSystem K`: cells between the objects of `K`, with an equivalence relation and
  with composites that are unique up to equivalence.
* `FurtherTheorems.CellSystem.category`: the category of equivalence classes of cells.
* `FurtherTheorems.CellSystem.Products`: products of cells, unique up to equivalence, for presentations
  of the products of their sources and targets.
* `FurtherTheorems.CellSystem.Products.productSystem`: the products of equivalence classes, and so a
  symmetric monoidal structure.
-/

namespace FurtherTheorems

open CategoryTheory

universe w w' v v' u u'

/-- Cells between the objects of `K`, with composites that are unique up to equivalence. -/
structure CellSystem (K : Type u) where
  /-- The cells from `X` to `Y`. -/
  Cell (X Y : K) : Type v
  /-- Equivalence of cells. -/
  setoid (X Y : K) : Setoid (Cell X Y)
  /-- The identity cell. -/
  id (X : K) : Cell X X
  /-- The cell `P` is a composite of `M` and `N`. -/
  IsComp {X Y Z : K} (M : Cell X Y) (N : Cell Y Z) (P : Cell X Z) : Prop
  exists_isComp {X Y Z : K} (M : Cell X Y) (N : Cell Y Z) : ∃ P, IsComp M N P
  isComp_unique {X Y Z : K} {M M' : Cell X Y} {N N' : Cell Y Z} {P P' : Cell X Z}
    (hM : (setoid X Y).r M M') (hN : (setoid Y Z).r N N') (h : IsComp M N P)
    (h' : IsComp M' N' P') : (setoid X Z).r P P'
  isComp_id_left {X Y : K} (M : Cell X Y) : IsComp (id X) M M
  isComp_id_right {X Y : K} (M : Cell X Y) : IsComp M (id Y) M
  isComp_assoc {X Y Z W : K} {M : Cell X Y} {N : Cell Y Z} {L : Cell Z W} {MN : Cell X Z}
    {NL : Cell Y W} {P : Cell X W} (h₁ : IsComp M N MN) (h₂ : IsComp N L NL)
    (h₃ : IsComp MN L P) : IsComp M NL P

namespace CellSystem

variable {K : Type u} (C : CellSystem.{v} K)

/-- The equivalence classes of cells from `X` to `Y`. -/
def Hom (X Y : K) : Type v := Quotient (C.setoid X Y)

/-- The class of a cell. -/
def ofCell {X Y : K} (M : C.Cell X Y) : C.Hom X Y := Quotient.mk _ M

variable {C} in
theorem ofCell_eq_ofCell_iff {X Y : K} {M N : C.Cell X Y} : C.ofCell M = C.ofCell N ↔ (C.setoid X Y).r M N :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

variable {C} in
theorem exists_ofCell {X Y : K} (f : C.Hom X Y) : ∃ M, C.ofCell M = f := Quotient.exists_rep f

/-- The composite of two classes. -/
noncomputable def comp {X Y Z : K} (f : C.Hom X Y) (g : C.Hom Y Z) : C.Hom X Z :=
  Quotient.map₂ (fun M N => (C.exists_isComp M N).choose)
    (fun _ _ hM _ _ hN => C.isComp_unique hM hN (C.exists_isComp _ _).choose_spec
      (C.exists_isComp _ _).choose_spec) f g

variable {C} in
theorem comp_ofCell {X Y Z : K} {M : C.Cell X Y} {N : C.Cell Y Z} {P : C.Cell X Z}
    (h : C.IsComp M N P) : C.comp (C.ofCell M) (C.ofCell N) = C.ofCell P :=
  ofCell_eq_ofCell_iff.mpr (C.isComp_unique ((C.setoid X Y).refl M) ((C.setoid Y Z).refl N)
    (C.exists_isComp M N).choose_spec h)

/-- The category of equivalence classes of cells. -/
@[instance_reducible]
noncomputable def category : Category.{v} K where
  Hom := C.Hom
  id X := C.ofCell (C.id X)
  comp := C.comp
  id_comp f := by
    obtain ⟨M, rfl⟩ := exists_ofCell f
    exact comp_ofCell (C.isComp_id_left M)
  comp_id f := by
    obtain ⟨M, rfl⟩ := exists_ofCell f
    exact comp_ofCell (C.isComp_id_right M)
  assoc f g h := by
    obtain ⟨M, rfl⟩ := exists_ofCell f
    obtain ⟨N, rfl⟩ := exists_ofCell g
    obtain ⟨L, rfl⟩ := exists_ofCell h
    obtain ⟨MN, h₁⟩ := C.exists_isComp M N
    obtain ⟨NL, h₂⟩ := C.exists_isComp N L
    obtain ⟨P, h₃⟩ := C.exists_isComp MN L
    rw [comp_ofCell h₁, comp_ofCell h₂, comp_ofCell h₃, comp_ofCell (C.isComp_assoc h₁ h₂ h₃)]

/-- Products of the cells of a system. For presentations of `E` as a product of `X` and `Y` and of
`E'` as a product of `X'` and `Y'`, a cell `P` from `E` to `E'` can be a product of a cell `M` from
`X` to `X'` and a cell `N` from `Y` to `Y'`; it is unique up to equivalence. -/
structure Products (C : CellSystem.{v} K) where
  /-- The presentations of `E` as a product of `X` and `Y`. -/
  Pres (X Y E : K) : Type w
  /-- The cell `P` is a product of `M` and `N`. -/
  IsProd {X Y E X' Y' E' : K} (S : Pres X Y E) (T : Pres X' Y' E') (M : C.Cell X X')
    (N : C.Cell Y Y') (P : C.Cell E E') : Prop
  exists_isProd {X Y E X' Y' E' : K} (S : Pres X Y E) (T : Pres X' Y' E') (M : C.Cell X X')
    (N : C.Cell Y Y') : ∃ P, IsProd S T M N P
  isProd_unique {X Y E X' Y' E' : K} {S : Pres X Y E} {T : Pres X' Y' E'} {M M' : C.Cell X X'}
    {N N' : C.Cell Y Y'} {P P' : C.Cell E E'} (hM : (C.setoid X X').r M M')
    (hN : (C.setoid Y Y').r N N') (h : IsProd S T M N P) (h' : IsProd S T M' N' P') :
      (C.setoid E E').r P P'
  isProd_id {X Y E : K} (S : Pres X Y E) : IsProd S S (C.id X) (C.id Y) (C.id E)
  isProd_comp {X Y E X' Y' E' X'' Y'' E'' : K} {S : Pres X Y E} {T : Pres X' Y' E'}
    {U : Pres X'' Y'' E''} {M : C.Cell X X'} {N : C.Cell Y Y'} {P : C.Cell E E'}
    {M' : C.Cell X' X''} {N' : C.Cell Y' Y''} {P' : C.Cell E' E''} {MM' : C.Cell X X''}
    {NN' : C.Cell Y Y''} {PP' : C.Cell E E''} (h : IsProd S T M N P) (h' : IsProd T U M' N' P')
    (hM : C.IsComp M M' MM') (hN : C.IsComp N N' NN') (hP : C.IsComp P P' PP') :
      IsProd S U MM' NN' PP'
  /-- The presentation with the two factors exchanged. -/
  swap {X Y E : K} (S : Pres X Y E) : Pres Y X E
  isProd_swap {X Y E X' Y' E' : K} {S : Pres X Y E} {T : Pres X' Y' E'} {M : C.Cell X X'}
    {N : C.Cell Y Y'} {P : C.Cell E E'} (h : IsProd S T M N P) :
      IsProd (swap S) (swap T) N M P
  isProd_swap_swap {X Y E : K} (S : Pres X Y E) :
    IsProd S (swap (swap S)) (C.id X) (C.id Y) (C.id E)
  /-- The presentations of an object as `X × (Y × Z)` and as `(X × Y) × Z` agree. -/
  IsAssociated {X Y Z F G E : K} (S : Pres X Y F) (T : Pres Y Z G) (U : Pres X G E)
    (V : Pres F Z E) : Prop
  exists_isAssociated {X Y Z F G E : K} (S : Pres X Y F) (T : Pres Y Z G) (V : Pres F Z E) :
    ∃ U : Pres X G E, IsAssociated S T U V
  isProd_assoc {X Y Z F G E X' Y' Z' F' G' E' : K} {S : Pres X Y F} {T : Pres Y Z G}
    {U : Pres X G E} {V : Pres F Z E} {S' : Pres X' Y' F'} {T' : Pres Y' Z' G'}
    {U' : Pres X' G' E'} {V' : Pres F' Z' E'} (h : IsAssociated S T U V)
    (h' : IsAssociated S' T' U' V') {L : C.Cell X X'} {M : C.Cell Y Y'} {N : C.Cell Z Z'}
    {LM : C.Cell F F'} {MN : C.Cell G G'} {P : C.Cell E E'} (h₁ : IsProd S S' L M LM)
    (h₂ : IsProd T T' M N MN) (h₃ : IsProd V V' LM N P) : IsProd U U' L MN P
  /-- Of the five ways to present an object as a product of four, if four consecutive ones agree
  with their neighbours, then so do the first and the last. -/
  isAssociated_of_pentagon {A B C D AB BC CD ABC BCD W : K} {ab : Pres A B AB} {bc : Pres B C BC}
    {cd : Pres C D CD} {a_bc : Pres A BC ABC} {ab_c : Pres AB C ABC} {b_cd : Pres B CD BCD}
    {bc_d : Pres BC D BCD} {a_bcd : Pres A BCD W} {abc_d : Pres ABC D W} {ab_cd : Pres AB CD W}
    (h₁ : IsAssociated ab bc a_bc ab_c) (h₂ : IsAssociated a_bc bc_d a_bcd abc_d)
    (h₃ : IsAssociated bc cd b_cd bc_d) (h₄ : IsAssociated ab_c cd ab_cd abc_d) :
      IsAssociated ab b_cd a_bcd ab_cd
  /-- Presentations that agree after exchanges of factors. -/
  isAssociated_of_hexagon {X Y Z XY YZ XZ W : K} {xy : Pres X Y XY} {yz : Pres Y Z YZ}
    {xz : Pres X Z XZ} {x_yz : Pres X YZ W} {xy_z : Pres XY Z W} {y_xz : Pres Y XZ W}
    (h₁ : IsAssociated xy yz x_yz xy_z) (h₂ : IsAssociated (swap xy) xz y_xz xy_z) :
      IsAssociated yz (swap xz) y_xz (swap x_yz)
  /-- The unit object. -/
  unit : K
  /-- The presentation of `X` as a product of the unit object and `X` is the canonical one. -/
  IsUnital {X : K} (S : Pres unit X X) : Prop
  exists_isUnital (X : K) : ∃ S : Pres unit X X, IsUnital S
  isProd_unital {X Y : K} {S : Pres unit X X} {T : Pres unit Y Y} (hS : IsUnital S)
    (hT : IsUnital T) (M : C.Cell X Y) : IsProd S T (C.id unit) M M
  isAssociated_unital {X Y E : K} {S : Pres unit X X} {T : Pres unit Y Y} (hS : IsUnital S)
    (hT : IsUnital T) (U : Pres X Y E) : IsAssociated (swap S) T U U
  exists_pres (X Y : K) : ∃ E : K, Nonempty (Pres X Y E)

namespace Products

variable {C} (P : Products.{w} C)

/-- The product of two classes. -/
noncomputable def map {X Y E X' Y' E' : K} (S : P.Pres X Y E) (T : P.Pres X' Y' E')
    (f : C.Hom X X') (g : C.Hom Y Y') : C.Hom E E' :=
  Quotient.map₂ (fun M N => (P.exists_isProd S T M N).choose)
    (fun _ _ hM _ _ hN => P.isProd_unique hM hN (P.exists_isProd _ _ _ _).choose_spec
      (P.exists_isProd _ _ _ _).choose_spec) f g

variable {P} in
theorem map_ofCell {X Y E X' Y' E' : K} {S : P.Pres X Y E} {T : P.Pres X' Y' E'}
    {M : C.Cell X X'} {N : C.Cell Y Y'} {L : C.Cell E E'} (h : P.IsProd S T M N L) :
      P.map S T (C.ofCell M) (C.ofCell N) = C.ofCell L :=
  ofCell_eq_ofCell_iff.mpr (P.isProd_unique ((C.setoid X X').refl M) ((C.setoid Y Y').refl N)
    (P.exists_isProd S T M N).choose_spec h)

/-- The products of the category of equivalence classes. -/
noncomputable def productSystem :
    letI := C.category
    ProductSystem.{w} K :=
  letI := C.category
  { Pres := P.Pres
    map := P.map
    map_id := fun S => map_ofCell (P.isProd_id S)
    map_comp := fun S T U f g f' g' => by
      obtain ⟨M, rfl⟩ := exists_ofCell f
      obtain ⟨N, rfl⟩ := exists_ofCell g
      obtain ⟨M', rfl⟩ := exists_ofCell f'
      obtain ⟨N', rfl⟩ := exists_ofCell g'
      obtain ⟨L, hL⟩ := P.exists_isProd S T M N
      obtain ⟨L', hL'⟩ := P.exists_isProd T U M' N'
      obtain ⟨MM', hM⟩ := C.exists_isComp M M'
      obtain ⟨NN', hN⟩ := C.exists_isComp N N'
      obtain ⟨LL', hLL'⟩ := C.exists_isComp L L'
      change C.comp (P.map _ _ _ _) (P.map _ _ _ _) = P.map _ _ (C.comp _ _) (C.comp _ _)
      rw [map_ofCell hL, map_ofCell hL', comp_ofCell hLL', comp_ofCell hM, comp_ofCell hN,
        map_ofCell (P.isProd_comp hL hL' hM hN hLL')]
    swap := P.swap
    map_swap := fun S T f g => by
      obtain ⟨M, rfl⟩ := exists_ofCell f
      obtain ⟨N, rfl⟩ := exists_ofCell g
      obtain ⟨L, hL⟩ := P.exists_isProd S T M N
      rw [map_ofCell hL, map_ofCell (P.isProd_swap hL)]
    map_swap_swap := fun S => map_ofCell (P.isProd_swap_swap S)
    IsAssociated := P.IsAssociated
    exists_isAssociated := P.exists_isAssociated
    map_map := fun {_ _ _ _ _ _ _ _ _ _ _ _ S T U V S' T' U' V'} h h' f g k => by
      obtain ⟨L, rfl⟩ := exists_ofCell f
      obtain ⟨M, rfl⟩ := exists_ofCell g
      obtain ⟨N, rfl⟩ := exists_ofCell k
      obtain ⟨LM, h₁⟩ := P.exists_isProd S S' L M
      obtain ⟨MN, h₂⟩ := P.exists_isProd T T' M N
      obtain ⟨Q, h₃⟩ := P.exists_isProd V V' LM N
      rw [map_ofCell h₁, map_ofCell h₂, map_ofCell h₃, map_ofCell (P.isProd_assoc h h' h₁ h₂ h₃)]
    isAssociated_of_pentagon := P.isAssociated_of_pentagon
    isAssociated_of_hexagon := P.isAssociated_of_hexagon
    unit := P.unit
    IsUnital := P.IsUnital
    exists_isUnital := P.exists_isUnital
    map_unital := fun {_ _ _ _} hS hT f => by
      obtain ⟨M, rfl⟩ := exists_ofCell f
      exact map_ofCell (P.isProd_unital hS hT M)
    isAssociated_unital := P.isAssociated_unital
    obj := fun X Y => (P.exists_pres X Y).choose
    pres := fun X Y => (P.exists_pres X Y).choose_spec.some }

end Products

section Map

variable {L : Type u'} (D : CellSystem.{v'} L)

/-- A map of objects and cells that preserves equivalences, identities and composites. -/
structure Map where
  /-- The image of an object. -/
  obj (X : K) : L
  /-- The image of a cell. -/
  cell {X Y : K} (M : C.Cell X Y) : D.Cell (obj X) (obj Y)
  cell_equiv {X Y : K} {M N : C.Cell X Y} (h : (C.setoid X Y).r M N) :
    (D.setoid (obj X) (obj Y)).r (cell M) (cell N)
  cell_id (X : K) : (D.setoid (obj X) (obj X)).r (cell (C.id X)) (D.id (obj X))
  isComp_cell {X Y Z : K} {M : C.Cell X Y} {N : C.Cell Y Z} {P : C.Cell X Z}
    (h : C.IsComp M N P) : D.IsComp (cell M) (cell N) (cell P)

variable {C D}

/-- The functor between the categories of equivalence classes. -/
@[reducible]
noncomputable def Map.functor (F : Map C D) :
    letI := C.category
    letI := D.category
    K ⥤ L :=
  letI := C.category
  letI := D.category
  { obj := F.obj
    map := Quotient.map F.cell fun _ _ h => F.cell_equiv h
    map_id := fun X => ofCell_eq_ofCell_iff.mpr (F.cell_id X)
    map_comp := fun f g => by
      obtain ⟨M, rfl⟩ := exists_ofCell f
      obtain ⟨N, rfl⟩ := exists_ofCell g
      obtain ⟨P, h⟩ := C.exists_isComp M N
      have h₁ := comp_ofCell h
      have h₂ := comp_ofCell (F.isComp_cell h)
      exact (congrArg (Quotient.map F.cell fun _ _ h => F.cell_equiv h) h₁).trans h₂.symm }

/-- A map of cells that preserves presentations of products, products of cells and the unit
object. -/
structure ProductsMap (F : Map C D) (P : Products.{w} C) (Q : Products.{w'} D) where
  /-- The image of a presentation. -/
  pres {X Y E : K} (S : P.Pres X Y E) : Q.Pres (F.obj X) (F.obj Y) (F.obj E)
  isProd_cell {X Y E X' Y' E' : K} {S : P.Pres X Y E} {T : P.Pres X' Y' E'} {M : C.Cell X X'}
    {N : C.Cell Y Y'} {L : C.Cell E E'} (h : P.IsProd S T M N L) :
      Q.IsProd (pres S) (pres T) (F.cell M) (F.cell N) (F.cell L)
  isProd_swap {X Y E : K} (S : P.Pres X Y E) :
    Q.IsProd (pres (P.swap S)) (Q.swap (pres S)) (D.id (F.obj Y)) (D.id (F.obj X)) (D.id (F.obj E))
  isAssociated {X Y Z F₁ G E : K} {S : P.Pres X Y F₁} {T : P.Pres Y Z G} {U : P.Pres X G E}
    {V : P.Pres F₁ Z E} (h : P.IsAssociated S T U V) :
      Q.IsAssociated (pres S) (pres T) (pres U) (pres V)
  /-- A cell from the unit object to the image of the unit object. -/
  unitCell : D.Cell Q.unit (F.obj P.unit)
  /-- An inverse of this cell. -/
  unitInv : D.Cell (F.obj P.unit) Q.unit
  unitCell_unitInv : D.IsComp unitCell unitInv (D.id Q.unit)
  unitInv_unitCell : D.IsComp unitInv unitCell (D.id (F.obj P.unit))
  isProd_unital {X : K} {S : P.Pres P.unit X X} (hS : P.IsUnital S)
    {T : Q.Pres Q.unit (F.obj X) (F.obj X)} (hT : Q.IsUnital T) :
      Q.IsProd T (pres S) unitCell (D.id (F.obj X)) (D.id (F.obj X))

/-- A map of cells that preserves products gives a functor that preserves products. -/
noncomputable def ProductsMap.hom {F : Map C D} {P : Products.{w} C} {Q : Products.{w'} D}
    (H : ProductsMap F P Q) :
    letI := C.category
    letI := D.category
    ProductSystem.Hom P.productSystem Q.productSystem F.functor :=
  letI := C.category
  letI := D.category
  { pres := H.pres
    map_map := fun S T f g => by
      obtain ⟨M, rfl⟩ := exists_ofCell f
      obtain ⟨N, rfl⟩ := exists_ofCell g
      obtain ⟨L, h⟩ := P.exists_isProd S T M N
      have h₁ := Products.map_ofCell h
      have h₂ := Products.map_ofCell (H.isProd_cell h)
      exact (congrArg (Quotient.map F.cell fun _ _ h => F.cell_equiv h) h₁).trans h₂.symm
    comparison_swap := fun S => Products.map_ofCell (H.isProd_swap S)
    isAssociated := H.isAssociated
    unitIso :=
      { hom := D.ofCell H.unitCell
        inv := D.ofCell H.unitInv
        hom_inv_id := comp_ofCell H.unitCell_unitInv
        inv_hom_id := comp_ofCell H.unitInv_unitCell }
    map_unital := fun hS _ hT => Products.map_ofCell (H.isProd_unital hS hT) }

end Map

end CellSystem

end FurtherTheorems
