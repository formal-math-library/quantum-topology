/-
Coherent data on families of planes, as maps of simplicial sets.
-/
import Canon.Bridge.Proofs.FactorizationHomology.BraidedAlgebra.PlanesPseudo
import Canon.Bridge.Proofs.FactorizationHomology.Extension.ValuesData
import Canon.Bridge.Proofs.FactorizationHomology.Families.PseudoTriangles
import Canon.Bridge.Proofs.FactorizationHomology.Families.Singles
import Canon.Bridge.Proofs.FactorizationHomology.Reading.DiskFunctor
import Canon.Bridge.Proofs.FactorizationHomology.Reading.Indices
import Canon.Lemmas.InfinityCat.OperadicNerveMapCells

/-!
# Coherent data on families of planes, as maps of simplicial sets

The proofs describe a disk algebra with the presentable linear category `A` as value at the plane by
coherent data on the families of planes (`FactorizationHomology.Bridge.PlanesPseudo`).  Officially a
disk algebra is a map of simplicial sets from the disks to the presentable linear categories.  This
file passes between coherent data and maps on the part of the disks spanned by families of planes.

## Main results

* `Presents V F`: the map `F` sends a 2-simplex of families of planes to the 2-simplex that the
  values of the coherent data `V` give.
* `ofData`, `presents_ofData`: every map has coherent data.
* `planesMap`, `presents_planesMap`: coherent data that are strict at identities have a map.
-/

universe w

open CategoryTheory Simplicial Opposite InfinityCat FactorizationHomology
  FactorizationHomology.Bridge PrTensor PrTensor.PrOp.Fam

noncomputable section

namespace Published2.Links.FactorizationHomology

variable {k : Type w} [CommRing k] {A : Pr.{w, w, w + 1} k}

/-- The family of surfaces consists of planes. -/
abbrev IsPlanes (X : SurfFam.{w}) : Prop := X = Disk2Op.planes.{w + 1} X.1

/-- A family of planes. -/
abbrev planesObj (n : ℕ) : {X : SurfFam.{w} // (fullPart IsPlanes.{w}).mem X} :=
  ⟨Disk2Op.planes n, rfl⟩

/-- The data of a map with equal families at the vertices. -/
def castData {K : SSet.{w + 2}} (D : CellMap k K) (Φ : K _⦋0⦌ → PrOp.Fam.{w} k) (h : D.obj = Φ) :
    CellMap k K where
  obj := Φ
  map e := by subst h; exact D.map e
  cell c := by subst h; exact D.cell c
  map_id a := by subst h; exact D.map_id a
  cell_idComp e := by subst h; exact D.cell_idComp e
  cell_compId e := by subst h; exact D.cell_compId e
  cocycle := by subst h; exact D.cocycle

theorem toHom_castData {K : SSet.{w + 2}} (D : CellMap k K) (Φ : K _⦋0⦌ → PrOp.Fam.{w} k)
    (h : D.obj = Φ) : (castData D Φ h).toHom = D.toHom := by
  subst h
  rfl

/-- The data of a map whose families are the powers of `A`. -/
abbrev powersData (D : CellMap k (familyPart IsPlanes.{w} : SSet.{w + 2}))
    (hobj : D.obj = fun v => planesPower A (OperadicNerve.family v.1).1) :
    CellMap k (familyPart IsPlanes.{w} : SSet.{w + 2}) :=
  castData D _ hobj

/-- The coherent data of a map that sends the family of `n` planes to the family of `n` copies of
`A`. -/
def ofData (D : CellMap k (familyPart IsPlanes.{w} : SSet.{w + 2}))
    (hobj : D.obj = fun v => planesPower A (OperadicNerve.family v.1).1)
    (hD : D.toHom ≫ PrOp.proj k = (familyPart IsPlanes.{w}).ι ≫ OperadicNerve.proj _ _) :
    PlanesPseudo A where
  val m n := readMap (powersData D hobj) (planesObj m) (planesObj n)
  index_val {m n} f := funext fun i => by
    have h := index_readHom (D := powersData D hobj) (X := planesObj m) (Y := planesObj n)
      ((congrArg (· ≫ PrOp.proj k) (toHom_castData D _ hobj)).trans hD) f i
    exact Option.map_id'.symm.trans h
  comp {l m n} f g h e := readComp (powersData D hobj) (X := planesObj l) (Y := planesObj m)
    (Z := planesObj n) f g h e
  unit n := eqToHom (readHom_id (powersData D hobj) (X := planesObj n))
  comp_left {l m n f f'} α g {h h'} e e' x :=
    (congrArg (cellApp · x) (readComp_natural_left (powersData D hobj) (X := planesObj l)
      (Y := planesObj m) (Z := planesObj n) α g e e')).trans
      (congrArg (_ ≫ ·) (cellApp_whiskerRight _ _ x))
  comp_right {l m n} f {g g'} β {h h'} e e' x :=
    (congrArg (cellApp · x) (readComp_natural_right (powersData D hobj) (X := planesObj l)
      (Y := planesObj m) (Z := planesObj n) f β e e')).trans
      (congrArg (_ ≫ ·) (cellApp_whiskerLeft _ _ x))
  assoc {l m n p} f g h fg gh d h₁ h₂ h₃ h₄ x :=
    readComp_assoc (powersData D hobj) (X := planesObj l) (Y := planesObj m) (Z := planesObj n)
      (T := planesObj p) f g h fg gh d h₁ h₂ h₃ h₄ x
  unit_comp {m n} g x := by
    refine (congrArg₂ (· ≫ ·) ((congrArg (cellApp · x) (readComp_id_left (powersData D hobj)
      (X := planesObj m) (Y := planesObj n) g)).trans (cellApp_eqToHom _ x))
        ((congrArg (Hom.functor _).map (cellApp_eqToHom _ x)).trans (eqToHom_map _ _))).trans ?_
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)
  comp_unit {m n} f x := by
    refine (congrArg₂ (· ≫ ·) ((congrArg (cellApp · x) (readComp_id_right (powersData D hobj)
      (X := planesObj m) (Y := planesObj n) f)).trans (cellApp_eqToHom _ x))
        (cellApp_eqToHom (readHom_id (powersData D hobj) (X := planesObj n))
          ((Hom.functor (readHom (powersData D hobj) (X := planesObj m) (Y := planesObj n)
            f)).obj x))).trans ?_
    exact (eqToHom_trans _ _).trans (eqToHom_refl _ _)

/-- The map `F` from the families of planes to the presentable categories has the values of the
coherent data `V`: for embeddings `f` and `g` of planes and an isotopy `γ` to their composite, it
sends the 2-simplex of `f`, `g` and `γ` to the 2-simplex of the functors `V f` and `V g` and of the
isomorphism that `V` gives for `γ`, followed by the comparison of `V` for the composite. -/
def Presents (V : PlanesPseudo A) (F : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k) :
    Prop :=
  ∀ (l m n : ℕ) (f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m)
    (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (h : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n) (γ : Path h (f ≫ g)),
    F.app (op ⦋2⦌) (partTriangle (P := fullPart IsPlanes.{w}) (X := planesObj l)
      (Y := planesObj m) (Z := planesObj n) f g γ).simplex =
      PrOp.triangle ((V.val l m).obj ⟨f⟩) ((V.val m n).obj ⟨g⟩)
        ((V.val l n).map (X := ⟨h⟩) (Y := ⟨f ≫ g⟩) (Path.Homotopic.Quotient.mk γ) ≫
          V.comp f g (f ≫ g) rfl)

theorem presents_ofData (D : CellMap k (familyPart IsPlanes.{w} : SSet.{w + 2}))
    (hobj : D.obj = fun v => planesPower A (OperadicNerve.family v.1).1)
    (hD : D.toHom ≫ PrOp.proj k = (familyPart IsPlanes.{w}).ι ≫ OperadicNerve.proj _ _) :
    Presents (ofData D hobj hD) D.toHom := fun l m n f g _ γ => by
  rw [← toHom_castData D _ hobj, CellMap.toHom_app_triangle]
  exact congrArg (PrOp.triangle _ _) (readCell_eq (powersData D hobj) (X := planesObj l)
    (Y := planesObj m) (Z := planesObj n) rfl γ γ (Path.Homotopic.refl _))

/-- The families whose members are planes. -/
abbrev PlaneFam : Type (w + 2) :=
  FamIn (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
    (· = Surface.plane.{w + 1} false)

/-- Morphisms of families whose members are planes, as morphisms of families of planes. -/
def toPlanes (X Y : PlaneFam.{w}) :
    C(X.1 ⟶ Y.1, Disk2Op.planes.{w + 1} X.1.1 ⟶ Disk2Op.planes.{w + 1} Y.1.1) := by
  obtain ⟨⟨m, P⟩, hP⟩ := X
  obtain ⟨⟨n, Q⟩, hQ⟩ := Y
  obtain rfl : P = fun _ => Surface.plane false := funext hP
  obtain rfl : Q = fun _ => Surface.plane false := funext hQ
  exact ContinuousMap.id _

theorem planeFam_induction {motive : PlaneFam.{w} → Prop}
    (h : ∀ n, motive ⟨Disk2Op.planes.{w + 1} n, fun _ => rfl⟩) (X : PlaneFam.{w}) : motive X := by
  obtain ⟨⟨n, P⟩, hP⟩ := X
  obtain rfl : P = fun _ => Surface.plane false := funext hP
  exact h n

theorem toPlanes_comp {X Y Z : PlaneFam.{w}} (f : X.1 ⟶ Y.1) (g : Y.1 ⟶ Z.1) :
    toPlanes X Y f ≫ toPlanes Y Z g = toPlanes X Z (f ≫ g) := by
  induction X using planeFam_induction with | _ l =>
  induction Y using planeFam_induction with | _ m =>
  induction Z using planeFam_induction with | _ n =>
  rfl

theorem comp_congr (V : PlanesPseudo A) {l m n : ℕ}
    {f : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} m}
    {g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n}
    {h h' : Disk2Op.planes.{w + 1} l ⟶ Disk2Op.planes.{w + 1} n} (e : f ≫ g = h) (e' : h = h') :
    V.comp f g h e = eqToHom (by rw [e']) ≫ V.comp f g h' (e.trans e') := by
  subst e'
  exact (Category.id_comp _).symm

theorem eq_eqToHom_of_comp {C : Type*} [Category* C] {a b : C} {f : a ⟶ b} {g : b ⟶ a} {h : b = a}
    (hg : g = eqToHom h) (hfg : f ≫ g = 𝟙 a) : f = eqToHom h.symm := by
  subst h hg
  exact (Category.comp_id f).symm.trans hfg

variable (V : PlanesPseudo A) (hV : ∀ n, ∃ h, V.unit n = eqToHom h)

include hV in
theorem comp_id_left_eq {m n : ℕ} (g : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (e : (V.val m n).obj ⟨g⟩ = (V.val m m).obj ⟨𝟙 _⟩ ≫ (V.val m n).obj ⟨g⟩) :
    V.comp (𝟙 _) g g (Category.id_comp g) = eqToHom e := by
  obtain ⟨h, hu⟩ := hV m
  refine cell_ext fun x => Eq.trans ?_ (cellApp_eqToHom e x).symm
  exact eq_eqToHom_of_comp ((congrArg (fun c => (Hom.functor _).map (cellApp c x)) hu).trans
    ((congrArg (Hom.functor _).map (cellApp_eqToHom h x)).trans (eqToHom_map _ _)))
      (V.unit_comp g x)

include hV in
theorem comp_id_right_eq {m n : ℕ} (f : Disk2Op.planes.{w + 1} m ⟶ Disk2Op.planes.{w + 1} n)
    (e : (V.val m n).obj ⟨f⟩ = (V.val m n).obj ⟨f⟩ ≫ (V.val n n).obj ⟨𝟙 _⟩) :
    V.comp f (𝟙 _) f (Category.comp_id f) = eqToHom e := by
  obtain ⟨h, hu⟩ := hV n
  refine cell_ext fun x => Eq.trans ?_ (cellApp_eqToHom e x).symm
  exact eq_eqToHom_of_comp ((congrArg (cellApp · _) hu).trans (cellApp_eqToHom h _))
    (V.comp_unit f x)

/-- Coherent data that are strict at identities, on families whose members are planes. -/
def toFamPseudo :
    FamPseudo k (Surface.forget.{w + 1} false) (Surface.continuous_comp.{w + 1} false)
      (· = Surface.plane.{w + 1} false) where
  value _ _ := A
  val X Y := FundamentalGroupoid.map (toPlanes X Y) ⋙ V.val _ _
  index_val {X Y} f := by
    induction X using planeFam_induction with | _ m =>
    induction Y using planeFam_induction with | _ n =>
    exact V.index_val f
  val_id X := by
    induction X using planeFam_induction with | _ m =>
    exact (hV m).choose
  comp {X Y Z} f g := V.comp (toPlanes X Y f) (toPlanes Y Z g) (toPlanes X Z (f ≫ g))
    (toPlanes_comp f g)
  comp_natural {X Y Z f f' g g'} α β x := by
    induction X using planeFam_induction with | _ l =>
    induction Y using planeFam_induction with | _ m =>
    induction Z using planeFam_induction with | _ n =>
    induction α using Quotient.ind with | _ γ =>
    induction β using Quotient.ind with | _ δ =>
    have hc := congrArg (fun q => cellApp ((V.val l n).map (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g'⟩) q) x)
      ((homClassComp_mk (hC := continuousComp_surfaceFam) γ δ).trans
        (Path.Homotopic.Quotient.mk_trans _ _))
    refine (congrArg (· ≫ _) (hc.trans ((congrArg (fun q => cellApp q x)
      ((V.val l n).map_comp (X := ⟨f ≫ g⟩) (Y := ⟨f' ≫ g⟩) (Z := ⟨f' ≫ g'⟩) _ _)).trans
        (cellApp_comp _ _ x)))).trans ?_
    exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (V.comp_right f' δ rfl rfl x)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (V.comp_left γ g rfl rfl x)).trans
        (Category.assoc _ _ _))))
  comp_assoc {X Y Z T} f g h x := by
    induction X using planeFam_induction with | _ l =>
    induction Y using planeFam_induction with | _ m =>
    induction Z using planeFam_induction with | _ n =>
    induction T using planeFam_induction with | _ p =>
    refine (V.assoc f g h (f ≫ g) (g ≫ h) ((f ≫ g) ≫ h) rfl rfl rfl (Category.assoc _ _ _).symm
      x).trans ?_
    refine (congrArg (· ≫ _) ((congrArg (cellApp · x) (comp_congr V _ (Category.assoc f g h))).trans
      ((cellApp_comp _ _ x).trans (congrArg (· ≫ _) (cellApp_eqToHom _ x))))).trans ?_
    exact Category.assoc _ _ _
  comp_id_left {X Y} g := by
    induction X using planeFam_induction with | _ m =>
    induction Y using planeFam_induction with | _ n =>
    refine (comp_congr V _ (Category.id_comp g)).trans ((congrArg (_ ≫ ·)
      (comp_id_left_eq V hV g ?_)).trans (eqToHom_trans _ _))
    rw [(hV m).choose, Category.id_comp]
  comp_id_right {X Y} f := by
    induction X using planeFam_induction with | _ m =>
    induction Y using planeFam_induction with | _ n =>
    refine (comp_congr V _ (Category.comp_id f)).trans ((congrArg (_ ≫ ·)
      (comp_id_right_eq V hV f ?_)).trans (eqToHom_trans _ _))
    rw [(hV n).choose, Category.comp_id]

theorem eq_plane_of_isPlanes {X : SurfFam.{w}} (h : IsPlanes X) (l : Fin X.1) :
    X.2 l = Surface.plane false := by
  obtain ⟨n, P⟩ := X
  exact congrFun (eq_of_heq (Sigma.mk.inj h).2) l

theorem members_planes (v : (familyPart IsPlanes.{w} : SSet.{w + 2}) _⦋0⦌)
    (l : Fin (OperadicNerve.family ((familyPart IsPlanes.{w}).ι.app _ v)).1) :
    (OperadicNerve.family ((familyPart IsPlanes.{w}).ι.app _ v)).2 l = Surface.plane false :=
  eq_plane_of_isPlanes ((vertex_mem_fullSubcomplex_iff _).1 v.2) l

/-- The map of coherent data that are strict at identities. -/
def planesMap : (familyPart IsPlanes.{w} : SSet.{w + 2}) ⟶ PrOp.{w} k :=
  (toFamPseudo V hV).toMap (familyPart IsPlanes.{w}).ι members_planes

theorem presents_planesMap : Presents V (planesMap V hV) := fun l m n f g _ γ =>
  (toFamPseudo V hV).toMap_app_triangle _ _ _ (X := ⟨Disk2Op.planes l, fun _ => rfl⟩)
    (Y := ⟨Disk2Op.planes m, fun _ => rfl⟩) (Z := ⟨Disk2Op.planes n, fun _ => rfl⟩) f g γ
    (OperadicNerve.triangle_congr rfl rfl fun _ => rfl)

/-- Maps to presentable categories with the same values on 2-simplices are equal. -/
theorem eq_of_app_two {K : SSet.{w + 2}} {F F' : K ⟶ PrOp.{w} k}
    (h : ∀ σ : K _⦋2⦌, F.app (op ⦋2⦌) σ = F'.app (op ⦋2⦌) σ) : F = F' := by
  rw [← CellMap.toHom_ofHom F, ← CellMap.toHom_ofHom F']
  refine congrArg CellMap.toHom (CellMap.ext_of_tri fun t => (tri_ofHom F t).trans
    (Eq.trans ?_ (tri_ofHom F' t).symm))
  unfold imageTri imageData
  rw [h]

end Published2.Links.FactorizationHomology

end
