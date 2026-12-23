import Canon.Lemmas.HigherCat.NerveEquivalence
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridAdjoints
import Canon.Lemmas.HigherFusion.Ribbon.Delooping.GridSegal
import Canon.Lemmas.HigherFusion.Ribbon.Examples.ParityGrids
import Canon.Lemmas.HigherFusion.Ribbon.Examples.RotationLifts

/-!
# The ribbon category of lines with a parity

A value on a cell is a labelling of its boxes by parities together with a family of rotations
over its parameters, the frame in which it is read.  A picture pulls the labelling back by its
fluxes and turns the frame; the sign of a morphism changes by the parity times the sign of the
lifts of the frames to unit quaternions.  The comparison with the grids of lines forgets the
frames, with coherence given by the signs of restriction.  As the lift changes sign around the
full turn, the full turn is the sign of the parity.

## Main definitions

* `HigherFusion.ParityExample.values`: the groupoids of values, as a diagram on pictures.
* `HigherFusion.ParityExample.chainValue σ`: the comparison along a chain of operators.
* `HigherFusion.ParityExample.ribbon`: the ribbon category.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherBord HigherCat
  CartesianMonoidalCategory
open HigherFusion.RotationLift HigherFusion.ParityGrid

noncomputable section

namespace HigherFusion.ParityExample

/-- The index of the gaps of a cell. -/
abbrev gapIndex (J : Cell) : Fin 2 → SimplexCategory := fun i => ⦋J.len i.castSucc⦌

/-- A labelling scaled by a sign. -/
def scale {m : Fin 2 → SimplexCategory} (w : ZMod 2) (β : LoopExample.labels (ZMod 2) m) :
    LoopExample.labels (ZMod 2) m :=
  w.val • β

/-- Scaling is additive in the sign. -/
theorem scale_add {m : Fin 2 → SimplexCategory} (w w' : ZMod 2)
    (β : LoopExample.labels (ZMod 2) m) : scale (w + w') β = scale w β + scale w' β := by
  refine Subtype.ext (funext fun p => funext fun q => ?_)
  change (w + w').val • β.1 p q = w.val • β.1 p q + w'.val • β.1 p q
  generalize β.1 p q = x
  revert w w' x
  decide

/-- Scaling by zero. -/
theorem scale_zero {m : Fin 2 → SimplexCategory} (β : LoopExample.labels (ZMod 2) m) :
    scale 0 β = 0 :=
  zero_smul ℕ β

/-- Scaling by the same sign twice is zero. -/
theorem scale_self {m : Fin 2 → SimplexCategory} (w : ZMod 2)
    (β : LoopExample.labels (ZMod 2) m) : scale (w + w) β = 0 := by
  rw [CharTwo.add_self_eq_zero, scale_zero]

/-- Signs along two composable morphisms between equally labelled values add up. -/
theorem scale_comp {m : Fin 2 → SimplexCategory} (l l' : LoopExample.labels (ZMod 2) m)
    {β β' : LoopExample.labels (ZMod 2) m} (h : β = β') (a b c : ZMod 2) :
    l + l' + scale (a + c) β = (l + scale (a + b) β) + (l' + scale (b + c) β') := by
  subst h
  rw [add_add_add_comm, ← scale_add]
  congr 2
  revert a b c
  decide

/-- The fluxes of a picture, as a homomorphism of labellings. -/
def flux {J K : PictureCell} (f : J ⟶ K) :
    LoopExample.labels (ZMod 2) (gapIndex K.cell) →+
      LoopExample.labels (ZMod 2) (gapIndex J.cell) :=
  AddMonoidHom.mk' (fun β => Multiplicative.toAdd
      (((LoopExample.boxes (ZMod 2)).map (Picture.forget.map f).op).hom (Multiplicative.ofAdd β)))
    fun β γ => map_mul ((LoopExample.boxes (ZMod 2)).map (Picture.forget.map f).op).hom
      (Multiplicative.ofAdd β) (Multiplicative.ofAdd γ)

/-- On operators the fluxes are the pullback. -/
theorem flux_toPicture {J K : BoxCell} (e : J ⟶ K)
    (β : LoopExample.labels (ZMod 2) (gapIndex K.cell)) :
    flux (BoxCell.toPicture.map e) β = pullLabel ((initFunctor 2).map (BoxCell.toIndex.map e)) β :=
  Subtype.ext (funext fun P => funext fun Q =>
    GroupExample.sum_flux_tube_smul e ⟨β.1, β.2⟩ P Q)

/-- A value on a cell: a labelling of its boxes and a frame in which it is read. -/
structure Value (J : PictureCell) where
  /-- The labelling. -/
  base : Labelled (gapIndex J.cell)
  /-- The frame. -/
  frame : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)

/-- The values on a cell, with the morphisms of their labellings. -/
instance category (J : PictureCell) : SmallCategory (Value J) where
  Hom x y := x.base ⟶ y.base
  id x := 𝟙 x.base
  comp f g := f ≫ g
  id_comp {x y} f := Category.id_comp (X := x.base) (Y := y.base) f
  comp_id {x y} f := Category.comp_id (X := x.base) (Y := y.base) f
  assoc {x y z w} f g h :=
    Category.assoc (W := x.base) (X := y.base) (Y := z.base) (Z := w.base) f g h

/-- The labellings of the values. -/
def forgetFrame (J : PictureCell) : Value J ⥤ Labelled (gapIndex J.cell) where
  obj x := x.base
  map f := f

/-- It is an equivalence. -/
theorem isEquivalence_forgetFrame (J : PictureCell) : (forgetFrame J).IsEquivalence where
  faithful := ⟨fun h => h⟩
  full := ⟨fun f => ⟨f, rfl⟩⟩
  essSurj := ⟨fun b => ⟨⟨b, 1⟩, ⟨Iso.refl _⟩⟩⟩

/-- They form a groupoid. -/
instance isGroupoid (J : PictureCell) : IsGroupoid (Value J) :=
  ⟨fun {x y} f => by
    have := IsGroupoid.all_isIso (C := Labelled (gapIndex J.cell)) (X := x.base) (Y := y.base) f
    obtain ⟨g, h₁, h₂⟩ := this.out
    exact ⟨⟨g, h₁, h₂⟩⟩⟩

/-- Values with equal labellings and frames have the same morphisms. -/
theorem hom_heq {J : PictureCell} {x y x' y' : Value J} (hx : x = x') (hy : y = y')
    {f : x ⟶ y} {g : x' ⟶ y'} (h : f.1 = g.1) : HEq f g := by
  subst hx hy
  exact heq_of_eq (Subtype.ext h)

/-- The sign of a value turned by a picture. -/
abbrev turnSign {J K : PictureCell} (f : J ⟶ K) (x : Value K) : ZMod 2 :=
  turn (Picture.tube f).param (Picture.rot f) x.frame

/-- A picture pulls the labelling back and turns the frame. -/
def restrict {J K : PictureCell} (f : J ⟶ K) : Value K ⥤ Value J where
  obj x := ⟨⟨flux f x.base.label⟩, carry (Picture.tube f).param x.frame * Picture.rot f⟩
  map {x y} l := ⟨flux f l.1 + scale (turnSign f x + turnSign f y) (flux f x.base.label),
    congrArg (flux f) l.2⟩
  map_id x := Subtype.ext (by
    change flux f 0 + scale _ _ = 0
    rw [map_zero, zero_add, scale_self])
  map_comp {x y z} l l' := Subtype.ext ((congrArg (· + scale _ _) (map_add (flux f) l.1 l'.1)).trans
    (scale_comp _ _ (congrArg (flux f) l.2) (turnSign f x) (turnSign f y) (turnSign f z)))

/-- Restricting along the identity does nothing. -/
theorem restrict_id (J : PictureCell) : restrict (𝟙 J) = 𝟭 (Value J) := by
  have hf : ∀ β, flux (𝟙 J) β = β := fun β => by
    refine Subtype.ext ?_
    exact congrArg (fun g => (Multiplicative.toAdd (g (Multiplicative.ofAdd β))).1)
      (congrArg MonCat.Hom.hom ((LoopExample.boxes (ZMod 2)).map_id (op J.cell)))
  have hobj : ∀ x : Value J, (restrict (𝟙 J)).obj x = x := fun x => by
    change (⟨⟨flux (𝟙 J) x.base.label⟩, carry (OrderHom.id : Fin _ →o Fin _) x.frame * 1⟩ :
      Value J) = x
    have hc : carry (OrderHom.id : Fin _ →o Fin _) x.frame = x.frame :=
      ContinuousMap.ext fun s => congrArg x.frame (ExtSimplex.map_id s)
    rw [hf, hc, mul_one]
  refine CategoryTheory.Functor.hext hobj fun x y l => hom_heq (hobj x) (hobj y) ?_
  obtain ⟨c, hc⟩ := exists_turn_one (m := J.cell.dim) (n := J.cell.dim) id
  have hs : ∀ h : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3),
      turn id (1 : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)) h = c := fun h => by
    have e := shift_comp id id h
    have hid : carry id h = h := ContinuousMap.ext fun s => congrArg h (ExtSimplex.map_id s)
    rw [hid] at e
    rw [hc, left_eq_add.1 e, zero_add]
  change flux (𝟙 J) l.1 + scale (turn id 1 x.frame + turn id 1 y.frame) _ = l.1
  rw [hs, hs, scale_self, add_zero, hf]

/-- Restricting along a composite is restricting twice. -/
theorem restrict_comp {J K N : PictureCell} (f : J ⟶ K) (g : K ⟶ N) :
    restrict (f ≫ g) = restrict g ⋙ restrict f := by
  have hf : ∀ β, flux (f ≫ g) β = flux f (flux g β) := fun β => by
    refine Subtype.ext ?_
    exact congrArg (fun h => (Multiplicative.toAdd (h (Multiplicative.ofAdd β))).1)
      (congrArg MonCat.Hom.hom ((LoopExample.boxes (ZMod 2)).map_comp
        (Picture.forget.map g).op (Picture.forget.map f).op))
  have hframe : ∀ h : C(ExtSimplex N.cell.dim, Matrix.rotationGroup 3),
      carry (Picture.tube (f ≫ g)).param h * Picture.rot (f ≫ g) =
        carry (Picture.tube f).param (carry (Picture.tube g).param h * Picture.rot g) *
          Picture.rot f := fun h => ContinuousMap.ext fun s => by
    change h (ExtSimplex.map (((Picture.tube g).param : _ → _) ∘ (Picture.tube f).param) s) *
        ((Picture.rot g) (ExtSimplex.map (Picture.tube f).param s) * Picture.rot f s) =
      h (ExtSimplex.map (Picture.tube g).param (ExtSimplex.map (Picture.tube f).param s)) *
        Picture.rot g (ExtSimplex.map (Picture.tube f).param s) * Picture.rot f s
    rw [ExtSimplex.map_comp, mul_assoc]
  have hobj : ∀ x : Value N, (restrict (f ≫ g)).obj x = (restrict g ⋙ restrict f).obj x :=
    fun x => by
      change (⟨⟨_⟩, _⟩ : Value J) = ⟨⟨_⟩, _⟩
      rw [hf, hframe]
      rfl
  refine CategoryTheory.Functor.hext hobj fun x y l => hom_heq (hobj x) (hobj y) ?_
  obtain ⟨c, hc⟩ := exists_turn_comp ((Picture.tube g).param : _ → _) (Picture.tube f).param
    (Picture.rot g) (Picture.rot f)
  change flux (f ≫ g) l.1 + scale (turnSign (f ≫ g) x + turnSign (f ≫ g) y) _ =
    flux f (flux g l.1 + scale (turnSign g x + turnSign g y) (flux g x.base.label)) +
      scale (turnSign f ((restrict g).obj x) + turnSign f ((restrict g).obj y))
        (flux f (flux g x.base.label))
  have ht : ∀ z : Value N, turnSign (f ≫ g) z =
      turnSign g z + turnSign f ((restrict g).obj z) + c := fun z => hc z.frame
  simp only [scale, map_add, map_nsmul, hf]
  rw [← scale, ← scale, ← scale, add_assoc, ← scale_add, ht, ht]
  congr 2
  generalize turnSign g x = a
  generalize turnSign g y = b
  generalize turnSign f ((restrict g).obj x) = a'
  generalize turnSign f ((restrict g).obj y) = b'
  clear hc ht
  revert a b a' b' c
  decide

/-- The groupoids of values, on pictures. -/
def values : PictureCellᵒᵖ ⥤ Cat.{0, 0} where
  obj J := Cat.of (Value J.unop)
  map f := (restrict f.unop).toCatHom
  map_id J := Cat.Hom.ext (restrict_id J.unop)
  map_comp f g := Cat.Hom.ext (restrict_comp g.unop f.unop)

/-! ### The comparison -/

variable {n : ℕ} (σ : ComposableArrows BoxCellᵒᵖ n)

/-- The operator from a cell of a chain to the first. -/
abbrev toFirst (i : Fin (n + 1)) : (σ.obj i).unop ⟶ σ.left.unop :=
  (σ.map (homOfLE (Fin.zero_le i))).unop

/-- The sign of a value along a chain. -/
abbrev chainSign (i : Fin (n + 1)) (x : Value (BoxCell.toPicture.obj σ.left.unop)) : ZMod 2 :=
  shift ((toFirst σ i).1.1 : _ → _) x.frame

/-- The labellings of a value along a chain. -/
def chainValue : Value (BoxCell.toPicture.obj σ.left.unop) × Fin (n + 1) ⥤
    Labelled ((initFunctor 2).obj (BoxCell.toIndex.obj σ.right.unop)) where
  obj p := (pull ((initFunctor 2).map (BoxCell.toIndex.map (σ.hom).unop))).obj p.1.base
  map {p q} f := ⟨pullLabel ((initFunctor 2).map (BoxCell.toIndex.map (σ.hom).unop)) f.1.1 +
      scale (chainSign σ p.2 p.1 + chainSign σ q.2 q.1)
        (pullLabel ((initFunctor 2).map (BoxCell.toIndex.map (σ.hom).unop)) p.1.base.label),
    congrArg (pullLabel _) f.1.2⟩
  map_id p := Subtype.ext (by
    change pullLabel _ 0 + scale _ _ = 0
    rw [map_zero, zero_add, scale_self])
  map_comp {p q r} f g := Subtype.ext
    ((congrArg (· + scale _ _) (map_add (pullLabel _) f.1.1 g.1.1)).trans
      (scale_comp _ _ (congrArg (pullLabel _) f.1.2) (chainSign σ p.2 p.1) (chainSign σ q.2 q.1)
        (chainSign σ r.2 r.1)))

/-- Scaled labellings pushed along three homomorphisms. -/
theorem push_scale {m₀ m₁ m₂ m₃ : Fin 2 → SimplexCategory}
    (F : LoopExample.labels (ZMod 2) m₀ →+ LoopExample.labels (ZMod 2) m₁)
    (G : LoopExample.labels (ZMod 2) m₁ →+ LoopExample.labels (ZMod 2) m₂)
    (H : LoopExample.labels (ZMod 2) m₂ →+ LoopExample.labels (ZMod 2) m₃)
    {K : LoopExample.labels (ZMod 2) m₀ →+ LoopExample.labels (ZMod 2) m₃}
    (hK : ∀ β, H (G (F β)) = K β) (l β : LoopExample.labels (ZMod 2) m₀) (w w' : ZMod 2) :
    H (G (F l + scale w (F β)) + scale w' (G (F β))) = K l + scale (w + w') (K β) := by
  simp only [scale, map_add, map_nsmul, hK]
  rw [← scale, ← scale, ← scale, add_assoc, ← scale_add]

/-- Restriction along an operator followed by a restriction is that along the composite, up to a
constant. -/
theorem exists_turn_operator {J' J : BoxCell} (e : J' ⟶ J) :
    ∃ c : ZMod 2, ∀ {K : BoxCell} (e' : K ⟶ J')
      (h : C(ExtSimplex J.cell.dim, Matrix.rotationGroup 3)),
      turn (e.1.1 : _ → _) 1 h + shift (e'.1.1 : _ → _) (carry (e.1.1 : _ → _) h * 1) =
        shift ((e' ≫ e).1.1 : _ → _) h + c := by
  obtain ⟨c, hc⟩ := exists_turn_one (n := J.cell.dim) (e.1.1 : _ → _)
  refine ⟨c, fun e' h => ?_⟩
  rw [mul_one, hc, add_right_comm]
  exact congrArg (· + c) (shift_comp (e.1.1 : _ → _) (e'.1.1 : _ → _) h).symm

/-- The morphisms of labellings with equal ends and equal signs. -/
theorem labelled_heq {m : Fin 2 → SimplexCategory} {x y x' y' : Labelled m} (hx : x = x')
    (hy : y = y') {f : x ⟶ y} {g : x' ⟶ y'} (h : f.1 = g.1) : HEq f g := by
  subst hx hy
  exact heq_of_eq (Subtype.ext h)

variable {σ}

/-- Along a restricted chain the labellings are the restricted ones. -/
theorem chainValue_restrict {k : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) :
    (restrict (BoxCell.toPicture.map (toFirst σ (θ.toOrderHom 0)))).prod (𝟭 (Fin (k + 1))) ⋙
        chainValue ((nerve BoxCellᵒᵖ).map θ.op σ) ⋙
          pull ((initFunctor 2).map (BoxCell.toIndex.map
            (σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))).unop)) =
      (𝟭 _).prod θ.toOrderHom.monotone.functor ⋙ chainValue σ := by
  let τ : ComposableArrows BoxCellᵒᵖ k := (nerve BoxCellᵒᵖ).map θ.op σ
  let e := toFirst σ (θ.toOrderHom 0)
  let w := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
  let P {J K : BoxCell} (u : J ⟶ K) := pullLabel ((initFunctor 2).map (BoxCell.toIndex.map u))
  have hhom : w.unop ≫ τ.hom.unop ≫ e = σ.hom.unop := congrArg Quiver.Hom.unop
    ((congrArg (· ≫ w) (σ.map_comp (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
      (homOfLE (θ.toOrderHom.monotone (Fin.zero_le (Fin.last k))))).symm).trans
      ((σ.map_comp _ _).symm.trans (congrArg σ.map (Subsingleton.elim _ _))))
  have hP : ∀ β, P w.unop (P τ.hom.unop (flux (BoxCell.toPicture.map e) β)) = P σ.hom.unop β :=
    fun β => (congrArg (fun z => P w.unop (P τ.hom.unop z)) (flux_toPicture e β)).trans
      (show _ = P σ.hom.unop β by rw [← hhom]; rfl)
  have hfirst : ∀ i, toFirst σ (θ.toOrderHom i) = toFirst τ i ≫ e := fun i =>
    congrArg Quiver.Hom.unop ((congrArg σ.map (Subsingleton.elim _ _)).trans
      (σ.map_comp (homOfLE (Fin.zero_le (θ.toOrderHom 0)))
        (homOfLE (θ.toOrderHom.monotone (Fin.zero_le i)))))
  obtain ⟨c, hc⟩ := exists_turn_operator e
  let S (x : Value (BoxCell.toPicture.obj σ.left.unop)) (i : Fin (k + 1)) : ZMod 2 :=
    turnSign (BoxCell.toPicture.map e) x +
      chainSign τ i ((restrict (BoxCell.toPicture.map e)).obj x)
  have hS : ∀ x i, S x i = chainSign σ (θ.toOrderHom i) x + c := fun x i =>
    (hc (toFirst τ i) x.frame).trans (congrArg (· + c)
      (congrArg (fun u : (σ.obj (θ.toOrderHom i)).unop ⟶
      σ.left.unop => shift (u.1.1 : _ → _) x.frame) (hfirst i).symm))
  refine CategoryTheory.Functor.hext (fun p => Labelled.ext (hP p.1.base.label)) fun p q f =>
    labelled_heq (Labelled.ext (hP p.1.base.label)) (Labelled.ext (hP q.1.base.label)) ?_
  refine (push_scale (flux (BoxCell.toPicture.map e)) (P τ.hom.unop) (P w.unop) hP f.1.1
    p.1.base.label (turnSign (BoxCell.toPicture.map e) p.1 + turnSign (BoxCell.toPicture.map e) q.1)
    (chainSign τ p.2 ((restrict (BoxCell.toPicture.map e)).obj p.1) +
      chainSign τ q.2 ((restrict (BoxCell.toPicture.map e)).obj q.1))).trans
    (congrArg (fun v => P σ.hom.unop f.1.1 + scale v (P σ.hom.unop p.1.base.label)) ?_)
  refine (show _ = S p.1 p.2 + S q.1 q.2 by simp only [S]; abel).trans ?_
  rw [hS, hS, add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]
  rfl

variable (σ) in
/-- The value of the comparison on a chain. -/
def compareValue : Value (BoxCell.toPicture.obj σ.left.unop) × Fin (n + 1) ⥤
    ((gridDiagram ParityLine).obj (op (BoxCell.toIndex.obj σ.right.unop)) : Cat) :=
  chainValue σ ⋙ toGrids (op (BoxCell.toIndex.obj σ.right.unop))

/-- A functor on squares as a map into a nerve. -/
def nerveSquare {X C : Type} [SmallCategory X] [SmallCategory C] {n : ℕ}
    (Φ : X × Fin (n + 1) ⥤ C) : nerve X ⊗ (Δ[n] ⊗ (Δ[0] : SSet.{0})) ⟶ nerve C where
  app _ := ↾fun p =>
    Functor.prod' p.1 (SSet.stdSimplex.objEquiv p.2.1).toOrderHom.monotone.functor ⋙ Φ
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => rfl

/-- Functors on squares that agree along an operator give maps into nerves that agree. -/
theorem nerveSquare_restrict {X X' C C' : Type} [SmallCategory X] [SmallCategory X']
    [SmallCategory C] [SmallCategory C'] {k n : ℕ} (θ : ⦋k⦌ ⟶ ⦋n⦌) (F : X ⥤ X') (W : C' ⥤ C)
    {Φ' : X' × Fin (k + 1) ⥤ C'} {Φ : X × Fin (n + 1) ⥤ C}
    (h : F.prod (𝟭 (Fin (k + 1))) ⋙ Φ' ⋙ W = (𝟭 X).prod θ.toOrderHom.monotone.functor ⋙ Φ) :
    nerveMap F ▷ (Δ[k] ⊗ (Δ[0] : SSet.{0})) ≫ nerveSquare Φ' ≫ nerveMap W =
      nerve X ◁ (SSet.stdSimplex.map θ ▷ Δ[0]) ≫ nerveSquare Φ := by
  refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
  exact congrArg (fun G => Functor.prod' p.1
    (SSet.stdSimplex.objEquiv p.2.1).toOrderHom.monotone.functor ⋙ G) h

/-- A commuting square composed with a restriction. -/
theorem comp_square {A A' A'' B B' C C' : Type} [Category A] [Category A'] [Category A'']
    [Category B] [Category B'] [Category C] [Category C'] {F : A ⥤ A'} {Φ' : A' ⥤ B'}
    {P : B' ⥤ B} {T' : B' ⥤ C'} {T : B ⥤ C} {W : C' ⥤ C} {Θ : A ⥤ A''} {Φ : A'' ⥤ B}
    (h₁ : P ⋙ T = T' ⋙ W) (h₂ : F ⋙ Φ' ⋙ P = Θ ⋙ Φ) :
    F ⋙ (Φ' ⋙ T') ⋙ W = Θ ⋙ Φ ⋙ T := by
  rw [← Functor.assoc Θ, ← h₂, Functor.assoc, ← h₁]
  rfl

variable (σ) in
/-- The map of the comparison on a chain. -/
def compareMap : (BoxCell.toPicture.op ⋙ values ⋙ nerveFunctor).obj σ.left ⊗
    (Δ[n] ⊗ (Δ[0] : SSet.{0})) ⟶ (BoxCell.toIndex.op ⋙ gridDelooping ParityLine).obj σ.right :=
  nerveSquare (compareValue σ)

/-- The maps on chains form a coherent family. -/
theorem isCoherent_compareMap :
    CoherentFamily.IsCoherent (F := BoxCell.toPicture.op ⋙ values ⋙ nerveFunctor)
      (G := BoxCell.toIndex.op ⋙ gridDelooping ParityLine) (K := (Δ[0] : SSet.{0}))
      fun _ σ => compareMap σ := by
  intro k n θ σ
  let w := σ.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last k))))
  have h : (restrict (BoxCell.toPicture.map (toFirst σ (θ.toOrderHom 0)))).prod
        (𝟭 (Fin (k + 1))) ⋙ compareValue ((nerve BoxCellᵒᵖ).map θ.op σ) ⋙
          ((gridDiagram ParityLine).map (BoxCell.toIndex.op.map w)).toFunctor =
      (𝟭 _).prod θ.toOrderHom.monotone.functor ⋙ compareValue σ := by
    exact comp_square (toGrids_naturality (BoxCell.toIndex.op.map w))
      (chainValue_restrict (σ := σ) θ)
  exact nerveSquare_restrict θ _ _ h

/-- **The ribbon category of lines with a parity.** -/
def ribbon : RotatedPictureExtension where
  Y := gridDelooping ParityLine
  isPresentation := ⟨(isKMonoidal_gridDelooping ParityLine).1.1,
    (isKMonoidal_gridDelooping ParityLine).2 1 rfl,
    exists_isKMonoidal_gridDelooping ParityLine⟩
  G := values ⋙ nerveFunctor
  kanComplex J :=
    letI : Groupoid (Value J.unop) := Groupoid.ofIsGroupoid
    kanComplex_nerve_of_groupoid (Value J.unop)
  comparison := ⟨fun _ σ => compareMap σ, isCoherent_compareMap⟩
  isWeakEquivalence_comparison J := by
    let U := forgetFrame (BoxCell.toPicture.obj J.unop) ⋙
      toGrids (op (BoxCell.toIndex.obj J.unop))
    have hU : Functor.prod' (𝟭 (Value (BoxCell.toPicture.obj J.unop)))
        ((Functor.const _).obj (0 : Fin 1)) ⋙ compareValue (ComposableArrows.mk₀ J) = U := by
      refine congrArg (· ⋙ toGrids (op (BoxCell.toIndex.obj J.unop)))
        (?_ : Functor.prod' (𝟭 (Value (BoxCell.toPicture.obj J.unop)))
          ((Functor.const _).obj (0 : Fin 1)) ⋙ chainValue (ComposableArrows.mk₀ J) =
            forgetFrame (BoxCell.toPicture.obj J.unop))
      refine CategoryTheory.Functor.hext (fun x => rfl) fun x y f => heq_of_eq (Subtype.ext ?_)
      have hs : ∀ z : Value (BoxCell.toPicture.obj J.unop),
          chainSign (ComposableArrows.mk₀ J) 0 z = 0 := fun z => by
        have e := shift_comp id id z.frame
        rw [show carry id z.frame = z.frame from
          ContinuousMap.ext fun s => congrArg z.frame (ExtSimplex.map_id s)] at e
        exact left_eq_add.1 e
      have hl : ∀ (m : Fin 2 → SimplexCategory) (l β : LoopExample.labels (ZMod 2) m)
          (u v : ZMod 2),
          u = 0 → v = 0 → l + scale (u + v) β = l := by
        rintro m l β _ _ rfl rfl
        rw [add_zero, scale_zero, add_zero]
      exact hl _ f.1 _ _ _ (hs x) (hs y)
    have : U.IsEquivalence :=
      @Functor.isEquivalence_trans _ _ _ _ _ _ (forgetFrame (BoxCell.toPicture.obj J.unop))
        (toGrids (op (BoxCell.toIndex.obj J.unop))) (isEquivalence_forgetFrame _)
        (isEquivalence_toGrids _)
    have h : coherentNat.component
        (⟨fun _ σ => compareMap σ, isCoherent_compareMap⟩ : (coherentNat
          (BoxCell.toPicture.op ⋙ values ⋙ nerveFunctor)
          (BoxCell.toIndex.op ⋙ gridDelooping ParityLine)) _⦋0⦌) J = nerveMap U := by
      refine SSet.hom_ext fun l => ConcreteCategory.hom_ext _ _ fun p => ?_
      refine Eq.trans ?_ (congrArg (fun G => p ⋙ G) hU)
      rfl
    exact h ▸ isWeakEquivalence_nerveMap_of_isEquivalence U

end HigherFusion.ParityExample

end
