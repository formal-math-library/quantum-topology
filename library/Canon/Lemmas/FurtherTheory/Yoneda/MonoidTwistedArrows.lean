import Canon.Lemmas.FurtherTheory.Yoneda.DiscreteValueFibre
import Canon.Lemmas.InfinityCat.CoCartesianFamilyReplacement
import Canon.Lemmas.InfinityCat.EquivalenceOverOfFibres
import Canon.Lemmas.InfinityCat.NerveElements
import Canon.Lemmas.InfinityCat.TwistedArrow.Copy
import Canon.Lemmas.InfinityCat.TwistedArrow.LeftFibration
import Canon.Lemmas.SSet.JoyalHorn.Dual

/-!
# Twisted arrows of a commutative monoid

For a commutative monoid `M` as a category `C` with one object, the product of the source and
target components is a map `Cᵒᵖ ⊗ C ⟶ C`, and followed by the regular action of `M` it is the
functor of maps of `C`.  An element `m` gives a map over `Cᵒᵖ ⊗ C` from the twisted arrows to
the left fibration that this functor classifies, sending an arrow `x` to the point `m * x`.  For a
finite `M` it is an equivalence over the base when multiplication by `m` is injective, so the
adjoint of the functor is a Yoneda embedding; the class of the point determines `m * x`.

## Main results

* `FurtherTheory.MonoidTwistedArrows.translate`: the map given by an element.
* `FurtherTheory.MonoidTwistedArrows.isEquivalenceOver_translate`
* `FurtherTheory.MonoidTwistedArrows.isYonedaEmbedding_yoneda`
* `FurtherTheory.MonoidTwistedArrows.valueClass_translate_injective`
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits SSet
open SimplexCategory (leftCopy rightCopy leftCopy_lt_rightCopy)

noncomputable section

namespace FurtherTheory.MonoidTwistedArrows

open InfinityFoundations
open InfinityCat (discreteMap componentsMap componentsFunctor nerveHomotopy altSliceUnder)

/-- Two functors with the same objects and the same composite with a faithful functor are
equal. -/
theorem functor_ext_of_faithful {A E D : Type*} [Category* A] [Category* E] [Category* D]
    (G : E ⥤ D) [G.Faithful] {X Y : A ⥤ E} (h : X ⋙ G = Y ⋙ G) (hobj : ∀ i, X.obj i = Y.obj i) :
    X = Y :=
  CategoryTheory.Functor.ext hobj fun i j f => G.map_injective (by
    simpa [eqToHom_map] using CategoryTheory.Functor.congr_hom h f)

variable (M : Type w) [CommMonoid M]

/-- The one object of the category of a monoid, one universe up. -/
def Obj (_M : Type w) : Type (w + 1) := PUnit

instance : Subsingleton (Obj M) := inferInstanceAs (Subsingleton PUnit)

/-- The object. -/
def Obj.star : Obj M := PUnit.unit

instance : Category.{w} (Obj M) where
  Hom _ _ := M
  id _ := (1 : M)
  comp f g := HMul.hMul (α := M) g f
  id_comp f := mul_one (M := M) f
  comp_id f := one_mul (M := M) f
  assoc f g h := (mul_assoc (G := M) h g f).symm

/-- The infinity-category of the monoid. -/
abbrev C : SSet.{w + 1} := nerve (Obj M)

variable {M}

/-- The arrow between two positions of a chain. -/
def arrow {n : ℕ} (x : ComposableArrows (Obj M) n) {p q : Fin (n + 1)} (h : p ≤ q) : M :=
  x.map (homOfLE h)

/-- Arrows between equal positions are equal. -/
theorem arrow_congr {n : ℕ} (x : ComposableArrows (Obj M) n) {p q p' q' : Fin (n + 1)}
    (h : p ≤ q) (hp : p = p') (hq : q = q') :
    arrow x h = arrow x (show p' ≤ q' from hp ▸ hq ▸ h) := by
  subst hp hq
  rfl

/-- The arrows of a chain compose by multiplication. -/
theorem arrow_trans {n : ℕ} (x : ComposableArrows (Obj M) n) {p q r : Fin (n + 1)}
    (h : p ≤ q) (h' : q ≤ r) : arrow x (h.trans h') = arrow x h' * arrow x h :=
  (x.map_comp (homOfLE h) (homOfLE h')).trans rfl

/-- Chains with equal arrows are equal. -/
theorem chain_ext {n : ℕ} {x y : ComposableArrows (Obj M) n}
    (h : ∀ (p q : Fin (n + 1)) (hpq : p ≤ q), arrow x hpq = arrow y hpq) : x = y :=
  Functor.hext (fun _ => Subsingleton.elim (α := Obj M) _ _) fun p q f =>
    heq_of_eq (h p q (leOfHom f))

instance : Subsingleton (C M _⦋0⦌) :=
  ⟨fun x y => chain_ext fun p q h => by
    obtain rfl : p = q := Subsingleton.elim (α := Fin 1) _ _
    exact ((x.map_id p).trans (y.map_id p).symm :)⟩

instance : Subsingleton (((C M).op ⊗ C M) _⦋0⦌) :=
  ⟨fun _ _ => Prod.ext (opObjEquiv.injective (Subsingleton.elim (α := C M _⦋0⦌) _ _))
    (Subsingleton.elim (α := C M _⦋0⦌) _ _)⟩

/-- The nerve is small. -/
theorem small_obj (n : SimplexCategoryᵒᵖ) : Small.{w} ((C M).obj n) :=
  small_of_injective (f := fun (x : (C M).obj n)
      (p : {p : Fin (n.unop.len + 1) × Fin (n.unop.len + 1) // p.1 ≤ p.2}) => arrow x p.2)
    fun _ _ h => chain_ext fun p q hpq => congrFun h ⟨(p, q), hpq⟩

variable (M)

/-- The product of the two components. -/
def mulMap : (C M).op ⊗ C M ⟶ C M where
  app n := ↾fun z =>
    { obj := fun _ => Obj.star M
      map := fun {i j} f => (arrow z.2 (leOfHom f) *
        arrow (opObjEquiv z.1) (Fin.rev_le_rev.2 (leOfHom f)) : M)
      map_id := fun i => by
        change arrow z.2 le_rfl * arrow (opObjEquiv z.1) le_rfl = (1 : M)
        exact ((congrArg₂ (· * ·) (z.2.map_id i) ((opObjEquiv z.1).map_id i.rev)).trans
          (one_mul (M := M) _) :)
      map_comp := fun {i j k} f g =>
        (congrArg₂ (HMul.hMul (α := M)) (arrow_trans z.2 (leOfHom f) (leOfHom g))
          ((arrow_trans (opObjEquiv z.1) (Fin.rev_le_rev.2 (leOfHom g))
            (Fin.rev_le_rev.2 (leOfHom f))).trans (mul_comm _ _))).trans
          (mul_mul_mul_comm _ _ _ _) }
  naturality n m θ := by
    ext z
    refine chain_ext fun p q h => congrArg (HMul.hMul _) ?_
    change arrow (opObjEquiv z.1) ((SimplexCategory.rev.map θ.unop).toOrderHom.monotone
      (Fin.rev_le_rev.2 h)) = arrow (opObjEquiv z.1) _
    refine arrow_congr _ _ ?_ ?_ <;> rw [SimplexCategory.rev_map_apply, Fin.rev_rev] <;> rfl

/-- The regular action. -/
def act : Obj M ⥤ Type w where
  obj _ := M
  map f := ↾fun x : M => HMul.hMul (α := M) f x
  map_id _ := by ext x; exact one_mul x
  map_comp f g := by ext x; exact mul_assoc (G := M) g f x

/-- The functor of maps. -/
def homFunctor : (C M).op ⊗ C M ⟶ kanComplexNerve.{w} :=
  mulMap M ≫ nerveMap (act M) ≫ discreteMap

/-- Its adjoint. -/
def yoneda : C M ⟶ presheaves.{w} (C M) :=
  curry (homFunctor M)

/-- The adjoint is the functor of maps. -/
theorem adjointFunctor_yoneda : adjointFunctor (yoneda M) = homFunctor M := by
  rw [adjointFunctor, InfinityFoundations.evaluation, ← uncurry_eq, yoneda, uncurry_curry]

variable {M}

/-- The middle arrow of a twisted simplex at a vertex. -/
def middle {d : SimplexCategoryᵒᵖ} (y : (edgewiseSubdivision.obj (C M)).obj d)
    (i : Fin (d.unop.len + 1)) : M :=
  arrow (show ComposableArrows (Obj M) (SimplexCategory.edgewise.obj d.unop).len from y)
    (leftCopy_lt_rightCopy i i).le

/-- Middle arrows are natural. -/
theorem middle_map {d d' : SimplexCategoryᵒᵖ} (θ : d ⟶ d')
    (y : (edgewiseSubdivision.obj (C M)).obj d) (i : Fin (d'.unop.len + 1)) :
    middle ((edgewiseSubdivision.obj (C M)).map θ y) i = middle y (θ.unop.toOrderHom i) :=
  arrow_congr _ ((SimplexCategory.edgewise.map θ.unop).toOrderHom.monotone
      (leftCopy_lt_rightCopy i i).le)
    (SimplexCategory.edgewise_map_leftCopy θ.unop i)
    (SimplexCategory.edgewise_map_rightCopy θ.unop i)

/-- The middle arrows are carried to each other by the product of the two components. -/
theorem mul_middle {d : SimplexCategoryᵒᵖ} (y : (edgewiseSubdivision.obj (C M)).obj d)
    {i j : Fin (d.unop.len + 1)} (h : i ≤ j) (m : M) :
    arrow ((mulMap M).app d ((twistedDiagonal (C M)).app d y)) h * (m * middle y i) =
      m * middle y j := by
  let x : ComposableArrows (Obj M) (SimplexCategory.edgewise.obj d.unop).len := y
  have hR : rightCopy (m := d.unop) i ≤ rightCopy j :=
    (AugmentedSimplexCategory.inr' d.unop d.unop).toOrderHom.monotone h
  have hL : leftCopy (m := d.unop) j ≤ leftCopy i :=
    (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).toOrderHom.monotone
      (Fin.rev_le_rev.2 h)
  refine Eq.trans ?_ (congrArg (HMul.hMul m) ((arrow_trans x
    (hL.trans (leftCopy_lt_rightCopy i i).le) hR).trans (congrArg (HMul.hMul _)
      (arrow_trans x hL (leftCopy_lt_rightCopy i i).le))).symm)
  change (arrow x hR * arrow x hL) * (m * arrow x (leftCopy_lt_rightCopy i i).le) = _
  ac_rfl

/-- A twisted simplex is determined by its two ends and one middle arrow. -/
theorem twisted_ext {d : SimplexCategoryᵒᵖ} {y y' : (edgewiseSubdivision.obj (C M)).obj d}
    (h : (twistedDiagonal (C M)).app d y = (twistedDiagonal (C M)).app d y')
    (h₀ : middle y 0 = middle y' 0) : y = y' := by
  have hop : ∀ (a b : Fin (d.unop.len + 1)) (hab : a ≤ b),
      arrow (show ComposableArrows (Obj M) _ from y)
          ((AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).toOrderHom.monotone
            (Fin.rev_le_rev.2 hab)) =
        arrow (show ComposableArrows (Obj M) _ from y')
          ((AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).toOrderHom.monotone
            (Fin.rev_le_rev.2 hab)) := fun a b hab =>
    congrArg (fun z : ((C M).op ⊗ C M).obj d => arrow (opObjEquiv z.1) (Fin.rev_le_rev.2 hab)) h
  have hself : ∀ (a b : Fin (d.unop.len + 1)) (hab : a ≤ b),
      arrow (show ComposableArrows (Obj M) _ from y)
          ((AugmentedSimplexCategory.inr' d.unop d.unop).toOrderHom.monotone hab) =
        arrow (show ComposableArrows (Obj M) _ from y')
          ((AugmentedSimplexCategory.inr' d.unop d.unop).toOrderHom.monotone hab) := fun a b hab =>
    congrArg (fun z : ((C M).op ⊗ C M).obj d => arrow z.2 hab) h
  refine chain_ext fun p q hpq => ?_
  rcases SimplexCategory.exists_copy (m := d.unop) p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases SimplexCategory.exists_copy (m := d.unop) q with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · refine hop b a (not_lt.1 fun hlt => ?_)
    exact absurd (SimplexCategory.leftCopy_lt_leftCopy.2 hlt) hpq.not_gt
  · have hL : leftCopy (m := d.unop) a ≤ leftCopy 0 :=
      (AugmentedSimplexCategory.inl' (SimplexCategory.rev.obj d.unop) d.unop).toOrderHom.monotone
        (Fin.rev_le_rev.2 (Fin.zero_le a))
    have hR : rightCopy (m := d.unop) 0 ≤ rightCopy b :=
      (AugmentedSimplexCategory.inr' d.unop d.unop).toOrderHom.monotone (Fin.zero_le b)
    have key : ∀ x : ComposableArrows (Obj M) (SimplexCategory.edgewise.obj d.unop).len,
        arrow x hpq =
          arrow x hR * (arrow x (leftCopy_lt_rightCopy 0 0).le * arrow x hL) := fun x =>
      (arrow_trans x (hL.trans (leftCopy_lt_rightCopy 0 0).le) hR).trans
        (congrArg (HMul.hMul _) (arrow_trans x hL _))
    exact (key _).trans ((congrArg₂ (· * ·) (hself 0 b (Fin.zero_le b))
      (congrArg₂ (· * ·) h₀ (hop 0 a (Fin.zero_le a)))).trans (key _).symm)
  · exact absurd hpq (leftCopy_lt_rightCopy b a).not_ge
  · refine hself a b (not_lt.1 fun hlt => ?_)
    exact absurd (SimplexCategory.rightCopy_lt_rightCopy.2 hlt) hpq.not_gt

variable (M)

/-- The twisted arrows to the elements of the regular action: the arrow `x` to `m * x`. -/
def toElements (m : M) : edgewiseSubdivision.obj (C M) ⟶ nerve (act M).Elements where
  app d := ↾fun y =>
    { obj := fun i => (⟨Obj.star M, (m * middle y i : M)⟩ : (act M).Elements)
      map := fun {i j} f => ⟨((mulMap M).app d ((twistedDiagonal (C M)).app d y)).map f,
        mul_middle y (leOfHom f) m⟩
      map_id := fun i => Subtype.ext
        (((mulMap M).app d ((twistedDiagonal (C M)).app d y)).map_id i)
      map_comp := fun f g => Subtype.ext
        (((mulMap M).app d ((twistedDiagonal (C M)).app d y)).map_comp f g) }
  naturality d d' θ := by
    ext y
    have himg := NatTrans.naturality_apply (twistedDiagonal (C M) ≫ mulMap M) θ y
    exact functor_ext_of_faithful (CategoryOfElements.π (act M)) himg fun i =>
      congrArg (fun x : M => (⟨Obj.star M, x⟩ : (act M).Elements))
        (congrArg (m * ·) (middle_map θ y i))

/-- The map to elements lies over the product of the components. -/
theorem toElements_π (m : M) :
    toElements M m ≫ nerveMap (CategoryOfElements.π (act M)) =
      twistedDiagonal (C M) ≫ mulMap M := rfl

/-- The point of spaces, as a Kan complex. -/
abbrev pointKan : InfinityCat.Kan.{w} := SSet.kanComplexNerve.point.{w}.obj ⟨⟨0⟩⟩

/-- An element as an object of the category of elements. -/
abbrev element (x : M) : (act M).Elements := ⟨Obj.star M, x⟩

/-- The elements as maps out of the point. -/
def elementArrows : (Functor.const (act M).Elements).obj pointKan.{w} ⟶
    CategoryOfElements.π (act M) ⋙ act M ⋙ DerivedGeometry.discreteKanComplex where
  app p := ObjectProperty.homMk { app := fun _ => ↾fun _ => p.2 }
  naturality p q f := by
    ext n x
    exact f.2.symm

/-- The points of the values given by the elements. -/
def elementsHomotopy : nerve (act M).Elements ⊗ Δ[1] ⟶ kanComplexNerve.{w} :=
  nerveHomotopy (elementArrows M) ≫ CoherentNerve.ofNerve InfinityCat.Kan.{w}

/-- The points start at the point. -/
theorem ι₀_elementsHomotopy :
    ι₀ ≫ elementsHomotopy M = SSet.const kanComplexNerve.point.{w} := by
  refine (InfinityCat.ι₀_nerveHomotopy_assoc _ _).trans ?_
  exact (congrArg (· ≫ CoherentNerve.ofNerve InfinityCat.Kan.{w})
    (InfinityCat.nerveMap_const _)).trans ((SSet.const_comp _ _).trans
      (congrArg SSet.const (InfinityCat.SpacesPoint.vertex_ext _ _ rfl)))

/-- The points end at the values. -/
theorem ι₁_elementsHomotopy : ι₁ ≫ elementsHomotopy M =
    nerveMap (CategoryOfElements.π (act M)) ≫ nerveMap (act M) ≫ discreteMap :=
  (InfinityCat.ι₁_nerveHomotopy_assoc _ _).trans rfl

/-- The map over the base sending an arrow `x` to the point `m * x` of the value. -/
def translate (m : M) :
    edgewiseSubdivision.obj (C M) ⟶ classifiedFibration (adjointFunctor (yoneda M)) :=
  pullback.lift (twistedDiagonal (C M))
    (toElements M m ≫ altSliceUnder.mk (elementsHomotopy M) (ι₀_elementsHomotopy M))
    (by
      rw [Category.assoc]
      refine Eq.trans ?_ (congrArg (toElements M m ≫ ·) (altSliceUnder.mk_forget _ _)).symm
      rw [ι₁_elementsHomotopy, adjointFunctor_yoneda, homFunctor]
      exact (Category.assoc _ _ _).symm.trans
        (((congrArg (· ≫ _) (toElements_π M m).symm).trans (Category.assoc _ _ _))))

/-- The map lies over the base. -/
theorem translate_proj (m : M) :
    translate M m ≫ classifiedFibration.proj (adjointFunctor (yoneda M)) =
      twistedDiagonal (C M) :=
  pullback.lift_fst _ _ _

/-- The point of an arrow. -/
theorem translate_snd (m : M) :
    translate M m ≫ pullback.snd (adjointFunctor (yoneda M)) pointedSpacesProjection =
      toElements M m ≫ altSliceUnder.mk (elementsHomotopy M) (ι₀_elementsHomotopy M) :=
  pullback.lift_snd _ _ _

/-- The point of an arrow, on vertices. -/
theorem translate_snd_app (m : M) (z : (edgewiseSubdivision.obj (C M)) _⦋0⦌) :
    (pullback.snd (adjointFunctor (yoneda M)) pointedSpacesProjection).app (op ⦋0⦌)
        ((translate M m).app (op ⦋0⦌) z) =
      (altSliceUnder.mk (elementsHomotopy M) (ι₀_elementsHomotopy M)).app (op ⦋0⦌)
        ((toElements M m).app (op ⦋0⦌) z) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (translate_snd M m) (op ⦋0⦌)) z

/-- Components on the nerve of Kan complexes. -/
theorem ofNerve_comp_componentsMap :
    CoherentNerve.ofNerve InfinityCat.Kan.{w} ≫ componentsMap = nerveMap componentsFunctor := by
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor _ _ _

/-- The class of the point of an arrow `x` determines `m * x`. -/
theorem valueClass_translate_injective {m m' : M}
    {y y' : (edgewiseSubdivision.obj (C M)) _⦋0⦌}
    (h : valueClass ((translate M m).app _ y) = valueClass ((translate M m').app _ y')) :
    m * middle y 0 = m' * middle y' 0 := by
  have key : ∀ (n : M) (z : (edgewiseSubdivision.obj (C M)) _⦋0⦌),
      valueClass ((translate M n).app _ z) =
        lift (SSet.const ((toElements M n).app _ z)) (𝟙 Δ[1]) ≫
          nerveHomotopy (elementArrows M) ≫ nerveMap componentsFunctor := fun n z => by
    rw [valueClass, translate_snd_app]
    refine (congrArg (· ≫ componentsMap)
      (altSliceUnder.edge_mk (elementsHomotopy M) (ι₀_elementsHomotopy M) _)).trans ?_
    rw [elementsHomotopy, Category.assoc, Category.assoc, ofNerve_comp_componentsMap]
  rw [key, key] at h
  have val : ∀ (n : M) (z : (edgewiseSubdivision.obj (C M)) _⦋0⦌),
      ((lift (SSet.const ((toElements M n).app _ z)) (𝟙 (Δ[1] : SSet.{w + 1})) ≫
          InfinityCat.nerveHomotopy (elementArrows M) ≫ nerveMap componentsFunctor).app (op ⦋1⦌)
          (stdSimplex.edge 1 0 1 (Fin.zero_le 1))).map
            (homOfLE (show (0 : Fin 2) ≤ 1 by decide)) =
        componentsFunctor.map ((elementArrows M).app (element M (n * middle z 0))) := by
    intro n z
    refine (congrArg (fun f : element M (n * middle z 0) ⟶ element M (n * middle z 0) =>
      componentsFunctor.map ((elementArrows M).app (element M (n * middle z 0)) ≫
        (CategoryOfElements.π (act M) ⋙ act M ⋙ DerivedGeometry.discreteKanComplex).map f))
          (((toElements M n).app _ z).map_id 0)).trans ?_
    exact congrArg componentsFunctor.map ((congrArg (CategoryStruct.comp _)
      (CategoryTheory.Functor.map_id (CategoryOfElements.π (act M) ⋙ act M ⋙
        DerivedGeometry.discreteKanComplex) (element M (n * middle z 0)))).trans (Category.comp_id _))
  have e := CategoryTheory.Functor.congr_hom
    (congrArg (fun g : (Δ[1] : SSet.{w + 1}) ⟶ nerve (Type w) =>
      g.app (op ⦋1⦌) (stdSimplex.edge 1 0 1 (Fin.zero_le 1))) h)
    (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  replace e := (val m y).symm.trans (e.trans (by rw [val m' y']))
  have e' := congrArg (fun f => π₀.lift (X := ((Functor.const SimplexCategoryᵒᵖ).obj M : SSet.{w}))
    (fun t => (t : M)) (fun a b ε => ε.src_eq.symm.trans ε.tgt_eq)
      (f (π₀.mk (stdSimplex.obj₀Equiv.symm 0)))) e
  exact e'

variable {M}

/-- The twisted vertex of an arrow. -/
def vertex (x : M) : (edgewiseSubdivision.obj (C M)) _⦋0⦌ :=
  (ComposableArrows.mk₁ (C := Obj M) (X₀ := Obj.star M) (X₁ := Obj.star M) x :
    ComposableArrows (Obj M) 1)

/-- The middle arrow of the twisted vertex of an arrow. -/
theorem middle_vertex (x : M) : middle (vertex x) 0 = x := rfl

/-- The simplices of a fibre over an object are its middle arrows. -/
theorem exists_isIso_const_fibre (b : ((C M).op ⊗ C M) _⦋0⦌) :
    ∃ a : (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{w + 1} M) ⟶
        pullback (twistedDiagonal (C M)) (SSet.const b : Δ[0] ⟶ _), IsIso a ∧
      ∀ x : ULift.{w + 1} M,
        (pullback.fst (twistedDiagonal (C M)) (SSet.const b)).app _ (a.app (op ⦋0⦌) x) =
          vertex x.down := by
  let P := pullback (twistedDiagonal (C M)) (SSet.const b : Δ[0] ⟶ _)
  let pr := pullback.fst (twistedDiagonal (C M)) (SSet.const b : Δ[0] ⟶ _)
  have hext : ∀ {n : ℕ} (z z' : P _⦋n⦌), pr.app _ z = pr.app _ z' → z = z' := fun {n} z z' h =>
    yonedaEquiv.symm.injective (pullback.hom_ext
      (yonedaEquiv.injective (by
        rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
        exact h))
      (stdSimplex.isTerminalObj₀.hom_ext _ _))
  let v : ULift.{w + 1} M → P _⦋0⦌ := fun x => yonedaEquiv (pullback.lift
    (yonedaEquiv.symm (vertex x.down)) (𝟙 Δ[0]) (yonedaEquiv.injective (Subsingleton.elim _ _)))
  have hv : ∀ x, pr.app _ (v x) = vertex x.down := fun x =>
    (yonedaEquiv_comp _ _).symm.trans
      ((congrArg yonedaEquiv (pullback.lift_fst _ _ _)).trans (Equiv.apply_symm_apply _ _))
  let a : (Functor.const SimplexCategoryᵒᵖ).obj (ULift.{w + 1} M) ⟶ P :=
    { app := fun n => ↾fun x => P.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (v x)
      naturality := fun n m f => by
        refine ConcreteCategory.hom_ext _ _ fun x => ?_
        exact (congrArg (fun t => P.map t _) (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))).trans
          (P.map_comp_apply _ f _) }
  have ha : ∀ (n : ℕ) x, middle (pr.app _ (a.app (op ⦋n⦌) x)) 0 = x.down := fun n x => by
    refine (congrArg (middle · 0) ((NatTrans.naturality_apply pr _ (v x)).trans
      (congrArg _ (hv x)))).trans ?_
    refine (middle_map _ _ _).trans ?_
    exact (congrArg (middle (vertex x.down)) (Subsingleton.elim (α := Fin 1) _ 0)).trans
      (middle_vertex _)
  have : IsIso a := by
    refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ a fun n => ?_
    rw [isIso_iff_bijective]
    obtain ⟨⟨n⟩⟩ := n
    refine ⟨fun x y h => ULift.ext _ _ ?_, fun z => ⟨ULift.up (middle (pr.app _ z) 0), ?_⟩⟩
    · exact (ha n x).symm.trans ((congrArg (fun z => middle (pr.app _ z) 0) h).trans (ha n y))
    · refine hext _ _ (twisted_ext ?_ (ha n _))
      have hc := pullback.condition (f := twistedDiagonal (C M))
        (g := (SSet.const b : Δ[0] ⟶ _))
      have hc' : ∀ z : P _⦋n⦌, (twistedDiagonal (C M)).app _ (pr.app _ z) =
          (SSet.const b : Δ[0] ⟶ _).app _ (stdSimplex.const 0 0 (op ⦋n⦌)) := fun z =>
        (ConcreteCategory.congr_hom (NatTrans.congr_app hc (op ⦋n⦌)) z).trans
          (congrArg ((SSet.const b : Δ[0] ⟶ _).app _)
            (show (pullback.snd (twistedDiagonal (C M)) (SSet.const b : Δ[0] ⟶ _)).app (op ⦋n⦌) z =
                stdSimplex.const 0 0 (op ⦋n⦌) from
              stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)))
      exact (hc' _).trans (hc' z).symm
  refine ⟨a, this, fun x => ?_⟩
  exact twisted_ext (Subsingleton.elim (α := ((C M).op ⊗ C M) _⦋0⦌) _ _) (ha 0 x)

variable (M)

/-- The twisted arrows form a left fibration. -/
theorem leftFibrations_twistedDiagonal : SSet.leftFibrations (twistedDiagonal (C M)) := by
  rintro _ _ _ ⟨i, hi⟩
  exact TwistedArrow.isLeftFibration_twistedDiagonal (C M) _ i hi

/-- The classified fibration is a left fibration. -/
theorem leftFibrations_proj :
    SSet.leftFibrations (classifiedFibration.proj (adjointFunctor (yoneda M))) := by
  have := SSet.kanComplexNerve_isQuasicategory.{w}
  exact MorphismProperty.pullback_fst (P := leftHornInclusions.{w + 1}.rlp) _ _
    (InfinityCat.altSlice.leftFibrations_forget _)

/-- For an injective multiplication the map is an equivalence over the base. -/
theorem isEquivalenceOver_translate [Finite M] {m : M} (hm : Function.Injective (m * ·)) :
    InfinityCat.IsEquivalenceOver (twistedDiagonal (C M))
      (classifiedFibration.proj (adjointFunctor (yoneda M))) (translate M m) := by
  have : Quasicategory (C M).op := SSet.JoyalHorn.quasicategory_op
  have : Quasicategory ((C M).op ⊗ C M) := InfinityCat.quasicategory_tensorObj _ _
  refine InfinityCat.isEquivalenceOver_of_isWeakEquivalence_fibres
    (X := Over.mk (twistedDiagonal (C M)))
    (Y := Over.mk (classifiedFibration.proj (adjointFunctor (yoneda M))))
    (leftFibrations_twistedDiagonal M) (leftFibrations_proj M)
    (Over.homMk (translate M m) (translate_proj M m)) fun b => ?_
  obtain ⟨a, _, ha⟩ := exists_isIso_const_fibre b
  let t : (nerve (Type w) : SSet.{w + 1}) _⦋0⦌ := (mulMap M ≫ nerveMap (act M)).app _ b
  obtain ⟨u, u', hu, ⟨H⟩⟩ := exists_equivalence_fibre_discrete (adjointFunctor (yoneda M)) b t
    (by rw [adjointFunctor_yoneda]; rfl)
  let e : Edge (nerveEquiv.symm PUnit.{w + 1}) t ≃ ULift.{w + 1} M :=
    nerve.homEquiv.trans
      { toFun := fun f => ULift.up (f PUnit.unit : M)
        invFun := fun x => ↾fun _ => (x.down : M)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  let pr := pullback.fst (classifiedFibration.proj (adjointFunctor (yoneda M)))
    (SSet.const b : Δ[0] ⟶ _)
  refine isWeakEquivalence_of_separates e _ a hu H (cl := fun z => valueClass (pr.app _ z))
    (fun ε => valueClass_eq_of_over (ε ≫ pr) (b := b) ?_) fun x y h => ?_
  · rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]
  · let f : Over.mk (twistedDiagonal (C M)) ⟶
        Over.mk (classifiedFibration.proj (adjointFunctor (yoneda M))) :=
      Over.homMk (translate M m) (translate_proj M m)
    have hfst : SSet.overFibreMap f b ≫ pr =
        pullback.fst (twistedDiagonal (C M)) (SSet.const b : Δ[0] ⟶ _) ≫ translate M m :=
      pullback.lift_fst _ _ _
    have hx : ∀ z : ULift.{w + 1} M, pr.app _ ((SSet.overFibreMap f b).app _ (a.app _ z)) =
          (translate M m).app _ (vertex z.down) := fun z =>
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfst (op ⦋0⦌)) (a.app _ z)).trans
        (congrArg ((translate M m).app _) (ha z))
    exact ULift.ext _ _ (hm (valueClass_translate_injective M
      ((congrArg valueClass (hx x)).symm.trans (h.trans (congrArg valueClass (hx y))))))

/-- The adjoint of the functor of maps is a Yoneda embedding. -/
theorem isYonedaEmbedding_yoneda [Finite M] : IsYonedaEmbedding (yoneda M) :=
  ⟨leftFibrations_twistedDiagonal M, translate M 1,
    isEquivalenceOver_translate M (fun _ _ h => by simpa using h)⟩

end FurtherTheory.MonoidTwistedArrows
