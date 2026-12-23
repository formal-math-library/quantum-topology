/-
The simplicial category underlying a simplicial coloured operad is the fibre of the operadic nerve
over the pointed set with one more point.
-/
import Canon.InfinityCat.SymmetricMonoidal
import Canon.Lemmas.InfinityCat.CoCartesian
import Canon.Lemmas.InfinityCat.CoherentNerveMap
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.FurtherNotions.LittleCubes.OperadicNerve

/-!
# The fibre of the operadic nerve of a simplicial coloured operad

The colours of a simplicial coloured operad `O` and its operations with one input form a simplicial
category.  A colour is a sequence of colours with one member, and this gives an isomorphism of the
homotopy coherent nerve of this simplicial category with the part of the operadic nerve of `O` over
the pointed set `⟨1⟩`.

## Main definitions and results

* `FurtherNotions.SimplicialOperad.Underlying O`: the underlying simplicial category.
* `FurtherNotions.SimplicialOperad.single O`: the simplicial functor to the category of operators.
-/

universe u v w

open CategoryTheory Simplicial SimplicialCategory Opposite MonoidalCategory InfinityCat

noncomputable section

namespace FurtherNotions.SimplicialOperad

variable (O : SimplicialColoredOperad.{u, v})

/-- The objects of the simplicial category underlying a simplicial coloured operad: the colours.  As
a category it is the one underlying the coloured operad of vertices. -/
abbrev Underlying : Type u :=
  (simplices O (op ⦋0⦌)).Underlying

variable {O}

/-- A colour as an object of the category underlying the coloured operad of simplices of dimension
`d`. -/
abbrev colourAt (X : Underlying O) (d : SimplexCategoryᵒᵖ) : (simplices O d).Underlying :=
  X

/-- Composition of operations with one input is compatible with the restriction of simplices. -/
theorem map_comp_one {X Y Z : Underlying O} {d d' : SimplexCategoryᵒᵖ} (f : d ⟶ d')
    (φ : colourAt X d ⟶ colourAt Y d) (ψ : colourAt Y d ⟶ colourAt Z d) :
    (O.Mul PUnit (fun _ => X) Z).map f (φ ≫ ψ : colourAt X d ⟶ colourAt Z d) =
      ((show colourAt X d' ⟶ colourAt Y d' from (O.Mul PUnit (fun _ => X) Y).map f φ) ≫
        (show colourAt Y d' ⟶ colourAt Z d' from (O.Mul PUnit (fun _ => Y) Z).map f ψ) :
          colourAt X d' ⟶ colourAt Z d') :=
  (O.map_relabel (X := fun _ : Σ _ : PUnit, PUnit => (X : O.Color)) f
    (Equiv.sigmaPUnit PUnit).symm _).trans (congrArg _
      (O.map_comp (J := PUnit) (I := fun _ => PUnit) (X := fun _ _ => (X : O.Color))
        (Y := fun _ => (Y : O.Color)) f (fun _ => φ) ψ))

/-- The simplicial category underlying a simplicial coloured operad. -/
instance instSimplicialCategoryUnderlying : SimplicialCategory (Underlying O) where
  Hom X Y := O.Mul PUnit (fun _ => X) Y
  id X := { app := fun d => ↾fun _ => 𝟙 (colourAt X d)
            naturality := fun d d' f => by
              ext u
              exact (O.map_id f X).symm }
  comp X Y Z := { app := fun d => ↾fun p => (p.1 ≫ p.2 : colourAt X d ⟶ colourAt Z d)
                  naturality := fun d d' f => by
                    ext p
                    exact (map_comp_one f p.1 p.2).symm }
  id_comp X Y := by
    ext d φ
    exact Category.id_comp (X := colourAt X d) (Y := colourAt Y d) φ
  comp_id X Y := by
    ext d φ
    exact Category.comp_id (X := colourAt X d) (Y := colourAt Y d) φ
  assoc W X Y Z := by
    ext d φ
    exact Category.assoc (W := colourAt W d) (X := colourAt X d) (Y := colourAt Y d)
      (Z := colourAt Z d) φ.1 φ.2.1 φ.2.2
  homEquiv {X Y} := (SSet.unitHomEquiv (O.Mul PUnit (fun _ => X) Y)).symm
  homEquiv_id X := (Equiv.symm_apply_eq _).2 rfl
  homEquiv_comp {X Y Z} f g := by
    refine (Equiv.symm_apply_eq _).2 ?_
    exact congrArg₂ (fun (f : X ⟶ Y) (g : Y ⟶ Z) => f ≫ g)
      ((SSet.unitHomEquiv (O.Mul PUnit (fun _ => X) Y)).apply_symm_apply f).symm
      ((SSet.unitHomEquiv (O.Mul PUnit (fun _ => Y) Z)).apply_symm_apply g).symm

/-- A colour as a sequence of colours with one member. -/
abbrev singleObj (X : Underlying O) : Operators O :=
  ⟨1, fun _ => X⟩

/-- The one point of the fibre of the identity of `⟨1⟩`. -/
def fibreEquiv (j : Fin 1) : ColoredOperad.Tensor.fiber (𝟙 (FinPointed.of 1)) j ≃ PUnit where
  toFun _ := PUnit.unit
  invFun _ := ⟨j, rfl⟩
  left_inv _ := Subtype.ext (Subsingleton.elim _ _)
  right_inv _ := rfl

/-- Relabelling an operation all of whose inputs have one colour. -/
def relabelConst {d : SimplexCategoryᵒᵖ} {I I' : Type} [Finite I] [Finite I'] {X Y : O.Color}
    (e : I ≃ I') (φ : (O.Mul I' (fun _ => X) Y).obj d) : (O.Mul I (fun _ => X) Y).obj d :=
  (O.level d).relabel e φ

/-- Relabelling along a bijection can be undone. -/
theorem relabelConst_bijective {d : SimplexCategoryᵒᵖ} {I I' : Type} [Finite I] [Finite I']
    {X Y : O.Color} (e : I ≃ I') :
    Function.Bijective (relabelConst (O := O) (d := d) (X := X) (Y := Y) e) := by
  have h {J J' : Type} [Finite J] [Finite J'] (f : J ≃ J') (χ : (O.Mul J' (fun _ => X) Y).obj d) :
      relabelConst f.symm (relabelConst f χ) = χ :=
    ((O.level d).relabel_trans _ _ _).trans
      ((congrArg (fun f' => relabelConst f' χ) f.symm_trans_self).trans
        ((O.level d).relabel_refl χ))
  exact Function.bijective_iff_has_inverse.2 ⟨relabelConst e.symm, h e, h e.symm⟩

/-- An operation with one input as a map of operators between sequences with one member. -/
def singleMap {X Y : Underlying O} {d : SimplexCategoryᵒᵖ} (φ : colourAt X d ⟶ colourAt Y d) :
    atDim (singleObj X) d ⟶ atDim (singleObj Y) d :=
  ColoredOperad.Tensor.Hom.mk (𝟙 _) fun j => relabelConst (fibreEquiv j) φ

/-- The identity operation gives the identity. -/
theorem singleMap_id (X : Underlying O) (d : SimplexCategoryᵒᵖ) :
    singleMap (𝟙 (colourAt X d)) = 𝟙 (atDim (singleObj X) d) :=
  ColoredOperad.Tensor.Hom.ext' rfl fun j =>
    (ColoredOperad.Tensor.unitMul_heq (O := simplices O d)
      (fun _ : ColoredOperad.Tensor.fiber (𝟙 (FinPointed.of 1)) j => X) ⟨j, rfl⟩
      (fun _ => Subtype.ext (Subsingleton.elim _ _)) (fibreEquiv j)).symm

/-- The composite of operations gives the composite. -/
theorem singleMap_comp {X Y Z : Underlying O} {d : SimplexCategoryᵒᵖ}
    (φ : colourAt X d ⟶ colourAt Y d) (ψ : colourAt Y d ⟶ colourAt Z d) :
    singleMap (φ ≫ ψ) = singleMap φ ≫ singleMap ψ := by
  refine ColoredOperad.Tensor.Hom.ext' rfl fun (k : Fin 1) => heq_of_eq ?_
  have h1 := ((O.level d).comp_relabel_inner
    (J := ColoredOperad.Tensor.fiber (𝟙 (FinPointed.of 1)) k)
    (X := fun _ _ => (X : O.Color)) (Y := fun _ => (Y : O.Color)) (fun j => fibreEquiv j.1)
    (fun _ => φ) ((O.level d).relabel (X := fun _ => (Y : O.Color)) (fibreEquiv k) ψ)).trans
      (congrArg _ ((O.level d).comp_relabel_outer (X := fun _ _ => (X : O.Color))
        (Y := fun _ => (Y : O.Color)) (fibreEquiv k) (fun _ : PUnit => φ) ψ))
  have h2 := (congrArg ((O.level d).relabel (ColoredOperad.Tensor.compFiberEquiv (𝟙 _) (𝟙 _) k))
    h1).trans ((O.level d).relabel_trans _ _ _)
  refine ((O.level d).relabel_trans _ _ _).trans (Eq.trans ?_
    (h2.trans ((O.level d).relabel_trans _ _ _)).symm)
  refine congrArg (fun e => relabelConst e ((O.level d).comp (I := fun _ : PUnit => PUnit)
    (X := fun _ _ => (X : O.Color)) (Y := fun _ => (Y : O.Color)) (fun _ => φ) ψ)) ?_
  exact Equiv.ext fun _ => rfl

/-- Operations with one input as a simplicial map of operators. -/
def singleHom (X Y : Underlying O) :
    (sHom X Y : SSet.{v}) ⟶ sHom (singleObj X) (singleObj Y) where
  app d := ↾fun φ => singleMap (X := X) (Y := Y) (d := d) φ
  naturality d d' f := by
    ext φ
    exact ColoredOperad.Tensor.Hom.ext' rfl fun j => heq_of_eq
      (O.map_relabel (X := fun _ => (X : O.Color)) f (fibreEquiv j) φ).symm

variable (O) in
/-- The simplicial functor from the underlying simplicial category to the category of operators: a
colour is a sequence with one member. -/
def single : EnrichedFunctor SSet.{v} (Underlying O) (Operators O) where
  obj X := singleObj X
  map X Y := singleHom X Y
  map_id X := by
    ext d u
    exact singleMap_id X d
  map_comp X Y Z := by
    ext d p
    exact singleMap_comp (X := X) (Y := Y) (Z := Z) p.1 p.2

variable (O) in
/-- The map of the homotopy coherent nerve of the underlying simplicial category to the operadic
nerve. -/
def ofUnderlyingNerve : SimplicialNerve (Underlying O) ⟶ operadicNerve O :=
  CoherentNerve.mapOfEnriched (single O)

/-- The map of pointed sets of a simplex of operators. -/
def index {X Y : Operators O} {d : SimplexCategoryᵒᵖ} (φ : (sHom X Y).obj d) :
    FinPtd.of.{max u v} X.len ⟶ FinPtd.of Y.len :=
  fun i => (show atDim X d ⟶ atDim Y d from φ).base.hom.toFun (some i)

/-- In a homotopy coherent diagram of operators, the map of pointed sets is the one along the path
without intermediate vertex. -/
theorem index_map {J : Type v} [LinearOrder J]
    (S : EnrichedFunctor SSet.{v} (SimplicialThickening J) (Operators O)) {a b : J}
    (hab : a ≤ b) {d : SimplexCategoryᵒᵖ} (s : (CoherentNerve.Chains a b).obj d) :
    index ((S.map ⟨a⟩ ⟨b⟩).app d s) =
      (CoherentNerve.orderFunctor isConstantOnEdges_indexFunctor S).map (homOfLE hab) := by
  obtain ⟨p, hp⟩ := (homEquiv' (SimplicialThickening.mk a) (SimplicialThickening.mk b)).surjective
    ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s)
  have h1 : (sHom (S.obj ⟨a⟩) (S.obj ⟨b⟩)).map (SimplexCategory.const ⦋0⦌ d.unop 0).op
      ((S.map ⟨a⟩ ⟨b⟩).app d s) = (S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌)
        ((CoherentNerve.Chains a b).map (SimplexCategory.const ⦋0⦌ d.unop 0).op s) :=
    (NatTrans.naturality_apply (S.map ⟨a⟩ ⟨b⟩) _ s).symm
  refine Eq.trans (b := index ((S.map ⟨a⟩ ⟨b⟩).app (op ⦋0⦌) (homEquiv' _ _ p))) ?_ (Eq.trans
    (b := (CoherentNerve.underlying S ⋙ indexFunctor O).map p) ?_
      (CoherentNerve.map_underlying_eq_of_hom isConstantOnEdges_indexFunctor S ⟨⟨⟨?_⟩⟩⟩).symm)
  · rw [hp, ← h1]
    rfl
  · rw [Functor.comp_map, CoherentNerve.underlying_map, homEquiv'_symm_eq]
    rfl
  · rintro k (rfl | rfl)
    · exact p.left
    · exact p.right

/-- The simplices that come from the underlying simplicial category lie over `⟨1⟩`. -/
theorem ofUnderlyingNerve_comp_proj :
    ofUnderlyingNerve O ≫ operadicNerveProj O = SSet.const (NFin.pt 1) := by
  ext d S
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun i j h => heq_of_eq ?_
  have hij : (⟨i⟩ : ULift.{v} (Fin (d.unop.len + 1))) ≤ ⟨j⟩ := ULift.up_le.2 (leOfHom h)
  exact (index_map (EnrichedFunctor.comp SSet S (single O)) hij
    (homEquiv' _ _ (CoherentNerve.edgePath _ _ hij))).symm

/-- A simplex of operators between sequences with one member that keeps the member comes from an
operation with one input. -/
theorem exists_singleHom_eq {X Y : Underlying O} {d : SimplexCategoryᵒᵖ}
    (φ : (sHom (singleObj X) (singleObj Y)).obj d) (h : index φ = 𝟙 (FinPtd.of.{max u v} 1)) :
    ∃ w : (sHom X Y).obj d, (singleHom X Y).app d w = φ := by
  obtain ⟨base, mul⟩ := φ
  obtain rfl : base = 𝟙 (FinPointed.of 1) := InducedCategory.hom_ext (Pointed.Hom.ext
    (funext (Option.forall.2 ⟨base.hom.map_point, fun i => congrFun h i⟩)))
  obtain ⟨w, hw⟩ := (relabelConst_bijective (fibreEquiv 0)).2 (mul (0 : Fin 1))
  refine ⟨w, ColoredOperad.Tensor.Hom.ext' rfl fun (j : Fin 1) => heq_of_eq ?_⟩
  obtain rfl : j = 0 := Subsingleton.elim _ _
  exact hw

/-- Transporting a simplex of operators that keeps all members. -/
theorem index_sCast {A B : Operators O} {X Y : Underlying O} (hA : A = singleObj X)
    (hB : B = singleObj Y) {d : SimplexCategoryᵒᵖ} {φ : (sHom A B).obj d}
    (h : FinPtd.of.{max u v} A.len = FinPtd.of B.len) (hφ : index φ = eqToHom h) :
    index (CoherentNerve.sCast hA hB φ) = 𝟙 (FinPtd.of.{max u v} 1) := by
  subst hA hB
  exact hφ

/-- The objects and maps of a degenerate chain of pointed sets. -/
theorem map_eq_eqToHom {m : ℕ} {d : SimplexCategoryᵒᵖ} (f : d.unop ⟶ ⦋0⦌)
    (F : ComposableArrows FinPtd.{w} d.unop.len) (h : NFin.{w}.map f.op (NFin.pt m) = F) :
    ∃ hF : ∀ i, F.obj i = FinPtd.of m, ∀ (i j : Fin (d.unop.len + 1)) (g : i ⟶ j),
      F.map g = eqToHom ((hF i).trans (hF j).symm) := by
  subst h
  exact ⟨fun _ => rfl, fun _ _ _ => rfl⟩

variable (O) in
/-- The homotopy coherent nerve of the underlying simplicial category is the fibre of the operadic
nerve over `⟨1⟩`. -/
theorem isIso_lift_ofUnderlyingNerve :
    IsIso (SSet.Subcomplex.lift (ofUnderlyingNerve O)
      (range_le_fibre _ _ _ (ofUnderlyingNerve_comp_proj (O := O)))) := by
  have hmap (X Y : Underlying O) (d : SimplexCategoryᵒᵖ) :
      Function.Injective (((single O).map X Y).app d) := fun φ ψ h =>
    (relabelConst_bijective (fibreEquiv 0)).1 (congrFun
      (eq_of_heq (ColoredOperad.Tensor.Hom.mk.inj h).2) (0 : Fin 1))
  have (d : SimplexCategoryᵒᵖ) : IsIso ((SSet.Subcomplex.lift (ofUnderlyingNerve O)
      (range_le_fibre _ _ _ (ofUnderlyingNerve_comp_proj (O := O)))).app d) := by
    rw [isIso_iff_bijective]
    refine ⟨fun T T' h => CoherentNerve.comp_injective (G := single O)
      (fun X Y h => congrFun (eq_of_heq (ColoredOperad.Tensor.mk.inj h).2) (0 : Fin 1)) hmap
      (congrArg Subtype.val h), fun ⟨S, hS⟩ => ?_⟩
    obtain ⟨f, hf⟩ := (SSet.Subcomplex.mem_ofSimplex_obj_iff _ _).1 hS
    obtain ⟨hobj, hS'⟩ := map_eq_eqToHom f _ hf
    have hsingle (a : ULift.{v} (Fin (d.unop.len + 1))) :
        ∃ X : Underlying O, S.obj ⟨a⟩ = singleObj X := by
      have h := congrArg ULift.down (hobj a.down)
      change (S.obj ⟨a⟩).len = 1 at h
      generalize S.obj ⟨a⟩ = Y at h
      obtain ⟨k, Y⟩ := Y
      obtain rfl : k = 1 := h
      exact ⟨Y 0, congrArg (ColoredOperad.Tensor.mk 1)
        (funext fun i => congrArg Y (Subsingleton.elim i 0))⟩
    choose X hX using hsingle
    obtain ⟨T, hT⟩ := CoherentNerve.exists_comp_eq hmap S X hX fun a b d' s => by
      have hab : a ≤ b := SimplicialThickening.Path.le (s.obj 0)
      exact exists_singleHom_eq _ (index_sCast (hX a) (hX b)
        ((hobj a.down).trans (hobj b.down).symm) ((index_map S hab s).trans
          (hS' a.down b.down (homOfLE (ULift.up_le.{0, v}.1 hab)))))
    exact ⟨T, Subtype.ext hT⟩
  exact NatIso.isIso_of_isIso_app _

end FurtherNotions.SimplicialOperad
