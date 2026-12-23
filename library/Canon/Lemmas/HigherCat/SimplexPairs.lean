import Canon.Lemmas.CobordismProgram.Bisimplicial.Diagonal
import Canon.Lemmas.HigherCat.Nerve
import Canon.Lemmas.SSet.DiscreteBase

/-!
# Pairs of simplices in a relation

Let `r` be a relation between the simplices of two simplicial sets `T` and `Y` that is kept by
the simplicial operators applied to either side. The pairs of related simplices of one dimension
form a simplicial subset of `T × Y`, the diagonal of the bisimplicial set of related pairs of
simplices of two dimensions. If for every simplex of `T` the simplices of `Y` related to it
contract to a point, the projection of the pairs to `T` is a weak equivalence: it is the
diagonal of a map that is a weak equivalence in every degree.

A simplicial set contracts to a point when its identity is homotopic to a constant map. A
simplicial set with a weak equivalence to it that is homotopic to a map through a contracting
one is weakly contractible.

## Main results

* `HigherCat.isWeakEquivalence_simplexPairs_fst`, `HigherCat.isWeakEquivalence_simplexPairs_snd`.
* `HigherCat.isWeakEquivalence_toUnit_of_factor`.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace HigherCat

variable {X X' : SSet.{u}}

/-- A simplicial set contracts to a point when its identity is homotopic, by a chain of
homotopies, to a map through the point. -/
def ContractsToPoint (X : SSet.{u}) : Prop :=
  ∃ v : 𝟙_ SSet.{u} ⟶ X, HomotopyClass.mk (toUnit X ≫ v) = HomotopyClass.mk (𝟙 X)

/-- Contraction to a point passes to retracts. -/
theorem ContractsToPoint.of_retract (h : ContractsToPoint X) (i : X' ⟶ X) (p : X ⟶ X')
    (hip : i ≫ p = 𝟙 X') : ContractsToPoint X' := by
  obtain ⟨v, hv⟩ := h
  refine ⟨v ≫ p, ?_⟩
  have e := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right i hv) p
  rw [Category.comp_id, hip] at e
  rw [← e, ← toUnit_unique (i ≫ toUnit X) (toUnit X'), Category.assoc, Category.assoc,
    Category.assoc]

/-- A simplicial set that contracts to a point is weakly contractible. -/
theorem ContractsToPoint.isWeakEquivalence_toUnit (h : ContractsToPoint X) :
    IsWeakEquivalence (toUnit X) := by
  obtain ⟨v, hv⟩ := h
  exact isWeakEquivalence_of_homotopyInverse _ v hv
    (congrArg HomotopyClass.mk (toUnit_unique _ _))

/-- A simplicial set is weakly contractible when a weak equivalence out of it is homotopic to
a map that factors through a simplicial set that contracts to a point. -/
theorem isWeakEquivalence_toUnit_of_factor {Y : SSet.{u}} {f : X ⟶ X'}
    (hf : IsWeakEquivalence f) (x : 𝟙_ SSet.{u} ⟶ X) (q : X ⟶ Y) (h : Y ⟶ X')
    (hY : ContractsToPoint Y) (e : HomotopyClass.mk f = HomotopyClass.mk (q ≫ h)) :
    IsWeakEquivalence (toUnit X) := by
  obtain ⟨v, hv⟩ := hY
  intro W _
  refine ⟨fun a b hab => ?_, fun c => ?_⟩
  · obtain ⟨a, rfl⟩ := HomotopyClass.mk_surjective a
    obtain ⟨b, rfl⟩ := HomotopyClass.mk_surjective b
    have hx : x ≫ toUnit X = 𝟙 (𝟙_ SSet.{u}) := toUnit_unique _ _
    have h' := congrArg (HomotopyClass.precomp x W) hab
    simp only [HomotopyClass.precomp_mk, reassoc_of% hx] at h'
    exact h'
  · obtain ⟨d, hd⟩ := (hf W).2 c
    obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective d
    refine ⟨HomotopyClass.mk (v ≫ h ≫ g), ?_⟩
    rw [← hd, HomotopyClass.precomp_mk, HomotopyClass.precomp_mk]
    have e₁ := HomotopyClass.mk_comp_congr_left e g
    have e₂ := HomotopyClass.mk_comp_congr_left (HomotopyClass.mk_comp_congr_right q hv) (h ≫ g)
    simp only [Category.assoc, Category.comp_id] at e₁ e₂
    rw [e₁, ← e₂, ← toUnit_unique (q ≫ toUnit Y) (toUnit X)]
    simp only [Category.assoc]

/-- A map to a discrete simplicial set whose fibres contract to points is a weak equivalence. -/
theorem isWeakEquivalence_of_contractsToPoint_fibres {I : Type u} {A : SSet.{u}}
    (π : A ⟶ discrete.obj I)
    (h : ∀ i, ContractsToPoint (SSet.DiscreteBase.fibre π i : SSet.{u})) :
    IsWeakEquivalence π := by
  choose v hv using h
  let F := fun i => SSet.DiscreteBase.fibre π i
  let a : I → A.obj (op ⦋0⦌) := fun i => ((v i).app (op ⦋0⦌) PUnit.unit).1
  let s : discrete.obj I ⟶ A :=
    { app := fun n => ↾fun i => A.map (SimplexCategory.const n.unop ⦋0⦌ 0).op (a i)
      naturality := fun n m f => by
        ext i
        exact ((A.map_comp_apply (SimplexCategory.const n.unop ⦋0⦌ 0).op f (a i)).symm).trans
          (congrArg (fun g => A.map g (a i)) (Subsingleton.elim (α := op ⦋0⦌ ⟶ m) _ _)) |>.symm }
  have hs : s ≫ π = 𝟙 _ := by
    ext n i
    exact (discrete_app_map π (SimplexCategory.const n.unop ⦋0⦌ 0).op (a i)).trans
      ((v i).app (op ⦋0⦌) PUnit.unit).2
  have hF : ∀ i, (F i).ι ≫ π ≫ s = toUnit _ ≫ v i ≫ (F i).ι := fun i => by
    ext n x
    change A.map _ (a (π.app n x.1)) = ((v i).app n PUnit.unit).1
    rw [show π.app n x.1 = i from x.2]
    exact congrArg Subtype.val
      (NatTrans.naturality_apply (v i) (SimplexCategory.const n.unop ⦋0⦌ 0).op PUnit.unit).symm
  intro W _
  refine ⟨fun c d hcd => ?_, fun c => ?_⟩
  · obtain ⟨c, rfl⟩ := HomotopyClass.mk_surjective c
    obtain ⟨d, rfl⟩ := HomotopyClass.mk_surjective d
    have h' := congrArg (HomotopyClass.precomp s W) hcd
    simp only [HomotopyClass.precomp_mk, reassoc_of% hs] at h'
    exact h'
  · obtain ⟨g, rfl⟩ := HomotopyClass.mk_surjective c
    refine ⟨HomotopyClass.mk (s ≫ g), ?_⟩
    rw [HomotopyClass.precomp_mk]
    refine (HomotopyClass.mk_eq_of_homotopy
      (SSet.DiscreteBase.nonempty_homotopy_of_fibres π fun i => ?_).some)
    have e : HomotopyClass.mk ((F i).ι ≫ π ≫ s ≫ g) = HomotopyClass.mk ((F i).ι ≫ g) := by
      have e' := HomotopyClass.mk_comp_congr_left (hv i) ((F i).ι ≫ g)
      simp only [Category.assoc, Category.id_comp] at e'
      rw [← e', reassoc_of% hF i]
    have key : ∀ {B : SSet.{u}} {b b' : B ⟶ W},
        Relation.EqvGen (fun b b' => Nonempty (SSet.Homotopy b b')) b b' →
          Nonempty (SSet.Homotopy b b') := by
      intro B b b' hbb'
      induction hbb' with
      | rel _ _ h => exact h
      | refl f => exact ⟨SSet.RelativeMorphism.Homotopy.refl _⟩
      | symm _ _ _ ih => exact SSet.KanHomotopy.homotopy_symm ih
      | trans _ _ _ _ _ ih₁ ih₂ => exact SSet.KanHomotopy.homotopy_trans ih₁ ih₂
    exact key (HomotopyClass.mk_eq_mk_iff.1 e)

section Pairs

open CobordismProgram.Bisimplicial

variable {T Y : SSet.{u}} (r : ∀ (a l : SimplexCategoryᵒᵖ), T.obj a → Y.obj l → Prop)
  (hT : ∀ {a a' l} (θ : a ⟶ a') (t : T.obj a) (y : Y.obj l), r a l t y → r a' l (T.map θ t) y)
  (hY : ∀ {a l l'} (η : l ⟶ l') (t : T.obj a) (y : Y.obj l), r a l t y → r a l' t (Y.map η y))

/-- The pairs of related simplices of one dimension. -/
def simplexPairs : (T ⊗ Y : SSet.{u}).Subcomplex where
  obj k := {p | r k k p.1 p.2}
  map θ p hp := hY θ _ _ (hT θ p.1 p.2 hp)

/-- The simplices related to a simplex `t`. -/
def relatedPart {a : SimplexCategoryᵒᵖ} (t : T.obj a) : Y.Subcomplex where
  obj l := {y | r a l t y}
  map η y hy := hY η t y hy

/-- The related pairs whose first member has the dimension `a`. -/
def pairsDegree (a : SimplexCategoryᵒᵖ) : (discrete.obj (T.obj a) ⊗ Y : SSet.{u}).Subcomplex where
  obj l := {p | r a l p.1 p.2}
  map η p hp := hY η p.1 p.2 hp

/-- The bisimplicial set of related pairs. -/
def pairsBisimplicial : SimplexCategoryᵒᵖ ⥤ SSet.{u} where
  obj a := (pairsDegree r hY a : SSet.{u})
  map θ := Subfunctor.lift ((pairsDegree r hY _).ι ≫ discrete.map (T.map θ) ▷ Y) (by
    rintro l _ ⟨p, rfl⟩
    exact hT θ _ _ p.2)
  map_id a := by
    ext l p
    refine Subtype.ext (Prod.ext ?_ rfl)
    change T.map (𝟙 a) p.1.1 = p.1.1
    simp
  map_comp θ η := by
    ext l p
    refine Subtype.ext (Prod.ext ?_ rfl)
    change T.map (θ ≫ η) p.1.1 = T.map η (T.map θ p.1.1)
    simp

/-- The projection of the related pairs to their first members, in every degree. -/
def pairsProjection : pairsBisimplicial r hT hY ⟶ T ⋙ discrete where
  app a := (pairsDegree r hY a).ι ≫ fst _ _
  naturality _ _ _ := rfl

/-- A simplicial set is the diagonal of the bisimplicial set constant in the second direction. -/
def diagConstIso : diag.obj (T ⋙ discrete) ≅ T :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun θ => by
    ext t
    rfl

/-- The diagonal of the related pairs is the simplicial set of pairs of one dimension. -/
def diagPairsIso : diag.obj (pairsBisimplicial r hT hY) ≅ (simplexPairs r hT hY : SSet.{u}) where
  hom :=
    { app := fun k => ↾fun p => ⟨(p.1.1, p.1.2), p.2⟩
      naturality := fun k k' θ => by
        ext p
        rfl }
  inv :=
    { app := fun k => ↾fun p => ⟨(p.1.1, p.1.2), p.2⟩
      naturality := fun k k' θ => by
        ext p
        rfl }

/-- The projection of related pairs is a weak equivalence when the simplices related to each
simplex contract to a point. -/
theorem isWeakEquivalence_simplexPairs_fst
    (h : ∀ (a : SimplexCategoryᵒᵖ) (t : T.obj a),
      ContractsToPoint (relatedPart r hY t : SSet.{u})) :
    IsWeakEquivalence ((simplexPairs r hT hY).ι ≫ fst T Y) := by
  have key : IsWeakEquivalence (diag.map (pairsProjection r hT hY)) := by
    refine isWeakEquivalence_diag_map _ fun a =>
      isWeakEquivalence_of_contractsToPoint_fibres _ fun t => ?_
    refine (h a t).of_retract
      (Subfunctor.lift ((SSet.DiscreteBase.fibre _ t).ι ≫ (pairsDegree r hY a).ι ≫ snd _ _) ?_)
      (Subfunctor.lift (Subfunctor.lift
        (lift ({ app := fun _ => ↾fun _ => t, naturality := fun _ _ _ => rfl } :
          (relatedPart r hY t : SSet.{u}) ⟶ discrete.obj (T.obj a)) (relatedPart r hY t).ι) ?_) ?_)
      ?_
    · rintro l _ ⟨⟨⟨⟨s, y⟩, hp⟩, hs⟩, rfl⟩
      cases hs
      exact hp
    · rintro l _ ⟨y, rfl⟩
      exact y.2
    · rintro l _ ⟨y, rfl⟩
      rfl
    · ext l ⟨⟨⟨s, y⟩, hp⟩, hs⟩
      cases hs
      rfl
  have e : (simplexPairs r hT hY).ι ≫ fst T Y =
      (diagPairsIso r hT hY).inv ≫ diag.map (pairsProjection r hT hY) ≫ diagConstIso.hom := by
    ext k p
    rfl
  rw [e]
  exact (isWeakEquivalence_of_isIso _).comp (key.comp (isWeakEquivalence_of_isIso _))

/-- The projection of related pairs to their second members is a weak equivalence when the
simplices related to each simplex contract to a point. -/
theorem isWeakEquivalence_simplexPairs_snd
    (h : ∀ (l : SimplexCategoryᵒᵖ) (y : Y.obj l),
      ContractsToPoint (relatedPart (T := Y) (Y := T) (fun l a y t => r a l t y)
        (fun θ y t => hT θ t y) y : SSet.{u})) :
    IsWeakEquivalence ((simplexPairs r hT hY).ι ≫ snd T Y) := by
  let swapped := simplexPairs (T := Y) (Y := T) (fun l a y t => r a l t y)
    (fun η y t => hY η t y) (fun θ y t => hT θ t y)
  let φ : (simplexPairs r hT hY : SSet.{u}) ⟶ (swapped : SSet.{u}) :=
    Subfunctor.lift ((simplexPairs r hT hY).ι ≫ lift (snd T Y) (fst T Y)) (by
      rintro k _ ⟨p, rfl⟩
      exact p.2)
  have : IsIso φ := by
    refine ⟨Subfunctor.lift (swapped.ι ≫ lift (snd Y T) (fst Y T)) ?_, ?_, ?_⟩
    · rintro k _ ⟨p, rfl⟩
      exact p.2
    · ext k p
      rfl
    · ext k p
      rfl
  exact (isWeakEquivalence_of_isIso φ).comp (isWeakEquivalence_simplexPairs_fst _ _ _ h)

end Pairs

end HigherCat
