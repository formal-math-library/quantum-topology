import Canon.Lemmas.InfinityCat.LabelledFamiliesMonoidal

/-!
# Families of endomorphisms of a unit object

A commutative monoid `A` is a symmetric monoidal category with one object, the unit, whose
endomorphisms are the elements of `A`.  Its families form a category over pointed finite sets:
a morphism is a pointed map with an element of `A` at every point of the target.  The nerve is
a symmetric monoidal infinity-category.  Its pointed objects are the elements of `A`, the maps
from the unit to itself: they form the category of elements of a functor to sets, in which the
element `0` is initial.

## Main definitions and results

* `InfinityCat.EndFam A`, `InfinityCat.EndFam.proj A`
* `InfinityCat.EndFam.Fibre A n`, `InfinityCat.EndFam.fibreIso`
* `InfinityCat.EndFam.isSymmetricMonoidal_proj`
* `InfinityCat.EndFam.pointings A`: the functor of the pointings.
-/

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

/-- A pointed finite set, as a family of copies of the unit object. -/
@[ext]
structure EndFam (A : Type) : Type where
  /-- The number of members. -/
  card : ℕ

namespace EndFam

variable {A B : Type} [AddCommMonoid A] [AddCommMonoid B]

/-- A morphism of families: a pointed map and an endomorphism at every member of the target. -/
@[ext]
structure Hom (X Y : EndFam A) : Type where
  /-- The pointed map. -/
  map : Fin X.card → Option (Fin Y.card)
  /-- The endomorphisms at the members of the target. -/
  lab : Fin Y.card → A

/-- The category of families: endomorphisms are pushed forward and added. -/
instance category : Category.{0} (EndFam A) where
  Hom := Hom
  id X := ⟨some, 0⟩
  comp f g := ⟨fun a => (f.map a).bind g.map, g.lab + SumFam.push g.map f.lab⟩
  id_comp {X Y} f := Hom.ext rfl (by
    change f.lab + SumFam.push f.map 0 = f.lab
    rw [LabFam.push_zero, add_zero])
  comp_id {X Y} f := Hom.ext (funext fun a => Option.bind_fun_some (f.map a)) (by
    change 0 + SumFam.push some f.lab = f.lab
    rw [SumFam.push_some, zero_add])
  assoc {X Y Z W} f g h := Hom.ext (funext fun a => Option.bind_assoc _ _ _) (by
    change h.lab + SumFam.push h.map (g.lab + SumFam.push g.map f.lab) =
      h.lab + SumFam.push h.map g.lab + SumFam.push (fun b => (g.map b).bind h.map) f.lab
    rw [LabFam.push_add, SumFam.push_bind, add_assoc])

/-- Two morphisms are equal when their pointed maps and their endomorphisms are. -/
theorem hom_ext {X Y : EndFam A} {f g : X ⟶ Y} (h : f.map = g.map) (h' : f.lab = g.lab) :
    f = g :=
  Hom.ext h h'

variable (A) in
/-- The functor to pointed finite sets. -/
def index : EndFam A ⥤ FinPtd.{0} where
  obj X := FinPtd.of X.card
  map f := f.map

variable (A) in
/-- The map of nerves to the nerve of pointed finite sets. -/
def proj : nerve (EndFam A) ⟶ NFin.{0} :=
  nerveMap (index A)

/-- A map of monoids gives a functor of families. -/
def mapLab (φ : A →+ B) : EndFam A ⥤ EndFam B where
  obj X := ⟨X.card⟩
  map f := ⟨f.map, fun b => φ (f.lab b)⟩
  map_id X := hom_ext rfl (funext fun _ => φ.map_zero)
  map_comp {X Y Z} f g := hom_ext rfl (funext fun c => by
    change φ (g.lab c + SumFam.push g.map f.lab c) =
      φ (g.lab c) + SumFam.push g.map (fun b => φ (f.lab b)) c
    rw [map_add, LabFam.push_map])

/-- A morphism without endomorphisms, over a pointed map. -/
abbrev ofMap {X Y : EndFam A} (α : Fin X.card → Option (Fin Y.card)) : X ⟶ Y := ⟨α, 0⟩

/-- Following a morphism without endomorphisms keeps the endomorphisms. -/
theorem lab_comp_of_eq_zero {X Y Z : EndFam A} (f : X ⟶ Y) (hf : f.lab = 0) (g : Y ⟶ Z) :
    (f ≫ g).lab = g.lab := by
  change g.lab + SumFam.push g.map f.lab = g.lab
  rw [hf, LabFam.push_zero, add_zero]

/-- A morphism without endomorphisms is coCartesian. -/
theorem isCoCartesianEdge_mk₁ {X Y : EndFam A} (f : X ⟶ Y) (hf : f.lab = 0) :
    IsCoCartesianEdge (proj A) (ComposableArrows.mk₁ f) := by
  refine (isCoCartesianEdge_nerveMap_mk₁_iff (index A) f).2 fun Z g u hu => ?_
  refine ⟨⟨u, g.lab⟩, ⟨rfl, hom_ext hu (lab_comp_of_eq_zero f hf _)⟩, fun h hh => ?_⟩
  exact hom_ext hh.1 ((lab_comp_of_eq_zero f hf h).symm.trans (congrArg Hom.lab hh.2))

/-- If no element of `A` but `0` has a negative, a coCartesian morphism has no
endomorphisms. -/
theorem lab_eq_zero_of_isCoCartesianEdge (hA : ∀ a b : A, a + b = 0 → a = 0) {X Y : EndFam A}
    (f : X ⟶ Y) (h : IsCoCartesianEdge (proj A) (ComposableArrows.mk₁ f)) : f.lab = 0 := by
  obtain ⟨e, ⟨he, hfe⟩, -⟩ := (isCoCartesianEdge_nerveMap_mk₁_iff (index A) f).1 h
    (ofMap f.map) (𝟙 _) (Category.comp_id _)
  have he' : e.map = some := he
  funext b
  have h' : e.lab b + SumFam.push e.map f.lab b = 0 := congrFun (congrArg Hom.lab hfe) b
  rw [he', SumFam.push_some, add_comm] at h'
  exact hA _ _ h'

/-- A map of monoids keeps coCartesian edges, if no element but `0` has a negative. -/
theorem isCoCartesianEdge_mapLab (φ : A →+ B) (hA : ∀ a b : A, a + b = 0 → a = 0)
    (e : (nerve (EndFam A)) _⦋1⦌) (he : IsCoCartesianEdge (proj A) e) :
    IsCoCartesianEdge (proj B) ((nerveMap (mapLab φ)).app _ e) := by
  obtain ⟨X, Y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  rw [nerveMap_app_mk₁]
  refine isCoCartesianEdge_mk₁ _ (funext fun b => ?_)
  exact (congrArg φ (congrFun (lab_eq_zero_of_isCoCartesianEdge hA f he) b)).trans φ.map_zero

/-- The nerve of the families is a coCartesian fibration over pointed finite sets. -/
theorem isCoCartesianFibration_proj : IsCoCartesianFibration (proj A) := by
  refine ⟨innerFibration_nerveMap (index A), fun x f hxf => ?_⟩
  obtain ⟨c, b, α, rfl⟩ := ComposableArrows.mk₁_surjective f
  obtain ⟨X, rfl⟩ := ComposableArrows.mk₀_surjective x
  obtain rfl : c = (index A).obj X := congrArg (fun s : ComposableArrows FinPtd 0 => s.obj 0) hxf
  exact ⟨ComposableArrows.mk₁ (ofMap (X := X) (Y := ⟨b.card⟩) α), ComposableArrows.ext₀ rfl,
    nerveMap_app_mk₁ (index A) (ofMap (X := X) (Y := ⟨b.card⟩) α), isCoCartesianEdge_mk₁ _ rfl⟩

/-! ### The fibres -/

/-- The one family of `n` members. -/
structure Fibre (A : Type) (n : ℕ) : Type where

/-- The endomorphisms of the family of `n` members: `n` elements, added. -/
instance Fibre.category (n : ℕ) : Category.{0} (Fibre A n) where
  Hom _ _ := Fin n → A
  id _ := 0
  comp := fun (f g : Fin n → A) => g + f
  id_comp := fun (f : Fin n → A) => add_zero f
  comp_id := fun (f : Fin n → A) => zero_add f
  assoc := fun (f g h : Fin n → A) => (add_assoc h g f).symm

/-- Two families of `n` members are equal. -/
instance Fibre.subsingleton (n : ℕ) : Subsingleton (Fibre A n) :=
  ⟨fun _ _ => rfl⟩

/-- The inclusion of the families of `n` members. -/
def fibreIncl (n : ℕ) : Fibre A n ⥤ EndFam A where
  obj _ := ⟨n⟩
  map f := ⟨some, f⟩
  map_comp := fun (f g : Fin n → A) => hom_ext rfl
    (show g + f = g + SumFam.push some f by rw [SumFam.push_some])

/-- The inclusion of the families of `n` members is faithful. -/
instance fibreIncl_faithful (n : ℕ) : (fibreIncl (A := A) n).Faithful where
  map_injective h := congrArg Hom.lab h

/-- The inclusion of the families of `n` members lies over the point `{*, 1, …, n}`. -/
theorem fibreIncl_comp_index (n : ℕ) :
    fibreIncl (A := A) n ⋙ index A = (Functor.const _).obj (FinPtd.of n) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ =>
    ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The nerve of the inclusion takes values in the fibre. -/
theorem range_nerveMap_fibreIncl_le (n : ℕ) :
    Subcomplex.range (nerveMap (fibreIncl (A := A) n)) ≤ fibre (proj A) (NFin.pt n) :=
  range_le_fibre (proj A) _ _ ((congrArg nerveMap (fibreIncl_comp_index n)).trans
    (nerveMap_const (J := Fibre A n) (FinPtd.of.{0} n)))

/-- The nerve of the endomorphisms of the family of `n` members is the fibre. -/
noncomputable def fibreIso (n : ℕ) :
    nerve (Fibre A n) ≅ (fibre (proj A) (NFin.pt n) : SSet.{0}) :=
  haveI : IsIso (Subcomplex.lift (nerveMap (fibreIncl (A := A) n))
      (range_nerveMap_fibreIncl_le n)) :=
    isIso_lift_nerveMap (fibreIncl (A := A) n) (fun _ _ _ => Subsingleton.elim _ _) _ _
      (fun y hy => by
        obtain ⟨φ, hφ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
        obtain ⟨⟨m⟩, rfl⟩ := ComposableArrows.mk₀_surjective y
        obtain rfl : m = n :=
          (congrArg (fun s : ComposableArrows FinPtd.{0} 0 => (s.obj 0).down) hφ).symm
        exact ⟨ComposableArrows.mk₀ ⟨⟩, nerveMap_app_mk₀ _ _⟩)
      (fun y hy => by
        obtain ⟨ψ, hψ⟩ := (Subcomplex.mem_ofSimplex_obj_iff _ _).1 hy
        obtain ⟨⟨m₁⟩, ⟨m₂⟩, f, rfl⟩ := ComposableArrows.mk₁_surjective y
        have h1 : (NFin.{0}).map ψ.op (NFin.pt n) = ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) :=
          ComposableArrows.ext₁ rfl rfl (by simp; rfl)
        have hp : ComposableArrows.mk₁ (𝟙 (FinPtd.of.{0} n)) =
            ComposableArrows.mk₁ ((index A).map f) :=
          h1.symm.trans (hψ.trans (nerveMap_app_mk₁ (index A) f))
        obtain ⟨h₁, h₂, hf⟩ := (mk₁_eq_mk₁_iff _ _).1 hp
        obtain rfl : n = m₁ := congrArg ULift.down h₁
        obtain rfl : n = m₂ := congrArg ULift.down h₂
        have hf' : f.map = some :=
          (hf.trans ((Category.id_comp _).trans (Category.comp_id _))).symm
        refine ⟨ComposableArrows.mk₁ (X₀ := (⟨⟩ : Fibre A n)) (X₁ := (⟨⟩ : Fibre A n)) f.lab, ?_⟩
        exact (nerveMap_app_mk₁ _ _).trans (congrArg ComposableArrows.mk₁ (hom_ext hf'.symm rfl)))
  asIso (Subcomplex.lift (nerveMap (fibreIncl (A := A) n)) (range_nerveMap_fibreIncl_le n))

/-- The isomorphism onto the fibre followed by the inclusion is the nerve of the inclusion. -/
theorem fibreIso_hom_ι (n : ℕ) :
    (fibreIso (A := A) n).hom ≫ (fibre (proj A) (NFin.pt n)).ι = nerveMap (fibreIncl n) :=
  rfl

/-! ### Segal's condition -/

/-- Pushforward along a pointed map. -/
def pushFunctor {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) : Fibre A m ⥤ Fibre A k where
  obj _ := ⟨⟩
  map f := SumFam.push α f
  map_id _ := LabFam.push_zero α
  map_comp f g := LabFam.push_add α g f

/-- The morphisms from families to their pushforwards. -/
def pushTransformation {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    fibreIncl (A := A) m ⟶ pushFunctor α ⋙ fibreIncl k where
  app _ := ofMap α
  naturality _ _ f := hom_ext (funext fun a => (Option.bind_fun_some (α a)).symm)
    (show (0 : Fin k → A) + SumFam.push α (f : Fin m → A) =
        SumFam.push α (f : Fin m → A) + SumFam.push some (0 : Fin k → A) by
      rw [SumFam.push_some, zero_add, add_zero])

/-- The transformation to the pushforwards along `α` lies over `α`. -/
theorem transformationFunctor_pushTransformation_comp_index {m k : ℕ}
    (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    transformationFunctor (pushTransformation (A := A) α) ⋙ index A =
      CategoryTheory.Prod.fst (Fin 2) (Fibre A m) ⋙ ComposableArrows.mk₁ α := by
  refine CategoryTheory.Functor.hext ?_ ?_
  · rintro ⟨i, x⟩
    fin_cases i <;> rfl
  · rintro ⟨i, x⟩ ⟨j, y⟩ ⟨f, g⟩
    fin_cases i <;> fin_cases j
    · exact heq_of_eq rfl
    · exact heq_of_eq (funext fun a => Option.bind_fun_some (α a))
    · exact absurd (show (1 : Fin 2) ≤ 0 from leOfHom f) (by decide)
    · exact heq_of_eq rfl

/-- The map between fibres given by pushforward. -/
noncomputable def pushMap {m k : ℕ} (α : FinPtd.of.{0} m ⟶ FinPtd.of k) :
    (fibre (proj A) (NFin.pt m) : SSet.{0}) ⟶ fibre (proj A) (NFin.pt k) :=
  (fibreIso m).inv ≫ nerveMap (pushFunctor α) ≫ (fibreIso k).hom

/-- The families of endomorphisms form a symmetric monoidal infinity-category. -/
instance isSymmetricMonoidal_proj : IsSymmetricMonoidal (proj A) where
  isCoCartesianFibration := isCoCartesianFibration_proj
  segal n := by
    refine ⟨fun i => pushMap (m := n) (k := 1) (FinPtd.rho.{0} n i),
      fun i => isAssociatedFunctor_of_transformation (index A) _ _ (pushTransformation _)
        (fibreIso n) (fibreIso_hom_ι n) (fibreIso 1) (fibreIso_hom_ι 1)
        (transformationFunctor_pushTransformation_comp_index _)
        (fun _ => isCoCartesianEdge_mk₁ _ rfl), ?_⟩
    have hI := isIso_pi_lift_nerveMap_eval (fun _ : Fin n => Fibre A 1)
    let M : Fibre A n ⥤ ∀ _ : Fin n, Fibre A 1 :=
      Functor.pi' fun i => pushFunctor (FinPtd.rho.{0} n i)
    have hM : IsIso (nerveMap M) := isIso_nerveMap_of_bijective _
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun z => ⟨⟨⟩, Subsingleton.elim _ _⟩⟩
      fun x y => ⟨fun f g h => funext fun i =>
          (SumFam.push_rho i f 0).symm.trans ((congrFun (congrFun h i) 0).trans
            (SumFam.push_rho i g 0)),
        fun φ => ⟨fun i => φ i 0, funext fun i => funext fun b => by
          obtain rfl : b = 0 := Subsingleton.elim _ _
          exact SumFam.push_rho i _ 0⟩⟩
    have h1 : (Pi.lift fun i : Fin n => nerveMap (pushFunctor (A := A) (FinPtd.rho.{0} n i))) =
        nerveMap M ≫ Pi.lift fun i => nerveMap (Pi.eval _ i) := by
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      rw [Category.assoc, Pi.lift_π, Pi.lift_π]
      rfl
    have h2 : (Pi.lift fun i : Fin n => pushMap (A := A) (m := n) (k := 1)
          (FinPtd.rho.{0} n i)) =
        (fibreIso n).inv ≫ (nerveMap M ≫ Pi.lift fun i => nerveMap (Pi.eval _ i)) ≫
          Limits.Pi.map (fun _ : Fin n => (fibreIso (A := A) 1).hom) := by
      rw [← h1]
      refine Limits.Pi.hom_ext _ _ fun i => ?_
      simp [pushMap]
    rw [h2]
    have : InnerFibration (proj A) := (isCoCartesianFibration_proj (A := A)).1
    exact isEquivalence_of_isIso _

/-! ### The pointings -/

variable (A) in
/-- The pointings of the members of a family: an endomorphism of the unit at each member,
pushed forward and then followed by the endomorphisms of a morphism. -/
def pointings : EndFam A ⥤ Type where
  obj X := Fin X.card → A
  map f := ↾fun D => f.lab + SumFam.push f.map D
  map_id X := by
    refine ConcreteCategory.hom_ext _ _ fun D => ?_
    change (0 : Fin X.card → A) + SumFam.push some D = D
    rw [SumFam.push_some, zero_add]
  map_comp {X Y Z} f g := by
    refine ConcreteCategory.hom_ext _ _ fun D => ?_
    change (g.lab + SumFam.push g.map f.lab) + SumFam.push (fun a => (f.map a).bind g.map) D =
      g.lab + SumFam.push g.map (f.lab + SumFam.push f.map D)
    rw [LabFam.push_add, SumFam.push_bind, add_assoc]

end EndFam

end InfinityCat
