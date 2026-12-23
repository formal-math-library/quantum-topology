import Canon.InfinityCat.DifferentialGradedNerve
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.UnderVertex.Basic
import Canon.Lemmas.LanglandsSpectral.LS.Cotangent.ArrowFamilies
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The arrows out of an object over diagrams of cycles

In a differential graded category over `ℤ` the families of chains in the morphisms out of an
object `a` map to the arrows out of `a` in the differential graded nerve, naturally over every
diagram of cycles of degree zero under a given object.  Over a single object this is a bijection
onto the fibre.

## Main definitions and results

* `LanglandsSpectral.familiesSpace a`: the simplicial sets of families.
* `LanglandsSpectral.arrowsOn`, `LanglandsSpectral.arrowsMap`: the maps over a diagram and over
  a part of one.
* `LanglandsSpectral.isIso_fibreArrows`: the bijection onto a fibre.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  InfinityCat InfinityCat.DGNerve EnrichedDGCategory

namespace LanglandsSpectral

variable {C : Type (u + 1)} [EnrichedDGCategory.{u} ℤ C] (a : C)

/-- The simplicial set of families in the morphisms out of `a`, functorially in cycles. -/
def familiesSpace : ZeroCycles ℤ C ⥤ SSet.{u + 1} :=
  homFunctor a ⋙ chainFamilies ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ _ _).obj
      (AddCommGrpCat.uliftFunctor.{u + 1, u} ⋙ forget AddCommGrpCat.{u + 1})

/-- An object, as a vertex of the differential graded nerve. -/
abbrev dgVertex : (dgNerve ℤ C : SSet.{u + 1}) _⦋0⦌ :=
  (nerveToDGNerve ℤ C).app _ (ComposableArrows.mk₀ (ZeroCycles.mk a))

variable {J : Type (u + 1)} [Category.{u + 1} J] (G : J ⥤ ZeroCycles ℤ C) {Z : ZeroCycles ℤ C}

/-- The string of a diagram along a chain. -/
abbrev stringAlong {n : ℕ} (σ : ComposableArrows J n) : ComposableArrows (ZeroCycles ℤ C) n :=
  σ ⋙ G

/-- A diagram of cycles, as a map to the differential graded nerve. -/
def diagramMap : (nerve J : SSet.{u + 1}) ⟶ dgNerve ℤ C where
  app n := ↾fun σ => (nerveToDGNerve ℤ C).app n (stringAlong G (n := n.unop.len) σ)
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun σ =>
    NatTrans.naturality_apply (nerveToDGNerve ℤ C) θ (stringAlong G σ)

/-- A cone of cycles over a chain of the diagram. -/
def IsConeAlong {n : ℕ} (σ : ComposableArrows J n) (e : ∀ j, Z ⟶ (stringAlong G σ).obj j) :
    Prop :=
  ∀ i j (h : i ≤ j), e i ≫ G.map (σ.map (homOfLE h)) = e j

variable {G} {a}

/-- The images of a family along a cone are compatible. -/
theorem isCompatible_images {n : ℕ} {σ : ComposableArrows J n}
    {e : ∀ j, Z ⟶ (stringAlong G σ).obj j} (he : IsConeAlong G σ e)
    (φ : familySubgroup (hom (k := ℤ) a Z.as) ⦋n⦌) :
    IsCompatible a (stringAlong G σ) fun j => mapFamily (postCycle a (e j)) ⦋n⦌ φ :=
  isCompatible_of_mapFamily_eq fun i j h => congrArg (fun f => mapFamily f ⦋n⦌ φ)
    (((homFunctor a).map_comp _ _).symm.trans (congrArg (homFunctor a).map (he i j h)))

variable (a)

/-- The arrow out of `a` of a family and a cone over a chain of the diagram. -/
def arrowAlong {n : ℕ} (σ : ComposableArrows J n) {e : ∀ j, Z ⟶ (stringAlong G σ).obj j}
    (he : IsConeAlong G σ e) (φ : familySubgroup (hom (k := ℤ) a Z.as) ⦋n⦌) :
    (underVertex (dgVertex a)) _⦋n⦌ :=
  ⟨arrowSimplex a (stringAlong G σ) _ (isCompatible_images he φ), Simplex.ext_point rfl⟩

/-- The restriction of a cone along a map of simplices is a cone. -/
theorem IsConeAlong.restrict {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) {σ : ComposableArrows J n}
    {e : ∀ j, Z ⟶ (stringAlong G σ).obj j} (he : IsConeAlong G σ e) :
    IsConeAlong G ((nerve J).map θ.op σ) fun j => e (θ.toOrderHom j) :=
  fun _ _ h => he _ _ (θ.toOrderHom.monotone h)

/-- The arrow of a family is natural in the chain. -/
theorem arrowAlong_map {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (σ : ComposableArrows J n)
    {e : ∀ j, Z ⟶ (stringAlong G σ).obj j} (he : IsConeAlong G σ e)
    (φ : familySubgroup (hom (k := ℤ) a Z.as) ⦋n⦌) :
    arrowAlong a ((nerve J).map θ.op σ) (he.restrict θ) (restrictFamily θ φ) =
      (underVertex (dgVertex a)).map θ.op (arrowAlong a σ he φ) :=
  Subtype.ext (arrowSimplex.map_cons (isCompatible_images he φ) θ).symm

variable (G)

/-- A cone of cycles over the objects of a part of the diagram. -/
structure PartCone (Z : ZeroCycles ℤ C) (P : Set J) where
  /-- The legs. -/
  leg : ∀ i, i ∈ P → (Z ⟶ G.obj i)
  /-- The legs commute with the diagram. -/
  leg_map : ∀ {i j} (hi : i ∈ P) (hj : j ∈ P) (f : i ⟶ j), leg i hi ≫ G.map f = leg j hj

variable {G}

/-- The legs of a cone along a chain in its part form a cone along it. -/
theorem PartCone.isConeAlong {P : Set J} (η : PartCone G Z P) {n : ℕ} (σ : ComposableArrows J n)
    (h : ∀ i, σ.obj i ∈ P) : IsConeAlong G σ fun j => η.leg _ (h j) :=
  fun _ _ _ => η.leg_map _ _ _

variable {P : Set J} {S : (nerve J).Subcomplex}
  (hS : ∀ {n : ℕ} (σ : (S : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
    (σ.1 : ComposableArrows J n).obj i ∈ P)

/-- **Families map to the arrows over a part of a diagram of cycles under their object.** -/
def arrowsOn (η : PartCone G Z P) :
    (S : SSet.{u + 1}) ⊗ (familiesSpace a).obj Z ⟶ underVertex (dgVertex a) where
  app n := ↾fun z => arrowAlong a (n := n.unop.len) z.1.1
    (η.isConeAlong z.1.1 (hS z.1)) z.2.down
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z =>
    arrowAlong_map a θ.unop z.1.1 (η.isConeAlong z.1.1 (hS z.1)) z.2.down

/-- The arrows of families lie over the diagram. -/
theorem arrowsOn_forget (η : PartCone G Z P) :
    arrowsOn a @hS η ≫ underVertex.forget (dgVertex a) = fst _ _ ≫ S.ι ≫ diagramMap G :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    arrowSimplex.map_tailFace (isCompatible_images
      (η.isConeAlong z.1.1 (hS z.1)) z.2.down)

/-- The composite of a cone with a map to its object. -/
abbrev PartCone.precomp {Z' : ZeroCycles ℤ C} (f : Z' ⟶ Z) (η : PartCone G Z P) :
    PartCone G Z' P where
  leg i hi := f ≫ η.leg i hi
  leg_map hi hj g := (Category.assoc _ _ _).trans (congrArg (f ≫ ·) (η.leg_map hi hj g))

/-- A cone restricted to a smaller part. -/
abbrev PartCone.restrict {Q : Set J} (h : Q ⊆ P) (η : PartCone G Z P) : PartCone G Z Q where
  leg i hi := η.leg i (h hi)
  leg_map _ _ g := η.leg_map _ _ g

/-- **The arrows are natural in the object of the cone.** -/
theorem map_arrowsOn {Z' : ZeroCycles ℤ C} (f : Z' ⟶ Z) (η : PartCone G Z P) :
    (S : SSet.{u + 1}) ◁ (familiesSpace a).map f ≫ arrowsOn a @hS η =
      arrowsOn a @hS (η.precomp f) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (arrowSimplex.congr rfl (heq_of_eq (funext fun j =>
      (congrArg (fun g => mapFamily g ⦋n.unop.len⦌ z.2.down)
        ((homFunctor a).map_comp f (η.leg _ (hS z.1 j)))).symm))
      (isCompatible_images (η.isConeAlong z.1.1 (hS z.1))
        (mapFamily ((homFunctor a).map f) ⦋n.unop.len⦌ z.2.down))
      (isCompatible_images ((η.precomp f).isConeAlong z.1.1 (hS z.1)) z.2.down))

/-- The arrows restrict along inclusions of parts. -/
theorem homOfLE_arrowsOn {Q : Set J} {S' : (nerve J).Subcomplex} (h : S' ≤ S) (hQ : Q ⊆ P)
    (hS' : ∀ {n : ℕ} (σ : (S' : SSet.{u + 1}) _⦋n⦌) (i : Fin (n + 1)),
      (σ.1 : ComposableArrows J n).obj i ∈ Q) (η : PartCone G Z P) :
    SSet.Subcomplex.homOfLE h ▷ (familiesSpace a).obj Z ≫ arrowsOn a @hS η =
      arrowsOn a @hS' (η.restrict hQ) :=
  rfl

variable (G)

/-- The legs of a cone along a chain form a cone along it. -/
theorem isConeAlong_app (η : (Functor.const J).obj Z ⟶ G) {n : ℕ} (σ : ComposableArrows J n) :
    IsConeAlong G σ fun j => η.app (σ.obj j) :=
  fun _ _ _ => (η.naturality _).symm.trans (Category.id_comp _)

/-- Families map to the arrows over the whole of a diagram under their object. -/
def arrowsMap (η : (Functor.const J).obj Z ⟶ G) :
    (nerve J : SSet.{u + 1}) ⊗ (familiesSpace a).obj Z ⟶ underVertex (dgVertex a) where
  app n := ↾fun z => arrowAlong a (n := n.unop.len) z.1 (isConeAlong_app G η z.1) z.2.down
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z =>
    arrowAlong_map a θ.unop z.1 (isConeAlong_app G η z.1) z.2.down

/-- The arrows of families lie over the diagram. -/
theorem arrowsMap_forget (η : (Functor.const J).obj Z ⟶ G) :
    arrowsMap a G η ≫ underVertex.forget (dgVertex a) = fst _ _ ≫ diagramMap G :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun z =>
    arrowSimplex.map_tailFace (isCompatible_images (isConeAlong_app G η z.1) z.2.down)

variable {G}

/-- The arrow of a family over one object. -/
def pointArrow {n : ℕ} (X : ZeroCycles ℤ C) (ψ : familySubgroup (hom (k := ℤ) a X.as) ⦋n⦌) :
    (underVertex (dgVertex a)) _⦋n⦌ :=
  ⟨arrowSimplex a (arrowSimplex.constString n X) _ (arrowSimplex.isCompatible_const ψ),
    Simplex.ext_point rfl⟩

/-- The arrow over one object is natural. -/
theorem pointArrow_map {n n' : ℕ} (θ : ⦋n'⦌ ⟶ ⦋n⦌) (X : ZeroCycles ℤ C)
    (ψ : familySubgroup (hom (k := ℤ) a X.as) ⦋n⦌) :
    pointArrow a X (restrictFamily θ ψ) =
      (underVertex (dgVertex a)).map θ.op (pointArrow a X ψ) :=
  Subtype.ext (arrowSimplex.map_cons (arrowSimplex.isCompatible_const ψ) θ).symm

/-- An object, as a vertex of the differential graded nerve through the nerve of cycles. -/
abbrev cycleVertex (X : ZeroCycles ℤ C) : (dgNerve ℤ C : SSet.{u + 1}) _⦋0⦌ :=
  (nerveToDGNerve ℤ C).app _ (ComposableArrows.mk₀ X)

/-- The arrows of families over one object. -/
def fibreArrows (X : ZeroCycles ℤ C) : (familiesSpace a).obj X ⟶ underVertex (dgVertex a) where
  app _ := ↾fun z => pointArrow a X z.down
  naturality _ _ θ := ConcreteCategory.hom_ext _ _ fun z => pointArrow_map a θ.unop X z.down

/-- The string of a degenerate simplex of one object is constant. -/
theorem map_cycleVertex {n : ℕ} (X : ZeroCycles ℤ C) (θ : ⦋n⦌ ⟶ ⦋0⦌) :
    (dgNerve ℤ C).map θ.op (cycleVertex X) =
      Simplex.map (stringSimplex (arrowSimplex.constString n X)) (OrderHom.id) :=
  (NatTrans.naturality_apply (nerveToDGNerve ℤ C) θ.op (ComposableArrows.mk₀ X)).symm

/-- The arrows over one object lie over it. -/
theorem fibreArrows_forget (X : ZeroCycles ℤ C) :
    fibreArrows a X ≫ underVertex.forget (dgVertex a) = SSet.const (cycleVertex X) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z =>
    (arrowSimplex.map_tailFace (arrowSimplex.isCompatible_const z.down)).trans
      (map_cycleVertex X (SimplexCategory.const n.unop ⦋0⦌ 0)).symm

/-- **The families are the fibre of the arrows out of `a`.** -/
theorem isIso_fibreArrows (X : ZeroCycles ℤ C) :
    IsIso (pullback.lift (fibreArrows a X)
      (SSet.stdSimplex.isTerminalObj₀.from ((familiesSpace a).obj X))
      ((fibreArrows_forget a X).trans (SSet.comp_const _ _).symm) :
        (familiesSpace a).obj X ⟶
          pullback (underVertex.forget (dgVertex a)) (SSet.const (X := Δ[0]) (cycleVertex X))) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  rw [isIso_iff_bijective]
  refine ⟨fun z z' h => ?_, fun w => ?_⟩
  · have h' : ∀ y : ((familiesSpace a).obj X).obj n,
        (pullback.fst (underVertex.forget (dgVertex a)) (SSet.const (cycleVertex X))).app n
          ((pullback.lift (fibreArrows a X)
            (SSet.stdSimplex.isTerminalObj₀.from ((familiesSpace a).obj X))
            ((fibreArrows_forget a X).trans (SSet.comp_const _ _).symm)).app n y) =
          (fibreArrows a X).app n y := fun y =>
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (fibreArrows a X)
        (SSet.stdSimplex.isTerminalObj₀.from ((familiesSpace a).obj X))
        ((fibreArrows_forget a X).trans (SSet.comp_const _ _).symm)) n) y
    exact ULift.ext _ _ (arrowSimplex.const_injective (congrArg Subtype.val
      ((h' z).symm.trans ((congrArg _ h).trans (h' z')))))
  · let x := (pullback.fst (underVertex.forget (dgVertex a))
      (SSet.const (X := Δ[0]) (cycleVertex X))).app n w
    have hx : (underVertex.forget (dgVertex a)).app n x =
        (dgNerve ℤ C).map (SimplexCategory.const n.unop ⦋0⦌ 0).op (cycleVertex X) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
        (f := underVertex.forget (dgVertex a)) (g := SSet.const (X := Δ[0]) (cycleVertex X))) n) w
    obtain ⟨ψ, hψ⟩ := arrowSimplex.exists_of_const (a := a) (X := X) x.1
      (congrFun (congrArg Simplex.obj x.2) 0)
      (hx.trans (map_cycleVertex X (SimplexCategory.const n.unop ⦋0⦌ 0)))
    let z : ((familiesSpace a).obj X).obj n := ULift.up ψ
    refine ⟨z, InfinityCat.app_ext_of_isPullback (IsPullback.of_hasPullback
      (underVertex.forget (dgVertex a)) (SSet.const (X := Δ[0]) (cycleVertex X))) ?_ ?_⟩
    · exact (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.lift_fst (fibreArrows a X)
        (SSet.stdSimplex.isTerminalObj₀.from ((familiesSpace a).obj X))
        ((fibreArrows_forget a X).trans (SSet.comp_const _ _).symm)) n) z).trans
          (Subtype.ext hψ : (fibreArrows a X).app n z = x)
    · exact (SSet.stdSimplex.objEquiv (m := n)).injective
        (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The string along a constant chain is constant. -/
theorem stringAlong_const {n : ℕ} (θ : ⦋n⦌ ⟶ ⦋0⦌) (j : J) :
    stringAlong G ((nerve J).map θ.op (ComposableArrows.mk₀ j)) =
      arrowSimplex.constString n (G.obj j) :=
  CategoryTheory.Functor.ext (fun _ => rfl) fun i k h => by
    change G.map ((ComposableArrows.mk₀ j).map (θ.toOrderHom.monotone.functor.map h)) =
      eqToHom rfl ≫ 𝟙 (G.obj j) ≫ eqToHom rfl
    rw [Subsingleton.elim (θ.toOrderHom.monotone.functor.map h)
        (eqToHom (Subsingleton.elim (α := Fin 1) _ _))]
    rw [eqToHom_map, eqToHom_map, Category.id_comp, eqToHom_trans]
    rfl

/-- **At a vertex the arrows over a part are those over its object.** -/
theorem lift_arrowsOn (η : PartCone G Z P) (v : (S : SSet.{u + 1}) _⦋0⦌) (j : J)
    (hv : v.1 = ComposableArrows.mk₀ j) (hj : j ∈ P) :
    lift (SSet.const v) (𝟙 ((familiesSpace a).obj Z)) ≫ arrowsOn a @hS η =
      (familiesSpace a).map (η.leg j hj) ≫ fibreArrows a (G.obj j) := by
  obtain ⟨v, hvS⟩ := v
  obtain rfl : v = ComposableArrows.mk₀ j := hv
  exact SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (arrowSimplex.congr (stringAlong_const (SimplexCategory.const n.unop ⦋0⦌ 0) j) HEq.rfl
      (isCompatible_images (η.isConeAlong _ fun _ => hj) z.down)
      (arrowSimplex.isCompatible_const
        (mapFamily (postCycle a (η.leg j hj)) ⦋n.unop.len⦌ z.down)))

/-- **At a vertex the arrows over a diagram are those over its object.** -/
theorem lift_arrowsMap (η : (Functor.const J).obj Z ⟶ G) (j : J) :
    lift (SSet.const (X := (familiesSpace a).obj Z) (ComposableArrows.mk₀ j : (nerve J) _⦋0⦌))
        (𝟙 _) ≫ arrowsMap a G η =
      (familiesSpace a).map (η.app j) ≫ fibreArrows a (G.obj j) :=
  SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun z => Subtype.ext
    (arrowSimplex.congr (stringAlong_const (SimplexCategory.const n.unop ⦋0⦌ 0) j) HEq.rfl
      (isCompatible_images (isConeAlong_app G η _) z.down)
      (arrowSimplex.isCompatible_const
        (mapFamily (postCycle a (η.app j)) ⦋n.unop.len⦌ z.down)))

end LanglandsSpectral

end
