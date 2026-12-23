import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.Links2.Proofs.GraphModule.Conjugation
import Canon.Lemmas.Ostrik.Existence.GraphFunctor
import Canon.Published2.GraphModule.Duality
import Mathlib.Combinatorics.Graph.Simple

/-!
# The endofunctor of a finite graph and its pairing with itself

The construction of module categories from finite graphs uses simple graphs and families of
finite-dimensional complex vector spaces indexed by the vertices.  Its endofunctor takes at every
vertex the product of the spaces at the neighbours, and real weights `c` of the directed edges give
a cup, a cap and a pairing of the endofunctor with itself.

The official endofunctor belongs to any graph with finitely many edges at each vertex, and its cup
and cap have a matrix for each two vertices.  A simple graph is a graph in which all indices are
vertices and two neighbours have one edge, so that the matrices of the weights have one entry.
Families indexed by the vertices are then the same as families indexed by all indices.  Conjugation
by this equivalence carries the official endofunctor, cup, cap and self-duality to those of the
construction.  The matrices of the cup are the weights `c`, and those of the cap are `-c`.

## Main definitions

* `Published2.Links.GraphModule.families`: the equivalence of the two kinds of families.
* `Published2.Links.GraphModule.weights`: the weights as matrices.

## Main statements

* `Published2.Links.GraphModule.graphFunctorIso_hom_π`,
  `Published2.Links.GraphModule.graphEndoIso_hom_π`
* `Published2.Links.GraphModule.cupNat_comp`, `Published2.Links.GraphModule.cup_comp`
* `Published2.Links.GraphModule.capNat_eq`, `Published2.Links.GraphModule.cap_eq`
* `Published2.Links.GraphModule.exactPairing_eq`
-/

open CategoryTheory Limits MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped Graph

namespace Published2.Links.GraphModule

open Published2.GraphModule (Edges)
open TensorCat.Ostrik.GraphModule (Fam cupNat capNat)

attribute [local instance] Abelian.hasFiniteBiproducts endofunctorMonoidalCategory

section Biproducts

variable {J C : Type*} [Category C] [HasZeroMorphisms C] {f g : J → C} [HasBiproduct f]
  [HasBiproduct g] {P Q : C}

/-- A map to a direct sum, followed by a direct sum of maps and a projection. -/
theorem lift_map_π (p : ∀ j, P ⟶ f j) (q : ∀ j, f j ⟶ g j) (j : J) :
    (biproduct.lift p ≫ biproduct.map q) ≫ biproduct.π g j = p j ≫ q j := by
  simp

/-- A map to a direct sum, followed by direct sums of maps and of identities and a projection. -/
theorem lift_map_map_π (p : ∀ j, P ⟶ f j) (q : ∀ j, f j ⟶ g j) (j : J) :
    ((biproduct.lift p ≫ biproduct.map q) ≫ biproduct.map fun j => 𝟙 (g j)) ≫ biproduct.π g j =
      p j ≫ q j := by
  simp

/-- The inclusion of a summand, followed by direct sums of maps and of identities and a map from the
direct sum. -/
theorem comp_map_map_desc (i : P ⟶ ⨁ f) (q : ∀ j, f j ⟶ g j) (h : ∀ j, g j ⟶ Q) {j : J}
    {s : f j ⟶ P} (hs : s ≫ i = biproduct.ι f j) :
    s ≫ ((i ≫ biproduct.map q) ≫ biproduct.map fun j => 𝟙 (g j)) ≫ biproduct.desc h =
      q j ≫ h j := by
  simp [reassoc_of% hs]

end Biproducts

/-! ### The graph of a simple graph -/

section Graph

variable {I : Type} (Gr : SimpleGraph I)

/-- The simple graph as a graph. -/
abbrev graph : Graph I (Sym2 I) := .ofSimpleGraph Gr

/-- All indices are vertices. -/
theorem mem_vertices (i : I) : i ∈ V(graph Gr) :=
  trivial

variable {Gr}

/-- The ends of an edge are neighbours. -/
theorem adj {i j : V(graph Gr)} (e : Edges (graph Gr) i j) : Gr.Adj j.1 i.1 :=
  ((Graph.ofSimpleGraph_adj_iff i.1 j.1).1 ⟨e.1, e.2⟩).symm

/-- There is at most one edge between two vertices. -/
instance (i j : V(graph Gr)) : Subsingleton (Edges (graph Gr) i j) :=
  ⟨fun e f => Subtype.ext (e.2.1.trans f.2.1.symm)⟩

/-- The edge between two neighbours. -/
def edge {i j : V(graph Gr)} (h : Gr.Adj j.1 i.1) : Edges (graph Gr) i j :=
  ⟨s(i.1, j.1), rfl, h.symm⟩

/-- An edge from `i` to `j`, seen as an edge from `j` to `i`. -/
def back {i j : V(graph Gr)} (e : Edges (graph Gr) i j) : Edges (graph Gr) j i :=
  edge (adj e).symm

/-- A sum over the edges between two neighbours has one term. -/
theorem finsum_edges {A : Type*} [AddCommMonoid A] {i j : V(graph Gr)} (e : Edges (graph Gr) i j)
    (φ : Edges (graph Gr) j i → A) : ∑ᶠ f, φ f = φ (back e) :=
  finsum_eq_single _ _ fun _ h => absurd (Subsingleton.elim _ _) h

variable (Gr)

/-- The neighbours of a vertex are the ends of the edges at this vertex. -/
def edgeEquiv (i : V(graph Gr)) : {v // Gr.Adj v i.1} ≃ Σ j, Edges (graph Gr) i j where
  toFun v := ⟨⟨v.1, mem_vertices Gr v⟩, edge v.2⟩
  invFun s := ⟨s.1.1, adj s.2⟩
  left_inv _ := rfl
  right_inv _ := Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _))

instance [Finite I] (i : V(graph Gr)) : Finite (Σ j, Edges (graph Gr) i j) :=
  .of_equiv _ (edgeEquiv Gr i)

/-- **Families.**  The families of objects indexed by all indices are equivalent to the families
indexed by the vertices of the graph: the object at a vertex stays the same. -/
def families (C : Type*) [Category C] : (Discrete I ⥤ C) ≌ (Discrete V(graph Gr) ⥤ C) where
  functor := (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun v => ⟨v.1⟩)
  inverse := (Functor.whiskeringLeft _ _ _).obj (Discrete.functor fun i => ⟨⟨i, mem_vertices Gr i⟩⟩)
  unitIso := NatIso.ofComponents fun x => Discrete.natIso fun i => Iso.refl (x.obj i)
  counitIso := NatIso.ofComponents fun x => Discrete.natIso fun v => Iso.refl (x.obj v)

instance (C : Type*) [Category C] [Preadditive C] : (families Gr C).functor.Additive where
  map_add := rfl

instance (k C : Type*) [CommRing k] [Category C] [Preadditive C] [Linear k C] :
    (families Gr C).functor.Linear k where
  map_smul _ _ := rfl

/-- The weights `c` of the directed edges as matrices: the matrix for two neighbours `i` and `j` has
the one entry `c i j`. -/
def weights (c : I → I → ℝ) (i j : V(graph Gr)) :
    Matrix (Edges (graph Gr) i j) (Edges (graph Gr) j i) ℂ :=
  .of fun _ _ => c i.1 j.1

end Graph

variable {I : Type} [Fintype I] [DecidableEq I] (Gr : SimpleGraph I)

/-! ### Products and direct sums -/

/-- The projection of the product of the spaces at the neighbours of a vertex to the space at the
end of an edge. -/
def proj (x : Fam I) (i : V(graph Gr)) (s : Σ j, Edges (graph Gr) i j) :
    FGModuleCat.of ℂ (∀ v : {v // Gr.Adj v i.1}, x.obj ⟨v⟩) ⟶ x.obj ⟨s.1.1⟩ :=
  FGModuleCat.ofHom (LinearMap.proj (φ := fun v : {v // Gr.Adj v i.1} => x.obj ⟨v⟩)
    ((edgeEquiv Gr i).symm s))

/-- The inclusion of the space at the end of an edge into the product of the spaces at the
neighbours of a vertex. -/
def single (x : Fam I) (i : V(graph Gr)) (s : Σ j, Edges (graph Gr) i j) :
    x.obj ⟨s.1.1⟩ ⟶ FGModuleCat.of ℂ (∀ v : {v // Gr.Adj v i.1}, x.obj ⟨v⟩) :=
  FGModuleCat.ofHom (LinearMap.single ℂ (fun v : {v // Gr.Adj v i.1} => x.obj ⟨v⟩)
    ((edgeEquiv Gr i).symm s))

/-- The inclusions and projections of the product compose like those of the direct sum. -/
theorem single_proj (x : Fam I) (i : V(graph Gr)) (s t : Σ j, Edges (graph Gr) i j) :
    single Gr x i s ≫ proj Gr x i t =
      biproduct.ι (fun s : Σ j, Edges (graph Gr) i j => x.obj ⟨s.1.1⟩) s ≫
        biproduct.π (fun s : Σ j, Edges (graph Gr) i j => x.obj ⟨s.1.1⟩) t := by
  obtain rfl | h := eq_or_ne s t
  · rw [biproduct.ι_π_self]
    ext a
    exact Pi.single_eq_same (M := fun v : {v // Gr.Adj v i.1} => x.obj ⟨v⟩)
      ((edgeEquiv Gr i).symm s) a
  · rw [biproduct.ι_π_ne _ h]
    ext a
    exact Pi.single_eq_of_ne (M := fun v : {v // Gr.Adj v i.1} => x.obj ⟨v⟩)
      ((edgeEquiv Gr i).symm.injective.ne h.symm) a

/-- The product of the spaces at the neighbours of a vertex is the direct sum over the edges at this
vertex. -/
noncomputable def vertexIso (x : Fam I) (i : V(graph Gr)) :
    FGModuleCat.of ℂ (∀ v : {v // Gr.Adj v i.1}, x.obj ⟨v⟩) ≅
      ⨁ fun s : Σ j, Edges (graph Gr) i j => x.obj ⟨s.1.1⟩ where
  hom := biproduct.lift (proj Gr x i)
  inv := biproduct.desc (single Gr x i)
  hom_inv_id := by
    have h (t) : biproduct.desc (single Gr x i) ≫ proj Gr x i t =
        biproduct.π (fun s : Σ j, Edges (graph Gr) i j => x.obj ⟨s.1.1⟩) t :=
      biproduct.hom_ext' _ _ fun s => by rw [biproduct.ι_desc_assoc, single_proj]
    refine ConcreteCategory.hom_ext _ _ fun a => funext fun v => ?_
    refine ConcreteCategory.congr_hom (?_ : (biproduct.lift (proj Gr x i) ≫
      biproduct.desc (single Gr x i)) ≫ proj Gr x i (edgeEquiv Gr i v) = proj Gr x i _) a
    rw [Category.assoc, h, biproduct.lift_π]
  inv_hom_id := by
    refine biproduct.hom_ext' _ _ fun s => biproduct.hom_ext _ _ fun t => ?_
    rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.lift_π, Category.comp_id, single_proj]

/-- Maps from the product of the spaces at the neighbours are determined by their restrictions. -/
theorem hom_ext_single {x : Fam I} {i : V(graph Gr)} {Z : FGModuleCat.{0} ℂ}
    {f g : FGModuleCat.of ℂ (∀ v : {v // Gr.Adj v i.1}, x.obj ⟨v⟩) ⟶ Z}
    (h : ∀ s, single Gr x i s ≫ f = single Gr x i s ≫ g) : f = g := by
  rw [← cancel_epi (vertexIso Gr x i).inv]
  exact biproduct.hom_ext' _ _ fun s => by
    simpa only [vertexIso, biproduct.ι_desc_assoc] using h s

/-! ### The endofunctor -/

/-- The endofunctor of a finite simple graph on families of finite-dimensional complex vector spaces
is isomorphic to the conjugate of the official one. -/
noncomputable def graphFunctorIso : TensorCat.Ostrik.GraphModule.graphFunctor Gr ≅
    (families Gr _).functor ⋙
      Published2.GraphModule.graphFunctor (graph Gr) (C := FGModuleCat.{0} ℂ) ⋙
        (families Gr _).inverse :=
  NatIso.ofComponents (fun x => Discrete.natIso fun w => vertexIso Gr x ⟨w.as, mem_vertices Gr _⟩)
    fun {x y} f => by
      ext ⟨w⟩ : 2
      refine biproduct.hom_ext (f := fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j =>
        y.obj ⟨s.1.1⟩) _ _ fun s => ?_
      refine Eq.trans ?_ (lift_map_π (proj Gr x _) (fun s => f.app ⟨s.1.1⟩) s).symm
      exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (biproduct.lift_π (proj Gr y _) s))

/-- **The endofunctor of a graph.**  For every finite simple graph the natural isomorphism
`graphFunctorIso` from the endofunctor of the proofs to the conjugate of
`Published2.GraphModule.graphFunctor`, with values in the finite-dimensional complex vector spaces,
takes at every vertex the projections of the product over the neighbours to the projections of the
direct sum over the edges. -/
theorem graphFunctorIso_hom_π (x : Fam I) (w : I)
    (s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j) :
    ((graphFunctorIso Gr).hom.app x).app ⟨w⟩ ≫ biproduct.π
      (fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j => x.obj ⟨s.1.1⟩) s = proj Gr x _ s :=
  biproduct.lift_π _ _

/-- The square of the endofunctor of the proofs is isomorphic to the conjugate of the square of the
official one. -/
noncomputable def squareIso : TensorCat.Ostrik.GraphModule.graphFunctor Gr ⋙
      TensorCat.Ostrik.GraphModule.graphFunctor Gr ≅
    (families Gr _).functor ⋙ (Published2.GraphModule.graphFunctor (graph Gr) ⋙
      Published2.GraphModule.graphFunctor (graph Gr) (C := FGModuleCat.{0} ℂ)) ⋙
        (families Gr _).inverse :=
  NatIso.hcomp (graphFunctorIso Gr) (graphFunctorIso Gr) ≪≫ conjComp (families Gr _) _ _

/-- On the squares of the endofunctors the isomorphism takes the projections to a walk of length two
to each other. -/
theorem squareIso_hom_π (x : Fam I) (w : I) (s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j)
    (t : Σ l, Edges (graph Gr) s.1 l) :
    (((squareIso Gr).hom.app x).app ⟨w⟩ ≫ biproduct.π
      (fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j =>
        ⨁ fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) s) ≫
      biproduct.π (fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) t =
    proj Gr ((TensorCat.Ostrik.GraphModule.graphFunctor Gr).obj x) _ s ≫ proj Gr x s.1 t :=
  (congrArg (· ≫ _) (lift_map_map_π
    (proj Gr ((TensorCat.Ostrik.GraphModule.graphFunctor Gr).obj x) _)
    (fun s => biproduct.lift (proj Gr x s.1)) s)).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (biproduct.lift_π _ t)))

/-- The conjugation of linear endofunctors by the equivalence of the families. -/
noncomputable abbrev conj : LinearEndofunctor ℂ (Discrete V(graph Gr) ⥤ FGModuleCat.{0} ℂ) ⥤
    LinearEndofunctor ℂ (Fam I) :=
  conjEndofunctor (families Gr _)

/-- The isomorphism of the endofunctors of a graph as an isomorphism in the category of linear
endofunctors. -/
noncomputable def graphEndoIso : TensorCat.Ostrik.GraphModule.graphEndo Gr ≅
    (conj Gr).obj (Published2.GraphModule.graphEndo (graph Gr) ℂ (FGModuleCat.{0} ℂ)) :=
  ObjectProperty.isoMk _ (graphFunctorIso Gr)

/-- **The endofunctor of a graph as a linear endofunctor.**  For every finite simple graph the
object which the graph gives in the category of linear endofunctors is isomorphic to the conjugate
of the official one, and the isomorphism takes at every vertex the projections of the product over
the neighbours to the projections of the direct sum over the edges. -/
theorem graphEndoIso_hom_π (x : Fam I) (w : I)
    (s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j) :
    ((graphEndoIso Gr).hom.hom.app x).app ⟨w⟩ ≫ biproduct.π
      (fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j => x.obj ⟨s.1.1⟩) s = proj Gr x _ s :=
  graphFunctorIso_hom_π Gr x w s

/-! ### Cup, cap and pairing -/

/-- **The cup of a weighted graph.**  For every finite simple graph with real weights `c` the cup of
the proofs, followed by the isomorphism of the squares, is the conjugate of the official cup with
the weights `c`. -/
theorem cupNat_comp (c : I → I → ℝ) :
    cupNat Gr c ≫ (squareIso Gr).hom = (families Gr _).unit ≫
      Functor.whiskerLeft (families Gr _).functor (Functor.whiskerRight
        (Published2.GraphModule.cup (graph Gr) (weights Gr c)) (families Gr _).inverse) := by
  ext x ⟨w⟩ : 4
  refine biproduct.hom_ext (f := fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j =>
    ⨁ fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) _ _ fun s => biproduct.hom_ext _ _
      fun t => ?_
  have h : (biproduct.lift (f := fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j =>
      ⨁ fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) (fun s => ∑ᶠ f, (c w s.1 : ℂ) •
        biproduct.ι (fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) ⟨_, f⟩) ≫
      biproduct.π _ s) ≫ biproduct.π _ t =
      (c w s.1 : ℂ) • (single Gr x s.1 ⟨_, back s.2⟩ ≫ proj Gr x s.1 t) := by
    rw [biproduct.lift_π, finsum_edges s.2, single_proj, Linear.smul_comp]
  refine Eq.trans ?_ ((congrArg (fun f => (f ≫ _) ≫ _) (Category.id_comp _)).trans h).symm
  refine ((congrArg (· ≫ _) (Category.assoc _ _ _)).trans ((Category.assoc _ _ _).trans
    (congrArg (((cupNat Gr c).app x).app ⟨w⟩ ≫ ·) (squareIso_hom_π Gr x w s t)))).trans ?_
  rfl

/-- **The cup in the category of linear endofunctors.**  For every finite simple graph with real
weights `c` the cup of the proofs, followed by the square of the isomorphism, is the conjugate of
the official cup with the weights `c`. -/
theorem cup_comp (c : I → I → ℝ) :
    TensorCat.Ostrik.GraphModule.cup Gr c ≫ ((graphEndoIso Gr).hom ⊗ₘ (graphEndoIso Gr).hom) ≫
        μ (conj Gr) _ _ =
      ε (conj Gr) ≫ (conj Gr).map
        (ObjectProperty.homMk (Published2.GraphModule.cup (graph Gr) (weights Gr c))) :=
  ObjectProperty.hom_ext _ (cupNat_comp Gr c)

variable [DecidableRel Gr.Adj]

/-- The cap of the proofs on the summand of a neighbour. -/
theorem capMap_single (c : I → I → ℝ) (V : I → Type) [∀ u, AddCommGroup (V u)]
    [∀ u, Module ℂ (V u)] (w : I) (v : {v // Gr.Adj v w}) (u : ∀ z : {z // Gr.Adj z v.1}, V z) :
    TensorCat.Ostrik.GraphModule.capMap Gr c V w
      (Pi.single (M := fun v : {v // Gr.Adj v w} => ∀ z : {z // Gr.Adj z v.1}, V z) v u) =
        -(c w v : ℂ) • u ⟨w, v.2.symm⟩ := by
  refine (Finset.sum_eq_single v (fun v' _ hv => ?_) fun h => absurd (Finset.mem_univ _) h).trans ?_
  · rw [Pi.single_eq_of_ne hv, Pi.zero_apply, smul_zero]
  · rw [Pi.single_eq_same]

/-- **The cap of a weighted graph.**  For every finite simple graph with real weights `c` the cap of
the proofs is the isomorphism of the squares, followed by the conjugate of the official cap with the
weights `-c`. -/
theorem capNat_eq (c : I → I → ℝ) : capNat Gr c =
    (squareIso Gr).hom ≫ Functor.whiskerLeft (families Gr _).functor (Functor.whiskerRight
      (Published2.GraphModule.cap (graph Gr) (-weights Gr c)) (families Gr _).inverse) ≫
        (families Gr _).unitInv := by
  refine Eq.symm ?_
  ext x ⟨w⟩ : 4
  refine hom_ext_single Gr (x := (TensorCat.Ostrik.GraphModule.graphFunctor Gr).obj x)
    (i := ⟨w, mem_vertices Gr w⟩) fun s => ?_
  have h : single Gr ((TensorCat.Ostrik.GraphModule.graphFunctor Gr).obj x) _ s ≫
      ((squareIso Gr).hom.app x).app ⟨w⟩ ≫ biproduct.desc
        (f := fun s : Σ j, Edges (graph Gr) ⟨w, mem_vertices Gr w⟩ j =>
          ⨁ fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) (fun s => ∑ᶠ f, -(c w s.1 : ℂ) •
        biproduct.π (fun t : Σ l, Edges (graph Gr) s.1 l => x.obj ⟨t.1.1⟩) ⟨_, f⟩) =
      -(c w s.1 : ℂ) • proj Gr x s.1 ⟨_, back s.2⟩ := by
    refine (comp_map_map_desc
      (vertexIso Gr ((TensorCat.Ostrik.GraphModule.graphFunctor Gr).obj x) _).hom
      (fun s => biproduct.lift (proj Gr x s.1)) _ ?_).trans ?_
    · rw [← Iso.eq_comp_inv]
      exact (biproduct.ι_desc _ _).symm
    · rw [finsum_edges s.2]
      exact (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (_ • ·) (biproduct.lift_π _ _))
  refine Eq.trans (congrArg (_ ≫ ·) (congrArg (_ ≫ ·) (Category.comp_id _))) (h.trans ?_)
  exact ConcreteCategory.hom_ext _ _ fun u =>
    (capMap_single Gr c (fun u => x.obj ⟨u⟩) w ((edgeEquiv Gr _).symm s) u).symm

/-- **The cap in the category of linear endofunctors.**  For every finite simple graph with real
weights `c` the cap of the proofs is the square of the isomorphism, followed by the conjugate of the
official cap with the weights `-c`. -/
theorem cap_eq (c : I → I → ℝ) : TensorCat.Ostrik.GraphModule.cap Gr c =
    ((graphEndoIso Gr).hom ⊗ₘ (graphEndoIso Gr).hom) ≫ μ (conj Gr) _ _ ≫ (conj Gr).map (Y := 𝟙_ _)
      (ObjectProperty.homMk (Published2.GraphModule.cap (graph Gr) (-weights Gr c))) ≫
        η (conj Gr) :=
  ObjectProperty.hom_ext _ ((capNat_eq Gr c).trans (Category.assoc _ _ _))

/-- There are finitely many edges between two vertices. -/
@[instance_reducible]
noncomputable def fintypeEdges {I : Type} (Gr : SimpleGraph I) (i j : V(graph Gr)) :
    Fintype (Edges (graph Gr) i j) :=
  @Fintype.ofFinite _ Finite.of_subsingleton

attribute [local instance] fintypeEdges

omit [Fintype I] [DecidableRel Gr.Adj] in
/-- The condition of the proofs on the weights is the official one for the matrices `c` of the cup
and `-c` of the cap. -/
theorem weights_mul_neg {c : I → I → ℝ} (hc : ∀ w v, Gr.Adj v w → c w v * c v w = -1)
    (i j : V(graph Gr)) : weights Gr c i j * (-weights Gr c) j i = 1 := by
  ext e f
  rw [Matrix.mul_apply, ← finsum_eq_sum_of_fintype, finsum_edges e, Subsingleton.elim f e,
    Matrix.one_apply_eq]
  refine (mul_neg _ _).trans ?_
  rw [weights, weights, Matrix.of_apply, Matrix.of_apply, ← Complex.ofReal_mul, hc _ _ (adj e),
    Complex.ofReal_neg, Complex.ofReal_one, neg_neg]

/-- **The self-duality of a weighted graph.**  For every finite simple graph with real weights `c`
such that `c i j * c j i = -1` on the edges, the pairing of the endofunctor of the proofs with
itself is the image of the official self-duality, with the matrices `c` and `-c`, under the
conjugation and the isomorphism of the endofunctors. -/
theorem exactPairing_eq {c : I → I → ℝ} (hc : ∀ w v, Gr.Adj v w → c w v * c v w = -1) :
    TensorCat.Ostrik.GraphModule.exactPairing Gr hc =
      letI F := Published2.GraphModule.graphEndo (graph Gr) ℂ (FGModuleCat.{0} ℂ)
      letI : ExactPairing F F := Published2.GraphModule.selfDual (weights_mul_neg Gr hc)
      letI := Functor.Monoidal.mapExactPairing (conj Gr) F F
      exactPairingCongr (graphEndoIso Gr) (graphEndoIso Gr) := by
  have ext {p q : ExactPairing (TensorCat.Ostrik.GraphModule.graphEndo Gr)
      (TensorCat.Ostrik.GraphModule.graphEndo Gr)} (h : p.coevaluation' = q.coevaluation')
      (h' : p.evaluation' = q.evaluation') : p = q := by
    cases p; cases q; congr
  refine ext ?_ ?_
  · have h := cup_comp Gr c =≫ (δ (conj Gr) _ _ ≫ _ ◁ (graphEndoIso Gr).inv ≫
      (graphEndoIso Gr).inv ▷ _)
    simp only [Category.assoc, Functor.Monoidal.μ_δ_assoc, tensorHom_def, whiskerLeft_hom_inv_assoc,
      hom_inv_whiskerRight, Category.comp_id] at h
    refine h.trans ?_
    simp only [← Category.assoc]
    rfl
  · refine (cap_eq Gr c).trans ?_
    simp only [tensorHom_def', Category.assoc]
    rfl

end Published2.Links.GraphModule
