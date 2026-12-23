/-
Vertices, edges and 2-simplices of the operadic nerve of a topological category.
-/
import Mathlib.Topology.Homotopy.TopCat.ZerothHomotopy
import Canon.FactorizationHomology.SurfaceOperad
import Canon.Lemmas.InfinityCat.CoherentTriangle
import Canon.Lemmas.InfinityCat.CoherentOver
import Canon.Lemmas.FactorizationHomology.Invariant
import Canon.Lemmas.FactorizationHomology.MfldOperad

/-!
# Cells of the operadic nerve of a topological category

For a topological category `C` with underlying sets and maps `U`, the operadic nerve
`InfinityCat.OperadicNerve U hC` is the homotopy coherent nerve of the topological category of
finite families of objects of `C`.  This file builds its cells of low dimension.

* `OperadicNerve.Fam.copies U hC n d`: the family of `n` copies of an object `d`;
  `OperadicNerve.Fam.Hom.ofCopies α f`: the morphism between families of copies with index
  map `α` and components `f i`; `Fam.Hom.continuous_ofCopies`: continuity in a parameter.
* `OperadicNerve.Fam.empty`, `OperadicNerve.Fam.pair X Y`, `OperadicNerve.Fam.triple X Y Z`:
  the families of no, two and three given objects; `Fam.Hom.ofEmpty X`: the morphism from the
  empty family; `Fam.Hom.ofIndexed α f`: the morphism of
  families with index map `α` and components `f i`, with its composites and its continuity in
  a parameter.
* `OperadicNerve.Fam.pathEdge γ`: the edge of the space of morphisms given by a path.
* `OperadicNerve.vertex X`, `OperadicNerve.edge f`: the vertex of a family and the edge of a
  morphism of families, with the faces of edges and the image under the structure map.
* `OperadicNerve.triangle f g γ`: the 2-simplex of two composable morphisms `f`, `g` and a
  path `γ` from a third morphism `h` to `f ≫ g`, with its faces `edge f`, `edge g`, `edge h`.
* `OperadicNerve.homotopy γ`: the 2-simplex of a path between two morphisms.
* `OperadicNerve.family_map_edge`, `OperadicNerve.family_map_triangle`: the vertices of these
  simplices.
-/

universe u

open CategoryTheory Simplicial Opposite

namespace InfinityCat

namespace OperadicNerve

variable {C : Type (u + 1)} [Category.{u} C] [∀ X Y : C, TopologicalSpace (X ⟶ Y)]
  {U : C ⥤ Type u} {hC : ∀ X Y Z : C, Continuous fun p : (X ⟶ Y) × (Y ⟶ Z) => p.1 ≫ p.2}

namespace Fam

variable (U hC) in
/-- The family of `n` copies of an object `d`. -/
abbrev copies (n : ℕ) (d : C) : Fam U hC :=
  ⟨n, fun _ => d⟩

/-- The morphism from `m` copies of an object `d` to `n` copies of an object `e` that sends
the `i`-th copy into the `α i`-th copy by the morphism `f i`; the underlying maps of the `f i`
are injective, and those of `f i` and `f i'` have disjoint images when `i ≠ i'` go to the same
copy. -/
def Hom.ofCopies {m n : ℕ} {d e : C} (α : Fin m → Fin n) (f : Fin m → (d ⟶ e))
    (hinj : ∀ i, Function.Injective (U.map (f i)))
    (hdisj : ∀ i i', i ≠ i' → α i = α i' →
      Disjoint (Set.range (U.map (f i))) (Set.range (U.map (f i')))) :
    copies U hC m d ⟶ copies U hC n e :=
  ⟨fun i => Sum.inr ⟨α i, f i⟩, fun i j g h => by
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hg
    exact hinj i, fun i i' j g g' hii' h h' => by
    obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hg
    obtain ⟨hj, hg'⟩ := Sigma.mk.inj (Sum.inr.inj h')
    obtain rfl := eq_of_heq hg'
    exact hdisj i i' hii' hj.symm⟩

/-- The index map of a morphism between families of copies. -/
theorem Hom.index_ofCopies {m n : ℕ} {d e : C} (α : Fin m → Fin n) (f : Fin m → (d ⟶ e))
    (hinj hdisj) (i : Fin m) :
    Hom.index (Hom.ofCopies (U := U) (hC := hC) α f hinj hdisj) i = some (α i) :=
  rfl

/-- Morphisms between families of copies with the same index map and the same components are
equal. -/
theorem Hom.ofCopies_congr {m n : ℕ} {d e : C} {α α' : Fin m → Fin n}
    {f f' : Fin m → (d ⟶ e)}
    (hα : α = α') (hf : f = f') (hinj hdisj hinj' hdisj') :
    Hom.ofCopies (U := U) (hC := hC) α f hinj hdisj = Hom.ofCopies α' f' hinj' hdisj' := by
  subst hα hf
  rfl

/-- The composite of two morphisms between families of copies. -/
theorem Hom.ofCopies_comp {l m n : ℕ} {c d e : C} (α : Fin l → Fin m) (f : Fin l → (c ⟶ d))
    (β : Fin m → Fin n) (g : Fin m → (d ⟶ e)) (hinj hdisj hinj' hdisj' hinj'' hdisj'') :
    Hom.ofCopies (U := U) (hC := hC) α f hinj hdisj ≫ Hom.ofCopies β g hinj' hdisj' =
      Hom.ofCopies (β ∘ α) (fun i => f i ≫ g (α i)) hinj'' hdisj'' :=
  rfl

/-- The identity of a family of copies. -/
theorem Hom.ofCopies_id {n : ℕ} {d : C} (hinj hdisj) :
    Hom.ofCopies (U := U) (hC := hC) (id : Fin n → Fin n) (fun _ => 𝟙 d) hinj hdisj = 𝟙 _ :=
  rfl

/-- A family of morphisms between families of copies with a fixed index map is continuous as
soon as its components are. -/
theorem Hom.continuous_ofCopies {T : Type*} [TopologicalSpace T] {m n : ℕ} {d e : C}
    (α : Fin m → Fin n) (f : T → Fin m → (d ⟶ e))
    (hinj : ∀ t i, Function.Injective (U.map (f t i)))
    (hdisj : ∀ t i i', i ≠ i' → α i = α i' →
      Disjoint (Set.range (U.map (f t i))) (Set.range (U.map (f t i'))))
    (hf : ∀ i, Continuous fun t => f t i) :
    Continuous fun t => Hom.ofCopies (U := U) (hC := hC) α (f t) (hinj t) (hdisj t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact continuous_inr.comp (continuous_sigmaMk.comp (hf i))

variable (U hC) in
/-- The empty family. -/
abbrev empty : Fam U hC :=
  ⟨0, fun i => i.elim0⟩

variable (U hC) in
/-- The family of the two objects `X` and `Y`, in this order. -/
abbrev pair (X Y : C) : Fam U hC :=
  ⟨2, ![X, Y]⟩

variable (U hC) in
/-- The family of the three objects `X`, `Y` and `Z`, in this order. -/
abbrev triple (X Y Z : C) : Fam U hC :=
  ⟨3, ![X, Y, Z]⟩

/-- The morphism from the empty family to a family `X`: it has no component. -/
def Hom.ofEmpty (X : Fam U hC) : empty U hC ⟶ X :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The morphism from the empty family to a family is unique. -/
theorem Hom.eq_ofEmpty {X : Fam U hC} (f : empty U hC ⟶ X) : f = Hom.ofEmpty X :=
  Subtype.ext (funext fun i => i.elim0)

theorem isHom_ofIndexed {X Y : Fam U hC} (α : Fin X.1 → Fin Y.1)
    (f : ∀ i, X.2 i ⟶ Y.2 (α i)) (hinj : ∀ i, Function.Injective (U.map (f i)))
    (hdisj : ∀ i i', i < i' → ∀ (x : U.obj (X.2 i)) (x' : U.obj (X.2 i')),
      (⟨α i, U.map (f i) x⟩ : Σ j, U.obj (Y.2 j)) ≠ ⟨α i', U.map (f i') x'⟩) :
    IsHom fun i => (Sum.inr ⟨α i, f i⟩ : Component X Y i) := by
  have key : ∀ i i', i ≠ i' → ∀ (x : U.obj (X.2 i)) (x' : U.obj (X.2 i')),
      (⟨α i, U.map (f i) x⟩ : Σ j, U.obj (Y.2 j)) ≠ ⟨α i', U.map (f i') x'⟩ := by
    intro i i' hii' x x'
    rcases lt_or_gt_of_ne hii' with h | h
    · exact hdisj i i' h x x'
    · exact (hdisj i' i h x' x).symm
  refine ⟨fun i j g h => ?_, fun i i' j g g' hii' h h' => ?_⟩
  · obtain ⟨rfl, hg⟩ := Sigma.mk.inj (Sum.inr.inj h)
    obtain rfl := eq_of_heq hg
    exact hinj i
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨x', hx'⟩
    refine key i i' hii' x x' ?_
    have e := congrArg (fun p : Σ j : Fin Y.1, (X.2 i ⟶ Y.2 j) =>
      (⟨p.1, U.map p.2 x⟩ : Σ j, U.obj (Y.2 j))) (Sum.inr.inj h)
    have e' := congrArg (fun p : Σ j : Fin Y.1, (X.2 i' ⟶ Y.2 j) =>
      (⟨p.1, U.map p.2 x'⟩ : Σ j, U.obj (Y.2 j))) (Sum.inr.inj h')
    exact e.trans ((congrArg (Sigma.mk j) hx'.symm).trans e'.symm)

/-- The morphism of families that sends the member `X i` into the member `Y (α i)` by the
morphism `f i`: the underlying maps of the `f i` are injective, and no two of them take the
same value in the same member of `Y`. -/
def Hom.ofIndexed {X Y : Fam U hC} (α : Fin X.1 → Fin Y.1) (f : ∀ i, X.2 i ⟶ Y.2 (α i))
    (hinj : ∀ i, Function.Injective (U.map (f i)))
    (hdisj : ∀ i i', i < i' → ∀ (x : U.obj (X.2 i)) (x' : U.obj (X.2 i')),
      (⟨α i, U.map (f i) x⟩ : Σ j, U.obj (Y.2 j)) ≠ ⟨α i', U.map (f i') x'⟩) : X ⟶ Y :=
  ⟨fun i => Sum.inr ⟨α i, f i⟩, isHom_ofIndexed α f hinj hdisj⟩

/-- The index map of a morphism of families given by its components. -/
theorem Hom.index_ofIndexed {X Y : Fam U hC} (α : Fin X.1 → Fin Y.1)
    (f : ∀ i, X.2 i ⟶ Y.2 (α i)) (hinj hdisj) (i : Fin X.1) :
    Hom.index (Hom.ofIndexed α f hinj hdisj) i = some (α i) :=
  rfl

/-- Morphisms of families with the same index map and the same components are equal. -/
theorem Hom.ofIndexed_congr {X Y : Fam U hC} (α : Fin X.1 → Fin Y.1)
    {f f' : ∀ i, X.2 i ⟶ Y.2 (α i)} (h : ∀ i, f i = f' i) (hinj hdisj hinj' hdisj') :
    Hom.ofIndexed α f hinj hdisj = Hom.ofIndexed α f' hinj' hdisj' := by
  obtain rfl : f = f' := funext h
  rfl

/-- The composite of two morphisms of families given by their components. -/
theorem Hom.ofIndexed_comp {X Y Z : Fam U hC} (α : Fin X.1 → Fin Y.1)
    (f : ∀ i, X.2 i ⟶ Y.2 (α i)) (β : Fin Y.1 → Fin Z.1) (g : ∀ j, Y.2 j ⟶ Z.2 (β j))
    (hinj hdisj hinj' hdisj' hinj'' hdisj'') :
    Hom.ofIndexed α f hinj hdisj ≫ Hom.ofIndexed β g hinj' hdisj' =
      Hom.ofIndexed (β ∘ α) (fun i => f i ≫ g (α i)) hinj'' hdisj'' :=
  rfl

/-- The composite of two morphisms of families given by their components, when the composites
of the components are given. -/
theorem Hom.ofIndexed_comp_eq {X Y Z : Fam U hC} (α : Fin X.1 → Fin Y.1)
    (f : ∀ i, X.2 i ⟶ Y.2 (α i)) (hinj hdisj) (β : Fin Y.1 → Fin Z.1)
    (g : ∀ j, Y.2 j ⟶ Z.2 (β j)) (hinj' hdisj') (k : ∀ i, X.2 i ⟶ Z.2 (β (α i)))
    (hinj'' hdisj'') (hk : ∀ i, f i ≫ g (α i) = k i) :
    Hom.ofIndexed α f hinj hdisj ≫ Hom.ofIndexed β g hinj' hdisj' =
      Hom.ofIndexed (β ∘ α) k hinj'' hdisj'' :=
  Subtype.ext (funext fun i =>
    congrArg (fun m => (Sum.inr ⟨β (α i), m⟩ : Component X Z i)) (hk i))

/-- A family of morphisms of families with a fixed index map is continuous as soon as its
components are. -/
theorem Hom.continuous_ofIndexed {T : Type*} [TopologicalSpace T] {X Y : Fam U hC}
    (α : Fin X.1 → Fin Y.1) (f : T → ∀ i, X.2 i ⟶ Y.2 (α i))
    (hinj : ∀ t i, Function.Injective (U.map (f t i)))
    (hdisj : ∀ t i i', i < i' → ∀ (x : U.obj (X.2 i)) (x' : U.obj (X.2 i')),
      (⟨α i, U.map (f t i) x⟩ : Σ j, U.obj (Y.2 j)) ≠ ⟨α i', U.map (f t i') x'⟩)
    (hf : ∀ i, Continuous fun t => f t i) :
    Continuous fun t => Hom.ofIndexed α (f t) (hinj t) (hdisj t) := by
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  exact continuous_inr.comp (continuous_sigmaMk.comp (hf i))

/-- Two values in the same member of a family are different as soon as they are different in
that member. -/
theorem sigma_mk_ne {ι : Type*} {β : ι → Type*} {j : ι} {a b : β j} (h : a ≠ b) :
    (⟨j, a⟩ : Σ j, β j) ≠ ⟨j, b⟩ :=
  fun e => h (eq_of_heq (Sigma.mk.inj e).2)

/-- Two values in different members of a family are different. -/
theorem sigma_mk_ne_of_fst {ι : Type*} {β : ι → Type*} {j j' : ι} (h : j ≠ j') (a : β j)
    (b : β j') : (⟨j, a⟩ : Σ j, β j) ≠ ⟨j', b⟩ :=
  fun e => h (Sigma.mk.inj e).1

/-- The edge of the space of morphisms between two families given by a path of morphisms. -/
noncomputable def pathEdge {X Y : Fam U hC} {f g : X ⟶ Y} (γ : Path f g) :
    (SimplicialCategory.sHom X Y) _⦋1⦌ :=
  (TopCat.toSSetObjEdgeEquiv (X := TopCat.of (X ⟶ Y)).symm (TopCat.pathEquiv.symm γ)).edge

/-- The origin of the edge of a path of morphisms of families. -/
theorem δ_one_pathEdge {X Y : Fam U hC} {f g : X ⟶ Y} (γ : Path f g) :
    (SimplicialCategory.sHom X Y).δ 1 (pathEdge γ) = SimplicialCategory.homEquiv' X Y f := by
  rw [homEquiv'_eq]
  exact (TopCat.toSSetObjEdgeEquiv (X := TopCat.of (X ⟶ Y)).symm
    (TopCat.pathEquiv.symm γ)).src_eq

/-- The end of the edge of a path of morphisms of families. -/
theorem δ_zero_pathEdge {X Y : Fam U hC} {f g : X ⟶ Y} (γ : Path f g) :
    (SimplicialCategory.sHom X Y).δ 0 (pathEdge γ) = SimplicialCategory.homEquiv' X Y g := by
  rw [homEquiv'_eq]
  exact (TopCat.toSSetObjEdgeEquiv (X := TopCat.of (X ⟶ Y)).symm
    (TopCat.pathEquiv.symm γ)).tgt_eq

end Fam

/-- The vertex of the operadic nerve given by a family. -/
noncomputable def vertex (X : Fam U hC) : (OperadicNerve U hC) _⦋0⦌ :=
  (CoherentNerve.ofNerve (Fam U hC)).app (op ⦋0⦌) (nerveEquiv.symm X)

/-- The vertex of a family stands for this family. -/
theorem family_vertex (X : Fam U hC) : family (vertex X) = X :=
  rfl

/-- Every vertex of the operadic nerve is the vertex of the family that it stands for. -/
theorem vertex_family (v : (OperadicNerve U hC) _⦋0⦌) : vertex (family v) = v :=
  CoherentNerve.vertex_ext rfl

/-- The edge of the operadic nerve given by a morphism of families. -/
noncomputable def edge {X Y : Fam U hC} (f : X ⟶ Y) : (OperadicNerve U hC) _⦋1⦌ :=
  (CoherentNerve.ofNerve (Fam U hC)).app (op ⦋1⦌) (ComposableArrows.mk₁ f)

/-- The origin of the edge of a morphism of families is the vertex of its source. -/
theorem δ_one_edge {X Y : Fam U hC} (f : X ⟶ Y) :
    (OperadicNerve U hC).δ 1 (edge f) = vertex X :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (Fam U hC)) (1 : Fin 2)
    (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- The end of the edge of a morphism of families is the vertex of its target. -/
theorem δ_zero_edge {X Y : Fam U hC} (f : X ⟶ Y) :
    (OperadicNerve U hC).δ 0 (edge f) = vertex Y :=
  (SSet.δ_naturality_apply (CoherentNerve.ofNerve (Fam U hC)) (0 : Fin 2)
    (ComposableArrows.mk₁ f)).symm.trans (congrArg _ (ComposableArrows.ext₀ rfl))

/-- Distinct morphisms of families give distinct edges. -/
theorem edge_injective {X Y : Fam U hC} :
    Function.Injective (edge : (X ⟶ Y) → (OperadicNerve U hC) _⦋1⦌) := by
  intro f g h
  have h' : ComposableArrows.mk₁ f = ComposableArrows.mk₁ g :=
    CoherentNerve.ofNerve_app_injective (Fam U hC) (op ⦋1⦌) h
  exact CoherentNerve.hom_eq_of_sigma_mk_eq (congrArg
    (fun F : ComposableArrows (Fam U hC) 1 =>
      (⟨F.obj 0, F.obj 1, F.map (homOfLE (Fin.zero_le (1 : Fin 2)))⟩ :
        Σ A B : Fam U hC, A ⟶ B)) h')

/-- The structure map sends the edge of a morphism of families to the edge of its index map. -/
theorem proj_app_edge {X Y : Fam U hC} (f : X ⟶ Y) :
    (proj U hC).app (op ⦋1⦌) (edge f) =
      ComposableArrows.mk₁ (X₀ := FinPtd.of X.1) (X₁ := FinPtd.of Y.1) (Fam.Hom.index f) :=
  (proj_ofNerve U hC (op ⦋1⦌) (ComposableArrows.mk₁ f)).trans
    (CoherentNerve.mk₁_comp f (Fam.indexFunctor U hC))

/-- The 2-simplex of the operadic nerve given by two composable morphisms of families `f` and
`g`, a third morphism `h` with the origin of `f` and the end of `g`, and a path `γ` from `h` to
the composite `f ≫ g` in the space of morphisms: its edge from the vertex `0` to the vertex `1`
is `f`, its edge from `1` to `2` is `g`, its edge from `0` to `2` is `h`, and `γ` is its
homotopy. -/
noncomputable def triangle {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) : (OperadicNerve U hC) _⦋2⦌ :=
  CoherentNerve.triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)

theorem δ_two_triangle {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) : (OperadicNerve U hC).δ 2 (triangle f g γ) = edge f :=
  CoherentNerve.δ_two_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)

theorem δ_zero_triangle {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) : (OperadicNerve U hC).δ 0 (triangle f g γ) = edge g :=
  CoherentNerve.δ_zero_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)

theorem δ_one_triangle {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) : (OperadicNerve U hC).δ 1 (triangle f g γ) = edge h := by
  refine (CoherentNerve.δ_one_triangle f g (Fam.pathEdge γ) (Fam.δ_zero_pathEdge γ)).trans ?_
  rw [Fam.δ_one_pathEdge, Equiv.symm_apply_apply]
  rfl

/-- The 2-simplex of the operadic nerve given by a path `γ` from a morphism of families `e` to
a morphism `h` with the same origin `X` and end `Y`: its edge from the vertex `0` to the vertex
`1` is `h`, its edge from `1` to `2` is the identity of `Y`, its edge from `0` to `2` is `e`,
and `γ` is its homotopy. -/
noncomputable def homotopy {X Y : Fam U hC} {e h : X ⟶ Y} (γ : Path e h) :
    (OperadicNerve U hC) _⦋2⦌ :=
  triangle h (𝟙 Y) (γ.cast rfl (Category.comp_id h))

theorem δ_two_homotopy {X Y : Fam U hC} {e h : X ⟶ Y} (γ : Path e h) :
    (OperadicNerve U hC).δ 2 (homotopy γ) = edge h :=
  δ_two_triangle _ _ _

theorem δ_zero_homotopy {X Y : Fam U hC} {e h : X ⟶ Y} (γ : Path e h) :
    (OperadicNerve U hC).δ 0 (homotopy γ) = edge (𝟙 Y) :=
  δ_zero_triangle _ _ _

theorem δ_one_homotopy {X Y : Fam U hC} {e h : X ⟶ Y} (γ : Path e h) :
    (OperadicNerve U hC).δ 1 (homotopy γ) = edge e :=
  δ_one_triangle _ _ _

/-- The families of the vertices of an edge are the source and the target of its morphism. -/
theorem family_map_edge {X Y : Fam U hC} (f : X ⟶ Y) (v : ⦋0⦌ ⟶ ⦋1⦌) :
    family ((OperadicNerve U hC).map v.op (edge f)) = X ∨
      family ((OperadicNerve U hC).map v.op (edge f)) = Y := by
  have h : ∀ i : Fin 2,
      (ComposableArrows.mk₁ f).obj i = X ∨ (ComposableArrows.mk₁ f).obj i = Y :=
    fun i => by fin_cases i; exacts [Or.inl rfl, Or.inr rfl]
  exact h (v.toOrderHom 0)

/-- The families of the vertices of a triangle are the three families of its morphisms. -/
theorem family_map_triangle {X Y Z : Fam U hC} (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ Z}
    (γ : Path h (f ≫ g)) (v : ⦋0⦌ ⟶ ⦋2⦌) :
    family ((OperadicNerve U hC).map v.op (triangle f g γ)) = X ∨
      family ((OperadicNerve U hC).map v.op (triangle f g γ)) = Y ∨
        family ((OperadicNerve U hC).map v.op (triangle f g γ)) = Z := by
  have h : ∀ i : Fin 3, (ComposableArrows.mk₂ f g).obj i = X ∨
      (ComposableArrows.mk₂ f g).obj i = Y ∨ (ComposableArrows.mk₂ f g).obj i = Z :=
    fun i => by fin_cases i; exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
  exact h (v.toOrderHom 0)

end OperadicNerve

end InfinityCat
