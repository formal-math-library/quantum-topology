import Canon.Lemmas.LanglandsTheory.UnitAssociative.ClassValues
import Canon.Lemmas.LanglandsTheory.UnitAssociative.TriangleValues

/-!
# Two factorisations of one edge of the family of modules

An edge of the family of modules between two given vertices gives at level zero a map of their
tuples.  If an edge has two factorisations by triangles, the two iterated values on every tuple of
cycles differ by a boundary.  With the long edge a value of three factors this is associativity;
with a restriction as last edge it is compatibility with restriction.

## Main definitions and results

* `LanglandsTheory.levelEdgeMap`: the map of tuples of an edge;
* `LanglandsTheory.IsHomologousOnCycles`: agreement on tuples of cycles up to boundaries;
* `LanglandsTheory.levelEdgeMap_comp_indexHom`, `LanglandsTheory.isHomologousOnCycles_comp`: triangles;
* `LanglandsTheory.values_sub_mem_boundaries`: two factorisations.
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SimplicialCategory SSet InfinityCat DerivedGeometry
  DerivedGeometry.Koszul

namespace LanglandsTheory

variable {k : Type u} [CommRing k]

/-- The tuple of modules at level zero of a vertex of the family. -/
abbrev vertexTuple (v : (moduleFamily k) _⦋0⦌) : ModuleTuple.{u} k :=
  (tupleOf v).level (op ⦋0⦌)

/-- The map of tuples at level zero of an edge between two vertices. -/
def levelEdgeMap {v w : (moduleFamily k) _⦋0⦌} (φ : SSet.Edge v w) :
    vertexTuple v ⟶ vertexTuple w :=
  eqToHom (congrArg vertexTuple φ.src_eq).symm ≫ moduleEdgeMap φ.edge ≫
    eqToHom (congrArg vertexTuple φ.tgt_eq)

/-- Two maps of tuples are homologous on cycles if their values on tuples of cycles differ by
boundaries. -/
def IsHomologousOnCycles {A B : ModuleTuple.{u} k} (G G' : A ⟶ B) : Prop :=
  ∀ (j : Fin B.index.card) {e : Fin A.index.card → ℤ} (x : ∀ i, (A.obj i).cycles (e i)),
    (G.maps j).toFun (cycleTuple x) - (G'.maps j).toFun (cycleTuple x) ∈
      (B.obj j).boundaries (∑ i ∈ fibre G'.indexHom j, e i)

theorem isHomologousOnCycles_conj {A B A' B' : ModuleTuple.{u} k} (p : A = A') (q : B = B')
    {G G' : A' ⟶ B'} (h : IsHomologousOnCycles G G') :
    IsHomologousOnCycles (eqToHom p ≫ G ≫ eqToHom q.symm) (eqToHom p ≫ G' ≫ eqToHom q.symm) := by
  subst p q
  simpa using h

theorem eqToHom_conj_indexHom {A B A' B' : ModuleTuple.{u} k} (p : A = A') (q : B = B')
    {G G' : A' ⟶ B'} (h : G.indexHom = G'.indexHom) :
    (eqToHom p ≫ G ≫ eqToHom q.symm).indexHom = (eqToHom p ≫ G' ≫ eqToHom q.symm).indexHom := by
  subst p q
  simpa using h

theorem eqToHom_conj_comp {A B C A' B' C' : ModuleTuple.{u} k} (p : A = A') (q : B = B')
    (r : C = C') (F : A' ⟶ B') (G : B' ⟶ C') :
    (eqToHom p ≫ F ≫ eqToHom q.symm) ≫ eqToHom q ≫ G ≫ eqToHom r.symm =
      eqToHom p ≫ (F ≫ G) ≫ eqToHom r.symm := by
  subst p q r
  simp

theorem eqToHom_conj_of_heq {A B X Y X' Y' : ModuleTuple.{u} k} (p : A = X) (q : Y = B)
    (pA : A = X') (pB : B = Y') {M : X ⟶ Y} {M' : X' ⟶ Y'} (h : M ≍ M') :
    eqToHom p ≫ M ≫ eqToHom q = eqToHom pA ≫ M' ≫ eqToHom pB.symm := by
  subst p q pA pB
  obtain rfl := eq_of_heq h
  rfl

variable {a b c : (moduleFamily k) _⦋0⦌} {f : SSet.Edge a b} {g : SSet.Edge b c}
  {h : SSet.Edge a c}

/-- The maps of the edges of a triangle in terms of the functor of the triangle. -/
theorem exists_triangle_maps (T : SSet.Edge.CompStruct f g h) :
    ∃ (S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3))) (moduleTuples k).Obj)
      (e : (@sHom (moduleTuples k).Obj _ _ (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)) _⦋1⦌)
      (F : @Quiver.Hom (moduleTuples k).Obj _ (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨1⟩⟩))
      (G : @Quiver.Hom (moduleTuples k).Obj _ (S.obj ⟨⟨1⟩⟩) (S.obj ⟨⟨2⟩⟩))
      (L : @Quiver.Hom (moduleTuples k).Obj _ (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩))
      (pa : vertexTuple a = SemifreeTuple.level (S.obj ⟨⟨0⟩⟩) (op ⦋0⦌))
      (pb : vertexTuple b = SemifreeTuple.level (S.obj ⟨⟨1⟩⟩) (op ⦋0⦌))
      (pc : vertexTuple c = SemifreeTuple.level (S.obj ⟨⟨2⟩⟩) (op ⦋0⦌)),
      levelEdgeMap f = eqToHom pa ≫ F.1.app (op ⦋0⦌) ≫ eqToHom pb.symm ∧
      levelEdgeMap g = eqToHom pb ≫ G.1.app (op ⦋0⦌) ≫ eqToHom pc.symm ∧
      levelEdgeMap h = eqToHom pa ≫ L.1.app (op ⦋0⦌) ≫ eqToHom pc.symm ∧
      (@sHom (moduleTuples k).Obj _ _ (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ 1 e = homEquiv' _ _ L ∧
      (@sHom (moduleTuples k).Obj _ _ (S.obj ⟨⟨0⟩⟩) (S.obj ⟨⟨2⟩⟩)).δ 0 e =
        homEquiv' _ _ (F ≫ G) := by
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 3)))
    (moduleTuples k).Obj := T.simplex
  obtain ⟨e, h₁, h₀⟩ := CoherentNerve.exists_edge_of_two_simplex S
  have e₂ : moduleEdgeMap ((moduleFamily k).δ 2 T.simplex) = _ :=
    congrArg (fun f => f.1.app (op ⦋0⦌)) (CoherentNerve.underlying_face_map S 2)
  have e₀ : moduleEdgeMap ((moduleFamily k).δ 0 T.simplex) = _ :=
    congrArg (fun f => f.1.app (op ⦋0⦌)) (CoherentNerve.underlying_face_map S 0)
  have e₁ : moduleEdgeMap ((moduleFamily k).δ 1 T.simplex) = _ :=
    congrArg (fun f => f.1.app (op ⦋0⦌)) (CoherentNerve.underlying_face_map S 1)
  have k₂ : (moduleFamily k).δ 2 T.simplex = f.edge := T.d₂
  have k₀ : (moduleFamily k).δ 0 T.simplex = g.edge := T.d₀
  have k₁ : (moduleFamily k).δ 1 T.simplex = h.edge := T.d₁
  have va : (moduleFamily k).δ 1 ((moduleFamily k).δ 2 T.simplex) = a :=
    (congrArg _ k₂).trans f.src_eq
  have vb : (moduleFamily k).δ 1 ((moduleFamily k).δ 0 T.simplex) = b :=
    (congrArg _ k₀).trans g.src_eq
  have vc : (moduleFamily k).δ 0 ((moduleFamily k).δ 0 T.simplex) = c :=
    (congrArg _ k₀).trans g.tgt_eq
  have pa : vertexTuple a = SemifreeTuple.level (S.obj ⟨⟨0⟩⟩) (op ⦋0⦌) :=
    (congrArg vertexTuple va).symm.trans rfl
  have pb : vertexTuple b = SemifreeTuple.level (S.obj ⟨⟨1⟩⟩) (op ⦋0⦌) :=
    (congrArg vertexTuple vb).symm.trans rfl
  have pc : vertexTuple c = SemifreeTuple.level (S.obj ⟨⟨2⟩⟩) (op ⦋0⦌) :=
    (congrArg vertexTuple vc).symm.trans rfl
  refine ⟨S, e, _, _, _, pa, pb, pc, ?_, ?_, ?_, (Equiv.symm_apply_eq _).1 h₁,
    (Equiv.symm_apply_eq _).1 h₀⟩
  · exact eqToHom_conj_of_heq _ _ pa pb ((congr_arg_heq moduleEdgeMap k₂).symm.trans (heq_of_eq e₂))
  · exact eqToHom_conj_of_heq _ _ pb pc ((congr_arg_heq moduleEdgeMap k₀).symm.trans (heq_of_eq e₀))
  · exact eqToHom_conj_of_heq _ _ pa pc ((congr_arg_heq moduleEdgeMap k₁).symm.trans (heq_of_eq e₁))

/-- A triangle composes the maps of positions. -/
theorem levelEdgeMap_comp_indexHom (T : SSet.Edge.CompStruct f g h) :
    (levelEdgeMap f ≫ levelEdgeMap g).indexHom = (levelEdgeMap h).indexHom := by
  obtain ⟨S, e, F, G, L, pa, pb, pc, hf, hg, hh, h₁, h₀⟩ := exists_triangle_maps T
  have key : (moduleTuplesToFinPtd k).map L = (moduleTuplesToFinPtd k).map (F ≫ G) := by
    have := isConstantOnEdges_moduleTuplesToFinPtd k e
    rwa [h₁, h₀, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at this
  have key' : (L.1.app (op ⦋0⦌)).indexHom =
      (F.1.app (op ⦋0⦌) ≫ G.1.app (op ⦋0⦌)).indexHom := key
  refine (congrArg ModuleTuple.Hom.indexHom ((congrArg₂ (fun p q => p ≫ q) hf hg).trans
    (eqToHom_conj_comp pa pb pc _ _))).trans (Eq.trans ?_ (congrArg ModuleTuple.Hom.indexHom hh).symm)
  exact eqToHom_conj_indexHom pa pc key'.symm

/-- A triangle composes the maps on tuples of cycles up to boundaries. -/
theorem isHomologousOnCycles_comp [Algebra ℚ k] (T : SSet.Edge.CompStruct f g h) :
    IsHomologousOnCycles (levelEdgeMap f ≫ levelEdgeMap g) (levelEdgeMap h) := by
  obtain ⟨S, e, F, G, L, pa, pb, pc, hf, hg, hh, h₁, h₀⟩ := exists_triangle_maps T
  have key : IsHomologousOnCycles (F.1.app (op ⦋0⦌) ≫ G.1.app (op ⦋0⦌)) (L.1.app (op ⦋0⦌)) :=
    fun j e' x => value_sub_mem_boundaries_of_edge e h₁ h₀ j (cycleTuple x) fun i => (x i).2.2
  refine (congrArg₂ IsHomologousOnCycles ((congrArg₂ (fun p q => p ≫ q) hf hg).trans
    (eqToHom_conj_comp pa pb pc _ _)) hh).mpr ?_
  exact isHomologousOnCycles_conj pa pc key

/-- **Two factorisations of one edge.**  If the first steps regroup the inputs in their order, the
two iterated values on a tuple of cycles differ by a boundary. -/
theorem values_sub_mem_boundaries [Algebra ℚ k] {b' : (moduleFamily k) _⦋0⦌}
    {f' : SSet.Edge a b'} {g' : SSet.Edge b' c}
    (T : SSet.Edge.CompStruct f g h) (T' : SSet.Edge.CompStruct f' g' h)
    (j : Fin (vertexTuple c).index.card) {e : Fin (vertexTuple a).index.card → ℤ}
    (hf : crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g).indexHom j) e = 0)
    (hf' : crossing (levelEdgeMap f').indexHom
      (fibre (levelEdgeMap f' ≫ levelEdgeMap g').indexHom j) e = 0)
    (x : ∀ i, ((vertexTuple a).obj i).cycles (e i)) :
    ((levelEdgeMap g).maps j).toFun (MultilinearMap.values (levelEdgeMap f).maps (cycleTuple x)) -
        ((levelEdgeMap g').maps j).toFun
          (MultilinearMap.values (levelEdgeMap f').maps (cycleTuple x)) ∈
      ((vertexTuple c).obj j).boundaries (∑ i ∈ fibre (levelEdgeMap h).indexHom j, e i) := by
  have h₁ := isHomologousOnCycles_comp T j x
  have h₂ := isHomologousOnCycles_comp T' j x
  have hz : ((crossing (levelEdgeMap f).indexHom
      (fibre (levelEdgeMap f ≫ levelEdgeMap g).indexHom j) e).negOnePow : ℤ) = 1 := by
    rw [hf]; simp
  have hz' : ((crossing (levelEdgeMap f').indexHom
      (fibre (levelEdgeMap f' ≫ levelEdgeMap g').indexHom j) e).negOnePow : ℤ) = 1 := by
    rw [hf']; simp
  have k₁ : ((levelEdgeMap f ≫ levelEdgeMap g).maps j).toFun (cycleTuple x) =
      ((levelEdgeMap g).maps j).toFun
        (MultilinearMap.values (levelEdgeMap f).maps (cycleTuple x)) :=
    (congrArg (fun s : ℤ => s • ((levelEdgeMap g).maps j).toFun _) hz).trans (one_smul _ _)
  have k₂ : ((levelEdgeMap f' ≫ levelEdgeMap g').maps j).toFun (cycleTuple x) =
      ((levelEdgeMap g').maps j).toFun
        (MultilinearMap.values (levelEdgeMap f').maps (cycleTuple x)) :=
    (congrArg (fun s : ℤ => s • ((levelEdgeMap g').maps j).toFun _) hz').trans (one_smul _ _)
  rw [← k₁, ← k₂]
  simpa using sub_mem h₁ h₂

end LanglandsTheory

end
