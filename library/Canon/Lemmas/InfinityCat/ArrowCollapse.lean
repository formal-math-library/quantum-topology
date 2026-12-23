import Canon.AlgebraicTopology.Quasicategory.SymmetricMonoidal.Basic
import Canon.Lemmas.InfinityCat.ArrowPrism
import Canon.Lemmas.InfinityCat.InvertibleEdge

/-!
# Localizing the walking arrow

The map from `N{0 < 1}` to the point is the localization at the arrow `0 ⟶ 1`: for a
quasicategory `E`, restriction along it identifies the homotopy category of `E` with the full
subcategory of the homotopy category of `Fun(N{0 < 1}, E)` on the invertible edges of `E`.

Every map out of `N{0 < 1}` receives a natural edge from the constant map at its value at `0`.
When the map names an invertible edge, this natural edge has an inverse in the homotopy
category; this is proved with fillers of inner horns of dimension `3` only.

## Main results

* `SSet.isLocalizationAt_collapse`: the map to the point is the localization at all edges.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite InfinityCat

noncomputable section

namespace SSet

variable {E : SSet.{0}}

/-! ### The natural edge from the constant map -/

/-- The monotone map of prisms that replaces the first coordinate by `0`. -/
def zeroPrism (b : ℕ) : Fin 2 × Fin (b + 1) →o Fin 2 × Fin (b + 1) where
  toFun p := (0, p.2)
  monotone' _ _ h := ⟨le_rfl, h.2⟩

/-- The cylinder `(a, i) ↦ min a i` on `{0, 1}`. -/
def minPrism : Fin 2 × Fin 2 →o Fin 2 × Fin 1 where
  toFun p := (min p.1 p.2, 0)
  monotone' _ _ h := ⟨min_le_min h.1 h.2, le_rfl⟩

/-- Composition of maps out of `N{0 < 1}` with the constant map at `0`. -/
def collapseFun (E : SSet.{0}) :
    (ihom (nerve (Fin 2))).obj E ⟶ (ihom (nerve (Fin 2))).obj E :=
  (MonoidalClosed.pre (const (nerveEquiv.symm (0 : Fin 2)) : nerve (Fin 2) ⟶ nerve (Fin 2))).app E

theorem collapseFun_app {b : ℕ} (v : ((ihom (nerve (Fin 2))).obj E) _⦋b⦌) :
    (collapseFun E).app _ v = prismAct (zeroPrism b) v := by
  obtain ⟨M, rfl⟩ := mapSimplex_surjective v
  rw [prismAct_mapSimplex, collapseFun, pre_app_mapSimplex]
  refine congrArg mapSimplex (congrArg (· ≫ M) ?_)
  refine SSet.hom_ext fun n => ConcreteCategory.hom_ext _ _ fun x => ?_
  exact Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
    (congrArg Prod.snd (ofPrismChain_prismChain x)).symm

/-- The edge from the constant map at the value at `0` to a map out of `N{0 < 1}`. -/
def collapseEdge (v : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌) :
    Edge ((collapseFun E).app _ v) v :=
  Edge.mk (prismAct minPrism v)
    (((δ_prismAct _ _ _).trans
      (congrArg (prismAct · v) (OrderHom.ext _ _ (funext (by decide))))).trans
        (collapseFun_app v).symm)
    (((δ_prismAct _ _ _).trans
      (congrArg (prismAct · v) (OrderHom.ext _ _ (funext (by decide))))).trans (prismAct_id v))

theorem collapseEdge_edge (v : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌) :
    (collapseEdge v).edge = prismAct minPrism v :=
  rfl

/-- The monotone map of the triangle through which a moved edge is followed by the edge at its
target. -/
def lowerTriangle : Fin 2 × Fin 3 →o Fin 2 × Fin 2 where
  toFun p := (if p.2 = 2 then p.1 else 0, if p.2 = 0 then 0 else 1)
  monotone' := by unfold Monotone; decide

/-- The monotone map of the triangle through which the edge at the source is followed by an
edge. -/
def upperTrianglePrism : Fin 2 × Fin 3 →o Fin 2 × Fin 2 where
  toFun p := (if p.2 = 0 then 0 else p.1, if p.2 = 2 then 1 else 0)
  monotone' := by unfold Monotone; decide

/-- The monotone map of the common diagonal of the two triangles. -/
def diagonalPrism : Fin 2 × Fin 2 →o Fin 2 × Fin 2 where
  toFun p := (min p.1 p.2, p.2)
  monotone' _ _ h := ⟨min_le_min h.1 h.2, h.2⟩

theorem prismAct_src {b : ℕ} {x y : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌} (m : Edge x y)
    (φ : Fin 2 × Fin (b + 1) →o Fin 2 × Fin 1) :
    prismAct φ x = prismAct ((opPrism (SimplexCategory.δ 1)).comp φ) m.edge :=
  (congrArg (prismAct φ) (m.src_eq.symm.trans (map_eq_prismAct _ _))).trans
    (prismAct_prismAct _ _ _)

theorem prismAct_tgt {b : ℕ} {x y : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌} (m : Edge x y)
    (φ : Fin 2 × Fin (b + 1) →o Fin 2 × Fin 1) :
    prismAct φ y = prismAct ((opPrism (SimplexCategory.δ 0)).comp φ) m.edge :=
  (congrArg (prismAct φ) (m.tgt_eq.symm.trans (map_eq_prismAct _ _))).trans
    (prismAct_prismAct _ _ _)

/-- The diagonal of the naturality square of an edge. -/
def diagonalEdge {x y : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌} (m : Edge x y) :
    Edge ((collapseFun E).app _ x) y :=
  Edge.mk (prismAct diagonalPrism m.edge)
    (by
      rw [δ_prismAct, collapseFun_app, prismAct_src m]
      exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide))))
    (by
      refine ((δ_prismAct _ _ _).trans ?_).trans (prismAct_id y)
      rw [prismAct_tgt m]
      exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide))))

theorem exists_lowerCompStruct {x y : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌} (m : Edge x y) :
    Nonempty (Edge.CompStruct (m.map (collapseFun E)) (collapseEdge y) (diagonalEdge m)) := by
  refine ⟨Edge.CompStruct.mk (prismAct lowerTriangle m.edge) ?_ ?_ ?_⟩
  · rw [Edge.map_edge, collapseFun_app, δ_prismAct]
    exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide)))
  · rw [collapseEdge_edge, δ_prismAct, prismAct_tgt m]
    exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide)))
  · rw [δ_prismAct]
    exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide)))

theorem exists_upperCompStruct {x y : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌} (m : Edge x y) :
    Nonempty (Edge.CompStruct (collapseEdge x) m (diagonalEdge m)) := by
  refine ⟨Edge.CompStruct.mk (prismAct upperTrianglePrism m.edge) ?_ ?_ ?_⟩
  · rw [collapseEdge_edge, δ_prismAct, prismAct_src m]
    exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide)))
  · rw [δ_prismAct]
    exact (congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide)))).trans
      (prismAct_id _)
  · rw [δ_prismAct]
    exact congrArg (prismAct · m.edge) (OrderHom.ext _ _ (funext (by decide)))

open Truncated in
/-- The natural transformation of the homotopy category of `Fun(N{0 < 1}, E)` from composition
with the constant map at `0` to the identity. -/
def collapseNatTrans (E : SSet.{0}) : (hoFunctor.map (collapseFun E)).toFunctor ⟶ 𝟭 _ :=
  HomotopyCategory.mkNatTrans (fun v => HomotopyCategory.homMk (collapseEdge v).toTruncated)
    fun x y m => by
      obtain ⟨s⟩ := exists_lowerCompStruct (Edge.ofTruncated m)
      obtain ⟨t⟩ := exists_upperCompStruct (Edge.ofTruncated m)
      exact (HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
        (HomotopyCategory.homMk_comp_homMk t.toTruncated).symm

/-- Composition with the constant map at `0` fixes the edge of a fixed vertex. -/
theorem prismAct_minPrism_of_fixed {v : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌}
    (h : (collapseFun E).app _ v = v) :
    prismAct minPrism v = ((ihom (nerve (Fin 2))).obj E).σ 0 v := by
  rw [collapseFun_app] at h
  conv_lhs => rw [← h]
  conv_rhs => rw [← h, SimplicialObject.σ, map_eq_prismAct]
  rw [prismAct_prismAct, prismAct_prismAct]
  exact congrArg (prismAct · v) (OrderHom.ext _ _ (funext (by decide)))

/-! ### Inverting the natural edge at an invertible edge -/

/-- The monotone map `(a, i) ↦ min a i` to the vertices of an edge. -/
def minVertex : Fin 2 × Fin 2 →o Fin 2 := OrderHom.fst.comp minPrism

/-- The monotone map of the edge back from a map out of `N{0 < 1}` to the constant one. -/
def backVertex : Fin 2 × Fin 2 →o Fin 3 where
  toFun p := if p.2 = 0 then p.1.castSucc else 2
  monotone' := by unfold Monotone; decide

/-- The monotone map of the triangle that shows the edge back to be a right inverse. -/
def rightInverseVertex : Fin 2 × Fin 3 →o Fin 3 where
  toFun p := if p.2 = 0 then 0 else if p.2 = 1 then p.1.castSucc else 2
  monotone' := by unfold Monotone; decide

/-- The monotone map of the triangle of the composite in the other order. -/
def roundTripTriangle : Fin 2 × Fin 3 →o Fin 4 where
  toFun p := if p.2 = 0 then (if p.1 = 0 then 0 else 1) else
    if p.2 = 1 then 2 else if p.1 = 0 then 2 else 3
  monotone' := by unfold Monotone; decide

/-- The square on the four vertices of a tetrahedron. -/
def tetrahedronSquare : Fin 2 × Fin 2 →o Fin 4 where
  toFun p := if p.2 = 0 then (if p.1 = 0 then 0 else 1) else if p.1 = 0 then 2 else 3
  monotone' := by unfold Monotone; decide

/-- The square on a triangle whose second side is collapsed. -/
def loopVertex : Fin 2 × Fin 2 →o Fin 3 where
  toFun p := if p.1 = 1 then 2 else p.2.castSucc
  monotone' := by unfold Monotone; decide

/-- The prism on a tetrahedron whose last vertex is repeated. -/
def loopTriangle : Fin 2 × Fin 3 →o Fin 4 where
  toFun p := if p.1 = 1 then 3 else p.2.castSucc
  monotone' := by unfold Monotone; decide

/-- A simplicial operator that agrees on a chain with a monotone map moves to the simplex. -/
theorem map_chain_factor {b c c' n : ℕ} (σ : E _⦋c'⦌) (θ : ⦋c⦌ ⟶ ⦋c'⦌)
    (f : Fin 2 × Fin (b + 1) →o Fin (c' + 1)) (g : Fin 2 × Fin (b + 1) →o Fin (c + 1))
    (ch : Fin (n + 1) →o Fin 2 × Fin (b + 1)) (h : ∀ i, f (ch i) = θ.toOrderHom (g (ch i))) :
    E.map (Quiver.Hom.op (X := ⦋n⦌) (Y := ⦋c'⦌) (SimplexCategory.Hom.mk (f.comp ch))) σ =
      E.map (Quiver.Hom.op (X := ⦋n⦌) (Y := ⦋c⦌) (SimplexCategory.Hom.mk (g.comp ch)))
        (E.map θ.op σ) := by
  rw [← Functor.map_comp_apply, ← op_comp]
  exact congrArg (fun φ : ⦋n⦌ ⟶ ⦋c'⦌ => E.map φ.op σ)
    (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext h)))

/-- The square of a tetrahedron with a degenerate face at `0, 1, 3` is the square of its
face at `0, 2, 3`. -/
theorem arrowPrismSimplex_tetrahedronSquare (T : E _⦋3⦌) (e : E _⦋1⦌) (hT : E.δ 2 T = E.σ 1 e)
    (hτ : E.δ 1 (E.δ 1 T) = e) :
    arrowPrismSimplex tetrahedronSquare T = arrowPrismSimplex loopVertex (E.δ 1 T) := by
  refine congrArg mapSimplex (SSet.hom_ext fun ⟨⟨n⟩⟩ => ConcreteCategory.hom_ext _ _ fun x => ?_)
  change E.map _ T = E.map _ (E.δ 1 T)
  by_cases hx : ∀ i, prismChain x i ≠ (0, 1)
  · let g : Fin 2 × Fin 2 →o Fin 3 :=
      { toFun p := if p.1 = 0 then p.2.castSucc else if p.2 = 0 then 1 else 2
        monotone' := by unfold Monotone; decide }
    refine (map_chain_factor T (SimplexCategory.δ 2) tetrahedronSquare g (prismChain x) fun i => ?_).trans
      ?_
    · have := hx i
      revert this
      generalize prismChain x i = p
      revert p
      decide
    refine Eq.trans ?_ (map_chain_factor (E.δ 1 T) (SimplexCategory.δ 1) loopVertex OrderHom.fst
      (prismChain x) fun i => ?_).symm
    · rw [show E.map (SimplexCategory.δ 2).op T = E.map (SimplexCategory.σ 1).op e from hT,
        show E.map (SimplexCategory.δ 1).op (E.δ 1 T) = e from hτ, ← Functor.map_comp_apply,
        ← op_comp]
      refine congrArg (fun φ : ⦋n⦌ ⟶ ⦋1⦌ => E.map φ.op e)
        (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun i => ?_)))
      have := hx i
      revert this
      change _ → (SimplexCategory.σ (1 : Fin 2)).toOrderHom (g (prismChain x i)) =
        (prismChain x i).1
      generalize prismChain x i = p
      revert p
      decide
    · have := hx i
      revert this
      generalize prismChain x i = p
      revert p
      decide
  · push Not at hx
    obtain ⟨j, hj⟩ := hx
    refine map_chain_factor T (SimplexCategory.δ 1) tetrahedronSquare loopVertex (prismChain x)
      fun i => ?_
    have hne : prismChain x i ≠ (1, 0) := fun hi => by
      rcases le_total i j with h | h
      · have := (prismChain x).monotone h
        rw [hi, hj] at this
        exact absurd this (by decide)
      · have := (prismChain x).monotone h
        rw [hi, hj] at this
        exact absurd this (by decide)
    revert hne
    generalize prismChain x i = p
    revert p
    decide

open Truncated in
/-- At the map of an invertible edge of a quasicategory the natural edge from the constant map
becomes an isomorphism of the homotopy category. -/
theorem isIso_homMk_collapseEdge [Quasicategory E] {e : E _⦋1⦌} (he : E.IsInvertibleEdge e) :
    IsIso (HomotopyCategory.homMk
      (collapseEdge (arrowPrismSimplex (b := 0) (c := 1) OrderHom.fst e)).toTruncated) := by
  obtain ⟨⟨g, s, t⟩⟩ := he
  set v := arrowPrismSimplex (b := 0) (c := 1) OrderHom.fst e with hv
  have hse : E.δ 2 s.simplex = e := s.d₂
  have hte : E.δ 0 t.simplex = e := t.d₀
  have hs1 : E.δ 1 s.simplex = E.σ 0 (E.δ 1 e) := s.d₁.trans (Edge.id_edge _)
  have ht1 : E.δ 1 t.simplex = E.σ 0 (E.δ 0 e) := t.d₁.trans (Edge.id_edge _)
  -- the two tetrahedra
  obtain ⟨T, hT₀, hT₂, hT₃⟩ := exists_tetrahedron₁ t.simplex (E.σ 1 e) s.simplex
    (t.d₂.trans s.d₀.symm)
    (ht1.trans (δ_comp_σ_of_le_apply (i := (0 : Fin 2)) (j := 0) le_rfl e).symm)
    ((δ_comp_σ_succ_apply (i := (1 : Fin 2)) e).trans hse.symm)
  have τ₂ : E.δ 2 (E.δ 1 T) = E.σ 0 (E.δ 1 e) := by
    exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 2) (by decide) T).symm.trans
      ((congrArg (E.δ 1) hT₃).trans hs1)
  have τ₀ : E.δ 0 (E.δ 1 T) = e := by
    exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 0) le_rfl T).trans
      ((congrArg (E.δ 0) hT₀).trans hte)
  have τ₁ : E.δ 1 (E.δ 1 T) = e := by
    exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl T).symm.trans
      ((congrArg (E.δ 1) hT₂).trans (δ_comp_σ_self_apply (i := (1 : Fin 2)) e))
  obtain ⟨T', hT'₀, hT'₁, hT'₃⟩ := exists_tetrahedron₂ (E.δ 1 T) (E.σ 0 e)
    (E.σ 0 (E.σ 0 (E.δ 1 e)))
    ((δ_comp_σ_of_gt_apply (i := (1 : Fin 2)) (j := 0) (by decide) e).trans
      (δ_comp_σ_succ_apply (i := (0 : Fin 2)) _).symm)
    (τ₂.trans (δ_comp_σ_self_apply (i := (0 : Fin 2)) _).symm)
    (τ₀.trans (δ_comp_σ_self_apply (i := (0 : Fin 2)) e).symm)
  -- the edge back
  have hfix : (collapseFun E).app _ v = arrowPrismSimplex (OrderHom.fst.comp (zeroPrism 0)) e := by
    rw [collapseFun_app, hv, prismAct_arrowPrismSimplex]
  have hη : (collapseEdge v).edge = arrowPrismSimplex minVertex e := by
    rw [collapseEdge_edge, hv, prismAct_arrowPrismSimplex]
    rfl
  let R : Edge v ((collapseFun E).app _ v) := Edge.mk (arrowPrismSimplex backVertex s.simplex)
    (by
      rw [δ_arrowPrismSimplex, hv, show backVertex.comp (opPrism (SimplexCategory.δ 1)) =
        (SimplexCategory.δ 2).toOrderHom.comp OrderHom.fst from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      exact congrArg (arrowPrismSimplex _) hse)
    (by
      rw [δ_arrowPrismSimplex, hfix, show backVertex.comp (opPrism (SimplexCategory.δ 0)) =
        (SimplexCategory.δ 0 ≫ SimplexCategory.δ (1 : Fin 3)).toOrderHom.comp
          (OrderHom.const _ 0) from OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor,
        show OrderHom.fst.comp (zeroPrism 0) =
          (SimplexCategory.δ (1 : Fin 2)).toOrderHom.comp (OrderHom.const _ 0) from
            OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      refine congrArg (arrowPrismSimplex _) ?_
      rw [op_comp, Functor.map_comp_apply]
      exact (congrArg (E.δ 0) hs1).trans (δ_comp_σ_self_apply (i := (0 : Fin 1)) _))
  let U : Edge v v := Edge.mk (arrowPrismSimplex tetrahedronSquare T)
    (by
      rw [δ_arrowPrismSimplex, hv, show tetrahedronSquare.comp (opPrism (SimplexCategory.δ 1)) =
        (SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.δ (3 : Fin 4)).toOrderHom.comp
          OrderHom.fst from OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor, op_comp,
        Functor.map_comp_apply]
      exact congrArg (arrowPrismSimplex _) ((congrArg (E.δ 2) hT₃).trans hse))
    (by
      rw [δ_arrowPrismSimplex, hv, show tetrahedronSquare.comp (opPrism (SimplexCategory.δ 0)) =
        (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)).toOrderHom.comp
          OrderHom.fst from OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor, op_comp,
        Functor.map_comp_apply]
      exact congrArg (arrowPrismSimplex _) ((congrArg (E.δ 0) hT₀).trans hte))
  let W : Edge v v := Edge.mk (arrowPrismSimplex loopVertex (E.δ 2 T'))
    (by
      rw [δ_arrowPrismSimplex, hv, show loopVertex.comp (opPrism (SimplexCategory.δ 1)) =
        (SimplexCategory.δ (1 : Fin 3)).toOrderHom.comp OrderHom.fst from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      refine congrArg (arrowPrismSimplex _) ?_
      exact (δ_comp_δ_apply (i := (1 : Fin 3)) (j := 1) le_rfl T').trans
        ((congrArg (E.δ 1) hT'₁).trans (δ_comp_σ_succ_apply (i := (0 : Fin 2)) e)))
    (by
      rw [δ_arrowPrismSimplex, hv, show loopVertex.comp (opPrism (SimplexCategory.δ 0)) =
        (SimplexCategory.δ (0 : Fin 3)).toOrderHom.comp OrderHom.fst from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      refine congrArg (arrowPrismSimplex _) ?_
      exact (δ_comp_δ_apply (i := (0 : Fin 3)) (j := 1) (by decide) T').trans
        ((congrArg (E.δ 1) hT'₀).trans τ₁))
  -- the three triangles
  have h₁ : Nonempty (Edge.CompStruct (collapseEdge v) R (Edge.id _)) := by
    refine ⟨Edge.CompStruct.mk (arrowPrismSimplex rightInverseVertex s.simplex) ?_ ?_ ?_⟩
    · rw [hη, δ_arrowPrismSimplex, show rightInverseVertex.comp (opPrism (SimplexCategory.δ 2)) =
        (SimplexCategory.δ 2).toOrderHom.comp minVertex from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      exact congrArg (arrowPrismSimplex _) hse
    · rw [δ_arrowPrismSimplex]
      exact congrArg (arrowPrismSimplex · s.simplex) (OrderHom.ext _ _ (funext (by decide)))
    · rw [δ_arrowPrismSimplex, Edge.id_edge, hfix,
        show rightInverseVertex.comp (opPrism (SimplexCategory.δ 1)) =
          (SimplexCategory.δ (1 : Fin 3)).toOrderHom.comp OrderHom.snd from
            OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor, SimplicialObject.σ,
        map_arrowPrismSimplex]
      rw [show E.map (SimplexCategory.δ (1 : Fin 3)).op s.simplex =
          E.map (SimplexCategory.σ (0 : Fin 1)).op (E.map (SimplexCategory.δ (1 : Fin 2)).op e)
        from hs1, ← Functor.map_comp_apply, ← op_comp, ← arrowPrismSimplex_factor]
      exact congrArg (arrowPrismSimplex · e) (OrderHom.ext _ _ (funext (by decide)))
  have h₂ : Nonempty (Edge.CompStruct R (collapseEdge v) U) := by
    refine ⟨Edge.CompStruct.mk (arrowPrismSimplex roundTripTriangle T) ?_ ?_ ?_⟩
    · rw [δ_arrowPrismSimplex, show roundTripTriangle.comp (opPrism (SimplexCategory.δ 2)) =
        (SimplexCategory.δ (3 : Fin 4)).toOrderHom.comp backVertex from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      exact congrArg (arrowPrismSimplex _) hT₃
    · rw [hη, δ_arrowPrismSimplex, show roundTripTriangle.comp (opPrism (SimplexCategory.δ 0)) =
        (SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.δ (0 : Fin 4)).toOrderHom.comp minVertex
          from OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor, op_comp,
        Functor.map_comp_apply]
      exact congrArg (arrowPrismSimplex _) ((congrArg (E.δ 0) hT₀).trans hte)
    · rw [δ_arrowPrismSimplex]
      exact congrArg (arrowPrismSimplex · T) (OrderHom.ext _ _ (funext (by decide)))
  have h₃ : Nonempty (Edge.CompStruct W U (Edge.id v)) := by
    refine ⟨Edge.CompStruct.mk (arrowPrismSimplex loopTriangle T') ?_ ?_ ?_⟩
    · rw [δ_arrowPrismSimplex, show loopTriangle.comp (opPrism (SimplexCategory.δ 2)) =
        (SimplexCategory.δ (2 : Fin 4)).toOrderHom.comp loopVertex from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      rfl
    · rw [δ_arrowPrismSimplex, show loopTriangle.comp (opPrism (SimplexCategory.δ 0)) =
        (SimplexCategory.δ (0 : Fin 4)).toOrderHom.comp loopVertex from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor]
      exact (congrArg (arrowPrismSimplex _) hT'₀).trans
        (arrowPrismSimplex_tetrahedronSquare T e hT₂ τ₁).symm
    · rw [δ_arrowPrismSimplex, show loopTriangle.comp (opPrism (SimplexCategory.δ 1)) =
        (SimplexCategory.δ (1 : Fin 4)).toOrderHom.comp loopVertex from
          OrderHom.ext _ _ (funext (by decide)), arrowPrismSimplex_factor, Edge.id_edge, hv,
        SimplicialObject.σ, map_arrowPrismSimplex]
      rw [show E.map (SimplexCategory.δ (1 : Fin 4)).op T' =
          E.map (SimplexCategory.σ (0 : Fin 2)).op e from hT'₁, ← arrowPrismSimplex_factor]
      exact congrArg (arrowPrismSimplex · e) (OrderHom.ext _ _ (funext (by decide)))
  -- in the homotopy category
  obtain ⟨c₁⟩ := h₁
  obtain ⟨c₂⟩ := h₂
  obtain ⟨c₃⟩ := h₃
  have k₁ := (HomotopyCategory.homMk_comp_homMk c₁.toTruncated).trans (HomotopyCategory.homMk_id _)
  have k₂ := HomotopyCategory.homMk_comp_homMk c₂.toTruncated
  have k₃ := (HomotopyCategory.homMk_comp_homMk c₃.toTruncated).trans (HomotopyCategory.homMk_id _)
  have idem : HomotopyCategory.homMk U.toTruncated ≫ HomotopyCategory.homMk U.toTruncated =
      HomotopyCategory.homMk U.toTruncated := by
    rw [← k₂, Category.assoc, reassoc_of% k₁]
  refine ⟨HomotopyCategory.homMk R.toTruncated, k₁, k₂.trans ?_⟩
  conv_lhs => rw [← Category.id_comp (HomotopyCategory.homMk U.toTruncated), ← k₃, Category.assoc,
    idem, k₃]

/-! ### The localization -/

/-- The map of `N{0 < 1}` to the point. -/
def arrowToPoint : nerve (Fin 2) ⟶ nerve (Fin 1) :=
  const (nerveEquiv.symm (0 : Fin 1))

/-- The point as the vertex `0` of `N{0 < 1}`. -/
def pointToArrow : nerve (Fin 1) ⟶ nerve (Fin 2) :=
  const (nerveEquiv.symm (0 : Fin 2))

theorem subsingleton_nerve_point (n : SimplexCategoryᵒᵖ) :
    Subsingleton ((nerve (Fin 1)).obj n) :=
  ⟨fun _ _ => CategoryTheory.Functor.ext (fun _ => Subsingleton.elim (α := Fin 1) _ _)
    fun _ _ _ => Subsingleton.elim _ _⟩

theorem pointToArrow_arrowToPoint : pointToArrow ≫ arrowToPoint = 𝟙 _ :=
  SSet.hom_ext fun _ => ConcreteCategory.hom_ext _ _ fun _ =>
    (subsingleton_nerve_point _).elim _ _

theorem collapseFun_eq (E : SSet.{0}) :
    collapseFun E =
      (MonoidalClosed.pre pointToArrow).app E ≫ (MonoidalClosed.pre arrowToPoint).app E := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map]
  exact congrArg (fun f => (MonoidalClosed.pre f).app E) (comp_const _ _).symm

theorem pre_arrowToPoint_pointToArrow (E : SSet.{0}) :
    (MonoidalClosed.pre arrowToPoint).app E ≫ (MonoidalClosed.pre pointToArrow).app E = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← MonoidalClosed.pre_map, pointToArrow_arrowToPoint,
    MonoidalClosed.pre_id]
  rfl

/-- The simplicial set of maps out of `N{0 < 1}` evaluated at one of its two vertices. -/
def arrowVertexEval (k : Fin 2) (E : SSet.{0}) : (ihom (nerve (Fin 2))).obj E ⟶ E where
  app n := ↾fun v => (MonoidalClosed.uncurry (yonedaEquiv.symm v)).app n
    (ofPrismChain (b := n.unop.len) ⟨fun i => (k, i), fun _ _ h => ⟨le_rfl, h⟩⟩)
  naturality n m θ := by
    ext v
    obtain ⟨⟨n⟩⟩ := n
    obtain ⟨⟨m⟩⟩ := m
    obtain ⟨M, rfl⟩ := mapSimplex_surjective (k := n) v
    obtain ⟨φ, rfl⟩ : ∃ φ : (⦋m⦌ : SimplexCategory) ⟶ ⦋n⦌, φ.op = θ := ⟨θ.unop, rfl⟩
    change (MonoidalClosed.uncurry (yonedaEquiv.symm
      (((ihom (nerve (Fin 2))).obj E).map φ.op (mapSimplex M)))).app _ _ =
        E.map φ.op ((MonoidalClosed.uncurry (yonedaEquiv.symm (mapSimplex M))).app _ _)
    rw [map_mapSimplex, uncurry_yonedaEquiv_symm_mapSimplex, uncurry_yonedaEquiv_symm_mapSimplex,
      ← NatTrans.naturality_apply M]
    refine congrArg (M.app _) ?_
    exact Prod.ext (CategoryTheory.Functor.ext (fun _ => rfl) fun _ _ _ => Subsingleton.elim _ _)
      rfl

theorem arrowVertexEval_arrowPrismSimplex (k : Fin 2) {b c : ℕ} (f : Fin 2 × Fin (b + 1) →o Fin (c + 1))
    (σ : E _⦋c⦌) : (arrowVertexEval k E).app _ (arrowPrismSimplex f σ) =
      E.map (Quiver.Hom.op (X := ⦋b⦌) (Y := ⦋c⦌) (SimplexCategory.Hom.mk
        (f.comp ⟨fun i => (k, i), fun _ _ h => ⟨le_rfl, h⟩⟩))) σ := by
  change (MonoidalClosed.uncurry (yonedaEquiv.symm
    (mapSimplex (prismSimplexHom f σ)))).app _ _ = _
  rw [uncurry_yonedaEquiv_symm_mapSimplex]
  rfl

theorem isInvertibleEdge_σ (x : E _⦋0⦌) : E.IsInvertibleEdge (E.σ 0 x) :=
  ⟨(⟨Edge.id x, Edge.CompStruct.idComp _, Edge.CompStruct.idComp _⟩ :
    (Edge.id x).InvStruct).ofEq rfl⟩

/-- A map out of `N{0 < 1}` that inverts the arrow inverts every edge. -/
theorem isInvertibleEdge_app_of_walkingArrow (F : nerve (Fin 2) ⟶ E)
    (h : E.IsInvertibleEdge (F.app _ walkingArrow)) (x : (nerve (Fin 2)) _⦋1⦌) :
    E.IsInvertibleEdge (F.app _ x) := by
  rw [← map_walkingArrow x, NatTrans.naturality_apply F]
  generalize hf : (⟨fun i => x.obj i, x.monotone⟩ : Fin 2 →o Fin 2) = f
  have hf' : f = OrderHom.id ∨ ∃ a, f = OrderHom.const _ a := by
    clear hf
    rcases f with ⟨f, hm⟩
    have := hm (Fin.zero_le (1 : Fin 2))
    by_cases h01 : f 0 = f 1
    · exact Or.inr ⟨f 0, OrderHom.ext _ _ (funext fun i => by fin_cases i <;> simp [h01])⟩
    · refine Or.inl (OrderHom.ext _ _ (funext fun i => ?_))
      change f i = i
      revert this h01
      generalize h0 : f 0 = a
      generalize h1 : f 1 = c
      intros
      fin_cases i <;> fin_cases a <;> fin_cases c <;> simp_all
  rcases hf' with rfl | ⟨a, rfl⟩
  · change E.IsInvertibleEdge (E.map (Quiver.Hom.op (𝟙 (⦋1⦌ : SimplexCategory))) _)
    rw [op_id, Functor.map_id_apply]
    exact h
  · rw [show Quiver.Hom.op (X := ⦋1⦌) (Y := ⦋1⦌)
        (SimplexCategory.Hom.mk (OrderHom.const (Fin 2) a)) =
      (SimplexCategory.σ 0 ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ a).op from rfl, op_comp,
      Functor.map_comp_apply]
    exact isInvertibleEdge_σ _

theorem isIso_app_of_iso {C : Type*} [Category C] {F : C ⥤ C} (η : F ⟶ 𝟭 C) {X Y : C}
    (e : X ≅ Y) [IsIso (η.app Y)] : IsIso (η.app X) := by
  have h : η.app X = F.map e.hom ≫ η.app Y ≫ e.inv := by
    rw [η.naturality_assoc]
    simp
  rw [h]
  infer_instance

open Truncated in
theorem collapseNatTrans_app (v : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌) :
    (collapseNatTrans E).app (hoObj v) =
      HomotopyCategory.homMk (collapseEdge v).toTruncated :=
  HomotopyCategory.mkNatTrans_app_mk _ _ _

open Truncated in
theorem collapseNatTrans_app_of_fixed {v : ((ihom (nerve (Fin 2))).obj E) _⦋0⦌}
    (h : (collapseFun E).app _ v = v) :
    ∃ h', (collapseNatTrans E).app (hoObj v) = eqToHom h' := by
  rw [collapseNatTrans_app]
  have ha := HomotopyCategory.congr_arrowMk_homMk (collapseEdge v).toTruncated
    (Edge.id v).toTruncated ((collapseEdge_edge v).trans (prismAct_minPrism_of_fixed h))
  rw [show HomotopyCategory.homMk (Edge.id v).toTruncated = 𝟙 _ from
    HomotopyCategory.homMk_id _] at ha
  obtain ⟨h₁, h₂, h₃⟩ := Arrow.mk_eq_mk_iff _ _ |>.1 ha
  refine ⟨h₁, h₃.trans ?_⟩
  rw [Category.id_comp, eqToHom_trans]
  rfl

/-- The map from `N{0 < 1}` to the point is the localization at all edges. -/
theorem isLocalizationAt_collapse : IsLocalizationAt (fun _ => True) arrowToPoint := by
  refine ⟨fun e _ => ?_, fun E hE => ?_⟩
  · have := subsingleton_nerve_point (op ⦋1⦌)
    rw [Subsingleton.elim (arrowToPoint.app _ e)
      ((nerve (Fin 1)).σ 0 (nerveEquiv.symm (0 : Fin 1)))]
    exact isInvertibleEdge_σ _
  · let P := (hoFunctor.map ((MonoidalClosed.pre arrowToPoint).app E)).toFunctor
    let S := (hoFunctor.map ((MonoidalClosed.pre pointToArrow).app E)).toFunctor
    have hPS : P ⋙ S = 𝟭 _ := by
      have h := congrArg (fun f => (hoFunctor.map f).toFunctor) (pre_arrowToPoint_pointToArrow E)
      simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id,
        Cat.Hom.comp_toFunctor, Cat.Hom.id_toFunctor] using h
    have hSP : (hoFunctor.map (collapseFun E)).toFunctor = S ⋙ P := by
      rw [collapseFun_eq, CategoryTheory.Functor.map_comp, Cat.Hom.comp_toFunctor]
    have hfixed : ∀ a, ∃ h', (collapseNatTrans E).app (P.obj a) = eqToHom h' := by
      intro a
      obtain ⟨w, rfl⟩ : ∃ w, hoObj w = a :=
        ⟨hoFunctor.obj.equiv _ a, (hoFunctor.obj.equiv _).symm_apply_apply a⟩
      refine collapseNatTrans_app_of_fixed
        (v := ((MonoidalClosed.pre arrowToPoint).app E).app _ w) ?_
      rw [collapseFun_eq, ← NatTrans.comp_app_apply, ← Category.assoc,
        pre_arrowToPoint_pointToArrow, Category.id_comp]
    refine ⟨⟨fun {a a'} φ => ?_⟩, ?_, fun G => ⟨fun hG x _ => ?_, fun hG => ?_⟩⟩
    · obtain ⟨ha, hηa⟩ := hfixed a
      obtain ⟨hb, hηb⟩ := hfixed a'
      have hn := (collapseNatTrans E).naturality φ
      rw [hηa, hηb, Functor.id_map, Functor.congr_hom hSP φ] at hn
      refine ⟨eqToHom (Functor.congr_obj hPS a).symm ≫ S.map φ ≫
        eqToHom (Functor.congr_obj hPS a'), ?_⟩
      change P.map _ = φ
      rw [← cancel_epi (eqToHom ha), ← hn]
      simp [eqToHom_map]
    · have : (P ⋙ S).Faithful := by rw [hPS]; infer_instance
      exact Functor.Faithful.of_comp P S
    · obtain ⟨a, ⟨ψ⟩⟩ := hG
      obtain ⟨ha, hηa⟩ := hfixed a
      have : IsIso ((collapseNatTrans E).app (P.obj a)) := by rw [hηa]; infer_instance
      have hη : IsIso ((collapseNatTrans E).app (hoObj G)) :=
        isIso_app_of_iso (collapseNatTrans E) ψ.symm
      rw [collapseNatTrans_app] at hη
      let ev := arrowVertexEval 1 E
      have hev : IsIso ((hoFunctor.map ev).toFunctor.map
          (Truncated.HomotopyCategory.homMk (collapseEdge G).toTruncated)) :=
        @Functor.map_isIso _ _ _ _ _ _ _ _ hη
      have : Nonempty ((collapseEdge G).map ev).InvStruct :=
        nonempty_invStruct_of_isIso_homMk _ hev
      obtain ⟨I⟩ := this
      refine isInvertibleEdge_app_of_walkingArrow _ ⟨I.ofEq ?_⟩ x
      obtain ⟨F, rfl⟩ : ∃ F, diagramVertex F = G :=
        ⟨homOfVertex G, diagramVertex_homOfVertex_eq G⟩
      rw [Edge.map_edge, collapseEdge_edge, homOfVertex_diagramVertex_eq,
        diagramVertex_eq_arrowPrismSimplex, prismAct_arrowPrismSimplex, arrowVertexEval_arrowPrismSimplex]
      change E.map _ _ = F.app _ walkingArrow
      rw [show (SimplexCategory.Hom.mk ((OrderHom.fst.comp
          minPrism).comp ⟨fun i => ((1 : Fin 2), i), fun _ _ h => ⟨le_rfl, h⟩⟩) :
          (⦋1⦌ : SimplexCategory).Hom ⦋1⦌) = SimplexCategory.Hom.id ⦋1⦌ from
        SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext (by decide)))]
      exact ConcreteCategory.congr_hom (E.map_id (op ⦋1⦌)) (F.app _ walkingArrow)
    · obtain ⟨F, rfl⟩ : ∃ F, diagramVertex F = G :=
        ⟨homOfVertex G, diagramVertex_homOfVertex_eq G⟩
      have he := hG walkingArrow trivial
      rw [homOfVertex_diagramVertex_eq] at he
      have : IsIso ((collapseNatTrans E).app (hoObj (diagramVertex F))) := by
        rw [collapseNatTrans_app, diagramVertex_eq_arrowPrismSimplex]
        exact isIso_homMk_collapseEdge he
      exact ⟨S.obj (hoObj (diagramVertex F)), ⟨eqToIso (Functor.congr_obj hSP _).symm ≪≫
        asIso ((collapseNatTrans E).app (hoObj (diagramVertex F)))⟩⟩

end SSet
