/-
Constant algebras in the types with compatible tensor products.
-/
import Canon.Lemmas.InfinityCat.TypeFamiliesConstant
import Canon.Lemmas.InfinityCat.TypeFamiliesDelta
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.InfinityCat.TruthValuesBar

/-!
# Constant algebras in the types with compatible tensor products

In a pullback of the symmetric monoidal infinity-category of finite families of types, the
types with the disjoint union as tensor product, along the nerve of the cut functor from the
opposite of `Δⁿ`, a type `W` is an algebra over every diagram of objects of `Δⁿ`, by the
constant map at `W`: all multiplications and actions are the fold maps.  The tensor product of
two copies of `W` over the algebra `W` is the pushout of two identities, which is `W`, and not
the disjoint union of two copies of `W`, the plain tensor product.  This file computes it as
the colimit of the two-sided bar construction, the form in which it enters good relative tensor
products.

## Main results

* `InfinityCat.TypeFam.isDeltaAlg_constMap`: the constant maps are algebras.
* `InfinityCat.TypeFam.exists_prism_constMap`: the pushforward of a constant map along a cocone
  of active morphisms from the corolla, and its colimit.
* `InfinityCat.TypeFam.exists_bar_constMap`: the two-sided bar construction of a type and its
  colimit.
* `InfinityCat.TypeFam.barAlg`, `InfinityCat.TypeFam.exists_bar_barAlg`: the same in the types
  with one tensor product, with the values as families of types.
-/

open CategoryTheory SSet Simplicial Opposite Limits MonoidalCategory CartesianMonoidalCategory

namespace InfinityCat

namespace TypeFam

section Delta

variable {n : ℕ} {C : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ NDelta.{1} n}
  (sq : IsPullback t p proj (NDelta.cut.{1} n)) (W : Type)

/-- In a pullback of the finite families of types along the nerve of the cut functor, the
constant map at a type over the nerve of a functor to the opposite of `Δⁿ` is an algebra. -/
theorem isDeltaAlg_constMap {J : Type 1} [Category.{0} J] (U : J ⥤ (DeltaN.{1} n)ᵒᵖ) :
    IsDeltaAlg (nerveMap U) p (constMap (Φ := DeltaN.cut n) sq W U) := by
  refine ⟨constMap_snd (Φ := DeltaN.cut n) sq W U, fun e _ hin => ?_⟩
  obtain ⟨j, j', f, rfl⟩ := ComposableArrows.mk₁_surjective e
  exact isCoCartesianEdge_constMap (Φ := DeltaN.cut n) sq W U f
    (DeltaN.existsUnique_cut_map_eq_some_of_isInert hin)

variable {J : Type 1} [Category.{0} J] {F : J ⥤ (DeltaN.{1} n)ᵒᵖ}
  (α : F ⟶ (Functor.const J).obj (op (DeltaN.corolla.{1} n)))

include sq in
/-- **The constant algebra at a type, pushed forward to the underlying infinity-category.**
In a pullback of the finite families of types along the nerve of the cut functor, let `α` be a
cocone of active morphisms from the corolla, under a diagram `F` in the opposite of `Δⁿ`.  Then
there is a map `G` on the product with `Δ[2]` whose face opposite to the vertex `1` is the image
of the cocone under the constant family at `W`, whose face opposite to the vertex `2` is an
active pushforward, and whose face opposite to the vertex `0` is a cocone `h` in the underlying
infinity-category: its value at `j` is the disjoint union of one copy of `W` for each cell of
`F j`, and if any two cells of the diagram are related by a chain of morphisms of the diagram,
it is a colimit cocone, with vertex `W`. -/
theorem exists_prism_constMap (hact : ∀ j, DeltaN.IsActive (α.app j).unop) (j₀ : J)
    (x₀ : Fin (DeltaN.numCells (F.obj j₀).unop.shape))
    (hconn : ∀ y : Σ j, Fin (DeltaN.numCells (F.obj j).unop.shape),
      Relation.EqvGen (fun y z : Σ j, Fin (DeltaN.numCells (F.obj j).unop.shape) =>
        ∃ f : y.1 ⟶ z.1, (DeltaN.cut n).map (F.map f) y.2 = some z.2) y ⟨j₀, x₀⟩) :
    ∃ (G : nerve J ⊗ Δ[2] ⟶ C) (h : nerve J ⊗ Δ[1] ⟶ (deltaUnderlying n p : SSet.{1}))
      (x : (deltaUnderlying n p : SSet.{1}) _⦋0⦌),
      (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ t =
          nerveCocone ((constFam (DeltaN.cut n) W).mapCocone ⟨_, α⟩) ∧
        (nerve J ◁ stdSimplex.δ 1) ≫ G ≫ p = nerveCocone ⟨_, α⟩ ∧
        IsActivePushforward p ((nerve J ◁ stdSimplex.δ 2) ≫ G) ∧
        (nerve J ◁ stdSimplex.δ 0) ≫ G = h ≫ (deltaUnderlying n p).ι ∧
        IsColimitCocone h x ∧
        (∀ j, t.app (op ⦋0⦌) ((ι₀ ≫ h).app (op ⦋0⦌) (nerveEquiv.symm j)).1 =
          nerveEquiv.symm (single.obj (Fin (DeltaN.numCells (F.obj j).unop.shape) × W))) ∧
        t.app (op ⦋0⦌) x.1 = nerveEquiv.symm (single.obj W) := by
  have htot : ∀ j x, ((DeltaN.cut n).map ((⟨_, α⟩ : Cocone F).ι.app j) x).isSome := fun j x =>
    Option.ne_none_iff_isSome.1 (DeltaN.cut_map_ne_none_of_isActive (hact j) x)
  have h₁ : ((DeltaN.cut.{1} n).obj (⟨_, α⟩ : Cocone F).pt).card = 1 :=
    DeltaN.numCells_corolla.{1} n
  obtain ⟨G, h, x, hG₁t, hG₁p, hG₂, hG₀, hht, hcol, hx⟩ :=
    exists_prism_constFam (Φ := DeltaN.cut n) sq W (⟨_, α⟩ : Cocone F) htot h₁ j₀ x₀ hconn
  have hfam : ∀ A : Type, (fam ((DeltaN.cut.{1} n).obj (⟨_, α⟩ : Cocone F).pt).card).obj
      (fun _ => A) = single.obj A := fun A =>
    congrArg (fun k => (⟨k, fun _ => A⟩ : TypeFam)) h₁
  refine ⟨G, h, x, hG₁t, hG₁p, fun k => ?_, hG₀, hcol, fun j => ?_, hx.trans
    (congrArg nerveEquiv.symm (hfam W))⟩
  · obtain ⟨j, rfl⟩ : ∃ j, k = nerveEquiv.symm j :=
      ⟨nerveEquiv k, (nerveEquiv.symm_apply_apply k).symm⟩
    exact ⟨(hG₂ j).1, (congrArg NDelta.IsActiveEdge (hG₂ j).2).mpr (hact j)⟩
  · have h1 := congrArg (fun φ : nerve J ⟶ nerve TypeFam =>
      φ.app (op ⦋0⦌) (nerveEquiv.symm j)) ((congrArg (ι₀ ≫ ·) hht).trans (ι₀_nerveCocone _))
    exact h1.trans ((nerveMap_app_mk₀ _ j).trans (congrArg nerveEquiv.symm (hfam _)))

end Delta

section Bar

variable {C : SSet.{1}} {t : C ⟶ nerve TypeFam} {p : C ⟶ NDelta.{1} 1}
  (sq : IsPullback t p proj (NDelta.cut.{1} 1)) (W : Type)

/-- A family of vertices of an object of `Δ`, as a morphism from `[0]`. -/
def vert (X : DeltaN.{1} 1) (v : ∀ k, Fin ((X.shape k).len + 1)) :
    DeltaN.of.{1} (fun _ : Fin 1 => ⦋0⦌) ⟶ X :=
  fun k => SimplexCategory.const ⦋0⦌ (X.shape k) (v k)

/-- The cut functor on the map of the two-sided bar construction induced by a vertex `v` of
`[a]`: the cell `c` of `[a + 2]` goes to the first cell of `[2]` if `c ≤ v`, and to the second
cell if `v < c`. -/
theorem cut_map_barOver_vert (X : DeltaN.{1} 1) (v : ∀ k, Fin ((X.shape k).len + 1))
    (c : Fin ((X.shape 0).len + 2)) (d : Fin 2)
    (h : (d = 0 ∧ (c : ℕ) ≤ v 0) ∨ (d = 1 ∧ (v 0 : ℕ) < c)) :
    (DeltaN.cut 1).map (DeltaN.barOver.map (vert X v)).left.op
        (DeltaN.cellEquiv (DeltaN.barOverObj X).left.shape fun _ => c) =
      some (DeltaN.cellEquiv (DeltaN.barOverObj (DeltaN.of.{1} fun _ => ⦋0⦌)).left.shape
        fun _ => d) := by
  refine (DeltaN.cut_map_eq_some_iff _ _ _).2 fun k => ?_
  obtain rfl : k = 0 := Subsingleton.elim _ _
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩
  · refine ⟨Fin.zero_le _, ?_⟩
    show c.succ ≤ DeltaN.barFun ((vert X v) 0).toOrderHom (0 : Fin 1).castSucc.succ
    rw [DeltaN.barFun_mid, Fin.succ_le_succ_iff, Fin.le_def]
    exact h
  · refine ⟨?_, ?_⟩
    · show DeltaN.barFun ((vert X v) 0).toOrderHom (0 : Fin 1).castSucc.succ ≤ c.castSucc
      rw [DeltaN.barFun_mid, Fin.le_def]
      exact h
    · show c.succ ≤ DeltaN.barFun ((vert X v) 0).toOrderHom (Fin.last 1).succ
      rw [DeltaN.barFun_last]
      exact Fin.succ_le_succ_iff.2 (Fin.le_last _)

/-- Any two cells of the values of the two-sided bar construction are related by a chain of
maps of the bar construction: every cell of `[a + 2]` goes to a cell of `[2]` under the map
induced by the vertex `0` of `[a]`, and the two cells of `[2]` are the images of the middle
cell of `[3]` under the maps induced by the two vertices of `[1]`. -/
theorem eqvGen_cut_bar
    (y : Σ j : (DeltaN.{1} 1)ᵒᵖ, Fin (DeltaN.numCells ((DeltaN.bar.{1}.op ⋙
      ((DeltaN.cellular.{1} DeltaN.two).ι ⋙ Over.forget _).op).obj j).unop.shape)) :
    Relation.EqvGen (fun y z : Σ j : (DeltaN.{1} 1)ᵒᵖ, Fin (DeltaN.numCells
        ((DeltaN.bar.{1}.op ⋙ ((DeltaN.cellular.{1} DeltaN.two).ι ⋙
          Over.forget _).op).obj j).unop.shape) =>
      ∃ f : y.1 ⟶ z.1, (DeltaN.cut 1).map ((DeltaN.bar.{1}.op ⋙
        ((DeltaN.cellular.{1} DeltaN.two).ι ⋙ Over.forget _).op).map f) y.2 = some z.2) y
      ⟨op (DeltaN.of.{1} fun _ => ⦋0⦌),
        DeltaN.cellEquiv (DeltaN.barOverObj (DeltaN.of.{1} fun _ => ⦋0⦌)).left.shape
          fun _ => (0 : Fin 2)⟩ := by
  have key : ∀ (X : DeltaN.{1} 1) (v : ∀ k, Fin ((X.shape k).len + 1))
      (c : Fin ((X.shape 0).len + 2)) (d : Fin 2),
      (d = 0 ∧ (c : ℕ) ≤ v 0) ∨ (d = 1 ∧ (v 0 : ℕ) < c) →
      Relation.EqvGen (fun y z : Σ j : (DeltaN.{1} 1)ᵒᵖ, Fin (DeltaN.numCells
          ((DeltaN.bar.{1}.op ⋙ ((DeltaN.cellular.{1} DeltaN.two).ι ⋙
            Over.forget _).op).obj j).unop.shape) =>
        ∃ f : y.1 ⟶ z.1, (DeltaN.cut 1).map ((DeltaN.bar.{1}.op ⋙
          ((DeltaN.cellular.{1} DeltaN.two).ι ⋙ Over.forget _).op).map f) y.2 = some z.2)
        ⟨op X, DeltaN.cellEquiv (DeltaN.barOverObj X).left.shape fun _ => c⟩
        ⟨op (DeltaN.of.{1} fun _ => ⦋0⦌),
          DeltaN.cellEquiv (DeltaN.barOverObj (DeltaN.of.{1} fun _ => ⦋0⦌)).left.shape
            fun _ => d⟩ := fun X v c d h =>
    Relation.EqvGen.rel _ _ ⟨(vert X v).op, cut_map_barOver_vert X v c d h⟩
  have h01 := (key (DeltaN.of.{1} fun _ => ⦋1⦌) (fun _ => (0 : Fin 2)) (1 : Fin 3) 1
    (Or.inr ⟨rfl, Nat.zero_lt_one⟩)).symm.trans _ _ _
      (key (DeltaN.of.{1} fun _ => ⦋1⦌) (fun _ => (1 : Fin 2)) (1 : Fin 3) 0
        (Or.inl ⟨rfl, le_refl _⟩))
  obtain ⟨⟨X⟩, i⟩ := y
  obtain ⟨c, rfl⟩ := (DeltaN.cellEquiv (DeltaN.barOverObj X).left.shape).surjective i
  obtain ⟨c, rfl⟩ : ∃ c₀ : Fin ((X.shape 0).len + 2), c = fun _ => c₀ :=
    ⟨c 0, funext fun k => by rw [Subsingleton.elim k 0]⟩
  by_cases hc : (c : ℕ) = 0
  · exact key X (fun _ => 0) c 0 (Or.inl ⟨rfl, hc.le⟩)
  · exact (key X (fun _ => 0) c 1 (Or.inr ⟨rfl, Nat.pos_of_ne_zero hc⟩)).trans _ _ _ h01

include sq in
/-- **The bar construction of a type.**  In a pullback of the finite families of types along
the nerve of the cut functor on the opposite of `Δ`, a type `W` is a pair of bimodules over
itself, by the constant map at `W` on the cellular objects over `[2]`.  Its two-sided bar
construction has an active pushforward to the underlying infinity-category, the simplicial
object `d` whose value at `[a]` is the disjoint union of `a + 2` copies of `W`, and `d` has a
colimit cocone with vertex `W`. -/
theorem exists_bar_constMap :
    ∃ (d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 p : SSet.{1})) (G : NDelta.{1} 1 ⊗ Δ[1] ⟶ C)
      (h : NDelta.{1} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 p : SSet.{1}))
      (x : (deltaUnderlying 1 p : SSet.{1}) _⦋0⦌),
      IsActivePushforward p G ∧
        ι₀ ≫ G = NDelta.bar ≫ constMap (Φ := DeltaN.cut 1) sq W
          ((DeltaN.cellular.{1} DeltaN.two).ι ⋙ Over.forget _).op ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 p).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        (∀ X : DeltaN.{1} 1, t.app (op ⦋0⦌) (d.app (op ⦋0⦌) (nerveEquiv.symm (op X))).1 =
          nerveEquiv.symm (single.obj (Fin ((X.shape 0).len + 2) × W))) ∧
        t.app (op ⦋0⦌) x.1 = nerveEquiv.symm (single.obj W) := by
  obtain ⟨G, h, x, hG₁t, hG₁p, hG₂, hG₀, hcol, hd, hx⟩ :=
    exists_prism_constMap sq W PropFam.barEnds.{1} (fun _ _ => ⟨rfl, rfl⟩)
      (op (DeltaN.of.{1} fun _ => ⦋0⦌))
      (DeltaN.cellEquiv (DeltaN.barOverObj (DeltaN.of.{1} fun _ => ⦋0⦌)).left.shape
        fun _ => (0 : Fin 2)) eqvGen_cut_bar
  refine ⟨ι₀ ≫ h, (_ ◁ stdSimplex.δ 2) ≫ G, h, x, hG₂, ?_, ?_, rfl, hcol, fun X => ?_, hx⟩
  · refine ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G) (ι₀_whiskerLeft_δ_two _)).trans
      (Category.assoc _ _ _))).trans (Eq.trans (sq.hom_ext ?_ ?_)
        (nerveMap_comp_constMap (Φ := DeltaN.cut 1) sq W _ DeltaN.bar.{1}.op).symm)
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·)
        ((Category.assoc _ _ _).trans hG₁t)).trans ((ι₀_nerveCocone _).trans
          (constMap_fst (Φ := DeltaN.cut 1) sq W _).symm))
    · exact (Category.assoc _ _ _).trans ((congrArg (ι₀ ≫ ·)
        ((Category.assoc _ _ _).trans hG₁p)).trans ((ι₀_nerveCocone _).trans
          (constMap_snd (Φ := DeltaN.cut 1) sq W _).symm))
  · exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ G)
      (ι₀_whiskerLeft_δ_zero _).symm).trans ((Category.assoc _ _ _).trans
        ((congrArg (ι₀ ≫ ·) hG₀).trans (Category.assoc _ _ _).symm)))
  · exact (hd (op X)).trans (congrArg (fun k => nerveEquiv.symm (single.obj (Fin k × W)))
      (Fin.prod_univ_one _))

/-- The family of types at a vertex of the types with `n` compatible tensor products. -/
noncomputable def deltaVal {n : ℕ} (x : (pullback proj (NDelta.cut.{1} n) : SSet.{1}) _⦋0⦌) :
    TypeFam :=
  nerveEquiv ((deltaFst n).app (op ⦋0⦌) x)

/-- The constant algebra at a type `W` over the cellular objects over `[2]`, in the types with
one tensor product: the type `W` as a pair of bimodules over itself. -/
noncomputable def barAlg (W : Type) :
    NDelta.cellOver.{1} DeltaN.two ⟶ pullback proj (NDelta.cut.{1} 1) :=
  constMap (Φ := DeltaN.cut 1) (isPullback_deltaProj 1) W
    ((DeltaN.cellular.{1} DeltaN.two).ι ⋙ Over.forget _).op

/-- The constant algebra at a type over the cellular objects over `[2]` is an algebra. -/
theorem isDeltaAlg_barAlg (W : Type) :
    IsDeltaAlg (NDelta.cellOverProj DeltaN.two) (deltaProj 1) (barAlg W) :=
  isDeltaAlg_constMap (isPullback_deltaProj 1) W _

/-- **The tensor product of a type with itself over itself.**  In the types with one tensor
product, the disjoint union, the two-sided bar construction of the constant algebra at `W` has
an active pushforward to the underlying infinity-category, a simplicial object `d` whose value
at `[0]` is the disjoint union of two copies of `W`, the plain tensor product, and `d` has a
colimit cocone whose vertex is `W`. -/
theorem exists_bar_barAlg (W : Type) :
    ∃ (d : NDelta.{1} 1 ⟶ (deltaUnderlying 1 (deltaProj 1) : SSet.{1}))
      (G : NDelta.{1} 1 ⊗ Δ[1] ⟶ pullback proj (NDelta.cut.{1} 1))
      (h : NDelta.{1} 1 ⊗ Δ[1] ⟶ (deltaUnderlying 1 (deltaProj 1) : SSet.{1}))
      (x : (deltaUnderlying 1 (deltaProj 1) : SSet.{1}) _⦋0⦌),
      IsActivePushforward (deltaProj 1) G ∧ ι₀ ≫ G = NDelta.bar ≫ barAlg W ∧
        ι₁ ≫ G = d ≫ (deltaUnderlying 1 (deltaProj 1)).ι ∧ ι₀ ≫ h = d ∧ IsColimitCocone h x ∧
        deltaVal (d.app (op ⦋0⦌) (NDelta.pt fun _ => ⦋0⦌)).1 = single.obj (Fin 2 × W) ∧
        deltaVal x.1 = single.obj W := by
  obtain ⟨d, G, h, x, hG, hG₀, hG₁, hh, hcol, hd, hx⟩ :=
    exists_bar_constMap (isPullback_deltaProj 1) W
  exact ⟨d, G, h, x, hG, hG₀, hG₁, hh, hcol,
    (Equiv.eq_symm_apply nerveEquiv).1 (hd (DeltaN.of.{1} fun _ => ⦋0⦌)),
    (Equiv.eq_symm_apply nerveEquiv).1 hx⟩

end Bar

end TypeFam

end InfinityCat
