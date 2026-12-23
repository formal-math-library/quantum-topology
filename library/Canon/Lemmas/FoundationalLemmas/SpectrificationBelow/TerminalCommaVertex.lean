import Canon.AlgebraicTopology.Quasicategory.KanExtension
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.CoconeSpaceNerve
import Canon.Lemmas.SSet.HomSpaceEdge
import Canon.Lemmas.SSet.HomSpaceNerve
import Canon.Lemmas.SSet.NerveRightKanExtension

/-!
# Terminal vertices of a comma over a point

If the vertex `(z, id)` of the comma `p ↓ p z` of a map `p : E ⟶ B` of quasi-categories is
terminal, then `p` gives bijections from the morphisms `y ⟶ z` of the homotopy category of `E`
to the morphisms `p y ⟶ p z` of that of `B`: the vertex is what makes `z` a value of the right
adjoint of `p` at `p z`.

## Main results

* `FoundationalLemmas.SpectrificationBelow.bijective_mapHomotopyCategory_of_terminal`: the bijection.
-/

universe u

open CategoryTheory hiding yonedaEquiv yonedaEquiv_comp
open SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits Simplicial
  Opposite

noncomputable section

namespace FoundationalLemmas.SpectrificationBelow

open SSet

/-- The functor of homotopy categories of a map of simplicial sets. -/
abbrev hoMap {X Y : SSet.{u}} (f : X ⟶ Y) :
    ((truncation 2).obj X).HomotopyCategory ⥤ ((truncation 2).obj Y).HomotopyCategory :=
  Truncated.mapHomotopyCategory ((truncation 2).map f)

/-- The object of the homotopy category named by a vertex. -/
abbrev hoVertex {X : SSet.{u}} (x : X _⦋0⦌) : ((truncation 2).obj X).HomotopyCategory :=
  Truncated.HomotopyCategory.mk x

/-- The class of an edge in the homotopy category. -/
abbrev hoEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) : hoVertex x ⟶ hoVertex y :=
  Truncated.HomotopyCategory.homMk e.toTruncated

variable {X : SSet.{u}}

/-- The class of a degenerate edge is the identity. -/
theorem hoEdge_id (x : X _⦋0⦌) : hoEdge (Edge.id x) = 𝟙 (hoVertex x) :=
  Truncated.HomotopyCategory.homMk_id (V := (truncation 2).obj X) x

/-- Edges with a contractible mapping space between their ends have one class. -/
theorem hoEdge_eq_of_contractible {x y : X _⦋0⦌}
    (h : trivialFibrations (toUnit (homSpace X x y))) (e e' : Edge x y) :
    hoEdge e = hoEdge e' := by
  have hv : ∀ φ : Edge x y, ∃ k : (Δ[0] : SSet.{u}) ⟶ homSpace X x y,
      homSpaceEdge (yonedaEquiv k) = φ := fun φ => by
    obtain ⟨k, hk⟩ := exists_homSpaceCylinder_eq (Z := Δ[0]) (x := x) (y := y)
      (fst _ _ ≫ yonedaEquiv.symm φ.edge)
      (by rw [lift_fst_assoc, const_comp, Edge.yonedaEquiv_symm_app_zero])
      (by rw [lift_fst_assoc, const_comp, Edge.yonedaEquiv_symm_app_one])
    exact ⟨k, homSpaceEdge_eq_of_homSpaceCylinder k φ hk⟩
  obtain ⟨k, hk⟩ := hv e
  obtain ⟨k', hk'⟩ := hv e'
  obtain ⟨q⟩ := nonempty_edge_of_trivialFibrations_toUnit h (yonedaEquiv k) (yonedaEquiv k')
  obtain ⟨d, ⟨s⟩, ⟨t⟩⟩ := exists_compStruct_homSpaceEdge q
  rw [hk'] at s
  rw [hk] at t
  have hs : hoEdge (Edge.id x) ≫ hoEdge e' = hoEdge d :=
    Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  have ht : hoEdge e ≫ hoEdge (Edge.id y) = hoEdge d :=
    Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated
  rw [hoEdge_id, Category.id_comp] at hs
  rw [hoEdge_id, Category.comp_id] at ht
  exact ht.trans hs.symm

/-- The map of a degenerate edge is constant. -/
theorem yonedaEquiv_symm_edge_id (x : X _⦋0⦌) :
    yonedaEquiv.symm (Edge.id x).edge = (const x : (Δ[1] : SSet.{u}) ⟶ X) := by
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  exact (const_app_edge (Z := (Δ[1] : SSet.{u})) x (stdSimplex.objEquiv.symm (𝟙 _))).symm

/-- A square in a simplicial set gives a commutative square of classes. -/
theorem hoEdge_square {a b c d : X _⦋0⦌} (top : Edge a b) (right : Edge b d) (left : Edge a c)
    (bottom : Edge c d) (s : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ X)
    (ht : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 Δ[1]) ≫ s = yonedaEquiv.symm top.edge)
    (hb : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 Δ[1]) ≫ s = yonedaEquiv.symm bottom.edge)
    (hl : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 0)) ≫ s = yonedaEquiv.symm left.edge)
    (hr : lift (𝟙 Δ[1]) (const (stdSimplex.obj₀Equiv.symm 1)) ≫ s = yonedaEquiv.symm right.edge) :
    hoEdge top ≫ hoEdge right = hoEdge left ≫ hoEdge bottom := by
  have face : ∀ (i : Fin 3) (t t' : (Δ[1] : SSet.{u}) _⦋2⦌),
      X.δ i (s.app (op ⦋2⦌) (t, t')) =
        s.app (op ⦋1⦌) ((Δ[1] : SSet.{u}).δ i t, (Δ[1] : SSet.{u}).δ i t') :=
    fun i t t' => app_pair_naturality s (SimplexCategory.δ i).op t t'
  have side : ∀ (φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) {p q : X _⦋0⦌} (e : Edge p q),
      φ ≫ s = yonedaEquiv.symm e.edge → s.app (op ⦋1⦌) (yonedaEquiv φ) = e.edge :=
    fun φ p q e he => (yonedaEquiv_comp φ s).symm.trans (by rw [he, Equiv.apply_symm_apply])
  have cI : yonedaEquiv (𝟙 (Δ[1] : SSet.{u})) = stdSimplex.objMk₁ 1 :=
    stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have c0 : yonedaEquiv (const (stdSimplex.obj₀Equiv.symm 0) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.objMk₁ 2 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have c1 : yonedaEquiv (const (stdSimplex.obj₀Equiv.symm 1) : (Δ[1] : SSet.{u}) ⟶ Δ[1]) =
      stdSimplex.objMk₁ 0 := stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl
  have eT : s.app (op ⦋1⦌) (stdSimplex.objMk₁ 2, stdSimplex.objMk₁ 1) = top.edge := by
    rw [← c0, ← cI]; exact side _ _ ht
  have eB : s.app (op ⦋1⦌) (stdSimplex.objMk₁ 0, stdSimplex.objMk₁ 1) = bottom.edge := by
    rw [← c1, ← cI]; exact side _ _ hb
  have eL : s.app (op ⦋1⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 2) = left.edge := by
    rw [← c0, ← cI]; exact side _ _ hl
  have eR : s.app (op ⦋1⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 0) = right.edge := by
    rw [← c1, ← cI]; exact side _ _ hr
  have P : (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 ∧
      (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 ∧
      (Δ[1] : SSet.{u}).δ 2 (stdSimplex.objMk₁ 2 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 2 :=
    ⟨stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
      stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
      stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl⟩
  have Q : (Δ[1] : SSet.{u}).δ 0 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 0 ∧
      (Δ[1] : SSet.{u}).δ 1 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 ∧
      (Δ[1] : SSet.{u}).δ 2 (stdSimplex.objMk₁ 1 : (Δ[1] : SSet.{u}) _⦋2⦌) =
      stdSimplex.objMk₁ 1 :=
    ⟨stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
      stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl,
      stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl⟩
  let diag : Edge a d := Edge.mk (s.app (op ⦋1⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 1))
    (by
      rw [← top.src_eq, ← eT]
      refine (app_pair_naturality s (SimplexCategory.δ 1).op _ _).trans
        (Eq.trans ?_ (app_pair_naturality s (SimplexCategory.δ 1).op _ _).symm)
      exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)))
    (by
      rw [← right.tgt_eq, ← eR]
      refine (app_pair_naturality s (SimplexCategory.δ 0).op _ _).trans
        (Eq.trans ?_ (app_pair_naturality s (SimplexCategory.δ 0).op _ _).symm)
      exact congrArg (s.app _) (Prod.ext (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)
        (stdSimplex.ext _ _ fun i => by fin_cases i; rfl)))
  have T : Edge.CompStruct top right diag :=
    Edge.CompStruct.mk (s.app (op ⦋2⦌) (stdSimplex.objMk₁ 2, stdSimplex.objMk₁ 1))
      (by rw [face, P.2.2, Q.2.2, eT]) (by rw [face, P.1, Q.1, eR])
      (by rw [face, P.2.1, Q.2.1]; rfl)
  have T' : Edge.CompStruct left bottom diag :=
    Edge.CompStruct.mk (s.app (op ⦋2⦌) (stdSimplex.objMk₁ 1, stdSimplex.objMk₁ 2))
      (by rw [face, P.2.2, Q.2.2, eL]) (by rw [face, P.1, Q.1, eB])
      (by rw [face, P.2.1, Q.2.1]; rfl)
  exact (Truncated.HomotopyCategory.homMk_comp_homMk T.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_comp_homMk T'.toTruncated).symm

/-- The map `Δ[1] ⊗ Δ[1] ⟶ Δ[2]` with the corners `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)` at the
vertices `0`, `1`, `2`, `2`. -/
def foldSquare : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ Δ[2] where
  app m := ↾fun (x : (Δ[1] : SSet.{u}).obj m × (Δ[1] : SSet.{u}).obj m) =>
    stdSimplex.objMk ⟨fun l =>
      if stdSimplex.asOrderHom x.1 l = 1 then 2
      else if stdSimplex.asOrderHom x.2 l = 1 then 1 else 0, fun l l' h => by
        have key : ∀ a a' b b' : Fin 2, a ≤ a' → b ≤ b' →
            (if a = 1 then (2 : Fin 3) else if b = 1 then 1 else 0) ≤
              (if a' = 1 then 2 else if b' = 1 then 1 else 0) := by decide
        exact key _ _ _ _ ((stdSimplex.asOrderHom x.1).monotone h)
          ((stdSimplex.asOrderHom x.2).monotone h)⟩

variable {E B : SSet.{u}} (p : E ⟶ B)

/-- A vertex of `Δ[1]` times a simplicial set. -/
theorem const_whiskerRight (c : (Δ[1] : SSet.{u}) _⦋0⦌) (W : SSet.{u}) :
    (const c : (Δ[0] : SSet.{u}) ⟶ Δ[1]) ▷ W = snd Δ[0] W ≫ lift (const c) (𝟙 W) := by
  apply CartesianMonoidalCategory.hom_ext <;> simp

/-- The end `c` of a family of arrows, read as a map. -/
theorem curry_comp_evVertex {W : SSet.{u}} (i : Fin 2) (a : Δ[1] ⊗ W ⟶ B) :
    curry a ≫ B.evVertex i =
      curry (snd Δ[0] W ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ a) :=
  (curry_comp_eHomWhiskerRight _ a).trans
    (congrArg curry (by rw [const_whiskerRight, Category.assoc]))

/-- The two equations of a map into the comma `p ↓ q`, in the form of an uncurried square. -/
theorem exists_map_to_comma {W : SSet.{u}} (q : (Δ[0] : SSet.{u}) ⟶ B) (a : Δ[1] ⊗ W ⟶ B)
    (f : W ⟶ E) (h₀ : lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ a = f ≫ p)
    (h₁ : lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ a =
      stdSimplex.isTerminalObj₀.from W ≫ q) :
    ∃ k : W ⟶ comma p q, k ≫ comma.toArrow p q = curry a ∧
      k ≫ comma.toProd p q ≫ fst _ _ = f := by
  refine ⟨pullback.lift (curry a) (lift f (stdSimplex.isTerminalObj₀.from W)) ?_,
    pullback.lift_fst _ _ _, (pullback.lift_snd_assoc _ _ _ _).trans (lift_fst _ _)⟩
  apply CartesianMonoidalCategory.hom_ext
  · refine ((Category.assoc _ _ _).trans (congrArg (curry a ≫ ·) (lift_fst _ _))).trans
      (((curry_comp_evVertex 0 a).trans ?_).trans
        ((Category.assoc _ _ _).trans ((congrArg (lift f _ ≫ ·) (tensorHom_fst _ _)).trans
          ((lift_fst_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
            (comp_toEHomStdSimplexZero_eq _))))).symm)
    rw [h₀]
  · refine ((Category.assoc _ _ _).trans (congrArg (curry a ≫ ·) (lift_snd _ _))).trans
      (((curry_comp_evVertex 1 a).trans ?_).trans
        ((Category.assoc _ _ _).trans ((congrArg (lift f _ ≫ ·) (tensorHom_snd _ _)).trans
          ((lift_snd_assoc _ _ _).trans ((Category.assoc _ _ _).symm.trans
            (comp_toEHomStdSimplexZero_eq _))))).symm)
    rw [h₁]

/-- The equations of a map into the comma `p ↓ q`. -/
theorem comma_ends {W : SSet.{u}} (q : (Δ[0] : SSet.{u}) ⟶ B) (k : W ⟶ comma p q) :
    lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 W) ≫ uncurry (k ≫ comma.toArrow p q) =
        k ≫ comma.toProd p q ≫ fst _ _ ≫ p ∧
      lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 W) ≫ uncurry (k ≫ comma.toArrow p q) =
        stdSimplex.isTerminalObj₀.from W ≫ q := by
  have e : k ≫ comma.toArrow p q ≫ lift (B.evVertex 0) (B.evVertex 1) =
      k ≫ comma.toProd p q ≫ ((p ≫ B.toEHomStdSimplexZero) ⊗ₘ (q ≫ B.toEHomStdSimplexZero)) :=
    k ≫= pullback.condition
  have ha : k ≫ comma.toArrow p q = curry (uncurry (k ≫ comma.toArrow p q)) :=
    (curry_uncurry _).symm
  generalize uncurry (k ≫ comma.toArrow p q) = a at ha ⊢
  have ev : ∀ i, k ≫ comma.toArrow p q ≫ B.evVertex i =
      curry (snd Δ[0] W ≫ lift (const (stdSimplex.obj₀Equiv.symm i)) (𝟙 W) ≫ a) := fun i =>
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ B.evVertex i) ha).trans (curry_comp_evVertex i a))
  have cancel : ∀ {r r' : W ⟶ B}, snd Δ[0] W ≫ r = snd Δ[0] W ≫ r' → r = r' := fun {r r'} h => by
    have h' := congrArg (lift (stdSimplex.isTerminalObj₀.from W) (𝟙 W) ≫ ·) h
    simpa using h'
  constructor
  · refine cancel (curry_injective ((ev 0).symm.trans ?_))
    refine ((congrArg (fun t => k ≫ comma.toArrow p q ≫ t)
      (lift_fst (B.evVertex 0) (B.evVertex 1)).symm).trans ?_).trans
      (comp_toEHomStdSimplexZero_eq (k ≫ comma.toProd p q ≫ fst _ _ ≫ p))
    refine ((congrArg (k ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ fst _ _) e))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (comma.toProd p q ≫ ·) (tensorHom_fst _ _))))).trans ?_
    simp only [Category.assoc]
  · refine cancel (curry_injective ((ev 1).symm.trans ?_))
    refine ((congrArg (fun t => k ≫ comma.toArrow p q ≫ t)
      (lift_snd (B.evVertex 0) (B.evVertex 1)).symm).trans ?_).trans
      ((comp_toEHomStdSimplexZero_eq ((k ≫ comma.toProd p q ≫ snd _ _) ≫ q)).trans
        (congrArg curry (congrArg (snd _ _ ≫ ·)
          (congrArg (· ≫ q) (stdSimplex.isTerminalObj₀.hom_ext _ _)))))
    refine ((congrArg (k ≫ ·) (Category.assoc _ _ _).symm).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ snd _ _) e))).trans ?_
    refine ((Category.assoc _ _ _).trans (congrArg (k ≫ ·) ((Category.assoc _ _ _).trans
      (congrArg (comma.toProd p q ≫ ·) (tensorHom_snd _ _))))).trans ?_
    simp only [Category.assoc]

/-- The arrows of a restricted family of points of the comma. -/
theorem uncurry_comp_toArrow {V W : SSet.{u}} (q : (Δ[0] : SSet.{u}) ⟶ B) (j : V ⟶ W)
    (k : W ⟶ comma p q) :
    uncurry ((j ≫ k) ≫ comma.toArrow p q) = Δ[1] ◁ j ≫ uncurry (k ≫ comma.toArrow p q) :=
  (congrArg uncurry (Category.assoc _ _ _)).trans (uncurry_natural_left _ _)

variable [Quasicategory E] [Quasicategory B]

omit [Quasicategory E] [Quasicategory B] in
/-- The class of the image of an edge. -/
theorem hoMap_hoEdge {x y : E _⦋0⦌} (e : Edge x y) :
    (hoMap p).map (hoEdge e) = hoEdge (e.map p) :=
  Truncated.mapHomotopyCategory_homMk _ _

/-- **Homs into a terminal object of a comma over a point.**  If the vertex `(z, id)` of
`p ↓ p z` is terminal, then `p` is a bijection on the morphisms into `z` of the homotopy
categories. -/
theorem bijective_mapHomotopyCategory_of_terminal {z : E _⦋0⦌}
    (v : (comma p (yonedaEquiv.symm (p.app _ z))) _⦋0⦌)
    (hA : uncurry (yonedaEquiv.symm v ≫ comma.toArrow _ _) =
      snd Δ[1] Δ[0] ≫ yonedaEquiv.symm (p.app _ z))
    (hP : yonedaEquiv.symm v ≫ comma.toProd _ _ ≫ fst _ _ = yonedaEquiv.symm z)
    (hv : ∀ w, trivialFibrations (toUnit (homSpace _ w v))) (y : E _⦋0⦌) :
    Function.Bijective fun f : hoVertex y ⟶ hoVertex z ↦ (hoMap p).map f := by
  let q : (Δ[0] : SSet.{u}) ⟶ B := yonedaEquiv.symm (p.app _ z)
  have hfrom : ∀ W : SSet.{u}, stdSimplex.isTerminalObj₀.from W ≫ q = const (p.app _ z) :=
    fun W => by
      change _ ≫ yonedaEquiv.symm _ = _
      rw [yonedaEquiv_symm_zero, comp_const]
  -- the vertex of the comma of an edge from `p y` to `p z`
  have mkVertex : ∀ α : Edge (p.app _ y) (p.app _ z), ∃ w : (Δ[0] : SSet.{u}) ⟶ comma p q,
      uncurry (w ≫ comma.toArrow p q) = fst Δ[1] Δ[0] ≫ yonedaEquiv.symm α.edge ∧
        w ≫ comma.toProd p q ≫ fst _ _ = yonedaEquiv.symm y := fun α => by
    obtain ⟨w, hw, hw'⟩ := exists_map_to_comma p q (fst Δ[1] Δ[0] ≫ yonedaEquiv.symm α.edge)
      (yonedaEquiv.symm y)
      (by rw [lift_fst_assoc, const_comp, Edge.yonedaEquiv_symm_app_zero,
        yonedaEquiv_symm_zero, const_comp])
      (by rw [lift_fst_assoc, const_comp, Edge.yonedaEquiv_symm_app_one, hfrom])
    exact ⟨w, (congrArg uncurry hw).trans (uncurry_curry _), hw'⟩
  -- an edge of the comma from the vertex of `α` to `v` gives a preimage of the class of `α`
  have proj : ∀ {α : Edge (p.app _ y) (p.app _ z)} (w : (Δ[0] : SSet.{u}) ⟶ comma p q),
      uncurry (w ≫ comma.toArrow p q) = fst Δ[1] Δ[0] ≫ yonedaEquiv.symm α.edge →
      w ≫ comma.toProd p q ≫ fst _ _ = yonedaEquiv.symm y →
      ∀ e : Edge (yonedaEquiv w) v, ∃ f : Edge y z,
        f.edge = (comma.toProd p q ≫ fst _ _).app _ e.edge ∧ hoEdge (f.map p) = hoEdge α := by
    intro α w hw hw' e
    have hs : const (stdSimplex.obj₀Equiv.symm 0) ≫ yonedaEquiv.symm e.edge = w := by
      rw [const_comp, Edge.yonedaEquiv_symm_app_zero, ← yonedaEquiv_symm_zero,
        Equiv.symm_apply_apply]
    have ht : const (stdSimplex.obj₀Equiv.symm 1) ≫ yonedaEquiv.symm e.edge =
        yonedaEquiv.symm v := by
      rw [const_comp, Edge.yonedaEquiv_symm_app_one, yonedaEquiv_symm_zero]
    have hsrc : (comma.toProd p q ≫ fst _ _).app _ (yonedaEquiv w) = y := by
      rw [← yonedaEquiv_comp, hw', Equiv.apply_symm_apply]
    have htgt : (comma.toProd p q ≫ fst _ _).app _ v = z := by
      rw [← Equiv.apply_symm_apply yonedaEquiv v, ← yonedaEquiv_comp, hP, Equiv.apply_symm_apply]
    let f : Edge y z := Edge.mk ((comma.toProd p q ≫ fst _ _).app _ e.edge)
      ((e.map _).src_eq.trans hsrc) ((e.map _).tgt_eq.trans htgt)
    refine ⟨f, rfl, ?_⟩
    obtain ⟨s₀, s₁⟩ := comma_ends p q (yonedaEquiv.symm e.edge)
    have vert : ∀ (c : (Δ[1] : SSet.{u}) _⦋0⦌) (k : (Δ[0] : SSet.{u}) ⟶ comma p q),
        const c ≫ yonedaEquiv.symm e.edge = k →
        lift (𝟙 Δ[1]) (const c) ≫ uncurry (yonedaEquiv.symm e.edge ≫ comma.toArrow p q) =
          lift (𝟙 Δ[1]) (stdSimplex.isTerminalObj₀.from _) ≫
            uncurry (k ≫ comma.toArrow p q) := by
      intro c k hk
      rw [← hk, uncurry_comp_toArrow, ← Category.assoc (lift _ _), lift_whiskerLeft, comp_const]
    have hq : hoEdge (f.map p) ≫ hoEdge (Edge.id (p.app _ z)) =
        hoEdge α ≫ hoEdge (Edge.id (p.app _ z)) := by
      refine hoEdge_square (f.map p) (Edge.id _) α (Edge.id _)
        (uncurry (yonedaEquiv.symm e.edge ≫ comma.toArrow p q)) ?_ ?_ ?_ ?_
      · rw [s₀]
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
        rfl
      · rw [s₁, yonedaEquiv_symm_edge_id]
        exact hfrom _
      · rw [vert _ w hs, hw, lift_fst_assoc, Category.id_comp]
      · rw [vert _ _ ht, hA, lift_snd_assoc, yonedaEquiv_symm_edge_id, yonedaEquiv_symm_zero,
          comp_const]
    rwa [hoEdge_id, Category.comp_id, Category.comp_id] at hq
  constructor
  · intro m m' hm
    obtain ⟨f, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
    obtain ⟨f', rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m'
    have hm' : hoEdge (f'.map p) = hoEdge (f.map p) :=
      ((hoMap_hoEdge p f').symm.trans hm.symm).trans (hoMap_hoEdge p f)
    obtain ⟨w, hw, hw'⟩ := mkVertex (f.map p)
    have lifts : ∀ g : Edge y z, hoEdge (g.map p) = hoEdge (f.map p) →
        ∃ e : Edge (yonedaEquiv w) v, g.edge = (comma.toProd p q ≫ fst _ _).app _ e.edge := by
      intro g hg
      obtain ⟨σ⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff (g.map p) (Edge.id _)
        (f.map p)).2 (by
          change hoEdge (g.map p) ≫ hoEdge (Edge.id (p.app _ z)) = hoEdge (f.map p)
          rw [hoEdge_id, Category.comp_id, hg])
      have corner : ∀ (φ : (Δ[1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[1]) (x : (Δ[2] : SSet.{u}) _⦋1⦌),
          yonedaEquiv (φ ≫ foldSquare) = x →
          φ ≫ foldSquare ≫ yonedaEquiv.symm σ.simplex =
            yonedaEquiv.symm ((yonedaEquiv.symm σ.simplex).app _ x) := by
        intro φ x hx
        apply yonedaEquiv.injective
        rw [Equiv.apply_symm_apply, ← hx, ← yonedaEquiv_comp, Category.assoc]
      have hface : ∀ i, (yonedaEquiv.symm σ.simplex).app (op ⦋1⦌)
          (yonedaEquiv (stdSimplex.δ (n := 1) i)) = B.δ i σ.simplex := fun i => by
        rw [← yonedaEquiv_comp, stdSimplex.δ_comp_yonedaEquiv_symm, Equiv.apply_symm_apply]
      obtain ⟨k, hk, hk'⟩ := exists_map_to_comma p q
        (foldSquare ≫ yonedaEquiv.symm σ.simplex) (yonedaEquiv.symm g.edge) (by
          rw [corner _ (yonedaEquiv (stdSimplex.δ (n := 1) 2))
            (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), hface, σ.d₂]
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, yonedaEquiv_comp, Equiv.apply_symm_apply]
          rfl) (by
          rw [corner _ ((Δ[2] : SSet.{u}).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op
              (stdSimplex.obj₀Equiv.symm 2))
            (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), NatTrans.naturality_apply]
          have h2 : (yonedaEquiv.symm σ.simplex).app (op ⦋0⦌)
              (stdSimplex.obj₀Equiv.symm 2) = p.app _ z := by
            refine Eq.trans ?_ (Edge.id (p.app _ z)).tgt_eq
            refine Eq.trans ?_ (congrArg (B.δ 0) ((hface 0).trans σ.d₀))
            rw [show (stdSimplex.obj₀Equiv.symm 2 : (Δ[2] : SSet.{u}) _⦋0⦌) =
                (Δ[2] : SSet.{u}).δ 0 (yonedaEquiv (stdSimplex.δ (n := 1) 0)) from
                stdSimplex.ext _ _ fun l => by fin_cases l; rfl]
            exact NatTrans.naturality_apply (yonedaEquiv.symm σ.simplex) _ _
          rw [h2]
          refine Eq.trans ?_ (hfrom _).symm
          apply yonedaEquiv.injective
          rw [Equiv.apply_symm_apply]
          rfl)
      have endpt : ∀ (c : (Δ[1] : SSet.{u}) _⦋0⦌) (t : (Δ[0] : SSet.{u}) ⟶ comma p q),
          uncurry (t ≫ comma.toArrow p q) = lift (fst Δ[1] Δ[0]) (const c) ≫ foldSquare ≫
            yonedaEquiv.symm σ.simplex →
          t ≫ comma.toProd p q ≫ fst _ _ = const c ≫ yonedaEquiv.symm g.edge →
          const c ≫ k = t := by
        intro c t htA htP
        apply pullback.hom_ext
        · refine uncurry_injective ?_
          change uncurry ((const c ≫ k) ≫ comma.toArrow p q) = uncurry (t ≫ comma.toArrow p q)
          rw [htA, uncurry_comp_toArrow]
          refine (congrArg (_ ≫ ·) ((congrArg uncurry hk).trans (uncurry_curry _))).trans ?_
          simp only [← Category.assoc]
          refine congrArg (fun φ => (φ ≫ foldSquare) ≫ yonedaEquiv.symm σ.simplex) ?_
          apply CartesianMonoidalCategory.hom_ext <;> simp
        · change (const c ≫ k) ≫ comma.toProd p q = t ≫ comma.toProd p q
          refine CartesianMonoidalCategory.hom_ext _ _ ?_
            (stdSimplex.isTerminalObj₀.hom_ext _ _)
          rw [Category.assoc, Category.assoc, Category.assoc, hk', htP]
      have edge' : ∀ (c : (Δ[1] : SSet.{u}) _⦋0⦌) (x : (Δ[2] : SSet.{u}) _⦋1⦌),
          yonedaEquiv (lift (𝟙 Δ[1]) (const c) ≫ foldSquare) = x →
          lift (fst Δ[1] Δ[0]) (const c) ≫ foldSquare ≫ yonedaEquiv.symm σ.simplex =
            fst Δ[1] Δ[0] ≫ yonedaEquiv.symm ((yonedaEquiv.symm σ.simplex).app _ x) := by
        intro c x hx
        rw [← corner _ x hx, ← Category.assoc (fst _ _), comp_lift, Category.comp_id, comp_const]
      have k₀ : const (stdSimplex.obj₀Equiv.symm 0) ≫ k = w := by
        refine endpt _ w ?_ ?_
        · rw [edge' _ (yonedaEquiv (stdSimplex.δ (n := 1) 1))
            (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), hface, σ.d₁, hw]
        · rw [hw', const_comp, Edge.yonedaEquiv_symm_app_zero, yonedaEquiv_symm_zero]
      have k₁ : const (stdSimplex.obj₀Equiv.symm 1) ≫ k = yonedaEquiv.symm v := by
        refine endpt _ _ ?_ ?_
        · rw [edge' _ (yonedaEquiv (stdSimplex.δ (n := 1) 0))
            (stdSimplex.ext _ _ fun l => by fin_cases l <;> rfl), hface, σ.d₀, hA]
          rw [yonedaEquiv_symm_edge_id, comp_const, yonedaEquiv_symm_zero, comp_const]
        · rw [hP, const_comp, Edge.yonedaEquiv_symm_app_one, yonedaEquiv_symm_zero]
      have e₀ : (comma p q).δ 1 (yonedaEquiv k) = yonedaEquiv w := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_one_eq_const, k₀]
      have e₁ : (comma p q).δ 0 (yonedaEquiv k) = v := by
        rw [← stdSimplex.yonedaEquiv_δ_comp, stdSimplex.δ_zero_eq_const, k₁,
          Equiv.apply_symm_apply]
      refine ⟨Edge.mk (yonedaEquiv k) e₀ e₁, ?_⟩
      change g.edge = (comma.toProd p q ≫ fst _ _).app _ (yonedaEquiv k)
      rw [← yonedaEquiv_comp, hk', Equiv.apply_symm_apply]
    obtain ⟨e, he⟩ := lifts f rfl
    obtain ⟨e', he'⟩ := lifts f' hm'
    have key := congrArg (hoMap (comma.toProd p q ≫ fst _ _)).map
      (hoEdge_eq_of_contractible (hv _) e e')
    rw [hoMap_hoEdge, hoMap_hoEdge] at key
    have hsrc : (comma.toProd p q ≫ fst _ _).app _ (yonedaEquiv w) = y := by
      rw [← yonedaEquiv_comp, hw', Equiv.apply_symm_apply]
    have htgt : (comma.toProd p q ≫ fst _ _).app _ v = z := by
      rw [← Equiv.apply_symm_apply yonedaEquiv v, ← yonedaEquiv_comp, hP, Equiv.apply_symm_apply]
    have conv : ∀ (g : Edge y z) (d : Edge (yonedaEquiv w) v),
        g.edge = (comma.toProd p q ≫ fst _ _).app _ d.edge →
        hoEdge g = eqToHom (congrArg hoVertex hsrc.symm) ≫
          hoEdge (d.map (comma.toProd p q ≫ fst _ _)) ≫ eqToHom (congrArg hoVertex htgt) :=
      fun g d hd => (InfinityCat.TwoCells.eqToHom_homMk_eqToHom _ _ hd.symm _ _).symm
    exact (conv f e he).trans
      ((congrArg (fun m => eqToHom _ ≫ m ≫ eqToHom _) key).trans (conv f' e' he').symm)
  · intro m
    obtain ⟨α, hα⟩ := InfinityCat.TwoCells.exists_homMk_eq (E := B) (x := p.app _ y)
      (y := p.app _ z) m
    obtain ⟨w, hw, hw'⟩ := mkVertex α
    obtain ⟨k⟩ := nonempty_hom_of_trivialFibrations_toUnit (hv (yonedaEquiv w))
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ k
    obtain ⟨f, -, hf⟩ := proj w hw hw' e
    exact ⟨hoEdge f, (hoMap_hoEdge p f).trans (hf.trans hα)⟩

end FoundationalLemmas.SpectrificationBelow

end
