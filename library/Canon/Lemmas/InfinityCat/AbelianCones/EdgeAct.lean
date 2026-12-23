import Canon.Lemmas.InfinityCat.AbelianCones.VertexValue

/-!
# The actions of morphisms on vertices

In a coherent diagram of simplicial abelian groups an identity acts as the identity on vertices.
For a complex of diagrams with fillable values the action of a composite on a cycle differs from
the composite of the actions by a boundary, as the two paths of a triangle span an edge of the
chains of paths.

## Main results

* `CoherentNerve.AbDiagram.edgeAct_id`;
* `CoherentNerve.AbDiagram.Hom.app_edgeAct`, `CoherentNerve.AbDiagram.act_edge`;
* `CoherentNerve.AbComplex.exists_edgeAct_comp_sub`.
-/

universe v

open CategoryTheory Simplicial Opposite DerivedGeometry

namespace CoherentNerve

variable {P : Type v} [Category.{v} P]

namespace AbDiagram

variable {D D' : AbDiagram P}

/-- An identity acts as the identity on vertices. -/
theorem edgeAct_id (p : P) (x : (D.obj p).obj (op ⦋0⦌)) : D.edgeAct (𝟙 p) x = x := by
  let f : ⦋1⦌ ⟶ ⦋0⦌ := SimplexCategory.isTerminalZero.from _
  have e : ComposableArrows.mk₁ (𝟙 p) =
      (ComposableArrows.mk₀ p).whiskerLeft (SimplexCategory.toCat.map f).toFunctor :=
    ComposableArrows.ext₁ rfl rfl
      ((((ComposableArrows.mk₀ p).map_id 0).symm.trans rfl).trans
        ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine eq_of_heq ((AbDiagram.act_heq (E := D) e ⟨0⟩ ⟨1⟩ _ _ HEq.rfl).trans (heq_of_eq ?_))
  refine (DFunLike.congr_fun (D.act_comap f (ComposableArrows.mk₀ p) ⟨0⟩ ⟨1⟩ _
    (Chains.edge (⟨0⟩ : Level.{v} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)) x).symm.trans ?_
  have hid : (Chains.push (levelMap f)
      (Chains.edge (⟨0⟩ : Level.{v} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _) :
        (Chains (⟨0⟩ : Level.{v} 0) ⟨0⟩).obj (op ⦋0⦌)) = Chains.id _ _ :=
    Chains.ext fun i => Set.ext fun y => by
      obtain rfl : y = ⟨0⟩ := ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)
      exact ⟨fun _ => rfl,
        fun _ => ⟨⟨0⟩, Or.inl rfl, ULift.ext _ _ (Subsingleton.elim (α := Fin 1) _ _)⟩⟩
  exact (congrArg (fun s => D.act (ComposableArrows.mk₀ p) ⟨0⟩ ⟨0⟩ _ s x) hid).trans
    (DFunLike.congr_fun (D.act_id _ _ _) x)

/-- A map of diagrams commutes with the actions of morphisms on vertices. -/
theorem Hom.app_edgeAct (φ : Hom D D') {p q : P} (g : p ⟶ q) (x : (D.obj p).obj (op ⦋0⦌)) :
    (φ.app q).app _ (D.edgeAct g x) = D'.edgeAct g ((φ.app p).app _ x) :=
  φ.act_app (ComposableArrows.mk₁ g) ⟨0⟩ ⟨1⟩ _ _ x

/-- The path without intermediate vertex in a chain acts as the morphism between its ends. -/
theorem act_edge {n : ℕ} (σ : ComposableArrows P n) (i j : Level.{v} n) (h : i ≤ j)
    (x : (D.obj (σ.obj i.down)).obj (op ⦋0⦌)) :
    D.act σ i j _ (Chains.edge i j h _) x =
      D.edgeAct (σ.map (homOfLE (show i.down ≤ j.down from h))) x := by
  let f : ⦋1⦌ ⟶ ⦋n⦌ := SimplexCategory.mkOfLe i.down j.down h
  have hs : (Chains.push (levelMap f)
      (Chains.edge (⟨0⟩ : Level.{v} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) (op ⦋0⦌)) :
        (Chains i j).obj (op ⦋0⦌)) = Chains.edge i j h _ :=
    Chains.ext fun _ => (Chains.push_obj _ _ _).trans (Set.image_pair _ _ _)
  refine (congrArg (fun s => D.act σ i j _ s x) hs).symm.trans ?_
  refine (DFunLike.congr_fun (D.act_comap f σ ⟨0⟩ ⟨1⟩ _
    (Chains.edge (⟨0⟩ : Level.{v} 1) ⟨1⟩ (Fin.zero_le (1 : Fin 2) :) _)) x).trans ?_
  exact eq_of_heq (AbDiagram.act_heq (E := D) (ComposableArrows.ext₁
    (F := σ.whiskerLeft (SimplexCategory.toCat.map f).toFunctor)
    (G := ComposableArrows.mk₁ (σ.map (homOfLE (show i.down ≤ j.down from h)))) rfl rfl
    ((Category.id_comp _).trans (Category.comp_id _)).symm) _ _ _ _ HEq.rfl)

end AbDiagram

namespace AbComplex

variable {V : AbComplex P}

/-- On a cycle the action of a composite differs from the composite of the actions by a
boundary. -/
theorem exists_edgeAct_comp_sub (hV : ∀ p, IsFillable (V.valueComplex p)) (e : ℤ) {p q r : P}
    (g : p ⟶ q) (g' : q ⟶ r) (x : ((V.obj e).obj p).obj (op ⦋0⦌))
    (hx : ∀ e'', ((V.d e e'').app p).app _ x = 0) :
    ∃ y, ((V.d (e + 1) e).app r).app _ y =
      (V.obj e).edgeAct g' ((V.obj e).edgeAct g x) - (V.obj e).edgeAct (g ≫ g') x := by
  let σ := ComposableArrows.mk₂ g g'
  let a : Level.{v} 2 := ⟨0⟩
  let b : Level.{v} 2 := ⟨1⟩
  let c : Level.{v} 2 := ⟨2⟩
  have hab : a ≤ b := (by decide : (0 : Fin 3) ≤ 1)
  have hbc : b ≤ c := (by decide : (1 : Fin 3) ≤ 2)
  let long : (SimplicialThickening.mk a) ⟶ (SimplicialThickening.mk c) :=
    { I := Set.univ
      left := trivial
      right := trivial
      left_le := fun k _ => (Fin.zero_le k.down :)
      le_right := fun k _ => (Fin.le_last k.down :) }
  let short := edgePath a c (hab.trans hbc)
  let H : (Chains a c).obj (op ⦋1⦌) :=
    ComposableArrows.mk₁ (⟨⟨⟨Set.subset_univ _⟩⟩⟩ : short ⟶ long)
  let θ : op ⦋0⦌ ⟶ op ⦋1⦌ := (SimplexCategory.σ 0).op
  let y : ((V.obj e).obj r : SimplicialObject AddCommGrpCat.{v}) _⦋1⦌ :=
    (V.obj e).act σ a c _ H (((V.obj e).obj p).map θ x)
  have hy : ∀ e'', ((V.d e e'').app r).app _ y = 0 := fun e'' => by
    refine ((V.d e e'').act_app σ a c _ H _).trans (Eq.trans (congrArg _ ?_) (map_zero _))
    exact (ConcreteCategory.congr_hom (((V.d e e'').app p).naturality θ) x).trans
      ((congrArg (((V.obj e'').obj p).map θ) (hx e'')).trans
        (map_zero (((V.obj e'').obj p).map θ).hom))
  have hface : ∀ i : Fin 2, SimplicialObject.δ ((V.obj e).obj r) i y =
      (V.obj e).act σ a c _ ((Chains a c).map (SimplexCategory.δ i).op H) x := fun i => by
    refine ((V.obj e).act_map σ a c (SimplexCategory.δ i).op H _).symm.trans (congrArg _ ?_)
    refine (ConcreteCategory.congr_hom (((V.obj e).obj p).map_comp θ _).symm x).trans ?_
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (((V.obj e).obj p).map_id _) x)
    exact congrArg (fun t : op ⦋0⦌ ⟶ op ⦋0⦌ => ((V.obj e).obj p).map t x)
      (Quiver.Hom.unop_inj (SimplexCategory.isTerminalZero.hom_ext _ _))
  have h₁ : SimplicialObject.δ ((V.obj e).obj r) 1 y = (V.obj e).edgeAct (g ≫ g') x := by
    refine (hface 1).trans ?_
    have hs : (Chains a c).map (SimplexCategory.δ (1 : Fin 2)).op H =
        Chains.edge a c (hab.trans hbc) (op ⦋0⦌) := Chains.ext fun i => by
      obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
      rfl
    refine (congrArg (fun s => (V.obj e).act σ a c _ s x) hs).trans ?_
    exact AbDiagram.act_edge σ a c (hab.trans hbc) x
  have h₀ : SimplicialObject.δ ((V.obj e).obj r) 0 y =
      (V.obj e).edgeAct g' ((V.obj e).edgeAct g x) := by
    refine (hface 0).trans ?_
    have hs : (Chains a c).map (SimplexCategory.δ (0 : Fin 2)).op H =
        Chains.comp (Chains.edge a b hab (op ⦋0⦌)) (Chains.edge b c hbc (op ⦋0⦌)) := by
      refine Chains.ext fun i => Set.ext fun t => ⟨fun _ => ?_, fun _ => ?_⟩
      · rw [Chains.comp_obj]
        obtain ⟨t⟩ := t
        fin_cases t
        exacts [Or.inl (Or.inl rfl), Or.inl (Or.inr rfl), Or.inr (Or.inr rfl)]
      · obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        trivial
    refine (congrArg (fun s => (V.obj e).act σ a c _ s x) hs).trans ?_
    refine (DFunLike.congr_fun ((V.obj e).act_comp σ a b c _ _ _) x).trans ?_
    exact (congrArg ((V.obj e).act σ b c _ _) (AbDiagram.act_edge σ a b hab x)).trans
      (AbDiagram.act_edge σ b c hbc _)
  obtain ⟨w, hw⟩ := exists_d_eq_δ_zero_sub_δ_one hV e r y hy
  exact ⟨w, hw.trans (congrArg₂ (· - ·) h₀ h₁)⟩

end AbComplex

end CoherentNerve
