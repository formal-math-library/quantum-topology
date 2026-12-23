/-
Functors from a relative nerve to the strings of a preordered monoid.
-/
import Canon.Lemmas.HigherCat.LaxArrowOrdered
import Canon.Lemmas.InfinityTwo.MonoidChainNerve
import Canon.Lemmas.InfinityTwo.RelativeNerveCells

/-!
# Functors from a relative nerve to the strings of a preordered monoid

The strings of elements of a preordered commutative monoid `M` form a diagram of preorders on `Δᵒᵖ`.
A functor over `Δᵒᵖ` from the relative nerve of a diagram `P` to the relative nerve of this diagram
gives a string to each vertex of a value of `P`, increasing along the edges and laxly compatible
with the maps of `Δ`, and each such assignment gives a functor.

## Main definitions and results

* `AdditionalLemmas.valueString`: the strings of a functor, with `AdditionalLemmas.reindex_valueString_le` and
  `AdditionalLemmas.isInvertibleEdge_arrowCell_iff`.
* `AdditionalLemmas.weightHom`: the functor of an assignment of strings, with
  `AdditionalLemmas.valueString_weightHom` and `AdditionalLemmas.isCoCartesianEdge_weightHom`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite HigherCat MonoidalCategory CartesianMonoidalCategory
open InfinityCat.Monadicity

namespace AdditionalLemmas.RelativeNerve

open Export (RelativeNerveSimplex relativeNerve)

section

variable {I : Type u} [SmallCategory I] {P : I ⥤ SSet.{u}} {n : SimplexCategory}

/-- The vertex number `j` of a simplex of a relative nerve, in the value at its object. -/
def vertexAt (s : RelativeNerveSimplex P n) (j : Fin (n.len + 1)) :
    (P.obj (s.chain.obj j)) _⦋0⦌ :=
  s.family ⦋0⦌ (SimplexCategory.const ⦋0⦌ n j)

/-- The start of an edge of a simplex of a relative nerve is the image of the vertex there. -/
theorem δ_one_family (s : RelativeNerveSimplex P n) (θ : ⦋1⦌ ⟶ n) :
    (P.obj (s.chain.obj (θ.toOrderHom (Fin.last 1)))).δ 1 (s.family ⦋1⦌ θ) =
      (P.map (s.chain.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last 0))))).app _
        (vertexAt s (θ.toOrderHom 0)) := by
  refine (s.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 1) θ).symm.trans (congrArg ((P.map _).app _) ?_)
  exact eq_of_heq (congr_arg_heq (s.family ⦋0⦌) (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x => by rw [Subsingleton.elim (α := Fin 1) x 0]; rfl))))

/-- The end of an edge of a simplex of a relative nerve is the vertex there. -/
theorem δ_zero_family (s : RelativeNerveSimplex P n) (θ : ⦋1⦌ ⟶ n) :
    (P.obj (s.chain.obj (θ.toOrderHom (Fin.last 1)))).δ 0 (s.family ⦋1⦌ θ) =
      vertexAt s (θ.toOrderHom (Fin.last 1)) := by
  refine (s.compat ⦋1⦌ ⦋0⦌ (SimplexCategory.δ 0) θ).symm.trans ?_
  refine (congrArg (fun g => (P.map g).app (op ⦋0⦌) (s.family ⦋0⦌ (SimplexCategory.δ 0 ≫ θ)))
    (s.chain.map_id (θ.toOrderHom (Fin.last 1)))).trans ?_
  refine (congrArg (fun g => g.app (op ⦋0⦌) (s.family ⦋0⦌ (SimplexCategory.δ 0 ≫ θ)))
    (P.map_id (s.chain.obj (θ.toOrderHom (Fin.last 1))))).trans ?_
  exact eq_of_heq (congr_arg_heq (s.family ⦋0⦌) (SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun x => by rw [Subsingleton.elim (α := Fin 1) x 0]; rfl))))

/-- The vertex of an included vertex of a value. -/
theorem vertexAt_valueIncl (i : I) (x : (P.obj i) _⦋0⦌) :
    vertexAt (n := ⦋0⦌) ((valueIncl P i).app _ x) 0 = x := by
  let s : RelativeNerveSimplex P ⦋0⦌ := (valueIncl P i).app _ x
  have h : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ := SimplexCategory.Hom.ext _ _
    (OrderHom.ext _ _ (funext fun y => Subsingleton.elim (α := Fin 1) _ _))
  have h' : vertexAt s 0 = s.family ⦋0⦌ (𝟙 _) := eq_of_heq (congr_arg_heq (s.family ⦋0⦌) h)
  exact h'.trans ((lastValue_rfl s).symm.trans (lastValue_valueIncl i x))

end

end AdditionalLemmas.RelativeNerve

namespace AdditionalLemmas

open RelativeNerve
open Export (RelativeNerveSimplex relativeNerve)

/-- An edge of the nerve of a preorder is invertible exactly when its end lies below its start. -/
theorem isInvertibleEdge_nerve_iff_le {D : Type u} [Preorder D] (e : (nerve D) _⦋1⦌) :
    (nerve D).IsInvertibleEdge e ↔ e.obj 1 ≤ e.obj 0 := by
  refine ⟨fun ⟨I⟩ => ?_, fun h => ?_⟩
  · have h₁ : I.inv.edge.obj 0 = e.obj 1 := congrArg (fun c => c.obj 0) I.inv.src_eq
    have h₂ : I.inv.edge.obj 1 = e.obj 0 := congrArg (fun c => c.obj 0) I.inv.tgt_eq
    exact h₁ ▸ h₂ ▸ leOfHom I.inv.edge.hom
  · obtain ⟨c₁⟩ := (nerve.nonempty_compStruct_iff e.hom (homOfLE h) (𝟙 _)).2
      (Subsingleton.elim _ _)
    obtain ⟨c₂⟩ := (nerve.nonempty_compStruct_iff (homOfLE h) e.hom (𝟙 _)).2
      (Subsingleton.elim _ _)
    rw [nerve.edgeMk_id] at c₁ c₂
    exact SSet.JoyalHorn.nonempty_invStruct_of_edge_eq (e := nerve.edgeMk e.hom)
      (nerve.ext_of_isThin (funext fun i => by fin_cases i <;> rfl)) ⟨⟨_, c₁, c₂⟩⟩

/-- Restricting strings along a map of `Δᵒᵖ`. -/
abbrev restrictString {M : Type u} [CommMonoid M] [Preorder M]
    {i j : AsSmall.{u} SimplexCategoryᵒᵖ} (f : i ⟶ j) :
    MonoidChain M (AsSmall.down.obj i).unop.len → MonoidChain M (AsSmall.down.obj j).unop.len :=
  MonoidChain.reindex (AsSmall.down.map f).unop.toOrderHom

variable {P : AsSmall.{u} SimplexCategoryᵒᵖ ⥤ SSet.{u}} {M : Type u} [CommMonoid M] [Preorder M]

/-! ### The strings of a functor -/

section

variable (σ : relativeNerve P ⟶ relativeNerve (AsSmall.down ⋙ monoidChainNerve M))
  (hσ : σ ≫ Export.relativeNerve.proj _ = Export.relativeNerve.proj P)

/-- The string that a functor gives to a vertex of a value of `P`. -/
noncomputable def valueString (i : AsSmall.{u} SimplexCategoryᵒᵖ) (x : (P.obj i) _⦋0⦌) :
    MonoidChain M (AsSmall.down.obj i).unop.len :=
  nerveEquiv (C := MonoidChain M (AsSmall.down.obj i).unop.len)
    ((valueMap σ hσ i).app (op ⦋0⦌) x)

variable {i j : AsSmall.{u} SimplexCategoryᵒᵖ} (f : i ⟶ j) (x : (P.obj i) _⦋0⦌)

/-- The ends of the 2-cell of a functor at a vertex. -/
theorem arrowCell_ends (e : (nerve (MonoidChain M (AsSmall.down.obj j).unop.len)) _⦋1⦌)
    (he : e = SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ arrowCell σ hσ f)) :
    e.obj 0 = restrictString f (valueString σ hσ i x) ∧
      e.obj 1 = valueString σ hσ j ((P.map f).app _ x) := by
  subst he
  have h₀ := (InfinityCat.δ_one_component (arrowCell σ hσ f) x).trans
    congr($(NatTrans.congr_app (ι₀_arrowCell σ hσ f) (op ⦋0⦌)) x)
  have h₁ := (InfinityCat.δ_zero_component (arrowCell σ hσ f) x).trans
    congr($(NatTrans.congr_app (ι₁_arrowCell σ hσ f) (op ⦋0⦌)) x)
  exact ⟨congrArg (nerveEquiv (C := MonoidChain M (AsSmall.down.obj j).unop.len)) h₀,
    congrArg (nerveEquiv (C := MonoidChain M (AsSmall.down.obj j).unop.len)) h₁⟩

/-- The strings of a functor are laxly compatible with the maps of `Δ`. -/
theorem reindex_valueString_le : restrictString f (valueString σ hσ i x) ≤
    valueString σ hσ j ((P.map f).app _ x) := by
  obtain ⟨h₀, h₁⟩ := arrowCell_ends σ hσ f x _ rfl
  exact h₀.ge.trans ((leOfHom (ComposableArrows.hom
    (C := MonoidChain M (AsSmall.down.obj j).unop.len) _)).trans h₁.le)

/-- The strings of a functor are strictly compatible with a map of `Δ` exactly where the 2-cell
over this map is invertible. -/
theorem isInvertibleEdge_arrowCell_iff :
    ((monoidChainNerve M).obj (AsSmall.down.obj j)).IsInvertibleEdge
      (SSet.yonedaEquiv (lift (SSet.const x) (𝟙 Δ[1]) ≫ arrowCell σ hσ f)) ↔
        valueString σ hσ j ((P.map f).app _ x) ≤ restrictString f (valueString σ hσ i x) := by
  obtain ⟨h₀, h₁⟩ := arrowCell_ends σ hσ f x _ rfl
  exact (isInvertibleEdge_nerve_iff_le _).trans (iff_of_eq (congrArg₂ (· ≤ ·) h₁ h₀))

end

/-! ### Functors given by strings -/

variable (w : ∀ i, (P.obj i) _⦋0⦌ → MonoidChain M (AsSmall.down.obj i).unop.len)
  (hw : ∀ i (e : (P.obj i) _⦋1⦌), w i ((P.obj i).δ 1 e) ≤ w i ((P.obj i).δ 0 e))
  (hw' : ∀ ⦃i j⦄ (f : i ⟶ j) (x : (P.obj i) _⦋0⦌),
    restrictString f (w i x) ≤ w j ((P.map f).app _ x))

include hw hw' in
/-- The strings given to the vertices of a simplex increase along its chain. -/
theorem restrictString_vertexAt_le {n : SimplexCategory} (s : RelativeNerveSimplex P n)
    {i j : Fin (n.len + 1)} (h : i ≤ j) :
    restrictString (s.chain.map (homOfLE h)) (w (s.chain.obj i) (vertexAt s i)) ≤
      w (s.chain.obj j) (vertexAt s j) :=
  (hw' _ _).trans (((hw _ (s.family ⦋1⦌ (SimplexCategory.mkOfLe (n := n.len) i j h))).trans_eq
    (congrArg _ (δ_zero_family s _))).trans_eq' (congrArg _ (δ_one_family s _)))

/-- Restricting a string along two morphisms of a chain, one after the other. -/
theorem restrictString_restrictString {n : ℕ}
    (c : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) n)
    {i j k : Fin (n + 1)} (h : i ≤ j) (h' : j ≤ k)
    (x : MonoidChain M (AsSmall.down.obj (c.obj i)).unop.len) :
    restrictString (c.map (homOfLE h')) (restrictString (c.map (homOfLE h)) x) =
      restrictString (c.map (homOfLE (h.trans h'))) x :=
  congrArg (fun g : c.obj i ⟶ c.obj k => restrictString g x) (c.map_comp _ _).symm

/-- Restricting a string along the identity of an object of a chain. -/
theorem restrictString_id {n : ℕ} (c : ComposableArrows (AsSmall.{u} SimplexCategoryᵒᵖ) n)
    (i : Fin (n + 1)) (x : MonoidChain M (AsSmall.down.obj (c.obj i)).unop.len) :
    restrictString (c.map (homOfLE le_rfl)) x = x :=
  congrArg (fun g : c.obj i ⟶ c.obj i => restrictString g x) (c.map_id i)

/-- The simplex of the relative nerve of the strings that an assignment of strings gives. -/
def weightSimplex {n : SimplexCategory} (s : RelativeNerveSimplex P n) :
    RelativeNerveSimplex (AsSmall.down ⋙ monoidChainNerve M) n where
  chain := s.chain
  family k θ := (Monotone.functor (f := fun i : Fin (k.len + 1) =>
    restrictString (s.chain.map (homOfLE (θ.toOrderHom.monotone (Fin.le_last i))))
      (w (s.chain.obj (θ.toOrderHom i)) (vertexAt s (θ.toOrderHom i)))) (by
    intro i j h
    refine Eq.trans_le ?_ ((MonoidChain.reindex _).monotone
      (restrictString_vertexAt_le w hw hw' s (θ.toOrderHom.monotone h)))
    exact (restrictString_restrictString s.chain _ _ _).symm) : ComposableArrows _ k.len)
  compat k l ψ θ :=
    nerve.ext_of_isThin (funext fun i => restrictString_restrictString s.chain _ _ _)

/-- Strings given to the vertices of the values, increasing along edges and laxly compatible with
the maps of `Δ`, give a functor of relative nerves. -/
def weightHom : relativeNerve P ⟶ relativeNerve (AsSmall.down ⋙ monoidChainNerve M) where
  app n := ↾fun s => weightSimplex w hw hw' (n := n.unop) s
  naturality _ _ _ := rfl

/-- The functor of an assignment of strings preserves a coCartesian edge if the assignment is
strictly compatible with the map of `Δ` below it. -/
theorem isCoCartesianEdge_weightHom (hP : ∀ i, SSet.Quasicategory (P.obj i))
    (s : RelativeNerveSimplex P ⦋1⦌)
    (hs : InfinityCat.IsCoCartesianEdge (X := relativeNerve P) (Export.relativeNerve.proj P) s)
    (h : ∀ x, w _ ((P.map (s.chain.map (homOfLE (Fin.le_last (0 : Fin 2))))).app _ x) ≤
      restrictString (s.chain.map (homOfLE (Fin.le_last (0 : Fin 2)))) (w _ x)) :
    InfinityCat.IsCoCartesianEdge (Export.relativeNerve.proj (AsSmall.down ⋙ monoidChainNerve M))
      ((weightHom w hw hw').app (op ⦋1⦌) s) := by
  refine isCoCartesianEdge_proj (fun _ => monoidChainNerve_quasicategory M _) _ ?_
  have hI : (P.obj (s.chain.obj 1)).IsInvertibleEdge (s.family ⦋1⦌ (𝟙 _)) :=
    lastValue_rfl s ▸ isInvertibleEdge_lastValue (F := P) hP hs rfl
  obtain ⟨I⟩ := hI
  have h₀ := ((congrArg (w _) I.inv.src_eq).ge.trans (hw _ I.inv.edge)).trans_eq
    (congrArg (w _) I.inv.tgt_eq)
  have h₁ : w _ (vertexAt s 1) ≤ restrictString (s.chain.map (homOfLE
      (Fin.le_last (0 : Fin 2)))) (w _ (vertexAt s 0)) :=
    ((congrArg (w _) (δ_zero_family s (𝟙 _))).ge.trans h₀).trans
      ((congrArg (w _) (δ_one_family s (𝟙 _))).trans_le (h _))
  have h₂ : (nerve (MonoidChain M (AsSmall.down.obj (s.chain.obj 1)).unop.len)).IsInvertibleEdge
      ((weightSimplex w hw hw' s).family ⦋1⦌ (𝟙 _)) :=
    (isInvertibleEdge_nerve_iff_le _).2 ((restrictString_id s.chain 1 _).trans_le h₁)
  exact SSet.JoyalHorn.nonempty_invStruct_of_edge_eq
    (e := Edge.mk ((weightSimplex w hw hw' s).family ⦋1⦌ (𝟙 _)) rfl rfl)
    (lastValue_rfl (weightSimplex w hw hw' s)).symm h₂

/-- The strings of the functor of an assignment of strings. -/
theorem valueString_weightHom (i : AsSmall.{u} SimplexCategoryᵒᵖ) (x : (P.obj i) _⦋0⦌) :
    valueString (weightHom w hw hw') rfl i x = w i x := by
  let s : RelativeNerveSimplex P ⦋0⦌ := (valueIncl P i).app _ x
  let t : RelativeNerveSimplex (AsSmall.down ⋙ monoidChainNerve M) ⦋0⦌ := weightSimplex w hw hw' s
  have h : (valueIncl (AsSmall.down ⋙ monoidChainNerve M) i).app _
      ((valueMap (weightHom w hw hw') rfl i).app _ x) = t :=
    congr($(NatTrans.congr_app (valueMap_valueIncl (weightHom w hw hw') rfl i) (op ⦋0⦌)) x)
  have h₁ : (valueMap (weightHom w hw hw') rfl i).app _ x = lastValue t (rfl : _ = i) :=
    (lastValue_valueIncl i _).symm.trans (lastValue_eq_of_eq h _)
  have h₂ : lastValue t (rfl : _ = i) = t.family ⦋0⦌ (𝟙 _) := lastValue_rfl t
  have h₃ : t.family ⦋0⦌ (𝟙 _) = monoidChainNerve.vertex (w i x) :=
    nerve.ext_of_isThin (funext fun k => by
      obtain rfl : k = 0 := Subsingleton.elim (α := Fin 1) _ _
      refine (restrictString_id s.chain 0 _).trans ?_
      exact congrArg (w i) (vertexAt_valueIncl (P := P) i x))
  exact congrArg (nerveEquiv (C := MonoidChain M (AsSmall.down.obj i).unop.len))
    (h₁.trans (h₂.trans h₃))

end AdditionalLemmas
