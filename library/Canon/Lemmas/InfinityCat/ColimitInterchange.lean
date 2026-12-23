import Canon.Lemmas.InfinityCat.ColimitHomotopyCategory
import Canon.Lemmas.InfinityCat.FunctorColimit

/-!
# Colimits commute with colimits

If a family of maps `D ⟶ E` indexed by `L` has a colimit `f` taken vertex by vertex and each map
of the family carries a cocone `c` to a colimit cocone, then so does `f` (Lurie, *Higher topos
theory*, Lemma 5.5.2.3).  The proof is in homotopy categories: morphisms out of the value of `f`
at the vertex of `c` correspond to cocones on the whole grid, along either of its two directions.

## Main results

* `InfinityCat.isColimitCocone_of_comp_constCls_bijective`: colimit cocones from their universal
  property in the homotopy category.
* `InfinityCat.isColimitCocone_comp_of_colimitFamily`: colimits commute with colimits.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

open MapEdge (cls mapEdge mapVertex)

variable {K L D E : SSet.{u}}

/-- A vertex moved along the only map of the point is itself. -/
theorem vertex_map_eq (X : SSet.{u}) (x : X _⦋0⦌) {φ : op ⦋0⦌ ⟶ op (⦋0⦌ : SimplexCategory)} :
    X.map φ x = x :=
  (congrArg (fun g ↦ X.map g x) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 ⦋0⦌)))).trans (X.map_id_apply _ x)

/-- A map of two variables evaluated at two vertices, in the two orders of restriction. -/
theorem app_lift_const_comm {X Y : SSet.{u}} (g : X ⊗ Y ⟶ E) (x : X _⦋0⦌) (y : Y _⦋0⦌) :
    (lift (𝟙 X) (SSet.const y) ≫ g).app _ x = (lift (SSet.const x) (𝟙 Y) ≫ g).app _ y := by
  have h : ((lift (𝟙 X) (SSet.const y)).app _ x : (X ⊗ Y) _⦋0⦌) =
      (lift (SSet.const x) (𝟙 Y)).app _ y :=
    Prod.ext (SSet.const_app_vertex _ _).symm (SSet.const_app_vertex _ _)
  exact congrArg (g.app _) h

/-- The simplex of a map of two variables gives the map back. -/
theorem uncurry_yonedaEquiv_symm_funSimplex {n : ℕ} (h : K ⊗ Δ[n] ⟶ E) :
    MonoidalClosed.uncurry (SSet.yonedaEquiv.symm (TwoCells.funSimplex h) : Δ[n] ⟶ (ihom K).obj E) = h := by
  ext d ⟨k, t⟩
  change h.app d (k, _) = h.app d (k, t)
  refine congrArg (fun s => h.app d (k, s)) ?_
  exact stdSimplex.ext _ _ fun l => rfl

/-- Composable edges of a quasicategory have a composite. -/
theorem exists_compStruct [Quasicategory E] {x y z : E _⦋0⦌} (a : Edge x y) (b : Edge y z) :
    ∃ c : Edge x z, Nonempty (Edge.CompStruct a b c) := by
  obtain ⟨c, hc⟩ := TwoCells.exists_homMk_eq (Truncated.HomotopyCategory.homMk a.toTruncated ≫
    Truncated.HomotopyCategory.homMk b.toTruncated)
  exact ⟨c, (TwoCells.nonempty_compStruct_iff a b c).2 hc.symm⟩

/-- The value at a vertex of the vertex of a map. -/
theorem evalAt_mapVertex {X : SSet.{u}} (q : X ⟶ E) (l : X _⦋0⦌) :
    (SSet.evalAt E l).app _ (MapEdge.mapVertex q) = q.app _ l := by
  change q.app _ _ = q.app _ l
  exact congrArg (q.app _) ((congrArg (fun g ↦ X.map g l) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _)))).trans (X.map_id_apply _ l))

/-- **A cocone with the universal property of a colimit in the homotopy category is a colimit
cocone**, when the diagram has a colimit. -/
theorem isColimitCocone_of_comp_constCls_bijective [Quasicategory E] {h c : K ⊗ Δ[1] ⟶ E}
    {y x : E _⦋0⦌} (hh : IsColimitCocone h y) {p : K ⟶ E} (h₀ : ι₀ ≫ h = p)
    (h₁ : ι₁ ≫ h = SSet.const y) (c₀ : ι₀ ≫ c = p) (c₁ : ι₁ ≫ c = SSet.const x)
    (hsurj : ∃ v : Edge x y, cls c c₀ c₁ ≫ constCls K v = cls h h₀ h₁)
    (hinj : ∀ v w : Edge x x, cls c c₀ c₁ ≫ constCls K v = cls c c₀ c₁ ≫ constCls K w →
      Truncated.HomotopyCategory.homMk v.toTruncated =
        Truncated.HomotopyCategory.homMk w.toTruncated) :
    IsColimitCocone c x := by
  obtain ⟨u, hu⟩ := hh.exists_cls_comp_constCls_eq h₀ h₁ (cls c c₀ c₁)
  obtain ⟨e, he⟩ := altSlice.exists_edge_of_cls_comp_constCls_eq h₀ h₁ c₀ c₁ u hu
  obtain ⟨v, hv⟩ := hsurj
  obtain ⟨uv, ⟨suv⟩⟩ := exists_compStruct u v
  obtain ⟨vu, ⟨svu⟩⟩ := exists_compStruct v u
  have hleft : cls h h₀ h₁ ≫ constCls K uv = cls h h₀ h₁ ≫ constCls K (Edge.id y) := by
    rw [← constCls_comp suv, ← Category.assoc, hu, hv, constCls_id, Category.comp_id]
  have hright : cls c c₀ c₁ ≫ constCls K vu = cls c c₀ c₁ ≫ constCls K (Edge.id x) := by
    rw [← constCls_comp svu, ← Category.assoc, hv, hu, constCls_id, Category.comp_id]
  have hiso : IsIso (Truncated.HomotopyCategory.homMk u.toTruncated) :=
    ⟨Truncated.HomotopyCategory.homMk v.toTruncated,
      ((Truncated.HomotopyCategory.homMk_comp_homMk suv.toTruncated).trans
        (hh.homMk_eq_of_cls_comp_eq h₀ h₁ _ _ hleft)).trans
        (Truncated.HomotopyCategory.homMk_id _),
      ((Truncated.HomotopyCategory.homMk_comp_homMk svu.toTruncated).trans
        (hinj _ _ hright)).trans (Truncated.HomotopyCategory.homMk_id _)⟩
  subst h₀
  refine (hh.iff_isInvertibleEdge h₁ c₀ c₁ e).2 ?_
  obtain ⟨I⟩ := SSet.nonempty_invStruct_of_isIso_homMk _ hiso
  exact isInvertibleEdge_of_edge_eq (f := u) he.symm
    ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The map to the quasicategory of maps from `L` sending an object to the constant map. -/
noncomputable abbrev constFunctor (L E : SSet.{u}) : E ⟶ (ihom L).obj E :=
  MonoidalClosed.curry (snd L E)

/-- A family of maps from `L` to functors from `K` as a family of maps from `K` to functors from
`L`. -/
noncomputable def flipFamily {S : SSet.{u}} (σ : K ⊗ S ⟶ (ihom L).obj E) :
    L ⊗ S ⟶ (ihom K).obj E :=
  MonoidalClosed.curry
    (lift (snd K (L ⊗ S) ≫ fst L S) (lift (fst K (L ⊗ S)) (snd K (L ⊗ S) ≫ snd L S)) ≫
      MonoidalClosed.uncurry σ)

/-- Flipping commutes with restriction along the parameter. -/
theorem whiskerLeft_comp_flipFamily {S S' : SSet.{u}} (φ : S' ⟶ S)
    (σ : K ⊗ S ⟶ (ihom L).obj E) :
    L ◁ φ ≫ flipFamily σ = flipFamily (K ◁ φ ≫ σ) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [flipFamily, flipFamily, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
    MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left]
  ext d ⟨k, ⟨l, s⟩⟩
  rfl

/-- The homotopy of constant functors on an edge is a homotopy of `E` followed by constant
maps. -/
theorem constEdge_mapEdge_constEdge {X Z : E _⦋0⦌} (v : Edge X Z) :
    constEdge K (mapEdge (constEdge L v) (ι₀_constEdge v) (ι₁_constEdge v)) =
      constEdge K v ≫ constFunctor L E := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]
  refine (MonoidalClosed.uncurry_natural_left _ _).trans ?_
  refine (congrArg (L ◁ snd K Δ[1] ≫ ·) (uncurry_yonedaEquiv_symm_funSimplex _)).trans ?_
  ext d ⟨l, ⟨k, t⟩⟩
  rfl

/-- The flip of a homotopy followed by constant maps is the homotopy of constant functors on
it. -/
theorem flipFamily_comp_constFunctor {f g : K ⟶ E} (m : K ⊗ Δ[1] ⟶ E) (m₀ : ι₀ ≫ m = f)
    (m₁ : ι₁ ≫ m = g) :
    flipFamily (m ≫ constFunctor L E) = constEdge L (mapEdge m m₀ m₁) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [flipFamily, MonoidalClosed.uncurry_curry, MonoidalClosed.uncurry_natural_left,
    MonoidalClosed.uncurry_curry, whiskerLeft_snd]
  refine Eq.trans ?_ ((MonoidalClosed.uncurry_natural_left _ _).trans
    (congrArg (K ◁ snd L Δ[1] ≫ ·) (uncurry_yonedaEquiv_symm_funSimplex m))).symm
  ext d ⟨k, ⟨l, t⟩⟩
  rfl

/-- Constant maps at constant maps. -/
theorem const_comp_constFunctor (z : E _⦋0⦌) :
    (SSet.const z : K ⟶ E) ≫ constFunctor L E = SSet.const (mapVertex (SSet.const z)) := by
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry, whiskerLeft_snd]
  ext d ⟨l, k⟩
  rfl

/-- Homotopic edges give the same class of homotopies between constant maps. -/
theorem constCls_eq_of_homMk_eq [Quasicategory E] (K : SSet.{u}) {x z : E _⦋0⦌} {u v : Edge x z}
    (h : Truncated.HomotopyCategory.homMk u.toTruncated =
      Truncated.HomotopyCategory.homMk v.toTruncated) :
    constCls K u = constCls K v := by
  rw [← Category.comp_id (constCls K u), ← constCls_id]
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff u (Edge.id z) v).2
    ((congrArg (· ≫ Truncated.HomotopyCategory.homMk (Edge.id z).toTruncated) h).trans
      ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans (Category.comp_id _)))
  exact constCls_comp s

/-- **Colimits commute with colimits.**  Let `H` be a family of colimit cocones on `L`-indexed
diagrams parametrised by `D`, with vertices given by `f`, and `c` a cocone in `D` that every map
of the family carries to a colimit cocone.  Then `f` carries `c` to a colimit cocone, as soon as
the image of its diagram has a colimit. -/
theorem isColimitCocone_comp_of_colimitFamily [Quasicategory E] {H : (L ⊗ D) ⊗ Δ[1] ⟶ E}
    {f : D ⟶ E} (H₁ : ι₁ ≫ H = snd L D ≫ f)
    (hcol : ∀ d : D _⦋0⦌,
      IsColimitCocone (lift (𝟙 L) (SSet.const d) ▷ Δ[1] ≫ H) (f.app _ d))
    {c : K ⊗ Δ[1] ⟶ D} {d₀ : D _⦋0⦌} (hc : ι₁ ≫ c = SSet.const d₀)
    (hrow : ∀ l : L _⦋0⦌, IsColimitCocone (c ≫ lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ H)
      ((lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ H).app _ d₀))
    (hE : ∃ (η : K ⊗ Δ[1] ⟶ E) (y : E _⦋0⦌), ι₀ ≫ η = (ι₀ ≫ c) ≫ f ∧ IsColimitCocone η y) :
    IsColimitCocone (c ≫ f) (f.app _ d₀) := by
  obtain ⟨η, y, η₀, hη⟩ := hE
  obtain ⟨η₁, -⟩ := id hη
  let x : E _⦋0⦌ := f.app _ d₀
  let p : K ⟶ D := ι₀ ≫ c
  let qc : L ⟶ E := lift (𝟙 L) (SSet.const d₀) ≫ ι₀ ≫ H
  let bcol : L ⊗ Δ[1] ⟶ E := lift (𝟙 L) (SSet.const d₀) ▷ Δ[1] ≫ H
  have b₀ : ι₀ ≫ bcol = qc := ι₀_comp_assoc _ _
  have b₁ : ι₁ ≫ bcol = SSet.const x := (hcol d₀).1
  -- the rows
  let r : K ⊗ Δ[1] ⟶ (ihom L).obj E := c ≫ MonoidalClosed.curry (ι₀ ≫ H)
  have r₁ : ι₁ ≫ r = SSet.const (mapVertex qc) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry, ← MonoidalCategory.whiskerLeft_comp_assoc, hc]
    ext d ⟨l, k⟩
    rfl
  have hr : IsColimitCocone r (mapVertex qc) := isColimitCocone_of_evalAt r₁ fun l => by
    have e : MonoidalClosed.curry (ι₀ ≫ H) ≫ SSet.evalAt E l =
        lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ H := by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry]
    have e' : (SSet.evalAt E l).app _ (mapVertex qc) =
        (lift (SSet.const l) (𝟙 D) ≫ ι₀ ≫ H).app _ d₀ :=
      (evalAt_mapVertex qc l).trans (app_lift_const_comm (ι₀ ≫ H) l d₀)
    rw [Category.assoc, e, e']
    exact hrow l
  -- the columns
  let a : L ⊗ Δ[1] ⟶ (ihom K).obj E := MonoidalClosed.curry
    (lift (lift (snd K (L ⊗ Δ[1]) ≫ fst _ _) (fst _ _ ≫ p))
      (snd K (L ⊗ Δ[1]) ≫ snd _ _) ≫ H)
  have a₁ : ι₁ ≫ a = SSet.const (mapVertex (p ≫ f)) := by
    refine MonoidalClosed.uncurry_injective ?_
    rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨k, l⟩
    exact congrArg (fun φ : L ⊗ D ⟶ E => φ.app d (l, p.app d k)) H₁
  have ha : IsColimitCocone a (mapVertex (p ≫ f)) := isColimitCocone_of_evalAt a₁ fun k => by
    have e : a ≫ SSet.evalAt E k = lift (𝟙 L) (SSet.const (p.app _ k)) ▷ Δ[1] ≫ H := by
      rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← Category.assoc]
      congr 1
      ext d ⟨l, t⟩ <;> first | rfl | exact NatTrans.naturality_apply p _ k
    have e' : (SSet.evalAt E k).app _ (mapVertex (p ≫ f)) = f.app _ (p.app _ k) :=
      evalAt_mapVertex (p ≫ f) k
    rw [e, e']
    exact hcol _
  let af : K ⊗ Δ[1] ⟶ (ihom L).obj E := flipFamily a
  have hafa : flipFamily af = a := by
    refine MonoidalClosed.uncurry_injective ?_
    simp only [af, flipFamily, MonoidalClosed.uncurry_curry]
    ext d ⟨k, ⟨l, t⟩⟩
    rfl
  have af₀ : ι₀ ≫ af = p ≫ MonoidalClosed.curry (ι₀ ≫ H) := by
    refine MonoidalClosed.uncurry_injective ?_
    simp only [af, flipFamily, a, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    ext d ⟨l, k⟩
    rfl
  have af₁ : ι₁ ≫ af = (p ≫ f) ≫ constFunctor L E := by
    refine MonoidalClosed.uncurry_injective ?_
    simp only [af, flipFamily, a, MonoidalClosed.uncurry_natural_left,
      MonoidalClosed.uncurry_curry]
    ext d ⟨l, k⟩
    exact congrArg (fun φ : L ⊗ D ⟶ E => φ.app d (l, p.app d k)) H₁
  have r₀ : ι₀ ≫ r = p ≫ MonoidalClosed.curry (ι₀ ≫ H) := (Category.assoc _ _ _).symm
  let ρ : K ⊗ Δ[1] ⟶ E := c ≫ f
  have ρ₀ : ι₀ ≫ ρ = p ≫ f := (Category.assoc _ _ _).symm
  have ρ₁ : ι₁ ≫ ρ = SSet.const x := ι₁_comp_comp_eq_const f hc
  have ρκ₁ : ι₁ ≫ ρ ≫ constFunctor L E = SSet.const (mapVertex (SSet.const x)) := by
    rw [reassoc_of% ρ₁, const_comp_constFunctor]
  have ρκ₀ : ι₀ ≫ ρ ≫ constFunctor L E = (p ≫ f) ≫ constFunctor L E := by
    rw [← Category.assoc, ρ₀]
  let b : Edge (mapVertex qc) (mapVertex (SSet.const x)) := mapEdge bcol b₀ b₁
  -- the grid
  have grid : cls r r₀ r₁ ≫ constCls K b =
      cls af af₀ af₁ ≫ cls (ρ ≫ constFunctor L E) ρκ₀ ρκ₁ := by
    refine MapEdge.cls_square (MonoidalClosed.curry
      (lift (lift (fst L ((K ⊗ Δ[1]) ⊗ Δ[1])) (snd L ((K ⊗ Δ[1]) ⊗ Δ[1]) ≫ fst _ _ ≫ c))
        (snd L ((K ⊗ Δ[1]) ⊗ Δ[1]) ≫ snd _ _) ≫ H)) r _ af _ r₀ r₁ (ι₀_constEdge b)
      (ι₁_constEdge b) af₀ af₁ ρκ₀ ρκ₁ ?_ ?_ ?_ ?_
    all_goals refine MonoidalClosed.uncurry_injective ?_
    · simp only [r, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext d ⟨l, w⟩
      rfl
    · refine Eq.trans ?_ ((MonoidalClosed.uncurry_natural_left _ _).trans
        (congrArg (L ◁ snd K Δ[1] ≫ ·) (uncurry_yonedaEquiv_symm_funSimplex bcol))).symm
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext d ⟨l, ⟨k, t⟩⟩
      exact congrArg (fun y => H.app d ((l, y), t))
        (congrArg (fun φ : K ⟶ D => φ.app d k) hc)
    · simp only [af, flipFamily, a, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry]
      ext d ⟨l, ⟨k, t⟩⟩
      rfl
    · simp only [ρ, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext d ⟨l, w⟩
      exact congrArg (fun φ : L ⊗ D ⟶ E => φ.app d (l, c.app d w)) H₁
  -- both ways round for a morphism out of the vertex
  have key : ∀ {z : E _⦋0⦌} (v : Edge x z) (c' : K ⊗ Δ[1] ⟶ E) (c'₀ : ι₀ ≫ c' = p ≫ f)
      (c'₁ : ι₁ ≫ c' = SSet.const z) (c'κ₀ : ι₀ ≫ c' ≫ constFunctor L E = (p ≫ f) ≫ constFunctor L E)
      (c'κ₁ : ι₁ ≫ c' ≫ constFunctor L E = SSet.const (mapVertex (SSet.const z))),
      cls ρ ρ₀ ρ₁ ≫ constCls K v = cls c' c'₀ c'₁ →
        cls af af₀ af₁ ≫ cls (c' ≫ constFunctor L E) c'κ₀ c'κ₁ =
          cls r r₀ r₁ ≫ constCls K b ≫
            constCls K (mapEdge (constEdge L v) (ι₀_constEdge v) (ι₁_constEdge v)) := by
    intro z v c' c'₀ c'₁ c'κ₀ c'κ₁ hv
    obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hv
    have hv' : cls (ρ ≫ constFunctor L E) ρκ₀ ρκ₁ ≫
        constCls K (mapEdge (constEdge L v) (ι₀_constEdge v) (ι₁_constEdge v)) =
          cls (c' ≫ constFunctor L E) c'κ₀ c'κ₁ :=
      (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨σ ≫ constFunctor L E,
        by rw [← Category.assoc, s₂],
        (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ constFunctor L E) s₀).trans
          (constEdge_mapEdge_constEdge v).symm),
        by rw [← Category.assoc, s₁]⟩
    exact (congrArg (cls af af₀ af₁ ≫ ·) hv'.symm).trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) grid.symm).trans (Category.assoc _ _ _)))
  -- injectivity on each of the two sides
  have injr : ∀ {z : E _⦋0⦌} (v w : Edge x z),
      cls r r₀ r₁ ≫ constCls K b ≫
          constCls K (mapEdge (constEdge L v) (ι₀_constEdge v) (ι₁_constEdge v)) =
        cls r r₀ r₁ ≫ constCls K b ≫
          constCls K (mapEdge (constEdge L w) (ι₀_constEdge w) (ι₁_constEdge w)) →
      Truncated.HomotopyCategory.homMk v.toTruncated =
        Truncated.HomotopyCategory.homMk w.toTruncated := by
    intro z v w hvw
    obtain ⟨bv, ⟨sv⟩⟩ := exists_compStruct b
      (mapEdge (constEdge L v) (ι₀_constEdge v) (ι₁_constEdge v))
    obtain ⟨bw, ⟨sw⟩⟩ := exists_compStruct b
      (mapEdge (constEdge L w) (ι₀_constEdge w) (ι₁_constEdge w))
    have e := hr.homMk_eq_of_cls_comp_eq r₀ r₁ _ _
      ((congrArg (cls r r₀ r₁ ≫ ·) (constCls_comp sv)).symm.trans
        (hvw.trans (congrArg (cls r r₀ r₁ ≫ ·) (constCls_comp sw))))
    exact (hcol d₀).homMk_eq_of_cls_comp_eq b₀ b₁ v w
      ((Truncated.HomotopyCategory.homMk_comp_homMk sv.toTruncated).trans
        (e.trans (Truncated.HomotopyCategory.homMk_comp_homMk sw.toTruncated).symm))
  have injc : ∀ {z : E _⦋0⦌} (m m' : K ⊗ Δ[1] ⟶ E) (m₀ : ι₀ ≫ m = p ≫ f)
      (m₁ : ι₁ ≫ m = SSet.const z) (m₀' : ι₀ ≫ m' = p ≫ f) (m₁' : ι₁ ≫ m' = SSet.const z)
      (n₀ : ι₀ ≫ m ≫ constFunctor L E = (p ≫ f) ≫ constFunctor L E)
      (n₁ : ι₁ ≫ m ≫ constFunctor L E = SSet.const (mapVertex (SSet.const z)))
      (n₀' : ι₀ ≫ m' ≫ constFunctor L E = (p ≫ f) ≫ constFunctor L E)
      (n₁' : ι₁ ≫ m' ≫ constFunctor L E = SSet.const (mapVertex (SSet.const z))),
      cls af af₀ af₁ ≫ cls (m ≫ constFunctor L E) n₀ n₁ =
          cls af af₀ af₁ ≫ cls (m' ≫ constFunctor L E) n₀' n₁' →
        cls m m₀ m₁ = cls m' m₀' m₁' := by
    intro z m m' m₀ m₁ m₀' m₁' n₀ n₁ n₀' n₁' hm
    obtain ⟨g, g₀, g₁, hg⟩ := MapEdge.exists_cls_eq
      (cls af af₀ af₁ ≫ cls (m ≫ constFunctor L E) n₀ n₁)
    have flipped : ∀ (k : K ⊗ Δ[1] ⟶ E) (k₀ : ι₀ ≫ k = p ≫ f) (k₁ : ι₁ ≫ k = SSet.const z)
        (o₀ : ι₀ ≫ k ≫ constFunctor L E = (p ≫ f) ≫ constFunctor L E)
        (o₁ : ι₁ ≫ k ≫ constFunctor L E = SSet.const (mapVertex (SSet.const z))),
        cls af af₀ af₁ ≫ cls (k ≫ constFunctor L E) o₀ o₁ = cls g g₀ g₁ →
        ∀ (j₀ : ι₀ ≫ flipFamily g = ι₀ ≫ a)
          (j₁ : ι₁ ≫ flipFamily g = SSet.const (mapVertex (SSet.const z))),
          cls a rfl a₁ ≫ constCls L (mapEdge k k₀ k₁) = cls (flipFamily g) j₀ j₁ := by
      intro k k₀ k₁ o₀ o₁ hk j₀ j₁
      obtain ⟨σ, s₂, s₀, s₁⟩ := (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 hk
      refine (MapEdge.cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨flipFamily σ, ?_, ?_, ?_⟩
      · rw [whiskerLeft_comp_flipFamily, s₂, hafa]
      · rw [whiskerLeft_comp_flipFamily]
        exact (congrArg flipFamily s₀).trans (flipFamily_comp_constFunctor k k₀ k₁)
      · rw [whiskerLeft_comp_flipFamily, s₁]
    have j₀ : ι₀ ≫ flipFamily g = ι₀ ≫ a := by
      refine MonoidalClosed.uncurry_injective ?_
      simp only [flipFamily, a, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext d ⟨k, l⟩
      exact congrArg (fun φ : L ⊗ K ⟶ E => φ.app d (l, k))
        ((MonoidalClosed.uncurry_natural_left ι₀ g).symm.trans
          ((congrArg MonoidalClosed.uncurry g₀).trans
            ((MonoidalClosed.uncurry_natural_left _ _).trans
              (congrArg (L ◁ p ≫ ·) (MonoidalClosed.uncurry_curry _)))))
    have j₁ : ι₁ ≫ flipFamily g = SSet.const (mapVertex (SSet.const z)) := by
      refine MonoidalClosed.uncurry_injective ?_
      simp only [flipFamily, MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
      ext d ⟨k, l⟩
      exact congrArg (fun φ : L ⊗ K ⟶ E => φ.app d (l, k))
        ((MonoidalClosed.uncurry_natural_left ι₁ g).symm.trans
          (congrArg MonoidalClosed.uncurry g₁))
    exact ha.homMk_eq_of_cls_comp_eq rfl a₁ (mapEdge m m₀ m₁) (mapEdge m' m₀' m₁')
      ((flipped m m₀ m₁ n₀ n₁ hg.symm j₀ j₁).trans
        (flipped m' m₀' m₁' n₀' n₁' (hm.symm.trans hg.symm) j₀ j₁).symm)
  have endκ : ∀ {z : E _⦋0⦌} (m : K ⊗ Δ[1] ⟶ E), ι₀ ≫ m = p ≫ f → ι₁ ≫ m = SSet.const z →
      ι₀ ≫ m ≫ constFunctor L E = (p ≫ f) ≫ constFunctor L E ∧
        ι₁ ≫ m ≫ constFunctor L E = SSet.const (mapVertex (SSet.const z)) := fun m h₀ h₁ =>
    ⟨by rw [← Category.assoc, h₀], by rw [← Category.assoc, h₁, const_comp_constFunctor]⟩
  refine isColimitCocone_of_comp_constCls_bijective hη η₀ η₁ ρ₀ ρ₁ ?_ fun v w hvw => ?_
  · obtain ⟨n₀, n₁⟩ := endκ η η₀ η₁
    obtain ⟨w, hw⟩ := hr.exists_cls_comp_constCls_eq r₀ r₁
      (cls af af₀ af₁ ≫ cls (η ≫ constFunctor L E) n₀ n₁)
    obtain ⟨v, hv⟩ := (hcol d₀).exists_cls_comp_constCls_eq b₀ b₁
      (Truncated.HomotopyCategory.homMk w.toTruncated)
    obtain ⟨c', c'₀, c'₁, hc'⟩ := MapEdge.exists_cls_eq (cls ρ ρ₀ ρ₁ ≫ constCls K v)
    obtain ⟨o₀, o₁⟩ := endκ c' c'₀ c'₁
    refine ⟨v, hc'.symm.trans (injc c' η c'₀ c'₁ η₀ η₁ o₀ o₁ n₀ n₁ ?_)⟩
    refine (key v c' c'₀ c'₁ o₀ o₁ hc'.symm).trans (Eq.trans ?_ hw)
    obtain ⟨bv, ⟨sv⟩⟩ := exists_compStruct b
      (mapEdge (constEdge L v) (ι₀_constEdge v) (ι₁_constEdge v))
    refine (congrArg (cls r r₀ r₁ ≫ ·) (constCls_comp sv)).trans ?_
    have e : Truncated.HomotopyCategory.homMk bv.toTruncated =
        Truncated.HomotopyCategory.homMk w.toTruncated :=
      (Truncated.HomotopyCategory.homMk_comp_homMk sv.toTruncated).symm.trans hv
    exact congrArg (cls r r₀ r₁ ≫ ·) (constCls_eq_of_homMk_eq K e)
  · obtain ⟨c', c'₀, c'₁, hc'⟩ := MapEdge.exists_cls_eq (cls ρ ρ₀ ρ₁ ≫ constCls K v)
    obtain ⟨o₀, o₁⟩ := endκ c' c'₀ c'₁
    exact injr v w ((key v c' c'₀ c'₁ o₀ o₁ hc'.symm).symm.trans
      (key w c' c'₀ c'₁ o₀ o₁ (hvw.symm.trans hc'.symm)))

end InfinityCat
