import Canon.Lemmas.FusionFieldTheory.FixedPoints.EdgeLift
import Canon.Lemmas.HigherCat.LoopCriterion
import Canon.Lemmas.InfinityCat.InvertibleEdge
import Canon.Lemmas.InfinityCat.KanInvertible
import Canon.Lemmas.InfinityCat.TwoCells

/-!
# Classes of paths as morphisms of the homotopy category

The paths between two points of a Kan complex are classified, up to homotopy, by the morphisms
between the points in the homotopy category, naturally in maps. A point of a homotopy fibre
product has such a class, from the image of its first leg to that of its second, and two points
are in one component exactly when their classes differ by the images of morphisms between the
legs.

## Main definitions and results

* `HigherCat.pathClass`: the class of a point of a homotopy fibre product with given legs.
* `HigherCat.π₀_mk_eq_iff_pathClass`: the components of a homotopy fibre product.
* `HigherCat.loopClass`, `HigherCat.bijective_π₀LoopClass`: paths between two points.
* `HigherCat.injective_mapπ₀_pathsMap`: trivial kernel on classes of loops.
* `HigherCat.subsingleton_π₀_hoPullback_self`: connected homotopy fibres.
* `HigherCat.exists_legs_of_connected`: over connected legs the components are double cosets.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MonoidalClosed HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace HigherCat

variable {A B C X Y Z : SSet.{u}}

/-! ### The homotopy category -/

/-- A vertex as an object of the homotopy category. -/
abbrev hoVertex (x : X _⦋0⦌) : ((SSet.truncation 2).obj X).HomotopyCategory :=
  SSet.Truncated.HomotopyCategory.mk x

/-- The class of an edge in the homotopy category. -/
abbrev edgeHom {x y : X _⦋0⦌} (e : SSet.Edge x y) : hoVertex x ⟶ hoVertex y :=
  SSet.Truncated.HomotopyCategory.homMk e.toTruncated

/-- The functor of homotopy categories of a map. -/
abbrev hoMap (f : X ⟶ Y) :
    ((SSet.truncation 2).obj X).HomotopyCategory ⥤ ((SSet.truncation 2).obj Y).HomotopyCategory :=
  SSet.Truncated.mapHomotopyCategory ((SSet.truncation 2).map f)

/-- The functor of a map takes the class of an edge to that of its image. -/
theorem hoMap_edgeHom (f : X ⟶ Y) {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    (hoMap f).map (edgeHom e) = edgeHom (e.map f) :=
  rfl

/-- The functor of a map takes identities to identities. -/
theorem hoMap_id (f : X ⟶ Y) (x : X _⦋0⦌) :
    (hoMap f).map (𝟙 (hoVertex x)) = 𝟙 (hoVertex (f.app _ x)) :=
  (hoMap f).map_id _

/-- In a Kan complex every morphism of the homotopy category is an isomorphism. -/
theorem isIso_of_kanComplex [SSet.KanComplex X] {x y : X _⦋0⦌} (m : hoVertex x ⟶ hoVertex y) :
    IsIso m := by
  obtain ⟨e, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  obtain ⟨g, l, ⟨s⟩, ⟨t⟩⟩ := InfinityCat.isInvertibleEdge_of_kanComplex e
  exact (SSet.isInvertibleEdge_iff_isIso_homMk e).1 (SSet.isInvertibleEdge_of_left_right e s t)

/-- The class of an edge with a degenerate simplex is the identity. -/
theorem edgeHom_eq_id {x : X _⦋0⦌} (e : SSet.Edge x x) (h : e.edge = X.σ 0 x) :
    edgeHom e = 𝟙 (hoVertex x) := by
  obtain rfl : e = SSet.Edge.id x := SSet.Edge.ext h
  exact SSet.Truncated.HomotopyCategory.homMk_id _

/-! ### Squares -/

/-- Two composable sides of a square compose to the class of its diagonal. -/
theorem edgeHom_comp_of_triangle (t : X _⦋2⦌) {x y z : X _⦋0⦌} (f : SSet.Edge x y)
    (g : SSet.Edge y z) (h : SSet.Edge x z) (h₂ : X.δ 2 t = f.edge) (h₀ : X.δ 0 t = g.edge)
    (h₁ : X.δ 1 t = h.edge) : edgeHom f ≫ edgeHom g = edgeHom h :=
  SSet.Truncated.HomotopyCategory.homMk_comp_homMk
    (SSet.Edge.CompStruct.mk t h₂ h₀ h₁).toTruncated

/-- A square commutes in the homotopy category. -/
theorem edgeHom_comp_eq_of_square (H : Δ[1] ⊗ Δ[1] ⟶ X) {x₀₀ x₁₀ x₀₁ x₁₁ : X _⦋0⦌}
    (e₀ : SSet.Edge x₀₀ x₁₀) (e₁ : SSet.Edge x₀₁ x₁₁) (l : SSet.Edge x₀₀ x₀₁)
    (r : SSet.Edge x₁₀ x₁₁)
    (h₀ : SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ H) =
      e₀.edge)
    (h₁ : SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ H) =
      e₁.edge)
    (hl : SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ H) =
      l.edge)
    (hr : SSet.yonedaEquiv (lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ H) =
      r.edge) :
    edgeHom e₀ ≫ edgeHom r = edgeHom l ≫ edgeHom e₁ := by
  let σ : Fin 2 → ((Δ[2] : SSet.{u}) ⟶ Δ[1]) := fun i => SSet.stdSimplex.σ i
  let v : Fin 2 → ((Δ[1] : SSet.{u}) ⟶ Δ[1]) := fun i =>
    SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)
  have face : ∀ (j : Fin 3) (a b : Fin 2) (p q : (Δ[1] : SSet.{u}) ⟶ Δ[1]),
      SSet.stdSimplex.δ j ≫ σ a = p → SSet.stdSimplex.δ j ≫ σ b = q →
      X.δ j (SSet.yonedaEquiv (lift (σ a) (σ b) ≫ H)) = SSet.yonedaEquiv (lift p q ≫ H) := by
    intro j a b p q hp hq
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, comp_lift, hp, hq]
  have d20 : SSet.stdSimplex.δ 2 ≫ σ 0 = v 0 := by
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl
  have d21 : SSet.stdSimplex.δ 2 ≫ σ 1 = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl
  have d00 : SSet.stdSimplex.δ 0 ≫ σ 0 = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl
  have d01 : SSet.stdSimplex.δ 0 ≫ σ 1 = v 1 := by
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl
  have d10 : SSet.stdSimplex.δ 1 ≫ σ 0 = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl
  have d11 : SSet.stdSimplex.δ 1 ≫ σ 1 = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl
  let t₁ : X _⦋2⦌ := SSet.yonedaEquiv (lift (σ 1) (σ 0) ≫ H)
  let t₂ : X _⦋2⦌ := SSet.yonedaEquiv (lift (σ 0) (σ 1) ≫ H)
  have a₂ : X.δ 2 t₁ = e₀.edge := (face 2 1 0 _ _ d21 d20).trans h₀
  have a₀ : X.δ 0 t₁ = r.edge := (face 0 1 0 _ _ d01 d00).trans hr
  have b₂ : X.δ 2 t₂ = l.edge := (face 2 0 1 _ _ d20 d21).trans hl
  have b₀ : X.δ 0 t₂ = e₁.edge := (face 0 0 1 _ _ d00 d01).trans h₁
  let d : SSet.Edge x₀₀ x₁₁ := SSet.Edge.mk (X.δ 1 t₁)
    (by rw [← e₀.src_eq, ← a₂]
        exact SSet.δ_comp_δ_self_apply (S := X) (i := (1 : Fin 2)) t₁)
    (by rw [← r.tgt_eq, ← a₀]
        exact (SSet.δ_comp_δ_self_apply (S := X) (i := (0 : Fin 2)) t₁).symm)
  have b₁ : X.δ 1 t₂ = d.edge :=
    (face 1 0 1 _ _ d10 d11).trans (face 1 1 0 _ _ d11 d10).symm
  exact (edgeHom_comp_of_triangle t₁ e₀ r d a₂ a₀ rfl).trans
    (edgeHom_comp_of_triangle t₂ l e₁ d b₂ b₀ b₁).symm

/-- The square of a triangle: the first coordinate runs along the sides, and its start is one
vertex. -/
def foldSquare : (Δ[1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[2] where
  app m := ↾fun x => SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk
    ⟨fun l => if SSet.stdSimplex.asOrderHom x.1 l = 0 then 0
      else (SSet.stdSimplex.asOrderHom x.2 l).succ,
      fun a b hab => by
        have h₁ := (SSet.stdSimplex.asOrderHom x.1).monotone hab
        have h₂ := (SSet.stdSimplex.asOrderHom x.2).monotone hab
        dsimp only
        revert h₁ h₂
        generalize SSet.stdSimplex.asOrderHom x.1 a = p, SSet.stdSimplex.asOrderHom x.1 b = q,
          SSet.stdSimplex.asOrderHom x.2 a = r, SSet.stdSimplex.asOrderHom x.2 b = s
        revert p q r s
        decide⟩)
  naturality _ _ _ := rfl

/-- The start of the first coordinate goes to the first vertex. -/
theorem lift_zero_foldSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ foldSquare =
      SSet.stdSimplex.isTerminalObj₀.from _ ≫ intervalVertex 0 ≫ SSet.stdSimplex.δ 2 := by
  apply SSet.yonedaEquiv.injective
  exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl

/-- The end of the first coordinate goes to the last side. -/
theorem lift_one_foldSquare :
    lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ foldSquare =
      SSet.stdSimplex.δ 0 := by
  apply SSet.yonedaEquiv.injective
  exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl

/-- The start of the second coordinate goes to the first side. -/
theorem foldSquare_zero :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) ≫ foldSquare =
      SSet.stdSimplex.δ 2 := by
  apply SSet.yonedaEquiv.injective
  exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl

/-- The end of the second coordinate goes to the long side. -/
theorem foldSquare_one :
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) ≫ foldSquare =
      SSet.stdSimplex.δ 1 := by
  apply SSet.yonedaEquiv.injective
  exact SSet.stdSimplex.ext _ _ fun c => by fin_cases c <;> rfl

/-! ### Paths as edges -/

/-- A point of the space of paths as a map out of the interval. -/
def pathSpace.toHom (V : Δ[0] ⟶ pathSpace Z) : Δ[1] ⟶ Z :=
  lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) ≫ uncurry V

/-- A point of the space of paths is that of its map. -/
theorem pathSpace.ofHom_toHom (V : Δ[0] ⟶ pathSpace Z) :
    pathSpace.ofHom (pathSpace.toHom V) = V := by
  have h : fst Δ[1] Δ[0] ≫ lift (𝟙 Δ[1]) (SSet.stdSimplex.isTerminalObj₀.from Δ[1]) =
      𝟙 (Δ[1] ⊗ Δ[0]) := by
    refine CartesianMonoidalCategory.hom_ext _ _ (by simp) ?_
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [pathSpace.ofHom, pathSpace.toHom, reassoc_of% h, curry_uncurry]

/-- The map of a point given by a map is that map. -/
theorem pathSpace.toHom_ofHom (γ : Δ[1] ⟶ Z) : pathSpace.toHom (pathSpace.ofHom γ) = γ := by
  rw [pathSpace.toHom, pathSpace.ofHom, uncurry_curry, lift_fst_assoc, Category.id_comp]

/-- The ends of the map of a point. -/
theorem pathSpace.intervalVertex_comp_toHom (V : Δ[0] ⟶ pathSpace Z) (i : Fin 2) :
    intervalVertex i ≫ pathSpace.toHom V = V ≫ pathSpace.ev Z i := by
  conv_rhs => rw [← pathSpace.ofHom_toHom V, pathSpace.ofHom_ev]

/-- Along a family of paths over the interval, the path over an end is a side of the square. -/
theorem pathSpace.toHom_intervalVertex_comp (φ : Δ[1] ⟶ pathSpace Z) (i : Fin 2) :
    pathSpace.toHom (intervalVertex i ≫ φ) =
      lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ uncurry φ := by
  rw [pathSpace.toHom, uncurry_natural_left, ← Category.assoc, lift_whiskerLeft, SSet.comp_const]

/-- The map of the image of a point. -/
theorem pathSpace.toHom_comp_map (V : Δ[0] ⟶ pathSpace Y) (f : Y ⟶ Z) :
    pathSpace.toHom (V ≫ (ihom Δ[1]).map f) = pathSpace.toHom V ≫ f := by
  rw [pathSpace.toHom, pathSpace.toHom, uncurry_natural_right, Category.assoc]

variable (a : A ⟶ C) (b : B ⟶ C)

/-- The edge of the path of a point of a homotopy fibre product. -/
def pathEdge (v : (hoPullback a b) _⦋0⦌) :
    SSet.Edge (a.app _ ((hoPullback.fst a b).app _ v))
      (b.app _ ((hoPullback.snd a b).app _ v)) :=
  SSet.Edge.mk (SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm v ≫ hoPullback.path a b)))
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
      rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) =
        intervalVertex 0 from rfl, pathSpace.intervalVertex_comp_toHom, Category.assoc,
        ← hoPullback.condition₀, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl)
    (by
      rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
      rw [show (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) =
        intervalVertex 1 from rfl, pathSpace.intervalVertex_comp_toHom, Category.assoc,
        ← hoPullback.condition₁, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
      rfl)

variable {a b}

/-- The class of a point of a homotopy fibre product with the given legs. -/
def pathClass (v : (hoPullback a b) _⦋0⦌) {x : A _⦋0⦌} {y : B _⦋0⦌}
    (hx : (hoPullback.fst a b).app _ v = x) (hy : (hoPullback.snd a b).app _ v = y) :
    hoVertex (a.app _ x) ⟶ hoVertex (b.app _ y) :=
  edgeHom ((pathEdge a b v).ofEq (congrArg _ hx) (congrArg _ hy))

/-- **An edge of a homotopy fibre product** moves the class of its start to that of its end by
the images of the edges of its legs. -/
theorem pathClass_comp_of_edge {v w : (hoPullback a b) _⦋0⦌} (D : SSet.Edge v w) {x x' : A _⦋0⦌}
    {y y' : B _⦋0⦌} (hx : (hoPullback.fst a b).app _ v = x)
    (hy : (hoPullback.snd a b).app _ v = y) (hx' : (hoPullback.fst a b).app _ w = x')
    (hy' : (hoPullback.snd a b).app _ w = y') :
    pathClass v hx hy ≫ (hoMap b).map (edgeHom ((D.map (hoPullback.snd a b)).ofEq hy hy')) =
      (hoMap a).map (edgeHom ((D.map (hoPullback.fst a b)).ofEq hx hx')) ≫
        pathClass w hx' hy' := by
  subst hx hy hx' hy'
  let E : Δ[1] ⟶ hoPullback a b := SSet.yonedaEquiv.symm D.edge
  have h₀ : intervalVertex 0 ≫ E = SSet.yonedaEquiv.symm v := by
    rw [intervalVertex_zero_comp_edge, SSet.yonedaEquiv_symm_zero]
  have h₁ : intervalVertex 1 ≫ E = SSet.yonedaEquiv.symm w := by
    rw [intervalVertex_one_comp_edge, SSet.yonedaEquiv_symm_zero]
  refine edgeHom_comp_eq_of_square (uncurry (E ≫ hoPullback.path a b)) _ _ _ _ ?_ ?_ ?_ ?_
  · rw [← pathSpace.toHom_intervalVertex_comp, ← Category.assoc, h₀]
    rfl
  · rw [← pathSpace.toHom_intervalVertex_comp, ← Category.assoc, h₁]
    rfl
  · change SSet.yonedaEquiv (pathSpace.incl Δ[1] 0 ≫ _) = _
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₀, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl
  · change SSet.yonedaEquiv (pathSpace.incl Δ[1] 1 ≫ _) = _
    rw [← pathSpace.comp_ev, Category.assoc, ← hoPullback.condition₁, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
    rfl

/-- Every edge between the images of two legs is the path of a point. -/
theorem exists_pathClass_eq [SSet.Quasicategory C] {x : A _⦋0⦌} {y : B _⦋0⦌}
    (m : hoVertex (a.app _ x) ⟶ hoVertex (b.app _ y)) :
    ∃ (v : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ v = x)
      (hy : (hoPullback.snd a b).app _ v = y), pathClass v hx hy = m := by
  obtain ⟨γ, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq m
  let P : Δ[0] ⟶ pathSpace C := pathSpace.ofHom (SSet.yonedaEquiv.symm γ.edge)
  let V : Δ[0] ⟶ hoPullback a b := hoPullback.mk (SSet.const x) (SSet.const y) P
    (by rw [pathSpace.ofHom_ev, intervalVertex_zero_comp_edge, SSet.const_comp])
    (by rw [pathSpace.ofHom_ev, intervalVertex_one_comp_edge, SSet.const_comp])
  refine ⟨SSet.yonedaEquiv V, ?_, ?_, ?_⟩
  · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_fst, SSet.yonedaEquiv_const]
  · rw [← SSet.yonedaEquiv_comp, hoPullback.mk_snd, SSet.yonedaEquiv_const]
  · refine congrArg edgeHom (SSet.Edge.ext ?_)
    change SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm (SSet.yonedaEquiv V) ≫
      hoPullback.path a b)) = γ.edge
    rw [Equiv.symm_apply_apply, hoPullback.mk_path, pathSpace.toHom_ofHom, Equiv.apply_symm_apply]

/-- Two points with the same legs and the same class are joined by an edge. -/
theorem nonempty_edge_of_pathClass_eq [SSet.Quasicategory C] {v w : (hoPullback a b) _⦋0⦌}
    {x : A _⦋0⦌} {y : B _⦋0⦌} (hx : (hoPullback.fst a b).app _ v = x)
    (hy : (hoPullback.snd a b).app _ v = y) (hx' : (hoPullback.fst a b).app _ w = x)
    (hy' : (hoPullback.snd a b).app _ w = y) (h : pathClass v hx hy = pathClass w hx' hy') :
    Nonempty (SSet.Edge v w) := by
  obtain ⟨S⟩ := (InfinityCat.TwoCells.nonempty_compStruct_iff
    ((pathEdge a b v).ofEq (congrArg _ hx) (congrArg _ hy)) (SSet.Edge.id _)
    ((pathEdge a b w).ofEq (congrArg _ hx') (congrArg _ hy'))).2
    ((congrArg₂ (· ≫ ·) h (SSet.Truncated.HomotopyCategory.homMk_id _)).trans
      (Category.comp_id _))
  let H : Δ[1] ⊗ Δ[1] ⟶ C := foldSquare ≫ SSet.yonedaEquiv.symm S.simplex
  have hl : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
      SSet.const (a.app _ x) := by
    rw [reassoc_of% lift_zero_foldSquare, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, S.d₂,
      intervalVertex_zero_comp_edge, SSet.comp_const]
  have hr : lift (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)) (𝟙 (Δ[1] : SSet.{u})) ≫ H =
      SSet.const (b.app _ y) := by
    rw [reassoc_of% lift_one_foldSquare, SSet.stdSimplex.δ_comp_yonedaEquiv_symm, S.d₀]
    exact FusionFieldTheory.yonedaEquiv_symm_σ _
  let E : Δ[1] ⟶ hoPullback a b := hoPullback.mk (SSet.const x) (SSet.const y) (curry H)
    (by rw [pathSpace.comp_ev, uncurry_curry, SSet.const_comp]; exact hl.symm)
    (by rw [pathSpace.comp_ev, uncurry_curry, SSet.const_comp]; exact hr.symm)
  have hend : ∀ (i : Fin 2) (u : (hoPullback a b) _⦋0⦌),
      (hoPullback.fst a b).app _ u = x → (hoPullback.snd a b).app _ u = y →
      SSet.yonedaEquiv (lift (𝟙 _) (SSet.const (SSet.stdSimplex.obj₀Equiv.symm i)) ≫ H) =
        (pathEdge a b u).edge →
      intervalVertex i ≫ E = SSet.yonedaEquiv.symm u := by
    intro i u hu₁ hu₂ hu
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.mk_fst, SSet.comp_const, SSet.yonedaEquiv_symm_comp, hu₁,
        SSet.yonedaEquiv_symm_zero]
    · rw [Category.assoc, hoPullback.mk_snd, SSet.comp_const, SSet.yonedaEquiv_symm_comp, hu₂,
        SSet.yonedaEquiv_symm_zero]
    · rw [Category.assoc, hoPullback.mk_path, ← pathSpace.ofHom_toHom (intervalVertex i ≫ curry H),
        pathSpace.toHom_intervalVertex_comp, uncurry_curry, ← pathSpace.ofHom_toHom (_ ≫ _)]
      exact congrArg pathSpace.ofHom (SSet.yonedaEquiv.injective hu)
  refine ⟨SSet.Edge.mk (SSet.yonedaEquiv E) ?_ ?_⟩
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_one_eq_const]
    refine (congrArg SSet.yonedaEquiv (hend 0 v hx hy ?_)).trans (Equiv.apply_symm_apply _ _)
    rw [reassoc_of% foldSquare_zero, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, S.d₂]
    rfl
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.δ_zero_eq_const]
    refine (congrArg SSet.yonedaEquiv (hend 1 w hx' hy' ?_)).trans (Equiv.apply_symm_apply _ _)
    rw [reassoc_of% foldSquare_one, SSet.stdSimplex.δ_comp_yonedaEquiv_symm,
      Equiv.apply_symm_apply, S.d₁]
    rfl

/-- Every point is joined to one with prescribed legs in the components of its own. -/
theorem exists_legs_of_π₀_mk_eq [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    (v : (hoPullback a b) _⦋0⦌) {x : A _⦋0⦌} {y : B _⦋0⦌}
    (e₁ : SSet.Edge ((hoPullback.fst a b).app _ v) x)
    (e₂ : SSet.Edge ((hoPullback.snd a b).app _ v) y) :
    ∃ (w : (hoPullback a b) _⦋0⦌) (hx : (hoPullback.fst a b).app _ w = x)
      (hy : (hoPullback.snd a b).app _ w = y), SSet.π₀.mk v = SSet.π₀.mk w ∧
        pathClass v rfl rfl ≫ (hoMap b).map (edgeHom e₂) =
          (hoMap a).map (edgeHom e₁) ≫ pathClass w hx hy := by
  have := fibration_hoPullback_fst_snd a b
  let ρ := lift (hoPullback.fst a b) (hoPullback.snd a b)
  obtain ⟨d, hd, hρ⟩ := FusionFieldTheory.exists_edge_lift ρ
    ((e₁.edge, e₂.edge) : (A ⊗ B : SSet.{u}) _⦋1⦌) v (Prod.ext e₁.src_eq.symm e₂.src_eq.symm)
  have h₁ : (hoPullback.fst a b).app _ d = e₁.edge := congrArg Prod.fst hρ
  have h₂ : (hoPullback.snd a b).app _ d = e₂.edge := congrArg Prod.snd hρ
  let D : SSet.Edge v ((hoPullback a b).δ 0 d) := SSet.Edge.mk d hd rfl
  have hx : (hoPullback.fst a b).app _ ((hoPullback a b).δ 0 d) = x := by
    rw [SSet.δ_naturality_apply, h₁, e₁.tgt_eq]
  have hy : (hoPullback.snd a b).app _ ((hoPullback a b).δ 0 d) = y := by
    rw [SSet.δ_naturality_apply, h₂, e₂.tgt_eq]
  refine ⟨_, hx, hy, SSet.π₀.sound D, ?_⟩
  have key := pathClass_comp_of_edge D rfl rfl hx hy
  have k₁ : (D.map (hoPullback.fst a b)).ofEq rfl hx = e₁ := SSet.Edge.ext h₁
  have k₂ : (D.map (hoPullback.snd a b)).ofEq rfl hy = e₂ := SSet.Edge.ext h₂
  rwa [k₁, k₂] at key

/-- **The components of a homotopy fibre product.** Two points are in one component exactly when
their classes differ by the images of morphisms between their legs. -/
theorem π₀_mk_eq_iff_pathClass [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    {v w : (hoPullback a b) _⦋0⦌} {x x' : A _⦋0⦌} {y y' : B _⦋0⦌}
    (hx : (hoPullback.fst a b).app _ v = x) (hy : (hoPullback.snd a b).app _ v = y)
    (hx' : (hoPullback.fst a b).app _ w = x') (hy' : (hoPullback.snd a b).app _ w = y') :
    SSet.π₀.mk v = SSet.π₀.mk w ↔
      ∃ (α : hoVertex x ⟶ hoVertex x') (β : hoVertex y ⟶ hoVertex y'),
        pathClass v hx hy ≫ (hoMap b).map β = (hoMap a).map α ≫ pathClass w hx' hy' := by
  constructor
  · intro h
    have := kanComplex_hoPullback a b
    obtain ⟨D⟩ := nonempty_edge_of_π₀_mk_eq _ h
    exact ⟨_, _, pathClass_comp_of_edge D hx hy hx' hy'⟩
  · subst hx hy
    rintro ⟨α, β, h⟩
    obtain ⟨e₁, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq α
    obtain ⟨e₂, rfl⟩ := InfinityCat.TwoCells.exists_homMk_eq β
    obtain ⟨w', hw₁, hw₂, hvw, hw⟩ := exists_legs_of_π₀_mk_eq v e₁ e₂
    have := isIso_of_kanComplex (edgeHom e₁)
    have : IsIso ((hoMap a).map (edgeHom e₁)) := Functor.map_isIso _ _
    have hc : pathClass w' hw₁ hw₂ = pathClass w hx' hy' :=
      (cancel_epi ((hoMap a).map (edgeHom e₁))).1 (hw.symm.trans h)
    obtain ⟨D⟩ := nonempty_edge_of_pathClass_eq hw₁ hw₂ hx' hy' hc
    exact hvw.trans (SSet.π₀.sound D)

/-- Over connected legs every point is in the component of one with prescribed legs, so the
components are double cosets by `π₀_mk_eq_iff_pathClass`. -/
theorem exists_legs_of_connected [SSet.KanComplex A] [SSet.KanComplex B] [SSet.KanComplex C]
    [Subsingleton (SSet.π₀ A)] [Subsingleton (SSet.π₀ B)] (x : A _⦋0⦌) (y : B _⦋0⦌)
    (v : (hoPullback a b) _⦋0⦌) :
    ∃ w : (hoPullback a b) _⦋0⦌, (hoPullback.fst a b).app _ w = x ∧
      (hoPullback.snd a b).app _ w = y ∧ SSet.π₀.mk v = SSet.π₀.mk w := by
  obtain ⟨e₁⟩ := nonempty_edge_of_π₀_mk_eq A
    (Subsingleton.elim (SSet.π₀.mk ((hoPullback.fst a b).app _ v)) (SSet.π₀.mk x))
  obtain ⟨e₂⟩ := nonempty_edge_of_π₀_mk_eq B
    (Subsingleton.elim (SSet.π₀.mk ((hoPullback.snd a b).app _ v)) (SSet.π₀.mk y))
  obtain ⟨w, hx, hy, h, -⟩ := exists_legs_of_π₀_mk_eq v e₁ e₂
  exact ⟨w, hx, hy, h⟩

/-! ### Paths between two points -/

/-- Simplices of the point are unique. -/
theorem eq_of_point {n : SimplexCategoryᵒᵖ} (s t : (Δ[0] : SSet.{u}).obj n) : s = t :=
  SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)

/-- An edge of the point has the class of the identity. -/
theorem edgeHom_of_point {s : (Δ[0] : SSet.{u}) _⦋0⦌} (e : SSet.Edge s s) :
    edgeHom e = 𝟙 (hoVertex s) :=
  edgeHom_eq_id e (eq_of_point _ _)

variable {p q : Δ[0] ⟶ X}

/-- The class of a path between two points. -/
def loopClass (v : (hoPullback p q) _⦋0⦌) :
    hoVertex (SSet.yonedaEquiv p) ⟶ hoVertex (SSet.yonedaEquiv q) :=
  pathClass v (x := SSet.yonedaEquiv (𝟙 Δ[0])) (y := SSet.yonedaEquiv (𝟙 Δ[0])) (eq_of_point _ _)
    (eq_of_point _ _)

/-- Paths joined by an edge have one class. -/
theorem loopClass_eq_of_edge {v w : (hoPullback p q) _⦋0⦌} (D : SSet.Edge v w) :
    loopClass v = loopClass w := by
  have key := pathClass_comp_of_edge D (x := SSet.yonedaEquiv (𝟙 Δ[0]))
    (y := SSet.yonedaEquiv (𝟙 Δ[0])) (x' := SSet.yonedaEquiv (𝟙 Δ[0]))
    (y' := SSet.yonedaEquiv (𝟙 Δ[0])) (eq_of_point _ _) (eq_of_point _ _) (eq_of_point _ _)
    (eq_of_point _ _)
  rw [edgeHom_of_point, edgeHom_of_point, hoMap_id, hoMap_id] at key
  exact ((Category.comp_id _).symm.trans key).trans (Category.id_comp _)

variable (p q) in
/-- The class of a component of paths between two points. -/
def π₀LoopClass : SSet.π₀ (hoPullback p q) →
    (hoVertex (SSet.yonedaEquiv p) ⟶ hoVertex (SSet.yonedaEquiv q)) :=
  SSet.π₀.lift loopClass fun _ _ D => loopClass_eq_of_edge D

/-- The class of a component is that of each of its points. -/
theorem π₀LoopClass_mk (v : (hoPullback p q) _⦋0⦌) :
    π₀LoopClass p q (SSet.π₀.mk v) = loopClass v :=
  rfl

/-- Every morphism is the class of a path. -/
theorem exists_loopClass_eq [SSet.Quasicategory X]
    (m : hoVertex (SSet.yonedaEquiv p) ⟶ hoVertex (SSet.yonedaEquiv q)) :
    ∃ v : (hoPullback p q) _⦋0⦌, loopClass v = m := by
  obtain ⟨v, _, _, hv⟩ := exists_pathClass_eq (a := p) (b := q)
    (x := SSet.yonedaEquiv (𝟙 Δ[0])) (y := SSet.yonedaEquiv (𝟙 Δ[0])) m
  exact ⟨v, hv⟩

/-- Paths with one class are in one component. -/
theorem π₀_mk_eq_of_loopClass_eq [SSet.Quasicategory X] {v w : (hoPullback p q) _⦋0⦌}
    (h : loopClass v = loopClass w) : SSet.π₀.mk v = SSet.π₀.mk w :=
  SSet.π₀.sound (nonempty_edge_of_pathClass_eq _ _ _ _ h).some

/-- **The components of the paths between two points are the morphisms between them** in the
homotopy category. -/
theorem bijective_π₀LoopClass (p q : Δ[0] ⟶ X) [SSet.Quasicategory X] :
    Function.Bijective (π₀LoopClass p q) := by
  refine ⟨fun s t h => ?_, fun m => ?_⟩
  · obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
    obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective t
    exact π₀_mk_eq_of_loopClass_eq h
  · obtain ⟨v, hv⟩ := exists_loopClass_eq m
    exact ⟨SSet.π₀.mk v, hv⟩

/-- **Classes of paths are natural in maps.** -/
theorem loopClass_pathsMap (f : X ⟶ Y) (v : (hoPullback p q) _⦋0⦌) :
    loopClass ((pathsMap f p q).app _ v) = (hoMap f).map (loopClass v) := by
  refine congrArg edgeHom (SSet.Edge.ext ?_)
  change SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm ((pathsMap f p q).app _ v) ≫
      hoPullback.path (p ≫ f) (q ≫ f))) =
    f.app _ (SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm v ≫ hoPullback.path p q)))
  rw [← SSet.yonedaEquiv_symm_comp, Category.assoc, pathsMap, hoPullback.map_path,
    ← Category.assoc, pathSpace.toHom_comp_map, SSet.yonedaEquiv_comp]

/-- The constant loop at a point. -/
abbrev constLoop (x : Δ[0] ⟶ X) : (hoPullback x x) _⦋0⦌ :=
  SSet.yonedaEquiv (hoPullback.lift (f := x) (g := x) (rfl : 𝟙 _ ≫ x = 𝟙 _ ≫ x))

/-- The class of the constant loop is the identity. -/
theorem loopClass_constLoop (x : Δ[0] ⟶ X) : loopClass (constLoop x) = 𝟙 _ := by
  refine edgeHom_eq_id _ ?_
  change SSet.yonedaEquiv (pathSpace.toHom (SSet.yonedaEquiv.symm (constLoop x) ≫
    hoPullback.path x x)) = _
  rw [Equiv.symm_apply_apply, hoPullback.lift_path, Category.id_comp, pathSpace.toHom,
    uncurry_natural_left, pathSpace.const, uncurry_curry, whiskerLeft_snd, ← Category.assoc,
    lift_snd, ← const_yonedaEquiv x, SSet.comp_const]
  rw [← FusionFieldTheory.yonedaEquiv_symm_σ, Equiv.apply_symm_apply, const_app_vertex]

/-- Classes of components are natural in maps. -/
theorem π₀LoopClass_mapπ₀ (f : X ⟶ Y) (s : SSet.π₀ (hoPullback p q)) :
    π₀LoopClass (p ≫ f) (q ≫ f) (SSet.mapπ₀ (pathsMap f p q) s) =
      (hoMap f).map (π₀LoopClass p q s) := by
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
  exact loopClass_pathsMap f v

/-- **A trivial kernel on classes of loops gives injectivity.** -/
theorem injective_mapπ₀_pathsMap [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (x : Δ[0] ⟶ X)
    (h : ∀ v : (hoPullback x x) _⦋0⦌,
      SSet.mapπ₀ (pathsMap f x x) (SSet.π₀.mk v) = SSet.π₀.mk (constLoop (x ≫ f)) →
        SSet.π₀.mk v = SSet.π₀.mk (constLoop x)) :
    Function.Injective (SSet.mapπ₀ (pathsMap f x x)) := by
  intro s t hst
  apply (bijective_π₀LoopClass x x).1
  have := isIso_of_kanComplex (π₀LoopClass x x t)
  obtain ⟨v, hv⟩ := exists_loopClass_eq (π₀LoopClass x x s ≫ inv (π₀LoopClass x x t))
  have hst' := congrArg (π₀LoopClass (x ≫ f) (x ≫ f)) hst
  rw [π₀LoopClass_mapπ₀, π₀LoopClass_mapπ₀] at hst'
  have hk : SSet.π₀.mk v = SSet.π₀.mk (constLoop x) := by
    refine h v ((bijective_π₀LoopClass (x ≫ f) (x ≫ f)).1 ?_)
    rw [SSet.mapπ₀_mk, π₀LoopClass_mk, π₀LoopClass_mk, loopClass_pathsMap, hv,
      loopClass_constLoop, Functor.map_comp, hst', ← Functor.map_comp, IsIso.hom_inv_id]
    exact (hoMap f).map_id _
  have hm : loopClass v = 𝟙 _ := (congrArg (π₀LoopClass x x) hk).trans (loopClass_constLoop x)
  rw [hv] at hm
  exact (IsIso.comp_inv_eq _).1 hm |>.trans (Category.id_comp _)

/-- Two morphisms into the image of a point differ by the image of a loop, through morphisms from
their sources to the point, when every class of a loop at the image is an image. -/
theorem exists_lift_of_surjective [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (x : Δ[0] ⟶ X) (hsurj : Function.Surjective (SSet.mapπ₀ (pathsMap f x x))) {y y' : X _⦋0⦌}
    (e : hoVertex y ⟶ hoVertex (SSet.yonedaEquiv x))
    (e' : hoVertex y' ⟶ hoVertex (SSet.yonedaEquiv x)) [IsIso e] [IsIso e']
    (m : (hoMap f).obj (hoVertex y) ⟶ (hoMap f).obj (hoVertex (SSet.yonedaEquiv x)))
    (n : (hoMap f).obj (hoVertex y') ⟶ (hoMap f).obj (hoVertex (SSet.yonedaEquiv x))) :
    ∃ l : hoVertex (SSet.yonedaEquiv x) ⟶ hoVertex (SSet.yonedaEquiv x),
      (hoMap f).map (e ≫ l ≫ inv e') ≫ n = m := by
  have : IsIso n := isIso_of_kanComplex n
  have : IsIso ((hoMap f).map e) := Functor.map_isIso _ e
  have : IsIso ((hoMap f).map e') := Functor.map_isIso _ e'
  let K : (hoMap f).obj (hoVertex (SSet.yonedaEquiv x)) ⟶
      (hoMap f).obj (hoVertex (SSet.yonedaEquiv x)) :=
    inv ((hoMap f).map e) ≫ m ≫ inv n ≫ (hoMap f).map e'
  obtain ⟨u, hu⟩ := (bijective_π₀LoopClass (x ≫ f) (x ≫ f)).2 K
  obtain ⟨z, rfl⟩ := hsurj u
  rw [π₀LoopClass_mapπ₀] at hu
  have hu' : (hoMap f).map (π₀LoopClass x x z) = K := hu
  refine ⟨π₀LoopClass x x z, ?_⟩
  rw [Functor.map_comp, Functor.map_comp, Functor.map_inv, hu']
  simp [K]

/-- **Connected homotopy fibres.** When every point over the component of an image is in the
component of the point, and every loop at the image is that of a loop up to homotopy, the homotopy
fibre over the image is connected. -/
theorem subsingleton_π₀_hoPullback_self [SSet.KanComplex X] [SSet.KanComplex Y] (f : X ⟶ Y)
    (x : Δ[0] ⟶ X)
    (h : ∀ y : X _⦋0⦌, SSet.π₀.mk (f.app _ y) = SSet.π₀.mk (SSet.yonedaEquiv (x ≫ f)) →
      SSet.π₀.mk y = SSet.π₀.mk (SSet.yonedaEquiv x))
    (hsurj : Function.Surjective (SSet.mapπ₀ (pathsMap f x x))) :
    Subsingleton (SSet.π₀ (hoPullback f (x ≫ f))) := by
  have := kanComplex_stdSimplex_zero.{u}
  let o : (Δ[0] : SSet.{u}) _⦋0⦌ := SSet.yonedaEquiv (𝟙 Δ[0])
  refine ⟨fun s t => ?_⟩
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective s
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective t
  -- classes of the points from the images of their legs to the image of the point
  let m := pathClass v (x := (hoPullback.fst f (x ≫ f)).app _ v) (y := o) rfl (eq_of_point _ _)
  let n := pathClass w (x := (hoPullback.fst f (x ≫ f)).app _ w) (y := o) rfl (eq_of_point _ _)
  have hy : ∀ u : (hoPullback f (x ≫ f)) _⦋0⦌,
      Nonempty (SSet.Edge ((hoPullback.fst f (x ≫ f)).app _ u) (SSet.yonedaEquiv x)) := fun u =>
    nonempty_edge_of_π₀_mk_eq X (h _ (SSet.π₀.sound ((pathEdge f (x ≫ f) u).ofEq rfl
      (congrArg _ (eq_of_point _ o)))))
  obtain ⟨e⟩ := hy v
  obtain ⟨e'⟩ := hy w
  have := isIso_of_kanComplex (edgeHom e)
  have := isIso_of_kanComplex (edgeHom e')
  have := isIso_of_kanComplex n
  obtain ⟨z, hz⟩ := exists_lift_of_surjective f x hsurj (edgeHom e) (edgeHom e') m n
  refine (π₀_mk_eq_iff_pathClass rfl (eq_of_point _ o) rfl (eq_of_point _ o)).2
    ⟨edgeHom e ≫ z ≫ inv (edgeHom e'), 𝟙 _, ?_⟩
  rw [hoMap_id]
  exact (Category.comp_id m).trans hz.symm

end HigherCat
