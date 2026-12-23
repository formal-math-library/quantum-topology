import Canon.Lemmas.InfinityCat.SpacesProduct
import Canon.Lemmas.InfinityCat.TwoCells
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts

/-!
# Products in the homotopy category of spaces

Every edge of the infinity-category of spaces is the edge of a map of Kan complexes, and the
product map preserves the classes of edges.  So the product of two Kan complexes is their product
in the homotopy category, and the point is a terminal object of the homotopy category.

## Main results

* `InfinityCat.SpacesProduct.exists_isLimit_binaryFan`: products, with the compatibility of the
  product map and the diagonal with pairings.
* `InfinityCat.SpacesProduct.nonempty_isTerminal_point`: the point is terminal.
-/

universe v u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory Opposite SSet CoherentNerve
  Limits
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat

/-- The object of the homotopy category of a vertex. -/
abbrev homotopyObj {X : SSet.{u}} (x : X _⦋0⦌) : ((truncation 2).obj X).HomotopyCategory :=
  Truncated.HomotopyCategory.mk (V := (truncation 2).obj X) x

/-- The morphism of the homotopy category of an edge. -/
abbrev homotopyHom {X : SSet.{u}} {x y : X _⦋0⦌} (e : SSet.Edge x y) :
    homotopyObj x ⟶ homotopyObj y :=
  Truncated.HomotopyCategory.homMk e.toTruncated

/-- A map of two variables sends pairs of edges with equal classes to edges with equal
classes. -/
theorem homotopyHom_pair_eq {X Y Z : SSet.{u}} [Quasicategory X] [Quasicategory Y]
    [Quasicategory Z] (μ : X ⊗ Y ⟶ Z) {x x' : X _⦋0⦌} {y y' : Y _⦋0⦌}
    {a a' : SSet.Edge x x'} {b b' : SSet.Edge y y'} (ha : homotopyHom a = homotopyHom a')
    (hb : homotopyHom b = homotopyHom b')
    (e e' : SSet.Edge (μ.app _ (x, y)) (μ.app _ (x', y')))
    (he : e.edge = μ.app _ (a.edge, b.edge)) (he' : e'.edge = μ.app _ (a'.edge, b'.edge)) :
    homotopyHom e = homotopyHom e' := by
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff a (SSet.Edge.id x') a').2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans ha))
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff b (SSet.Edge.id y') b').2
    ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
      ((Category.comp_id _).trans hb))
  have r : SSet.Edge.CompStruct e (SSet.Edge.id (μ.app _ (x', y'))) e' := by
    refine SSet.Edge.CompStruct.mk (μ.app _ (s.simplex, t.simplex)) ?_ ?_ ?_
    · refine ((SSet.δ_naturality_apply μ 2 _).symm.trans ?_).trans he.symm
      exact congrArg (μ.app _) (Prod.ext s.d₂ t.d₂)
    · refine ((SSet.δ_naturality_apply μ 0 _).symm.trans ?_).trans
        (SSet.σ_naturality_apply μ 0 (x', y'))
      exact congrArg (μ.app _) (Prod.ext s.d₀ t.d₀)
    · refine ((SSet.δ_naturality_apply μ 1 _).symm.trans ?_).trans he'.symm
      exact congrArg (μ.app _) (Prod.ext s.d₁ t.d₁)
  refine Eq.trans ?_ (Truncated.HomotopyCategory.homMk_comp_homMk r.toTruncated)
  exact ((congrArg (_ ≫ ·) (Truncated.HomotopyCategory.homMk_id _)).trans
    (Category.comp_id _)).symm

namespace SpacesProduct

variable {X Y Z W : Kan.{u}}

/-- The edge of a map of Kan complexes. -/
def edgeOfHom (f : X ⟶ Y) :
    SSet.Edge (X := kanComplexNerve.{u}) (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf Y) :=
  SSet.Edge.mk ((ofNerve Kan.{u}).app (op ⦋1⦌) (ComposableArrows.mk₁ f))
    ((SSet.δ_naturality_apply (ofNerve Kan.{u}) 1 _).symm.trans
      (congrArg ((ofNerve Kan.{u}).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))
    ((SSet.δ_naturality_apply (ofNerve Kan.{u}) 0 _).symm.trans
      (congrArg ((ofNerve Kan.{u}).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)))

/-- Composites of maps give composites of their edges. -/
theorem homotopyHom_edgeOfHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    homotopyHom (edgeOfHom f) ≫ homotopyHom (edgeOfHom g) = homotopyHom (edgeOfHom (f ≫ g)) := by
  have r : SSet.Edge.CompStruct (edgeOfHom f) (edgeOfHom g) (edgeOfHom (f ≫ g)) := by
    refine SSet.Edge.CompStruct.mk
      ((ofNerve Kan.{u}).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) ?_ ?_ ?_
    · exact (SSet.δ_naturality_apply (ofNerve Kan.{u}) 2 _).symm.trans
        (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f g))
    · exact (SSet.δ_naturality_apply (ofNerve Kan.{u}) 0 _).symm.trans
        (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f g))
    · exact (SSet.δ_naturality_apply (ofNerve Kan.{u}) 1 _).symm.trans
        (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f g))
  exact Truncated.HomotopyCategory.homMk_comp_homMk r.toTruncated

/-- Every vertex of the infinity-category of spaces is that of a Kan complex. -/
theorem exists_vertexOf_eq (z : kanComplexNerve.{u} _⦋0⦌) :
    ∃ Z : Kan.{u}, CoherentNerve.vertexOf Z = z :=
  ⟨_, (KanNerveConstColimit.eq_vertexOf z).symm⟩

/-- Every edge of the infinity-category of spaces is that of a map of Kan complexes. -/
theorem exists_edgeOfHom_eq
    (e : SSet.Edge (X := kanComplexNerve.{u}) (CoherentNerve.vertexOf X)
      (CoherentNerve.vertexOf Y)) :
    ∃ f : X ⟶ Y, edgeOfHom f = e := by
  obtain ⟨e, h₀, h₁⟩ := e
  let S : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) Kan.{u} := e
  have hX : S.obj ⟨⟨0⟩⟩ = X :=
    congrArg (fun v : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} =>
      v.obj ⟨⟨0⟩⟩) h₀
  have hY : S.obj ⟨⟨1⟩⟩ = Y :=
    congrArg (fun v : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) Kan.{u} =>
      v.obj ⟨⟨0⟩⟩) h₁
  subst hX hY
  exact ⟨_, SSet.Edge.ext (eq_ofOrderFunctor_mk₁ S).symm⟩

/-- The product map on vertices. -/
theorem map_app_vertexOf (X Y : Kan.{u}) :
    map.{u}.app (op ⦋0⦌) (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y) =
      CoherentNerve.vertexOf (tensor X Y) :=
  KanNerveConstColimit.eq_vertexOf _

/-- The product of two maps. -/
def tensorMap (f : X ⟶ Z) (g : Y ⟶ W) : tensor X Y ⟶ tensor Z W :=
  ObjectProperty.homMk (f.hom ⊗ₘ g.hom)

/-- The edge of a product of two maps is the product of their edges. -/
theorem edgeOfHom_tensorMap (f : X ⟶ Z) (g : Y ⟶ W) :
    (edgeOfHom (tensorMap f g)).edge =
      map.{u}.app (op ⦋1⦌) ((edgeOfHom f).edge, (edgeOfHom g).edge) := by
  refine (eq_ofOrderFunctor_mk₁ (map.{u}.app (op ⦋1⦌)
    ((edgeOfHom f).edge, (edgeOfHom g).edge))).trans ?_ |>.symm
  rfl

/-- The projection to the first factor. -/
def projFst (X Y : Kan.{u}) : tensor X Y ⟶ X := ObjectProperty.homMk (fst _ _)

/-- The projection to the second factor. -/
def projSnd (X Y : Kan.{u}) : tensor X Y ⟶ Y := ObjectProperty.homMk (snd _ _)

/-- The product of two spaces is their product in the homotopy category, and the pairing of two
morphisms is the diagonal followed by their product. -/
theorem exists_isLimit_binaryFan (x y : kanComplexNerve.{u} _⦋0⦌) :
    ∃ (π₁ : homotopyObj (map.app _ (x, y)) ⟶ homotopyObj x)
      (π₂ : homotopyObj (map.app _ (x, y)) ⟶ homotopyObj y),
      Nonempty (IsLimit (BinaryFan.mk π₁ π₂)) ∧
      ∀ (w : kanComplexNerve.{u} _⦋0⦌) (a : SSet.Edge w x) (b : SSet.Edge w y)
        (d : SSet.Edge w (map.app _ (w, w)))
        (m : SSet.Edge (map.app _ (w, w)) (map.app _ (x, y))),
        d.edge = diagonal.app (op ⦋1⦌) (kanComplexNerve.{u}.σ 0 w, stdSimplex.objMk₁ 1) →
        m.edge = map.app _ (a.edge, b.edge) →
        homotopyHom d ≫ homotopyHom m ≫ π₁ = homotopyHom a ∧
          homotopyHom d ≫ homotopyHom m ≫ π₂ = homotopyHom b := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨X, rfl⟩ := exists_vertexOf_eq x
  obtain ⟨Y, rfl⟩ := exists_vertexOf_eq y
  rw [map_app_vertexOf]
  refine ⟨homotopyHom (edgeOfHom (projFst X Y)), homotopyHom (edgeOfHom (projSnd X Y)), ⟨?_⟩,
    fun w a b d m hd hm => ?_⟩
  · have key : ∀ {Z : ((truncation 2).obj kanComplexNerve.{u}).HomotopyCategory}
        (f : Z ⟶ homotopyObj (CoherentNerve.vertexOf X))
        (g : Z ⟶ homotopyObj (CoherentNerve.vertexOf Y)),
        ∃! l : Z ⟶ homotopyObj (CoherentNerve.vertexOf (tensor X Y)),
          l ≫ homotopyHom (edgeOfHom (projFst X Y)) = f ∧
            l ≫ homotopyHom (edgeOfHom (projSnd X Y)) = g := by
      intro Z f g
      obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
      obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
      obtain ⟨a, rfl⟩ := TwoCells.exists_homMk_eq f
      obtain ⟨b, rfl⟩ := TwoCells.exists_homMk_eq g
      obtain ⟨a, rfl⟩ := exists_edgeOfHom_eq a
      obtain ⟨b, rfl⟩ := exists_edgeOfHom_eq b
      refine ⟨homotopyHom (edgeOfHom (ObjectProperty.homMk (lift a.hom b.hom) : Z ⟶ tensor X Y)),
        ⟨?_, ?_⟩, fun l hl => ?_⟩
      · exact homotopyHom_edgeOfHom_comp _ _
      · exact homotopyHom_edgeOfHom_comp _ _
      · obtain ⟨l, rfl⟩ := TwoCells.exists_homMk_eq l
        obtain ⟨l, rfl⟩ := exists_edgeOfHom_eq l
        rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp] at hl
        have e : ∀ (p : Z ⟶ X) (q : Z ⟶ Y) (h : Z ⟶ tensor X Y), p = h ≫ projFst X Y →
            q = h ≫ projSnd X Y → diag Z ≫ tensorMap p q = h := by
          rintro p q h rfl rfl
          refine ObjectProperty.hom_ext _ ?_
          ext n z
          rfl
        change homotopyHom (edgeOfHom l) = _
        rw [← e (l ≫ projFst X Y) (l ≫ projSnd X Y) l rfl rfl,
          ← e a b (ObjectProperty.homMk (lift a.hom b.hom)) rfl rfl,
          ← homotopyHom_edgeOfHom_comp, ← homotopyHom_edgeOfHom_comp]
        refine congrArg (_ ≫ ·) ?_
        exact homotopyHom_pair_eq map.{u} hl.1 hl.2
          (SSet.Edge.mk (edgeOfHom _).edge
            ((edgeOfHom _).src_eq.trans (map_app_vertexOf Z Z).symm)
            ((edgeOfHom _).tgt_eq.trans (map_app_vertexOf X Y).symm))
          (SSet.Edge.mk (edgeOfHom _).edge
            ((edgeOfHom _).src_eq.trans (map_app_vertexOf Z Z).symm)
            ((edgeOfHom _).tgt_eq.trans (map_app_vertexOf X Y).symm))
          (edgeOfHom_tensorMap _ _) (edgeOfHom_tensorMap _ _)
    exact BinaryFan.IsLimit.mk _ (fun f g => (key f g).choose)
      (fun f g => (key f g).choose_spec.1.1) (fun f g => (key f g).choose_spec.1.2)
      fun f g l h₁ h₂ => (key f g).choose_spec.2 l ⟨h₁, h₂⟩
  · obtain ⟨W, rfl⟩ := exists_vertexOf_eq w
    obtain ⟨a, rfl⟩ := exists_edgeOfHom_eq a
    obtain ⟨b, rfl⟩ := exists_edgeOfHom_eq b
    obtain ⟨d, d₀, d₁⟩ := d
    obtain ⟨m, m₀, m₁⟩ := m
    subst hd hm
    revert d₁ m₀
    rw [map_app_vertexOf]
    intro d₁ m₀
    have hd : (diagonal.app (op ⦋1⦌) (kanComplexNerve.{u}.σ 0 (CoherentNerve.vertexOf W),
        stdSimplex.objMk₁ 1) : kanComplexNerve.{u} _⦋1⦌) = (edgeOfHom (diag W)).edge :=
      transformation_app_edge _ _ _
    have h₁ : homotopyHom (SSet.Edge.mk _ d₀ d₁) = homotopyHom (edgeOfHom (diag W)) :=
      congrArg homotopyHom (SSet.Edge.ext hd)
    have h₂ : homotopyHom (SSet.Edge.mk _ m₀ m₁) = homotopyHom (edgeOfHom (tensorMap a b)) :=
      congrArg homotopyHom (SSet.Edge.ext (edgeOfHom_tensorMap a b).symm)
    refine ⟨(congrArg₂ (fun p q => p ≫ q ≫ homotopyHom (edgeOfHom (projFst X Y))) h₁ h₂).trans ?_,
      (congrArg₂ (fun p q => p ≫ q ≫ homotopyHom (edgeOfHom (projSnd X Y))) h₁ h₂).trans ?_⟩
    · rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp]
      rfl
    · rw [homotopyHom_edgeOfHom_comp, homotopyHom_edgeOfHom_comp]
      rfl

/-- The point, as a Kan complex. -/
def pointKan : Kan.{u} :=
  ⟨Δ[0], by
    have : IsIso (terminal.from (Δ[0] : SSet.{u})) :=
      isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
    infer_instance⟩

/-- The map to the point. -/
def toPointKan (X : Kan.{u}) : X ⟶ pointKan :=
  ObjectProperty.homMk (stdSimplex.isTerminalObj₀.from X.obj)

/-- The point is a terminal object of the homotopy category of spaces. -/
theorem nonempty_isTerminal_point :
    Nonempty (IsTerminal (homotopyObj (CoherentNerve.vertexOf pointKan.{u}))) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  have key : ∀ Z : ((truncation 2).obj kanComplexNerve.{u}).HomotopyCategory,
      ∃! l : Z ⟶ homotopyObj (CoherentNerve.vertexOf pointKan.{u}), True := by
    intro Z
    obtain ⟨z, rfl⟩ := Truncated.HomotopyCategory.mk_surjective Z
    obtain ⟨Z, rfl⟩ := exists_vertexOf_eq z
    refine ⟨homotopyHom (edgeOfHom (toPointKan Z)), trivial, fun l _ => ?_⟩
    obtain ⟨l, rfl⟩ := TwoCells.exists_homMk_eq l
    obtain ⟨l, rfl⟩ := exists_edgeOfHom_eq l
    exact congrArg (fun f => homotopyHom (edgeOfHom f))
      (ObjectProperty.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _))
  exact ⟨IsTerminal.ofUniqueHom (fun Z => (key Z).choose)
    fun Z l => (key Z).choose_spec.2 l trivial⟩

/-- The maps to the point are natural for all simplices of the mapping objects. -/
theorem isNatural_toPointKan :
    IsNatural (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := constant pointKan.{u})
      toPointKan := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext p
  exact stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- The homotopy from the identity of spaces to the constant map at the point. -/
def toPointHomotopy : kanComplexNerve.{u} ⊗ Δ[1] ⟶ kanComplexNerve.{u} :=
  transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := constant pointKan.{u})
    toPointKan isNatural_toPointKan

/-- The homotopy to the point starts at the identity. -/
theorem ι₀_toPointHomotopy : ι₀ ≫ toPointHomotopy.{u} = 𝟙 _ :=
  Eq.trans (ι₀_comp_transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u})
    (F₁ := constant pointKan.{u}) toPointKan isNatural_toPointKan) CoherentNerve.mapOfEnriched_id

/-- The homotopy to the point ends at the constant map at the point. -/
theorem ι₁_toPointHomotopy :
    ι₁ ≫ toPointHomotopy.{u} = SSet.const (CoherentNerve.vertexOf pointKan.{u}) :=
  Eq.trans (ι₁_comp_transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u})
    (F₁ := constant pointKan.{u}) toPointKan isNatural_toPointKan) (mapOfEnriched_constant _)

/-- The diagonal starts at the identity. -/
theorem ι₀_diagonal : ι₀ ≫ diagonal.{u} = 𝟙 _ :=
  Eq.trans (ι₀_comp_transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := square)
    diag isNatural_diag) CoherentNerve.mapOfEnriched_id

/-- The diagonal ends at the square of the product map. -/
theorem ι₁_diagonal : ι₁ ≫ diagonal.{u} = lift (𝟙 _) (𝟙 _) ≫ map.{u} :=
  Eq.trans (ι₁_comp_transformation (F₀ := EnrichedFunctor.id SSet.{u} Kan.{u}) (F₁ := square)
    diag isNatural_diag) lift_id_id_comp_map.symm

end SpacesProduct

end InfinityCat

end
