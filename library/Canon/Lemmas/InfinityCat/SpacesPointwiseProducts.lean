import Canon.Lemmas.InfinityCat.MapEdges
import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Mathlib.CategoryTheory.Limits.Constructions.FiniteProductsOfBinaryProducts

/-!
# Products of functors to spaces

Finitely many functors to spaces have a product that is formed value by value: it maps to each
of them by transformations whose components are products in the homotopy category of spaces, and
every family of transformations out of another functor factors through it.

## Main results

* `InfinityCat.SpacesProduct.exists_projections`: the projections of the product map, as
  transformations of functors of two spaces that retract the diagonal.
* `InfinityCat.SpacesProduct.exists_pointwiseProduct`: the products.
-/

universe u

open CategoryTheory MonoidalCategory Simplicial SimplicialCategory Limits Opposite SSet
  CoherentNerve
open CartesianMonoidalCategory (fst snd lift)

noncomputable section

namespace InfinityCat

open MapEdge (cls component mapVertex)

namespace MapEdge

variable {K L D E : SSet.{u}} [Quasicategory E]

/-- Whether classes of transformations compose does not depend on the names of their ends. -/
theorem cls_comp_congr {f g j f' g' j' : K ⟶ E} {a b c a' b' c' : K ⊗ Δ[1] ⟶ E}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (ea : a = a') (eb : b = b') (ec : c = c')
    (a'₀ : ι₀ ≫ a' = f') (a'₁ : ι₁ ≫ a' = g') (b'₀ : ι₀ ≫ b' = g') (b'₁ : ι₁ ≫ b' = j')
    (c'₀ : ι₀ ≫ c' = f') (c'₁ : ι₁ ≫ c' = j') :
    cls a' a'₀ a'₁ ≫ cls b' b'₀ b'₁ = cls c' c'₀ c'₁ := by
  subst ea eb ec
  exact (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ((cls_comp_cls_iff _ _ _ _ _ _ _ _ _).1 h)

/-- Composable classes of transformations have composable classes of components. -/
theorem homotopyHom_component_of_cls_comp {f g j : K ⟶ E} {a b c : K ⊗ Δ[1] ⟶ E}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (k : K _⦋0⦌) :
    homotopyHom (component a a₀ a₁ k) ≫ homotopyHom (component b b₀ b₁ k) =
      homotopyHom (component c c₀ c₁ k) := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  obtain ⟨s⟩ := nonempty_compStruct_component (a₀ := a₀) (a₁ := a₁) (b₀ := b₀) (b₁ := b₁)
    (c₀ := c₀) (c₁ := c₁) h₂ h₀ h₁ k
  exact Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated

/-- The components of an invertible class are invertible. -/
theorem isIso_component_of_isIso_cls {f g : K ⟶ E} (a : K ⊗ Δ[1] ⟶ E) (a₀ : ι₀ ≫ a = f)
    (a₁ : ι₁ ≫ a = g) [IsIso (cls a a₀ a₁)] (k : K _⦋0⦌) :
    IsIso (homotopyHom (component a a₀ a₁ k)) := by
  obtain ⟨b, b₀, b₁, hb⟩ := exists_cls_eq (inv (cls a a₀ a₁))
  have h₁ := homotopyHom_component_of_cls_comp
    (show cls a a₀ a₁ ≫ cls b b₀ b₁ = cls (fst K Δ[1] ≫ f) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) by
      rw [hb, IsIso.hom_inv_id, cls_fst]) k
  have h₂ := homotopyHom_component_of_cls_comp
    (show cls b b₀ b₁ ≫ cls a a₀ a₁ = cls (fst K Δ[1] ≫ g) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) by
      rw [hb, IsIso.inv_hom_id, cls_fst]) k
  rw [component_fst] at h₁ h₂
  exact ⟨_, h₁.trans (Truncated.HomotopyCategory.homMk_id _),
    h₂.trans (Truncated.HomotopyCategory.homMk_id _)⟩

omit [Quasicategory E] in
/-- The component of a precomposed transformation is the component at the image. -/
theorem component_precomp_edge {f g : K ⟶ E} {f' g' : L ⟶ E} (a : K ⊗ Δ[1] ⟶ E)
    (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) (p : L ⟶ K) (p₀ : ι₀ ≫ p ▷ Δ[1] ≫ a = f')
    (p₁ : ι₁ ≫ p ▷ Δ[1] ≫ a = g') (k : L _⦋0⦌) :
    (component (p ▷ Δ[1] ≫ a) p₀ p₁ k).edge = (component a a₀ a₁ (p.app _ k)).edge := by
  refine congrArg SSet.yonedaEquiv ?_
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, const_comp]

/-- Precomposition preserves composites of classes. -/
theorem cls_precomp_comp {f g j : K ⟶ E} {f' g' j' : L ⟶ E} {a b c : K ⊗ Δ[1] ⟶ E}
    {a₀ : ι₀ ≫ a = f} {a₁ : ι₁ ≫ a = g} {b₀ : ι₀ ≫ b = g} {b₁ : ι₁ ≫ b = j}
    {c₀ : ι₀ ≫ c = f} {c₁ : ι₁ ≫ c = j}
    (h : cls a a₀ a₁ ≫ cls b b₀ b₁ = cls c c₀ c₁) (p : L ⟶ K)
    (p₀ : ι₀ ≫ p ▷ Δ[1] ≫ a = f') (p₁ : ι₁ ≫ p ▷ Δ[1] ≫ a = g')
    (q₀ : ι₀ ≫ p ▷ Δ[1] ≫ b = g') (q₁ : ι₁ ≫ p ▷ Δ[1] ≫ b = j')
    (r₀ : ι₀ ≫ p ▷ Δ[1] ≫ c = f') (r₁ : ι₁ ≫ p ▷ Δ[1] ≫ c = j') :
    cls (p ▷ Δ[1] ≫ a) p₀ p₁ ≫ cls (p ▷ Δ[1] ≫ b) q₀ q₁ = cls (p ▷ Δ[1] ≫ c) r₀ r₁ := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := (cls_comp_cls_iff a b c a₀ a₁ b₀ b₁ c₀ c₁).1 h
  refine (cls_comp_cls_iff _ _ _ _ _ _ _ _ _).2 ⟨p ▷ Δ[2] ≫ σ, ?_, ?_, ?_⟩
  · rw [whisker_exchange_assoc, h₂]
  · rw [whisker_exchange_assoc, h₀]
  · rw [whisker_exchange_assoc, h₁]

/-- Transformations of maps and of the maps they are composed with commute. -/
theorem cls_interchange {F G : D ⟶ E} (τ : D ⊗ Δ[1] ⟶ E) (τ₀ : ι₀ ≫ τ = F) (τ₁ : ι₁ ≫ τ = G)
    {f g : K ⟶ D} (a : K ⊗ Δ[1] ⟶ D) (a₀ : ι₀ ≫ a = f) (a₁ : ι₁ ≫ a = g) :
    cls (a ≫ F) (show ι₀ ≫ a ≫ F = f ≫ F by rw [reassoc_of% a₀])
        (show ι₁ ≫ a ≫ F = g ≫ F by rw [reassoc_of% a₁]) ≫
      cls (g ▷ Δ[1] ≫ τ) (show ι₀ ≫ g ▷ Δ[1] ≫ τ = g ≫ F by rw [ι₀_comp_assoc, τ₀])
        (show ι₁ ≫ g ▷ Δ[1] ≫ τ = g ≫ G by rw [ι₁_comp_assoc, τ₁]) =
      cls (f ▷ Δ[1] ≫ τ) (show ι₀ ≫ f ▷ Δ[1] ≫ τ = f ≫ F by rw [ι₀_comp_assoc, τ₀])
        (show ι₁ ≫ f ▷ Δ[1] ≫ τ = f ≫ G by rw [ι₁_comp_assoc, τ₁]) ≫
      cls (a ≫ G) (show ι₀ ≫ a ≫ G = f ≫ G by rw [reassoc_of% a₀])
        (show ι₁ ≫ a ≫ G = g ≫ G by rw [reassoc_of% a₁]) := by
  refine cls_square (a ▷ Δ[1] ≫ τ) _ _ _ _ _ _ _ _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [ι₀_comp_assoc, τ₀]
  · rw [← comp_whiskerRight_assoc, a₁]
  · rw [← comp_whiskerRight_assoc, a₀]
  · rw [ι₁_comp_assoc, τ₁]

end MapEdge

namespace SpacesProduct

/-- Composable maps of Kan complexes give composable classes of edges, whatever names their
endpoints have. -/
theorem homotopyHom_comp_of_edgeOfHom {X Y Z : Kan.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {x y z : kanComplexNerve.{u} _⦋0⦌} (a : SSet.Edge x y) (b : SSet.Edge y z)
    (c : SSet.Edge x z) (ha : a.edge = (edgeOfHom f).edge) (hb : b.edge = (edgeOfHom g).edge)
    (hc : c.edge = (edgeOfHom h).edge) :
    homotopyHom a ≫ homotopyHom b = homotopyHom c := by
  subst e
  have r : SSet.Edge.CompStruct a b c := by
    refine SSet.Edge.CompStruct.mk
      ((ofNerve Kan.{u}).app (op ⦋2⦌) (ComposableArrows.mk₂ f g)) ?_ ?_ ?_
    · exact ((SSet.δ_naturality_apply (ofNerve Kan.{u}) 2 _).symm.trans
        (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.δ₂_mk₂_eq f g))).trans ha.symm
    · exact ((SSet.δ_naturality_apply (ofNerve Kan.{u}) 0 _).symm.trans
        (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.δ₀_mk₂_eq f g))).trans hb.symm
    · exact ((SSet.δ_naturality_apply (ofNerve Kan.{u}) 1 _).symm.trans
        (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.δ₁_mk₂_eq f g))).trans hc.symm
  exact Truncated.HomotopyCategory.homMk_comp_homMk r.toTruncated

/-- The edge of an identity is degenerate. -/
theorem edgeOfHom_id (X : Kan.{u}) :
    (edgeOfHom (𝟙 X)).edge = kanComplexNerve.{u}.σ 0 (CoherentNerve.vertexOf X) :=
  (congrArg ((ofNerve Kan.{u}).app (op ⦋1⦌)) (nerve.σ₀_mk₀_eq (C := Kan.{u}) X).symm).trans
    (SSet.σ_naturality_apply (ofNerve Kan.{u}) 0 _)

/-- An edge that is the edge of an identity gives the identity. -/
theorem homotopyHom_eq_id_of_edgeOfHom {X : Kan.{u}}
    (a : SSet.Edge (X := kanComplexNerve.{u}) (CoherentNerve.vertexOf X)
      (CoherentNerve.vertexOf X)) (ha : a.edge = (edgeOfHom (𝟙 X)).edge) :
    homotopyHom a = 𝟙 _ :=
  (congrArg homotopyHom (SSet.Edge.ext (ha.trans (edgeOfHom_id X)) :
    a = SSet.Edge.id (CoherentNerve.vertexOf X))).trans (Truncated.HomotopyCategory.homMk_id _)

/-- The diagonal at a space is the edge of the diagonal map. -/
theorem diagonal_app_edge (X : Kan.{u}) :
    (diagonal.app (op ⦋1⦌) (kanComplexNerve.{u}.σ 0 (CoherentNerve.vertexOf X),
      stdSimplex.objMk₁ 1) : kanComplexNerve.{u} _⦋1⦌) = (edgeOfHom (diag X)).edge :=
  transformation_app_edge _ _ _

/-- Two edges given by the projections of a product exhibit it as the product in the homotopy
category. -/
theorem nonempty_isLimit_binaryFan_of_proj {X Y : Kan.{u}} {x y : kanComplexNerve.{u} _⦋0⦌}
    (hx : CoherentNerve.vertexOf X = x) (hy : CoherentNerve.vertexOf Y = y)
    (e₁ : SSet.Edge (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) x)
    (e₂ : SSet.Edge (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) y)
    (h₁ : e₁.edge = (edgeOfHom (projFst X Y)).edge)
    (h₂ : e₂.edge = (edgeOfHom (projSnd X Y)).edge) :
    Nonempty (IsLimit (BinaryFan.mk (homotopyHom e₁) (homotopyHom e₂))) := by
  subst hx hy
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨π₁, π₂, ⟨hlim⟩, hpair⟩ :=
    exists_isLimit_binaryFan (CoherentNerve.vertexOf X) (CoherentNerve.vertexOf Y)
  let W := tensor X Y
  let w := map.{u}.app (op ⦋0⦌) (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)
  have hw : w = CoherentNerve.vertexOf W := map_app_vertexOf X Y
  have hww : map.{u}.app (op ⦋0⦌) (w, w) = CoherentNerve.vertexOf (tensor W W) := by
    rw [hw, map_app_vertexOf]
  let d : SSet.Edge w (map.app _ (w, w)) := SSet.Edge.mk (edgeOfHom (diag W)).edge
    ((edgeOfHom _).src_eq.trans hw.symm) ((edgeOfHom _).tgt_eq.trans hww.symm)
  let m : SSet.Edge (map.app _ (w, w))
      (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) :=
    SSet.Edge.mk (edgeOfHom (tensorMap (projFst X Y) (projSnd X Y))).edge
      ((edgeOfHom _).src_eq.trans hww.symm) ((edgeOfHom _).tgt_eq.trans hw.symm)
  have hd : d.edge = diagonal.app (op ⦋1⦌) (kanComplexNerve.{u}.σ 0 w, stdSimplex.objMk₁ 1) :=
    (diagonal_app_edge W).symm.trans (congrArg (fun v => diagonal.app (op ⦋1⦌)
      (kanComplexNerve.{u}.σ 0 v, stdSimplex.objMk₁ 1)) hw.symm)
  have hm : m.edge = map.app _ (e₁.edge, e₂.edge) :=
    (edgeOfHom_tensorMap _ _).trans (congrArg (map.app _) (Prod.ext h₁.symm h₂.symm))
  have hid : homotopyHom d ≫ homotopyHom m = 𝟙 (homotopyObj w) := by
    let one : SSet.Edge w w := SSet.Edge.mk (edgeOfHom (𝟙 W)).edge
      ((edgeOfHom _).src_eq.trans hw.symm) ((edgeOfHom _).tgt_eq.trans hw.symm)
    refine (homotopyHom_comp_of_edgeOfHom
      (show diag W ≫ tensorMap (projFst X Y) (projSnd X Y) = 𝟙 W from rfl) d m one rfl rfl
      rfl).trans ?_
    have h : one = SSet.Edge.id w := SSet.Edge.ext ((edgeOfHom_id W).trans
      (congrArg (kanComplexNerve.{u}.σ 0) hw.symm))
    rw [h]
    exact Truncated.HomotopyCategory.homMk_id _
  obtain ⟨q₁, q₂⟩ := hpair w e₁ e₂ d m hd hm
  rw [← Category.assoc, hid, Category.id_comp] at q₁ q₂
  exact ⟨q₁ ▸ q₂ ▸ hlim⟩

/-- The natural family of the projections away from the point on the right. -/
theorem isNatural_projFst_point :
    IsNatural (F₀ := tensorRight pointKan.{u}) (F₁ := EnrichedFunctor.id SSet.{u} Kan.{u})
      fun X => projFst X pointKan := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext p
  rfl

/-- The natural family of the projections away from the point on the left. -/
theorem isNatural_projSnd_point :
    IsNatural (F₀ := tensorLeft pointKan.{u}) (F₁ := EnrichedFunctor.id SSet.{u} Kan.{u})
      fun X => projSnd pointKan X := by
  intro X Y d x
  refine Functor.functorHom_ext fun e f => ?_
  ext p
  rfl

/-- The component at a space of the transformation of a natural family is the edge of its
member. -/
theorem component_transformation_edge {F₀ F₁ : EnrichedFunctor SSet.{u} Kan.{u} Kan.{u}}
    (η : ∀ X : Kan.{u}, F₀.obj X ⟶ F₁.obj X) (hη : IsNatural η)
    {f g : kanComplexNerve.{u} ⟶ kanComplexNerve.{u}}
    (h₀ : ι₀ ≫ transformation η hη = f) (h₁ : ι₁ ≫ transformation η hη = g) (X : Kan.{u}) :
    (component (transformation η hη) h₀ h₁ (CoherentNerve.vertexOf X)).edge =
      (edgeOfHom (η X)).edge := by
  refine ((TwoCells.component_eq_app (transformation η hη) _).trans
    (congrArg ((transformation η hη).app (op ⦋1⦌))
      (Prod.ext ?_ (SSet.stdSimplex.ext _ _ fun i => by fin_cases i <;> rfl)))).trans
        (transformation_app_edge η hη (CoherentNerve.vertexOf X))
  exact congrArg (fun f => kanComplexNerve.{u}.map (Quiver.Hom.op f) _)
    (SimplexCategory.isTerminalZero.hom_ext _ _)

/-- A transformation from the product map to a projection that retracts the diagonal up to
invertible transformations can be corrected to retract it. -/
theorem exists_retraction {P : (kanComplexNerve.{u} ⊗ kanComplexNerve.{u}) ⟶ kanComplexNerve.{u}}
    (hP : lift (𝟙 _) (𝟙 _) ≫ P = 𝟙 _)
    (π : (kanComplexNerve.{u} ⊗ kanComplexNerve.{u}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
    (π₀ : ι₀ ≫ π = map) (π₁ : ι₁ ≫ π = P)
    (d₀ : ι₀ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π = lift (𝟙 _) (𝟙 _) ≫ map)
    (d₁ : ι₁ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π = 𝟙 _)
    (hdiag : ∀ x, IsIso (homotopyHom (component diagonal ι₀_diagonal ι₁_diagonal x) ≫
      homotopyHom (component (lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π) d₀ d₁ x))) :
    ∃ (π' : (kanComplexNerve.{u} ⊗ kanComplexNerve.{u}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
      (π'₀ : ι₀ ≫ π' = map) (π'₁ : ι₁ ≫ π' = P)
      (d'₀ : ι₀ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π' = lift (𝟙 _) (𝟙 _) ≫ map)
      (d'₁ : ι₁ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π' = 𝟙 _),
      (∀ q, ∃ e : homotopyObj (P.app (op ⦋0⦌) q) ⟶ homotopyObj (P.app (op ⦋0⦌) q), IsIso e ∧
        homotopyHom (component π π₀ π₁ q) ≫ e = homotopyHom (component π' π'₀ π'₁ q)) ∧
      cls diagonal ι₀_diagonal ι₁_diagonal ≫ cls (lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π') d'₀ d'₁ =
        𝟙 _ := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨c, c₀, c₁, hc⟩ := MapEdge.exists_cls_eq
    (cls diagonal ι₀_diagonal ι₁_diagonal ≫ cls _ d₀ d₁)
  have : IsIso (cls c c₀ c₁) := by
    refine MapEdge.isIso_cls c c₀ c₁
      ((MapEdge.isInvertibleTransformation_iff c c₀ c₁).2 fun x => ?_)
    change IsIso (homotopyHom (component c c₀ c₁ x))
    rw [← MapEdge.homotopyHom_component_of_cls_comp hc.symm x]
    exact hdiag x
  obtain ⟨b, b₀, b₁, hb⟩ := MapEdge.exists_cls_eq (inv (cls c c₀ c₁))
  have : IsIso (cls b b₀ b₁) := by rw [hb]; infer_instance
  have q₀ : ι₀ ≫ P ▷ Δ[1] ≫ b = P := by rw [ι₀_comp_assoc, b₀, Category.comp_id]
  have q₁ : ι₁ ≫ P ▷ Δ[1] ≫ b = P := by rw [ι₁_comp_assoc, b₁, Category.comp_id]
  obtain ⟨π', π'₀, π'₁, hπ'⟩ := MapEdge.exists_cls_eq (cls π π₀ π₁ ≫ cls (P ▷ Δ[1] ≫ b) q₀ q₁)
  have d'₀ : ι₀ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π' = lift (𝟙 _) (𝟙 _) ≫ map := by
    rw [ι₀_comp_assoc, π'₀]
  have d'₁ : ι₁ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π' = 𝟙 _ := by rw [ι₁_comp_assoc, π'₁, hP]
  refine ⟨π', π'₀, π'₁, d'₀, d'₁, fun q => ⟨_, ?_,
    MapEdge.homotopyHom_component_of_cls_comp hπ'.symm q⟩, ?_⟩
  · have := MapEdge.isIso_component_of_isIso_cls b b₀ b₁ (P.app _ q)
    have e := MapEdge.component_precomp_edge b b₀ b₁ P q₀ q₁ q
    rwa [show component (P ▷ Δ[1] ≫ b) q₀ q₁ q = component b b₀ b₁ (P.app _ q) from
      SSet.Edge.ext e]
  · have hb' : lift (𝟙 kanComplexNerve.{u}) (𝟙 _) ▷ Δ[1] ≫ P ▷ Δ[1] ≫ b = b := by
      rw [← comp_whiskerRight_assoc, hP, id_whiskerRight, Category.id_comp]
    have h₁ := MapEdge.cls_precomp_comp hπ'.symm (lift (𝟙 _) (𝟙 _)) d₀ d₁
      (by rw [ι₀_comp_assoc, q₀, hP]) (by rw [ι₁_comp_assoc, q₁, hP]) d'₀ d'₁
    have h₂ := MapEdge.cls_comp_congr h₁ rfl hb' rfl d₀ d₁ b₀ b₁ d'₀ d'₁
    rw [← h₂, ← Category.assoc, ← hc, hb, IsIso.hom_inv_id]

/-- **The projections of the product map.** They are transformations from the product of two
spaces to the first and to the second, whose components are products in the homotopy category
and which retract the diagonal. -/
theorem exists_projections :
    ∃ (π : (kanComplexNerve.{u} ⊗ kanComplexNerve.{u}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
      (π₀ : ι₀ ≫ π = map) (π₁ : ι₁ ≫ π = fst _ _)
      (ρ : (kanComplexNerve.{u} ⊗ kanComplexNerve.{u}) ⊗ Δ[1] ⟶ kanComplexNerve.{u})
      (ρ₀ : ι₀ ≫ ρ = map) (ρ₁ : ι₁ ≫ ρ = snd _ _),
      (∀ q, Nonempty (IsLimit (BinaryFan.mk (homotopyHom (component π π₀ π₁ q))
        (homotopyHom (component ρ ρ₀ ρ₁ q))))) ∧
      (∀ d₀ d₁, cls diagonal ι₀_diagonal ι₁_diagonal ≫
        cls (g := 𝟙 _) (lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π) d₀ d₁ = 𝟙 _) ∧
      ∀ d₀ d₁, cls diagonal ι₀_diagonal ι₁_diagonal ≫
        cls (g := 𝟙 _) (lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ ρ) d₀ d₁ = 𝟙 _ := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  let S := kanComplexNerve.{u}
  let P : S _⦋0⦌ := CoherentNerve.vertexOf pointKan.{u}
  -- the two steps towards the first projection
  let t₁ := transformation (F₀ := tensorRight pointKan.{u})
    (F₁ := EnrichedFunctor.id SSet.{u} Kan.{u}) (fun X => projFst X pointKan) isNatural_projFst_point
  have t₁₀ : ι₀ ≫ t₁ = lift (𝟙 _) (SSet.const P) ≫ map :=
    (ι₀_comp_transformation _ _).trans (lift_id_const_comp_map P).symm
  have t₁₁ : ι₁ ≫ t₁ = 𝟙 S :=
    (ι₁_comp_transformation _ _).trans CoherentNerve.mapOfEnriched_id
  let a₁ : (S ⊗ S) ⊗ Δ[1] ⟶ S :=
    lift (fst _ _ ≫ fst _ _) (snd S S ▷ Δ[1] ≫ toPointHomotopy) ≫ map
  have a₁₀ : ι₀ ≫ a₁ = map := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_fst_assoc, ι₀_comp_assoc,
      ι₀_toPointHomotopy, Category.comp_id, CartesianMonoidalCategory.lift_fst_snd,
      Category.id_comp]
  have a₁₁ : ι₁ ≫ a₁ = fst S S ≫ lift (𝟙 _) (SSet.const P) ≫ map := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_fst_assoc, ι₁_comp_assoc,
      ι₁_toPointHomotopy, comp_const, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, comp_const]
  -- the two steps towards the second projection
  let t₂ := transformation (F₀ := tensorLeft pointKan.{u})
    (F₁ := EnrichedFunctor.id SSet.{u} Kan.{u}) (fun X => projSnd pointKan X) isNatural_projSnd_point
  have t₂₀ : ι₀ ≫ t₂ = lift (SSet.const P) (𝟙 _) ≫ map :=
    (ι₀_comp_transformation _ _).trans (lift_const_id_comp_map P).symm
  have t₂₁ : ι₁ ≫ t₂ = 𝟙 S :=
    (ι₁_comp_transformation _ _).trans CoherentNerve.mapOfEnriched_id
  let a₂ : (S ⊗ S) ⊗ Δ[1] ⟶ S :=
    lift (fst S S ▷ Δ[1] ≫ toPointHomotopy) (fst _ _ ≫ snd _ _) ≫ map
  have a₂₀ : ι₀ ≫ a₂ = map := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₀_fst_assoc, ι₀_comp_assoc,
      ι₀_toPointHomotopy, Category.comp_id, CartesianMonoidalCategory.lift_fst_snd,
      Category.id_comp]
  have a₂₁ : ι₁ ≫ a₂ = snd S S ≫ lift (SSet.const P) (𝟙 _) ≫ map := by
    rw [← Category.assoc, CartesianMonoidalCategory.comp_lift, ι₁_fst_assoc, ι₁_comp_assoc,
      ι₁_toPointHomotopy, comp_const, ← Category.assoc, CartesianMonoidalCategory.comp_lift,
      Category.comp_id, comp_const]
  obtain ⟨π, π₀, π₁, hπ⟩ := MapEdge.exists_cls_eq (f := map) (g := fst S S)
    (cls a₁ a₁₀ a₁₁ ≫ cls (fst S S ▷ Δ[1] ≫ t₁)
      (by rw [ι₀_comp_assoc, t₁₀]) (by rw [ι₁_comp_assoc, t₁₁, Category.comp_id]))
  obtain ⟨ρ, ρ₀, ρ₁, hρ⟩ := MapEdge.exists_cls_eq (f := map) (g := snd S S)
    (cls a₂ a₂₀ a₂₁ ≫ cls (snd S S ▷ Δ[1] ≫ t₂)
      (by rw [ι₀_comp_assoc, t₂₀]) (by rw [ι₁_comp_assoc, t₂₁, Category.comp_id]))
  have hπc : ∀ (X Y : Kan.{u}) (e : SSet.Edge (map.app _
      (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) (CoherentNerve.vertexOf X)),
      e.edge = (edgeOfHom (projFst X Y)).edge →
      homotopyHom (component π π₀ π₁ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) =
        homotopyHom e := fun X Y e he => by
    refine (MapEdge.homotopyHom_component_of_cls_comp hπ.symm _).symm.trans
      (homotopyHom_comp_of_edgeOfHom
        (show tensorMap (𝟙 X) (toPointKan Y) ≫ projFst X pointKan = projFst X Y from rfl)
        _ _ _ ?_ ?_ he)
    · rw [edgeOfHom_tensorMap, edgeOfHom_id]
      exact congrArg (map.app _) (Prod.ext
        (component_fst_comp (fst S S) (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y))
        ((MapEdge.component_precomp_edge toPointHomotopy ι₀_toPointHomotopy ι₁_toPointHomotopy
          (snd S S) rfl rfl _).trans (component_transformation_edge _ _ _ _ Y)))
    · exact (MapEdge.component_precomp_edge t₁ t₁₀ t₁₁ (fst S S) _ _ _).trans
        (component_transformation_edge _ _ _ _ X)
  have hρc : ∀ (X Y : Kan.{u}) (e : SSet.Edge (map.app _
      (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) (CoherentNerve.vertexOf Y)),
      e.edge = (edgeOfHom (projSnd X Y)).edge →
      homotopyHom (component ρ ρ₀ ρ₁ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)) =
        homotopyHom e := fun X Y e he => by
    refine (MapEdge.homotopyHom_component_of_cls_comp hρ.symm _).symm.trans
      (homotopyHom_comp_of_edgeOfHom
        (show tensorMap (toPointKan X) (𝟙 Y) ≫ projSnd pointKan Y = projSnd X Y from rfl)
        _ _ _ ?_ ?_ he)
    · rw [edgeOfHom_tensorMap, edgeOfHom_id]
      exact congrArg (map.app _) (Prod.ext
        ((MapEdge.component_precomp_edge toPointHomotopy ι₀_toPointHomotopy ι₁_toPointHomotopy
          (fst S S) rfl rfl _).trans (component_transformation_edge _ _ _ _ X))
        (component_fst_comp (snd S S) (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)))
    · exact (MapEdge.component_precomp_edge t₂ t₂₀ t₂₁ (snd S S) _ _ _).trans
        (component_transformation_edge _ _ _ _ Y)
  have hretr : ∀ (Q : S ⊗ S ⟶ S) (τ : (S ⊗ S) ⊗ Δ[1] ⟶ S) (τ₀ : ι₀ ≫ τ = map)
      (τ₁ : ι₁ ≫ τ = Q) (d₀ : ι₀ ≫ lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ τ = lift (𝟙 S) (𝟙 S) ≫ map)
      (d₁ : ι₁ ≫ lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ τ = 𝟙 S) (X : Kan.{u})
      (pr : tensor X X ⟶ X), diag X ≫ pr = 𝟙 X →
      (∀ e : SSet.Edge (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf X))
          (Q.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf X)),
        e.edge = (edgeOfHom pr).edge → homotopyHom (component τ τ₀ τ₁
          (CoherentNerve.vertexOf X, CoherentNerve.vertexOf X)) = homotopyHom e) →
      Q.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf X) = CoherentNerve.vertexOf X →
      IsIso (homotopyHom (component diagonal ι₀_diagonal ι₁_diagonal (CoherentNerve.vertexOf X)) ≫
        homotopyHom (component (lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ τ) d₀ d₁
          (CoherentNerve.vertexOf X))) := by
    intro Q τ τ₀ τ₁ d₀ d₁ X pr hpr hc hQ
    let e : SSet.Edge (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf X))
        (Q.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf X)) :=
      SSet.Edge.mk (edgeOfHom pr).edge ((edgeOfHom _).src_eq.trans (map_app_vertexOf X X).symm)
        ((edgeOfHom _).tgt_eq.trans hQ.symm)
    have key : ∀ {x y y' : S _⦋0⦌} (hy : y = y') (a b : SSet.Edge x y)
        (_ : homotopyHom a = homotopyHom b) (a' : SSet.Edge x y'), a'.edge = a.edge →
          ∃ b' : SSet.Edge x y', b'.edge = b.edge ∧ homotopyHom a' = homotopyHom b' := by
      rintro x y _ rfl a b h a' ha
      exact ⟨b, rfl, (congrArg homotopyHom (SSet.Edge.ext ha)).trans h⟩
    obtain ⟨e', he', h'⟩ := key hQ _ e (hc e rfl)
      (component (lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ τ) d₀ d₁ (CoherentNerve.vertexOf X))
      (MapEdge.component_precomp_edge τ τ₀ τ₁ _ d₀ d₁ _)
    refine cast (congrArg (fun z => IsIso (homotopyHom
      (component diagonal ι₀_diagonal ι₁_diagonal (CoherentNerve.vertexOf X)) ≫ z)) h'.symm) ?_
    have h := homotopyHom_comp_of_edgeOfHom hpr
      (component diagonal ι₀_diagonal ι₁_diagonal (CoherentNerve.vertexOf X)) e'
      (edgeOfHom (𝟙 X)) (component_transformation_edge _ _ _ _ X) he' rfl
    exact cast (congrArg IsIso (h.trans (homotopyHom_eq_id_of_edgeOfHom _ rfl)).symm)
      ⟨⟨𝟙 _, Category.comp_id _, Category.comp_id _⟩⟩
  have dπ₀ : ι₀ ≫ lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ π = lift (𝟙 S) (𝟙 S) ≫ map := by
    rw [ι₀_comp_assoc, π₀]
  have dπ₁ : ι₁ ≫ lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ π = 𝟙 S := by
    rw [ι₁_comp_assoc, π₁, CartesianMonoidalCategory.lift_fst]
  have dρ₀ : ι₀ ≫ lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ ρ = lift (𝟙 S) (𝟙 S) ≫ map := by
    rw [ι₀_comp_assoc, ρ₀]
  have dρ₁ : ι₁ ≫ lift (𝟙 S) (𝟙 S) ▷ Δ[1] ≫ ρ = 𝟙 S := by
    rw [ι₁_comp_assoc, ρ₁, CartesianMonoidalCategory.lift_snd]
  obtain ⟨π', π'₀, π'₁, _, _, hπ', rπ⟩ := exists_retraction (CartesianMonoidalCategory.lift_fst _ _)
    π π₀ π₁ dπ₀ dπ₁ fun x => by
      obtain ⟨X, rfl⟩ := exists_vertexOf_eq x
      exact hretr _ π π₀ π₁ dπ₀ dπ₁ X (projFst X X) rfl (hπc X X) rfl
  obtain ⟨ρ', ρ'₀, ρ'₁, _, _, hρ', rρ⟩ := exists_retraction (CartesianMonoidalCategory.lift_snd _ _)
    ρ ρ₀ ρ₁ dρ₀ dρ₁ fun x => by
      obtain ⟨X, rfl⟩ := exists_vertexOf_eq x
      exact hretr _ ρ ρ₀ ρ₁ dρ₀ dρ₁ X (projSnd X X) rfl (hρc X X) rfl
  refine ⟨π', π'₀, π'₁, ρ', ρ'₀, ρ'₁, fun q => ?_, fun _ _ => rπ, fun _ _ => rρ⟩
  obtain ⟨x, y⟩ := q
  obtain ⟨X, rfl⟩ := exists_vertexOf_eq x
  obtain ⟨Y, rfl⟩ := exists_vertexOf_eq y
  let e₁ : SSet.Edge (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y))
      (CoherentNerve.vertexOf X) :=
    SSet.Edge.mk (edgeOfHom (projFst X Y)).edge
      ((edgeOfHom _).src_eq.trans (map_app_vertexOf X Y).symm) (edgeOfHom _).tgt_eq
  let e₂ : SSet.Edge (map.app _ (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y))
      (CoherentNerve.vertexOf Y) :=
    SSet.Edge.mk (edgeOfHom (projSnd X Y)).edge
      ((edgeOfHom _).src_eq.trans (map_app_vertexOf X Y).symm) (edgeOfHom _).tgt_eq
  obtain ⟨L⟩ := nonempty_isLimit_binaryFan_of_proj rfl rfl e₁ e₂ rfl rfl
  obtain ⟨u₁, hu₁, k₁⟩ := hπ' (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)
  obtain ⟨u₂, hu₂, k₂⟩ := hρ' (CoherentNerve.vertexOf X, CoherentNerve.vertexOf Y)
  rw [hπc X Y e₁ rfl] at k₁
  rw [hρc X Y e₂ rfl] at k₂
  rw [← k₁, ← k₂]
  exact ⟨IsLimit.equivOfNatIsoOfIso
    (mapPairIso (@asIso _ _ _ _ u₁ hu₁) (@asIso _ _ _ _ u₂ hu₂))
    (BinaryFan.mk (homotopyHom e₁) (homotopyHom e₂))
    (BinaryFan.mk (homotopyHom e₁ ≫ u₁) (homotopyHom e₂ ≫ u₂))
    (BinaryFan.ext (Iso.refl _) (Category.id_comp _).symm (Category.id_comp _).symm) L⟩

variable {T : SSet.{u + 1}}

/-- The component of a pairing projects to the component of its member. -/
theorem cls_pairing_comp {F : kanComplexNerve.{u} ⊗ kanComplexNerve.{u} ⟶ kanComplexNerve.{u}}
    {π : (kanComplexNerve.{u} ⊗ kanComplexNerve.{u}) ⊗ Δ[1] ⟶ kanComplexNerve.{u}}
    (π₀ : ι₀ ≫ π = map) (π₁ : ι₁ ≫ π = F)
    (r : ∀ d₀ d₁, cls diagonal ι₀_diagonal ι₁_diagonal ≫
      cls (g := 𝟙 _) (lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π) d₀ d₁ = 𝟙 _)
    (hF : lift (𝟙 _) (𝟙 _) ≫ F = 𝟙 _)
    {f g : T ⟶ kanComplexNerve.{u}} {p : T ⟶ kanComplexNerve.{u} ⊗ kanComplexNerve.{u}}
    (hp : p ≫ F = g) (a : T ⊗ Δ[1] ⟶ kanComplexNerve.{u} ⊗ kanComplexNerve.{u})
    (a₀ : ι₀ ≫ a = f ≫ lift (𝟙 _) (𝟙 _)) (a₁ : ι₁ ≫ a = p)
    (α : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (α₀ : ι₀ ≫ α = f) (α₁ : ι₁ ≫ α = g)
    (haα : a ≫ F = α) :
    have := CoherentNerve.quasicategory_simplicialNerve (C := Kan.{u})
    cls (f ▷ Δ[1] ≫ diagonal) (show ι₀ ≫ f ▷ Δ[1] ≫ diagonal = f by
        rw [ι₀_comp_assoc, ι₀_diagonal, Category.comp_id])
      (show ι₁ ≫ f ▷ Δ[1] ≫ diagonal = (f ≫ lift (𝟙 _) (𝟙 _)) ≫ map by
        rw [ι₁_comp_assoc, ι₁_diagonal, Category.assoc]) ≫
      cls (a ≫ map) (show ι₀ ≫ a ≫ map = _ by rw [reassoc_of% a₀]; rfl)
        (show ι₁ ≫ a ≫ map = p ≫ map by rw [reassoc_of% a₁]) ≫
      cls (p ▷ Δ[1] ≫ π) (show ι₀ ≫ p ▷ Δ[1] ≫ π = p ≫ map by rw [ι₀_comp_assoc, π₀])
        (show ι₁ ≫ p ▷ Δ[1] ≫ π = g by rw [ι₁_comp_assoc, π₁, hp]) = cls α α₀ α₁ := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  subst hp
  rw [MapEdge.cls_interchange π π₀ π₁ a a₀ a₁, ← Category.assoc]
  have hδ : ∀ (h : kanComplexNerve.{u} ⊗ Δ[1] ⟶ kanComplexNerve.{u}), h = fst _ _ ≫ 𝟙 _ →
      f ▷ Δ[1] ≫ h = fst T Δ[1] ≫ f := fun h e => by
    rw [e, Category.comp_id, CartesianMonoidalCategory.whiskerRight_fst]
  have d₀ : ι₀ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π = lift (𝟙 _) (𝟙 _) ≫ map := by
    rw [ι₀_comp_assoc, π₀]
  have d₁ : ι₁ ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π = 𝟙 kanComplexNerve.{u} := by
    rw [ι₁_comp_assoc, π₁, hF]
  have h₁ := MapEdge.cls_precomp_comp
    (show cls diagonal ι₀_diagonal ι₁_diagonal ≫ cls _ d₀ d₁ =
      cls (fst _ _ ≫ 𝟙 kanComplexNerve.{u}) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) by
        rw [r, MapEdge.cls_fst]) f
    (f' := f) (g' := (f ≫ lift (𝟙 _) (𝟙 _)) ≫ map) (j' := f)
    (by rw [ι₀_comp_assoc, ι₀_diagonal, Category.comp_id])
    (by rw [ι₁_comp_assoc, ι₁_diagonal, Category.assoc])
    (by rw [ι₀_comp_assoc, d₀, Category.assoc])
    (by rw [ι₁_comp_assoc, d₁, Category.comp_id])
    (by rw [hδ _ rfl, ι₀_fst_assoc]) (by rw [hδ _ rfl, ι₁_fst_assoc])
  have eF : (f ≫ lift (𝟙 _) (𝟙 _)) ≫ F = f := by rw [Category.assoc, hF, Category.comp_id]
  have h₂ := MapEdge.cls_comp_congr h₁ rfl
    (show f ▷ Δ[1] ≫ lift (𝟙 _) (𝟙 _) ▷ Δ[1] ≫ π = (f ≫ lift (𝟙 _) (𝟙 _)) ▷ Δ[1] ≫ π by
      rw [comp_whiskerRight_assoc]) (hδ _ rfl)
    (show ι₀ ≫ f ▷ Δ[1] ≫ diagonal = f by rw [ι₀_comp_assoc, ι₀_diagonal, Category.comp_id])
    (show ι₁ ≫ f ▷ Δ[1] ≫ diagonal = (f ≫ lift (𝟙 _) (𝟙 _)) ≫ map by
      rw [ι₁_comp_assoc, ι₁_diagonal, Category.assoc])
    (show _ = (f ≫ lift (𝟙 _) (𝟙 _)) ≫ map by rw [ι₀_comp_assoc, π₀])
    (show _ = (f ≫ lift (𝟙 _) (𝟙 _)) ≫ F by rw [ι₁_comp_assoc, π₁])
    (show ι₀ ≫ fst T Δ[1] ≫ f = f from ι₀_fst_assoc _ _)
    (show ι₁ ≫ fst T Δ[1] ≫ f = (f ≫ lift (𝟙 _) (𝟙 _)) ≫ F by rw [ι₁_fst_assoc, eF])
  rw [h₂]
  refine MapEdge.cls_comp_congr
    (show cls (fst T Δ[1] ≫ f) (ι₀_fst_assoc _ _) (ι₁_fst_assoc _ _) ≫ cls α α₀ α₁ =
      cls α α₀ α₁ by rw [MapEdge.cls_fst, Category.id_comp]) rfl haα.symm rfl _ _ _ _ _ _

/-- **Functors to spaces have pointwise finite products.** Every property of functors to spaces
that holds of the constant point and passes to products holds of the products of functors with
it. -/
theorem exists_pointwiseProduct (Q : (T ⟶ kanComplexNerve.{u}) → Prop)
    (hpt : Q (SSet.const (CoherentNerve.vertexOf pointKan)))
    (hmul : ∀ g h, Q g → Q h → Q (lift g h ≫ map)) :
    ∀ (n : ℕ) (g : Fin n → (T ⟶ kanComplexNerve.{u})), (∀ s, Q (g s)) →
      ∃ (G : T ⟶ kanComplexNerve.{u}), Q G ∧
        ∃ (π : Fin n → (T ⊗ Δ[1] ⟶ kanComplexNerve.{u})) (π₀ : ∀ s, ι₀ ≫ π s = G)
          (π₁ : ∀ s, ι₁ ≫ π s = g s),
          (∀ t : T _⦋0⦌, Nonempty (IsLimit (Fan.mk _ fun s =>
            homotopyHom (component (π s) (π₀ s) (π₁ s) t)))) ∧
          ∀ (f : T ⟶ kanComplexNerve.{u}) (α : Fin n → (T ⊗ Δ[1] ⟶ kanComplexNerve.{u}))
            (α₀ : ∀ s, ι₀ ≫ α s = f) (α₁ : ∀ s, ι₁ ≫ α s = g s),
            have := CoherentNerve.quasicategory_simplicialNerve (C := Kan.{u})
            ∃ (θ : T ⊗ Δ[1] ⟶ kanComplexNerve.{u}) (θ₀ : ι₀ ≫ θ = f) (θ₁ : ι₁ ≫ θ = G),
              ∀ s, cls θ θ₀ θ₁ ≫ cls (π s) (π₀ s) (π₁ s) = cls (α s) (α₀ s) (α₁ s) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  intro n
  induction n with
  | zero =>
    intro g _
    refine ⟨_, hpt, fun s => s.elim0, fun s => s.elim0, fun s => s.elim0, fun t => ?_,
      fun f α α₀ α₁ => ⟨f ▷ Δ[1] ≫ toPointHomotopy,
        (ι₀_comp_assoc f _).trans ((congrArg (f ≫ ·) ι₀_toPointHomotopy).trans
          (Category.comp_id _)),
        (ι₁_comp_assoc f _).trans ((congrArg (f ≫ ·) ι₁_toPointHomotopy).trans (comp_const _ _)),
        fun s => s.elim0⟩⟩
    obtain ⟨ht⟩ := nonempty_isTerminal_point.{u}
    have hP : homotopyObj ((SSet.const (CoherentNerve.vertexOf pointKan.{u}) :
        T ⟶ kanComplexNerve.{u}).app _ t) = homotopyObj (CoherentNerve.vertexOf pointKan.{u}) :=
      congrArg homotopyObj (SSet.const_app_vertex _ t)
    exact ⟨IsLimit.mk (fun s => ht.from _ ≫ eqToHom hP.symm) (fun _ j => j.as.elim0)
      fun s m _ => (cancel_mono (eqToHom hP)).1 (ht.hom_ext _ _)⟩
  | succ n ih =>
    intro g hg
    obtain ⟨G, hG, π, π₀, π₁, hlim, hfac⟩ := ih (fun s => g s.succ) (fun s => hg s.succ)
    obtain ⟨p, p₀, p₁, q, q₀, q₁, hpq, rp, rq⟩ := exists_projections.{u}
    let L := lift (g 0) G
    have hq₁ : ι₁ ≫ L ▷ Δ[1] ≫ q = G := by
      rw [ι₁_comp_assoc, q₁, CartesianMonoidalCategory.lift_snd]
    have hp₁ : ι₁ ≫ L ▷ Δ[1] ≫ p = g 0 := by
      rw [ι₁_comp_assoc, p₁, CartesianMonoidalCategory.lift_fst]
    have hq₀ : ι₀ ≫ L ▷ Δ[1] ≫ q = L ≫ map := by rw [ι₀_comp_assoc, q₀]
    have hp₀ : ι₀ ≫ L ▷ Δ[1] ≫ p = L ≫ map := by rw [ι₀_comp_assoc, p₀]
    choose ψ ψ₀ ψ₁ hψ using fun s =>
      MapEdge.exists_cls_eq (cls _ hq₀ hq₁ ≫ cls (π s) (π₀ s) (π₁ s))
    refine ⟨L ≫ map, hmul _ _ (hg 0) hG, Fin.cons (L ▷ Δ[1] ≫ p) ψ,
      Fin.cases (by simpa using hp₀) (fun s => by simpa using ψ₀ s),
      Fin.cases (by simpa using hp₁) (fun s => by simpa using ψ₁ s), fun t => ?_,
      fun f α α₀ α₁ => ?_⟩
    · obtain ⟨hl⟩ := hlim t
      obtain ⟨hb⟩ := hpq (L.app _ t)
      let F := extendFan (f := fun s => homotopyObj ((g s).app _ t))
        (Fan.mk _ fun s => homotopyHom (component (π s) (π₀ s) (π₁ s) t))
        (BinaryFan.mk (homotopyHom (component p p₀ p₁ (L.app _ t)))
          (homotopyHom (component q q₀ q₁ (L.app _ t))))
      refine ⟨(extendFanIsLimit (fun s => homotopyObj ((g s).app _ t)) hl hb).ofIsoLimit
        (Cone.ext (Iso.refl _) fun ⟨s⟩ => ?_)⟩
      refine Eq.trans ?_ (Category.id_comp _).symm
      induction s using Fin.cases with
      | zero =>
        exact congrArg homotopyHom
          (SSet.Edge.ext (MapEdge.component_precomp_edge p p₀ p₁ L hp₀ hp₁ t).symm)
      | succ i =>
        refine Eq.trans ?_ (MapEdge.homotopyHom_component_of_cls_comp (hψ i).symm t)
        exact congrArg (· ≫ _) (congrArg homotopyHom
          (SSet.Edge.ext (MapEdge.component_precomp_edge q q₀ q₁ L hq₀ hq₁ t).symm))
    · obtain ⟨θ, θ₀, θ₁, hθ⟩ := hfac f (fun s => α s.succ) (fun s => α₀ s.succ) (fun s => α₁ s.succ)
      let a := lift (α 0) θ
      have a₀ : ι₀ ≫ a = f ≫ lift (𝟙 _) (𝟙 _) := by
        rw [CartesianMonoidalCategory.comp_lift, CartesianMonoidalCategory.comp_lift, α₀, θ₀,
          Category.comp_id]
      have a₁ : ι₁ ≫ a = L := by rw [CartesianMonoidalCategory.comp_lift, α₁, θ₁]
      obtain ⟨σ, σ₀, σ₁, hσ⟩ := MapEdge.exists_cls_eq
        (cls (f ▷ Δ[1] ≫ diagonal) (show ι₀ ≫ f ▷ Δ[1] ≫ diagonal = f by
            rw [ι₀_comp_assoc, ι₀_diagonal, Category.comp_id])
          (show ι₁ ≫ f ▷ Δ[1] ≫ diagonal = (f ≫ lift (𝟙 _) (𝟙 _)) ≫ map by
            rw [ι₁_comp_assoc, ι₁_diagonal, Category.assoc]) ≫
        cls (a ≫ map) (show ι₀ ≫ a ≫ map = _ by rw [reassoc_of% a₀]; rfl)
          (show ι₁ ≫ a ≫ map = L ≫ map by rw [reassoc_of% a₁]))
      refine ⟨σ, σ₀, σ₁, fun s => ?_⟩
      induction s using Fin.cases with
      | zero =>
        have := cls_pairing_comp p₀ p₁ rp (CartesianMonoidalCategory.lift_fst _ _)
          (CartesianMonoidalCategory.lift_fst (g 0) G) a a₀ a₁ (α 0) (α₀ 0) (α₁ 0)
          (CartesianMonoidalCategory.lift_fst _ _)
        rw [hσ, Category.assoc]
        exact this
      | succ i =>
        have := cls_pairing_comp q₀ q₁ rq (CartesianMonoidalCategory.lift_snd _ _)
          (CartesianMonoidalCategory.lift_snd (g 0) G) a a₀ a₁ θ θ₀ θ₁
          (CartesianMonoidalCategory.lift_snd _ _)
        rw [← hθ i, ← this]
        simp only [Fin.cons_succ]
        rw [hψ i, hσ]
        simp only [Category.assoc]
        rfl

end SpacesProduct

end InfinityCat

end
