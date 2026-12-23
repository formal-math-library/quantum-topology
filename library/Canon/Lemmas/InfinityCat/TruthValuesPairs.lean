import Canon.Lemmas.InfinityCat.TruthValuesPullback
import Canon.Lemmas.InfinityCat.NervePrism

/-!
# Pairs of an object and a family of truth values

For a functor `Φ : B ⥤ FinPtd`, the category `PropFam.Pair Φ` of pairs of an object `b` of `B`
and a family of propositions indexed by the points of `Φ b`.  Its nerve maps to every pullback
of the truth values along the nerve of `Φ`, compatibly with the projection to the nerve of `B`;
natural transformations between functors to the pairs therefore give maps from cylinders and
prisms to the pullback.
-/

universe w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

namespace InfinityCat

namespace PropFam

variable {B : Type w} [Category.{0} B]

/-- A pair of an object `b` of `B` and a family of propositions indexed by the points of
`Φ b`. -/
structure Pair (Φ : B ⥤ FinPtd.{w}) : Type w where
  /-- The object of `B`. -/
  base : B
  /-- The family of propositions over the object. -/
  fam : Fin (Φ.obj base).card → Prop

namespace Pair

variable {Φ : B ⥤ FinPtd.{w}}

/-- The category of pairs: a morphism from `(b, p)` to `(b', p')` is a morphism `f : b ⟶ b'`
of `B` such that `p a` implies `p' a'` whenever `Φ f` sends `a` to `a'`. -/
instance category : Category.{0} (Pair Φ) where
  Hom x y := {f : x.base ⟶ y.base // ∀ a a', Φ.map f a = some a' → x.fam a → y.fam a'}
  id x := ⟨𝟙 x.base, fun a a' h ha => by
    rw [Φ.map_id] at h
    exact Option.some_injective _ h ▸ ha⟩
  comp f g := ⟨f.1 ≫ g.1, fun a c h ha => by
    rw [Φ.map_comp] at h
    obtain ⟨b, hb, hc⟩ := Option.bind_eq_some_iff.1 h
    exact g.2 b c hc (f.2 a b hb ha)⟩
  id_comp f := Subtype.ext (Category.id_comp _)
  comp_id f := Subtype.ext (Category.comp_id _)
  assoc f g h := Subtype.ext (Category.assoc _ _ _)

variable (Φ) in
/-- The functor from the pairs to `B` that forgets the family. -/
def forget : Pair Φ ⥤ B where
  obj x := x.base
  map f := f.1

variable {J : Type w} [Category.{0} J]

/-- The functor to the pairs given by a functor `G` to `B` and families of propositions over
the values of `G ⋙ Φ`, monotone along the morphisms. -/
def lift (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    J ⥤ Pair Φ where
  obj j := ⟨G.obj j, fam j⟩
  map f := ⟨G.map f, hfam f⟩
  map_id j := Subtype.ext (G.map_id j)
  map_comp f g := Subtype.ext (G.map_comp f g)

end Pair

variable {Φ : B ⥤ FinPtd.{w}} {C : SSet.{w}} {t : C ⟶ nerve PropFam.{w}} {r : C ⟶ nerve B}
  (sq : IsPullback t r proj.{w} (baseMap Φ))

/-- The map from the nerve of the category of pairs to a pullback of the truth values along
the nerve of `Φ`. -/
noncomputable def pairMap : nerve (Pair Φ) ⟶ C :=
  pullMap sq (Pair.forget Φ) (fun x => x.fam) fun f => f.2

/-- The map from the nerve of the pairs lies over the nerve of the functor forgetting the
family. -/
theorem pairMap_comp_snd : pairMap sq ≫ r = nerveMap (Pair.forget Φ) :=
  pullMap_comp_snd sq (Pair.forget Φ) (fun x => x.fam) fun f => f.2

/-- The map from the nerve of the pairs sends the vertex of a pair to the vertex of its
family. -/
theorem pairMap_app_mk₀ (x : Pair Φ) :
    (pairMap sq).app (op ⦋0⦌) (ComposableArrows.mk₀ x) = pullVertex sq x.base x.fam :=
  pullMap_app_mk₀ sq (Pair.forget Φ) (fun x => x.fam) (fun f => f.2) x

/-- The map from the nerve of the pairs sends the edge of a morphism of pairs to the edge
over the underlying morphism of `B`. -/
theorem pairMap_app_mk₁ {x y : Pair Φ} (f : x ⟶ y) :
    (pairMap sq).app (op ⦋1⦌) (ComposableArrows.mk₁ f) = pullEdge sq f.1 x.fam y.fam f.2 :=
  pullMap_app_mk₁ sq (Pair.forget Φ) (fun x => x.fam) (fun f => f.2) f

variable {J : Type w} [Category.{0} J]

/-- The map to the pullback given by a functor to `B` and families of propositions factors
through the nerve of the category of pairs. -/
theorem nerveMap_lift_comp_pairMap (G : J ⥤ B) (fam : ∀ j, Fin (Φ.obj (G.obj j)).card → Prop)
    (hfam : ∀ {j j' : J} (f : j ⟶ j') (a a'), Φ.map (G.map f) a = some a' → fam j a → fam j' a') :
    nerveMap (Pair.lift G fam hfam) ≫ pairMap sq = pullMap sq G fam hfam := by
  refine pull_hom_ext sq ?_ fun k => ?_
  · rw [Category.assoc, pairMap_comp_snd, pullMap_comp_snd]
    rfl
  · obtain ⟨j, rfl⟩ := ComposableArrows.mk₀_surjective k
    rw [pullMap_app_mk₀]
    exact (congrArg ((pairMap sq).app _) (nerveMap_app_mk₀ (Pair.lift G fam hfam) j)).trans
      (pairMap_app_mk₀ sq _)

/-- The component at `j` of the map from the cylinder given by a natural transformation `θ`
of functors to the pairs is the edge over the component of `θ` at `j`. -/
theorem component_nerveHomotopy_pairMap {F F' : J ⥤ Pair Φ} (θ : F ⟶ F') (j : J) :
    yonedaEquiv (CartesianMonoidalCategory.lift (const (nerveEquiv.symm j)) (𝟙 Δ[1]) ≫
        nerveHomotopy θ ≫ pairMap sq) =
      pullEdge sq (θ.app j).1 (F.obj j).fam (F'.obj j).fam (θ.app j).2 :=
  (component_comp (nerveHomotopy θ) (pairMap sq) (nerveEquiv.symm j)).trans
    ((congrArg ((pairMap sq).app _) (component_nerveHomotopy θ j)).trans
      (pairMap_app_mk₁ sq (θ.app j)))

end PropFam

end InfinityCat
