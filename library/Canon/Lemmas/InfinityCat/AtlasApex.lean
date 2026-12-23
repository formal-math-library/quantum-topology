import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.InfinityCat.LeftLocalizationExistence
import Canon.Lemmas.SSet.Anodyne

/-!
# Values of extensions of diagrams that lift to an atlas

When restriction of maps into `W` along `g : J ⟶ L` is a trivial fibration, two extensions to `L`
of a diagram on `J` have edges between their values.  So if the diagram lifts to an atlas
`p : E ⟶ W` with `E` trivial over the base, every value of an extension is in the image of `p`.

## Main results

* `InfinityCat.LeftLocalization.nonempty_edge_of_extensions`: two extensions.
* `InfinityCat.LeftLocalization.mem_range_of_restricts`: values of extensions.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite

noncomputable section

namespace InfinityCat.LeftLocalization

variable {S : SSet.{u}} {J L W E : Over S}

/-- Two extensions of a diagram have an edge between their values. -/
theorem nonempty_edge_of_extensions {g : J ⟶ L} (h : Restricts g W) (x x' : L ⟶ W)
    (hx : g ≫ x = g ≫ x') (t : L.left _⦋0⦌) :
    Nonempty (SSet.Edge (x.left.app _ t) (x'.left.app _ t)) := by
  let pt : ∀ y : L ⟶ W, (mapOver L.hom W.hom) _⦋0⦌ := fun y =>
    SSet.yonedaEquiv (mapOver.curry L.hom W.hom (fst L.left Δ[0] ≫ y.left)
      (by rw [Category.assoc, Over.w y]))
  have hr : (restr g W).app _ (pt x) = (restr g W).app _ (pt x') := by
    simp only [pt, ← SSet.yonedaEquiv_comp]
    refine congrArg SSet.yonedaEquiv (mapOver.hom_ext _ _ ?_)
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      mapOver.whiskerLeft_precomp_ev, whisker_exchange_assoc, mapOver.whiskerLeft_curry_ev,
      whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (congrArg CommaMorphism.left hx)
  obtain ⟨d⟩ := SSet.KanHomotopy.nonempty_edge_of_rlp _ h
    ((SSet.Edge.id ((restr g W).app _ (pt x))).ofEq rfl hr)
  let φ : mapOver L.hom W.hom ⟶ W.left :=
    lift (SSet.const t) (𝟙 _) ≫ mapOver.ev L.hom W.hom
  have hφ : ∀ y : L ⟶ W, φ.app _ (pt y) = y.left.app _ t := fun y => by
    rw [← SSet.yonedaEquiv_comp]
    have e : mapOver.curry L.hom W.hom (fst L.left Δ[0] ≫ y.left)
        (by rw [Category.assoc, Over.w y]) ≫ φ = SSet.const (y.left.app _ t) := by
      simp only [φ]
      rw [comp_lift_assoc, SSet.comp_const, Category.comp_id, ← Category.id_comp
        (mapOver.curry _ _ _ _), ← SSet.comp_const (𝟙 _) t, ← lift_whiskerLeft_assoc,
        mapOver.whiskerLeft_curry_ev, lift_fst_assoc, SSet.comp_const, SSet.const_comp]
    rw [e, SSet.yonedaEquiv_const]
  exact ⟨(d.map φ).ofEq (hφ x) (hφ x')⟩

/-- **Values of an extension of a diagram that lifts to the atlas are in its image.** -/
theorem mem_range_of_restricts {g : J ⟶ L} [Mono g.left] (h : Restricts g W) (p : E ⟶ W)
    (hp : SSet.leftFibrations p.left)
    (hE : (MorphismProperty.monomorphisms SSet.{u}).rlp E.hom) (x : L ⟶ W) (e : J ⟶ E)
    (he : e ≫ p = g ≫ x) (t : L.left _⦋0⦌) :
    x.left.app _ t ∈ Set.range (p.left.app (op ⦋0⦌)) := by
  have := hE g.left (MorphismProperty.monomorphisms.infer_property _)
  have sq : CommSq e.left g.left E.hom L.hom := ⟨(Over.w e).trans (Over.w g).symm⟩
  let e' : L ⟶ E := Over.homMk sq.lift sq.fac_right
  have he' : g ≫ e' ≫ p = g ≫ x := by
    rw [← he, ← Category.assoc]
    exact congrArg (· ≫ p) (Over.OverMorphism.ext sq.fac_left)
  obtain ⟨d⟩ := nonempty_edge_of_extensions h (e' ≫ p) x he' t
  obtain ⟨e₁, he₁, hd⟩ := hp.exists_lift_edge (sq.lift.app _ t) d.edge d.src_eq
  exact ⟨E.left.δ 0 e₁, (SSet.δ_naturality_apply p.left 0 e₁).trans
    ((congrArg (W.left.δ 0) hd).trans d.tgt_eq)⟩

end InfinityCat.LeftLocalization

end
