import Canon.InfinityCat.FullyFaithful
import Canon.Lemmas.InfinityCat.UniversalArrowEdges
import Canon.Lemmas.Quasicategory.MapSpace

/-!
# Universal arrows of nerves from bijections of morphisms

Mapping spaces in nerves of categories are discrete, so an arrow `η : x ⟶ G z` is a universal
arrow of nerves as soon as `g ↦ η ≫ G g` is bijective; this is the converse of
`InfinityCat.IsUniversalArrow.bijective_nerve`.

## Main results

* `InfinityCat.MapSpace.eq_const_of_nerve`: simplices of mapping spaces of nerves are constant.
* `InfinityCat.isUniversalArrow_nerveArrow`: the criterion.
-/

universe v u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

namespace MapSpace

variable {E : Type u} [Category.{v} E]

/-- A simplex of a mapping space of a nerve is constant at each of its vertices. -/
theorem eq_const_of_nerve {n : ℕ} {x y : (nerve E) _⦋0⦌}
    (g : (Δ[n] : SSet.{max u v}) ⟶ (nerve E).mapSpace x y) (v : (Δ[n] : SSet.{max u v}) _⦋0⦌) :
    g = SSet.const (g.app _ v) := by
  rw [← SSet.const_comp v g]
  refine SSet.mapSpace.hom_ext ?_
  rw [SSet.mapSpace.arrows_comp]
  exact (nerve.whiskerLeft_const_comp_of_ends (SSet.mapSpace.arrows g)
    (SSet.mapSpace.lift_const_zero_comp_arrows g) (SSet.mapSpace.lift_const_one_comp_arrows g)
    v).symm

/-- The edge of a vertex is the one read from its family of arrows. -/
theorem vertexEdge_eq_edge {C : SSet.{u}} {a b : C _⦋0⦌} (v : (SSet.mapSpace C a b) _⦋0⦌) :
    vertexEdge v = SSet.mapSpace.edge (SSet.yonedaEquiv.symm v) := by
  refine Edge.ext (congrArg SSet.yonedaEquiv ?_)
  refine (lift_whiskerRight_assoc _ _ _ _).trans ?_
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (comp_lift _ _ _))).trans ?_
  rw [lift_snd, lift_fst]
  rw [SSet.mapSpace.arrows, MonoidalClosed.uncurry_eq]
  refine Eq.trans ?_ (lift_whiskerLeft_assoc _ _ _ _).symm
  refine congrArg (· ≫ _) (congrArg (lift (𝟙 _)) ?_)
  rw [SSet.yonedaEquiv_symm_zero]
  exact ((Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ _) (SSet.comp_const _ _))).symm

end MapSpace

variable {E : Type u} [Category.{v} E] {E' : Type u} [Category.{v} E'] (R : E' ⥤ E) {x : E}
  {z : E'}

/-- Every edge to the image of a vertex is the edge of a morphism. -/
theorem nerveArrow_surjective {w : E'}
    (e : Edge (nerveEquiv.symm x) ((nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm w))) :
    ∃ f : x ⟶ R.obj w, nerveArrow R f = e := by
  obtain ⟨f, hf⟩ := nerve.edgeMk_surjective (e.ofEq rfl (nerveMap_app_mk₀ R w))
  have he : (nerve.edgeMk f).edge = e.edge := by
    rw [hf]
    rfl
  exact ⟨f, Edge.ext he⟩

/-- A map of mapping spaces in nerves that is bijective on vertices is an isomorphism. -/
theorem MapSpace.isIso_of_bijective_vertices {a b : (nerve E') _⦋0⦌} {c d : (nerve E) _⦋0⦌}
    (φ : SSet.mapSpace (nerve E') a b ⟶ SSet.mapSpace (nerve E) c d)
    (hφ : Function.Bijective fun v : (SSet.mapSpace (nerve E') a b) _⦋0⦌ => φ.app _ v) :
    IsIso φ := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun d => ?_
  obtain ⟨⟨m⟩⟩ := d
  rw [isIso_iff_bijective]
  let o : (Δ[m] : SSet.{max u v}) _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  refine ⟨fun p p' e => SSet.yonedaEquiv.symm.injective ?_, fun q => ?_⟩
  · have e' : SSet.yonedaEquiv.symm p ≫ φ = SSet.yonedaEquiv.symm p' ≫ φ :=
      (SSet.yonedaEquiv_symm_comp _ _).trans
        ((congrArg SSet.yonedaEquiv.symm e).trans (SSet.yonedaEquiv_symm_comp _ _).symm)
    rw [MapSpace.eq_const_of_nerve (SSet.yonedaEquiv.symm p) o,
      MapSpace.eq_const_of_nerve (SSet.yonedaEquiv.symm p') o]
    exact congrArg SSet.const (hφ.1 (congrArg (fun F => F.app _ o) e'))
  · obtain ⟨v, hv⟩ := hφ.2 ((SSet.yonedaEquiv.symm q).app _ o)
    refine ⟨SSet.yonedaEquiv (SSet.const v), (SSet.yonedaEquiv_comp _ φ).symm.trans ?_⟩
    refine (congrArg SSet.yonedaEquiv ((SSet.const_comp v φ).trans ?_)).trans
      (SSet.yonedaEquiv.apply_symm_apply q)
    exact (congrArg SSet.const hv).trans
      (MapSpace.eq_const_of_nerve (SSet.yonedaEquiv.symm q) o).symm

/-- The action on vertices of a comparison map of nerves. -/
theorem IsComparisonMap.nerve_vertex {η : x ⟶ R.obj z} {w : E'}
    {φ : SSet.mapSpace (nerve E') (nerveEquiv.symm z) (nerveEquiv.symm w) ⟶
      SSet.mapSpace (nerve E) (nerveEquiv.symm x)
        ((nerveMap R).app (op ⦋0⦌) (nerveEquiv.symm w))}
    (hφ : IsComparisonMap (nerveMap R) (nerveArrow R η) (nerveEquiv.symm w) φ)
    (v : (SSet.mapSpace (nerve E') (nerveEquiv.symm z) (nerveEquiv.symm w)) _⦋0⦌) {g : z ⟶ w}
    (hg : MapSpace.vertexEdge v = nerve.edgeMk g) :
    MapSpace.vertexEdge (φ.app _ v) = nerveArrow R (η ≫ R.map g) := by
  obtain ⟨f, hf⟩ := nerveArrow_surjective R (MapSpace.vertexEdge (φ.app _ v))
  rw [← hf]
  refine congrArg (nerveArrow R) ?_
  refine ((nonempty_compStruct_nerveArrow_iff g f).1
    ((TwoCells.nonempty_compStruct_iff _ _ _).2 ?_)).symm
  rw [hf, ← hg]
  exact hφ.homMk_comp v

/-- A morphism is read from its edge. -/
theorem nerveArrow_injective {w : E'} {f f' : x ⟶ R.obj w}
    (h : nerveArrow R f = nerveArrow R f') : f = f' :=
  (Arrow.mk_inj _ _).1 (congrArg ComposableArrows.arrowEquiv (congrArg Edge.edge h))

/-- **An arrow that induces bijections of morphism sets is a universal arrow of nerves.** -/
theorem isUniversalArrow_nerveArrow (η : x ⟶ R.obj z)
    (h : ∀ w : E', Function.Bijective fun g : z ⟶ w => η ≫ R.map g) :
    IsUniversalArrow (nerveMap R) (nerveArrow R η) := by
  intro y
  obtain ⟨w, rfl⟩ := nerveEquiv.symm.surjective y
  obtain ⟨φ, hφ⟩ := exists_isComparisonMap (nerveArrow R η) (nerveEquiv.symm w)
  refine ⟨φ, hφ, ?_⟩
  have hv : Function.Bijective fun v => φ.app (op ⦋0⦌) v := by
    refine ⟨fun v v' e => ?_, fun t => ?_⟩
    · obtain ⟨g, hg⟩ := nerve.edgeMk_surjective (MapSpace.vertexEdge v)
      obtain ⟨g', hg'⟩ := nerve.edgeMk_surjective (MapSpace.vertexEdge v')
      have := nerveArrow_injective R ((hφ.nerve_vertex R v hg.symm).symm.trans
        ((congrArg MapSpace.vertexEdge e).trans (hφ.nerve_vertex R v' hg'.symm)))
      have e₂ : MapSpace.vertexEdge v = MapSpace.vertexEdge v' :=
        hg.symm.trans ((congrArg nerve.edgeMk ((h w).1 this)).trans hg')
      exact SSet.yonedaEquiv.symm.injective (SSet.mapSpace.edge_bijective.1
        ((MapSpace.vertexEdge_eq_edge v).symm.trans
          (e₂.trans (MapSpace.vertexEdge_eq_edge v'))))
    · obtain ⟨f, hf⟩ := nerveArrow_surjective R (MapSpace.vertexEdge t)
      obtain ⟨g, hg⟩ := (h w).2 f
      obtain ⟨v, hv⟩ := MapSpace.exists_vertexEdge_eq (nerve.edgeMk g)
      have e₂ := ((hφ.nerve_vertex R v hv).trans (congrArg (nerveArrow R) hg)).trans hf
      exact ⟨v, SSet.yonedaEquiv.symm.injective (SSet.mapSpace.edge_bijective.1
        ((MapSpace.vertexEdge_eq_edge _).symm.trans
          (e₂.trans (MapSpace.vertexEdge_eq_edge t))))⟩
  have := MapSpace.isIso_of_bijective_vertices φ hv
  refine (MapSpace.isHomotopyEquivalence_iff φ).2 ⟨inv φ, ?_, ?_⟩
  · rw [IsIso.hom_inv_id]
  · rw [IsIso.inv_hom_id]

end InfinityCat

end
