import Canon.Bridge.Proofs.InfinityCat.CatColimits.MapCoconeLeg
import Canon.Bridge.Proofs.InfinityCat.CatColimits.Universal

/-!
# Legs of cocones of infinity-categories

The leg at `k` of the cocone of a functor out of the elements of a diagram of infinity-categories is
the restriction of this functor to the value of the diagram at `k`.

## Main results

* `InfinityCat.BarRealization.functor_mapsCylinder_edge`: the functor of an edge given by a map.
* `InfinityCat.BarRealization.transportCylinder_eq_mapCocone`: the cylinder of a map out of the
  elements is its cocone.
* `InfinityCat.BarRealization.functor_transportCylinder_edge`: its legs.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet CoherentNerve

namespace InfinityCat.BarRealization

variable {L T : CatObj.{w}}

/-- The functor of the edge in the cylinder of a map is the map. -/
theorem functor_mapsCylinder_edge (f : (sHom L T).obj (op ⦋0⦌))
    (z : ((Δ[0] : SSet.{w + 1}) ⊗ (Δ[0] : SSet.{w + 1}) : SSet.{w + 1}) _⦋1⦌)
    (e : Edge (CoherentNerve.vertexOf (C := CatObj.{w}) L)
      (CoherentNerve.vertexOf (C := CatObj.{w}) T))
    (he : e.edge = (mapsCylinder T f).app (op ⦋1⦌) (z, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
    (CatInfty.functor e).hom = ((homEquiv' L T).symm f : L ⟶ T) := by
  let x := CoherentNerve.vertexOf (C := CatObj.{w}) L
  let y := CoherentNerve.vertexOf (C := CatObj.{w}) T
  let t : (Δ[1] : SSet.{w + 1}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
  let S : (coneSlice.homSpace x y).obj (op ⦋1⦌) :=
    ⟨(sHom L T).map (stdSimplex.objEquiv z.2).op f⟩
  let i₀ : Idx.{w} (op ⦋1⦌) := ⟨0⟩
  let i₁ : Idx.{w} (op ⦋1⦌) := ⟨1⟩
  let s₁ : (Chains i₀ i₁).obj (op ⦋0⦌) := Chains.edge i₀ i₁ (Fin.zero_le (1 : Fin 2)) _
  refine CatInfty.functor_eq_of_sigma e f ?_
  refine (congrArg (fun R : (SimplicialNerve CatObj.{w}) _⦋1⦌ => (⟨R.obj ⟨i₀⟩, R.obj ⟨i₁⟩,
    (R.map ⟨i₀⟩ ⟨i₁⟩).app (op ⦋0⦌) s₁⟩ : Σ A B : CatObj.{w}, (sHom A B).obj (op ⦋0⦌))) he).trans ?_
  have hobj := coneSlice.homCylinder_obj t S
  refine sigma_of_heq (hobj 0) (hobj 1) ((coneSlice.value_homCylinder_cross t S rfl rfl s₁
    (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0) (fun k => ?_) fun k c hc hc0 => ?_).trans (heq_of_eq ?_))
  · exact ⟨(s₁.obj k).left, rfl⟩
  · exact (show c = 0 from hc0).le
  · change (sHom L T).map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op
      ((sHom L T).map (stdSimplex.objEquiv z.2).op f) = f
    rw [← Functor.map_comp_apply, ← op_comp]
    exact (congrArg (fun φ : ⦋0⦌ ⟶ ⦋0⦌ => (sHom L T).map φ.op f)
      (SimplexCategory.isTerminalZero.hom_ext _ (𝟙 _))).trans (Functor.map_id_apply _ _ _)

variable {K : SSet.{w}} {p : SSet.uliftFunctor.{w + 1, w}.obj K ⟶ CatInfty.{w}} {C : Over K}

/-- The map of a point of the space of maps out of the elements inverts the transport edges. -/
theorem invertsTransport_symm (g : (transportMaps p T C : SSet.{w}) _⦋0⦌) :
    InvertsTransport (overDiagram p C) ((homVertexEquiv _ _).symm g.1) := fun _ hc =>
  isInvertibleEdge_app_of_mem_invertingMaps g.2 _ _ hc

/-- The cylinder of a map out of the elements is the cocone of this map. -/
theorem transportCylinder_eq_mapCocone (g : (transportMaps p T C : SSet.{w}) _⦋0⦌) :
    transportCylinder p T g =
      fst (SSet.uliftFunctor.{w + 1, w}.obj C.left) (Δ[0] : SSet.{w + 1}) ▷ Δ[1] ≫
        mapCocone (overDiagram p C) ((homVertexEquiv _ _).symm g.1) (invertsTransport_symm g) := by
  refine Eq.trans ?_ (congrArg ((liftedCylinder C.left ⦋0⦌).hom ≫ ·)
    (((coconeOfMap (overDiagram p C) _ (invertsTransport_symm g)).comap (fst C.left Δ[1])).comp_glue
      (isBasedAt_constTime C.left T) (fst C.left (SSet.stdSimplex.{w}.obj ⦋0⦌) ▷ Δ[1]))).symm
  refine congrArg ((liftedCylinder C.left ⦋0⦌).hom ≫ ·)
    (glue_congr T rfl rfl (whiskerRight_snd _ _).symm fun e σ j d s =>
      coconeFunctors_sigma_congr rfl fun d' θ x x' hx => ?_)
  refine congrArg₂ (transportValue g) (Quiver.Hom.unop_inj
    (SimplexCategory.isTerminalZero.hom_ext _ _)) ?_
  exact elementsRebase_coconeElement σ.1 j _ x x' (Sigma.mk.inj_iff.1 hx).2

/-- The functor of a leg in the cylinder of a map out of the elements is the restriction of the map
to the value. -/
theorem functor_transportCylinder_edge (g : (transportMaps p T C : SSet.{w}) _⦋0⦌)
    (k : C.left _⦋0⦌) (z : (Δ[0] : SSet.{w + 1}) _⦋1⦌)
    (e : Edge ((overDiagram p C).app (op ⦋0⦌) ⟨k⟩) (CoherentNerve.vertexOf (C := CatObj.{w}) T))
    (he : e.edge = (transportCylinder p T g).app (op ⦋1⦌)
      (((⟨C.left.σ 0 k⟩ : (SSet.uliftFunctor.{w + 1, w}.obj C.left) _⦋1⦌), z),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) :
    (CatInfty.functor e).hom =
      catElements.inclusion (overDiagram p C) k ≫ (homVertexEquiv _ _).symm g.1 :=
  functor_mapCocone_edge _ _ (invertsTransport_symm g) k e (he.trans
    (congrArg (fun φ => φ.app (op ⦋1⦌)
      (((⟨C.left.σ 0 k⟩ : (SSet.uliftFunctor.{w + 1, w}.obj C.left) _⦋1⦌), z),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) (transportCylinder_eq_mapCocone g)))

end InfinityCat.BarRealization
