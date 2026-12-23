import Canon.Lemmas.InfinityCat.BarRealization.CocontinuousEdges
import Canon.Lemmas.InfinityCat.BarRealization.Proofs.CatLegs
import Canon.Lemmas.InfinityCat.BarRealization.SubcategoryColimits

/-!
# Cocones with cocontinuous legs

The cocone of a functor out of the elements of a diagram has cocontinuous legs exactly when the
functor is cocontinuous on every value of the diagram.

## Main results

* `InfinityCat.BarRealization.maps_mem_fibreLegsIn_iff`, for the cocones under one object.
* `InfinityCat.BarRealization.toCoconesApp_mem_fibreLegsIn_iff`, for the cocones under a diagram.
-/

universe w u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory SimplicialCategory Simplicial
  Opposite SSet Limits

namespace InfinityCat.BarRealization

/-- The legs of a cocone given by a cylinder. -/
theorem legEdge_hom {D K N : SSet.{u}} {π : K ⟶ D} {q : N ⟶ D}
    (G : (N ⊗ (Δ[0] : SSet.{u})) ⊗ Δ[1] ⟶ D) (c : (Δ[0] : SSet.{u}) ⟶ K)
    (h₀ : ι₀ ≫ G = fst N _ ≫ q) (h₁ : ι₁ ≫ G = snd N _ ≫ c ≫ π) (k : N _⦋0⦌) :
    altSlice.legEdge ((pullback.fst (altSlice.forget q) π).app _
        (SSet.yonedaEquiv (sliceOver.hom G c h₀ h₁))) k =
      (MapEdge.component G h₀ h₁
        ((k, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))) : (N ⊗ Δ[0] : SSet.{u}) _⦋0⦌)).edge := by
  refine Eq.trans (congrArg (altSlice.legEdge · k) ?_) (legEdge_lift G (c ≫ π) h₀ h₁ _ k)
  rw [← SSet.yonedaEquiv_comp, sliceOver.hom, pullback.lift_fst]
  exact (congrArg SSet.yonedaEquiv (Category.id_comp _).symm).trans (SSet.yonedaEquiv_comp _ _)

variable {K : SSet.{u}} {p : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {C : Over K}
  {L T : CatObj.{u}} {Q : SSet.{u} → Prop}

/-- The cocone of a map out of `L` has a cocontinuous leg when the map is cocontinuous. -/
theorem maps_mem_fibreLegsIn_iff
    {ψ : SSet.uliftFunctor.{u + 1, u}.obj (sHom L T : SSet.{u}) ⟶ sliceOver (apexMap T) (apexMap L)}
    (hψ : ∀ {m : SimplexCategory} (f : (sHom L T).obj (op m)),
      ∃ (h₀ : ι₀ ≫ mapsCylinder T f = fst _ _ ≫ apexMap L)
        (h₁ : ι₁ ≫ mapsCylinder T f = snd _ _ ≫ stdSimplex.isTerminalObj₀.from _ ≫ apexMap T),
        ψ.app (op m) ⟨f⟩ = SSet.yonedaEquiv (sliceOver.hom (mapsCylinder T f) _ h₀ h₁))
    (hL : Q L.carrier) (hT : Q T.carrier) (f : (sHom L T).obj (op ⦋0⦌)) :
    ψ.app (op ⦋0⦌) ⟨f⟩ ∈ fibreLegsIn (apexMap L) (apexMap T) (cocontinuousEdges.{w} Q) ↔
      SSet.PreservesSmallColimits.{w} ((homEquiv' L T).symm f : L ⟶ T) := by
  obtain ⟨h₀, h₁, hf⟩ := hψ f
  have ha : ∀ k : (Δ[0] : SSet.{u + 1}) _⦋0⦌, (apexMap L).app _ k = CoherentNerve.vertexOf L :=
    fun k => const_app_zero (X := Δ[0]) _ k
  have hb : ∀ k : (Δ[0] : SSet.{u + 1}) _⦋0⦌, (apexMap T).app _ k = CoherentNerve.vertexOf T :=
    fun k => const_app_zero (X := Δ[0]) _ k
  have key : ∀ k : (Δ[0] : SSet.{u + 1}) _⦋0⦌,
      altSlice.legEdge ((pullback.fst (altSlice.forget (apexMap L)) (apexMap T)).app _
        (ψ.app (op ⦋0⦌) ⟨f⟩)) k ∈ cocontinuousEdges.{w} Q ↔
        SSet.PreservesSmallColimits.{w} ((homEquiv' L T).symm f : L ⟶ T) := fun k => by
    rw [hf]
    refine (iff_of_eq (congrArg (· ∈ cocontinuousEdges.{w} Q) (legEdge_hom _ _ h₀ h₁ k))).trans ?_
    let e₀ := MapEdge.component (mapsCylinder T f) h₀ h₁
      ((k, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) :
        ((Δ[0] : SSet.{u + 1}) ⊗ Δ[0] : SSet.{u + 1}) _⦋0⦌)
    let e : Edge (X := CatInfty.{u}) (CoherentNerve.vertexOf (C := CatObj.{u}) L)
        (CoherentNerve.vertexOf (C := CatObj.{u}) T) :=
      Edge.mk e₀.edge (e₀.src_eq.trans (ha k)) (e₀.tgt_eq.trans
          (hb (stdSimplex.obj₀Equiv.symm 0)))
    have he := functor_mapsCylinder_edge f _ e (MapEdge.component_edge _ h₀ h₁ _)
    refine (edge_mem_cocontinuousEdges e).trans ?_
    rw [he]
    exact ⟨fun h => h.2.2, fun h => ⟨hL, hT, h⟩⟩
  exact ⟨fun h => (key (stdSimplex.obj₀Equiv.symm 0)).1 (h _), fun h k => (key k).2 h⟩

/-- The cocone of a map out of the elements has cocontinuous legs when the map is cocontinuous on
every value. -/
theorem toCoconesApp_mem_fibreLegsIn_iff
    (hp : ∀ k : C.left _⦋0⦌, Q (CatInfty.obj ((overDiagram p C).app _ ⟨k⟩)).obj)
    (hT : Q T.carrier) (g : (transportMaps p T C : SSet.{u}) _⦋0⦌) :
    (toCoconesApp p T C).app (op ⦋0⦌) ⟨g⟩ ∈
        fibreLegsIn (overDiagram p C) (apexMap T) (cocontinuousEdges.{w} Q) ↔
      ∀ k : C.left _⦋0⦌, SSet.PreservesSmallColimits.{w}
        (catElements.inclusion (overDiagram p C) k ≫ (homVertexEquiv _ _).symm g.1) := by
  have hb : ∀ k : (Δ[0] : SSet.{u + 1}) _⦋0⦌, (apexMap T).app _ k = CoherentNerve.vertexOf T :=
    fun k => const_app_zero (X := Δ[0]) _ k
  refine (Equiv.ulift.forall_congr fun k => ?_)
  refine (iff_of_eq (congrArg (· ∈ cocontinuousEdges.{w} Q) (legEdge_hom _ _
    (ι₀_transportCylinder p T g) (ι₁_transportCylinder p T g) k))).trans ?_
  let e₀ := MapEdge.component (transportCylinder p T g) (ι₀_transportCylinder p T g)
    (ι₁_transportCylinder p T g) ((k, SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u + 1}))) :
      (SSet.uliftFunctor.{u + 1, u}.obj C.left ⊗ Δ[0] : SSet.{u + 1}) _⦋0⦌)
  let e : Edge (X := CatInfty.{u}) ((overDiagram p C).app _ ⟨k.down⟩)
      (CoherentNerve.vertexOf (C := CatObj.{u}) T) :=
    Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans (hb (stdSimplex.obj₀Equiv.symm 0)))
  have he := functor_transportCylinder_edge g k.down _ e (MapEdge.component_edge _
    (ι₀_transportCylinder p T g) (ι₁_transportCylinder p T g) _)
  refine (edge_mem_cocontinuousEdges e).trans ?_
  rw [he]
  exact ⟨fun h => h.2.2, fun h => ⟨hp _, hT, h⟩⟩

end InfinityCat.BarRealization
