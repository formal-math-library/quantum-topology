import Canon.Bridge.Proofs.InfinityCat.CatColimits.MapCoconeLeg
import Canon.Lemmas.InfinityCat.CatTransfer.Uniqueness
import Canon.Lemmas.InfinityCat.OperadicColimitFunctors.Proofs.CoconeFunctor

/-!
# The legs of the functor of a cocone

Let `i` be the functor of a cocone of infinity-categories.  On the value of the diagram at a vertex,
`i` is naturally equivalent to the leg of the cocone there.

## Main results

* `InfinityCat.exists_compStruct_legs_altSlice`
* `InfinityCat.IsFunctorOfCocone.areNaturallyEquivalent_leg`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits

noncomputable section

namespace InfinityCat

/-- The ends of the interval as faces. -/
theorem stdSimplex_map_δ_eq_const (i : Fin 2) :
    (SSet.stdSimplex.{u}.map (SimplexCategory.δ i.rev) : Δ[0] ⟶ Δ[1]) =
      SSet.const (stdSimplex.obj₀Equiv.symm i) := by
  refine SSet.yonedaEquiv.injective ?_
  fin_cases i <;> (apply SSet.stdSimplex.ext; intro t; fin_cases t; rfl)

/-- An edge of cocones over the degenerate edge of their apex gives two triangles at each vertex. -/
theorem exists_compStruct_legs_altSlice {K C : SSet.{u}} {p : K ⟶ C} {x : C _⦋0⦌}
    {c c' : K ⊗ Δ[1] ⟶ C} {h₀ : ι₀ ≫ c = p} {h₁ : ι₁ ≫ c = SSet.const x} {h₀' : ι₀ ≫ c' = p}
    {h₁' : ι₁ ≫ c' = SSet.const x}
    (E : Edge (altSlice.coconeVertexOf c x h₀ h₁) (altSlice.coconeVertexOf c' x h₀' h₁'))
    (hE : (altSlice.forget p).app _ E.edge = C.σ 0 x) (k : K _⦋0⦌) {e e' : Edge (p.app _ k) x}
    (he : e.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ c))
    (he' : e'.edge = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 _) ≫ c')) :
    ∃ d : Edge (p.app _ k) x, Nonempty (Edge.CompStruct e (Edge.id x) d) ∧
      Nonempty (Edge.CompStruct (Edge.id _) e' d) := by
  let G : (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ C := E.edge.1.1
  have hG₀ : ι₀ ≫ G = fst K _ ≫ p := E.edge.2.1
  have hG₁ : ι₁ ≫ G = snd K _ ≫ E.edge.1.2 := E.edge.2.2
  have hs : (K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 0) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ▷ Δ[1] ≫ G =
      fst K Δ[0] ▷ Δ[1] ≫ c := by
    rw [← stdSimplex_map_δ_eq_const]
    exact congrArg (fun v => v.1.1) E.src_eq
  have ht : (K ◁ (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{u}) ⟶ Δ[1])) ▷ Δ[1] ≫ G =
      fst K Δ[0] ▷ Δ[1] ≫ c' := by
    rw [← stdSimplex_map_δ_eq_const]
    exact congrArg (fun v => v.1.1) E.tgt_eq
  let Φ : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ C := lift (lift (SSet.const k) (snd _ _)) (fst _ _) ≫ G
  have hend : ∀ (i : Fin 2) (a b : (Δ[1] : SSet.{u}) _⦋1⦌),
      a = CatTransfer.intervalEdge i i le_rfl → Φ.app _ (a, b) =
        (lift (𝟙 (K ⊗ Δ[1])) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ G).app (op ⦋1⦌)
          ((SSet.const k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K).app _ (a, b), b) := by
    rintro i _ b rfl
    exact congrArg (G.app (op ⦋1⦌)) (Prod.ext rfl ((CatTransfer.intervalEdge_self i).trans
      (CatTransfer.const_app_one (A := K ⊗ Δ[1]) (stdSimplex.obj₀Equiv.symm i)
        ((SSet.const k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K).app _ (_, b), b)).symm))
  refine CatTransfer.exists_compStruct_square Φ ?_ ?_ ?_ ?_
  · rw [CatTransfer.intervalEdge_zero_one, CatTransfer.intervalEdge_self, he, component_eq_app_σ]
    refine (CatTransfer.app_side_cocone G 0 k _).trans ?_
    rw [hs]
    rfl
  · refine (hend 1 _ _ rfl).trans (Eq.trans ?_ hE)
    rw [CatTransfer.intervalEdge_zero_one]
    exact congrArg (fun φ : K ⊗ (Δ[1] : SSet.{u}) ⟶ C => φ.app (op ⦋1⦌)
      ((SSet.const k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K).app (op ⦋1⦌)
        (CatTransfer.intervalEdge 1 1 le_rfl, stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)),
        stdSimplex.objEquiv.symm (𝟙 ⦋1⦌))) hG₁
  · refine (hend 0 _ _ rfl).trans ?_
    refine (congrArg (fun φ : K ⊗ (Δ[1] : SSet.{u}) ⟶ C => φ.app (op ⦋1⦌)
      ((SSet.const k : (Δ[1] : SSet.{u}) ⊗ Δ[1] ⟶ K).app (op ⦋1⦌)
        (CatTransfer.intervalEdge 0 0 le_rfl, CatTransfer.intervalEdge 0 1 (Fin.zero_le _)),
        CatTransfer.intervalEdge 0 1 (Fin.zero_le _))) hG₀).trans ?_
    exact (congrArg (p.app (op ⦋1⦌)) (CatTransfer.const_app_one
      (A := (Δ[1] : SSet.{u}) ⊗ Δ[1]) k (CatTransfer.intervalEdge 0 0 le_rfl,
        CatTransfer.intervalEdge 0 1 (Fin.zero_le _)))).trans (σ_naturality_apply p 0 k)
  · rw [CatTransfer.intervalEdge_zero_one, CatTransfer.intervalEdge_self, he', component_eq_app_σ]
    refine (CatTransfer.app_side_cocone G 1 k _).trans ?_
    rw [ht]
    rfl

open BarRealization in
/-- **On the values of the diagram the functor of a cocone is the leg of the cocone.** -/
theorem IsFunctorOfCocone.areNaturallyEquivalent_leg {K : SSet.{u}}
    {q : SSet.uliftFunctor.{u + 1, u}.obj K ⟶ CatInfty.{u}} {T : CatObj.{u}}
    {c : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ (Δ[1] : SSet.{u + 1}) ⟶ CatInfty.{u}}
    {i : catElements q ⟶ T.carrier} (h : IsFunctorOfCocone c i) (k : K _⦋0⦌)
    (e : Edge (q.app (op ⦋0⦌) ⟨k⟩) (CoherentNerve.vertexOf (C := CatObj.{u}) T))
    (he : e.edge = SSet.yonedaEquiv
      (lift (SSet.const (⟨k⟩ : (SSet.uliftFunctor.{u + 1, u}.obj K) _⦋0⦌)) (𝟙 _) ≫ c)) :
    AreNaturallyEquivalent (catElements.inclusion q k ≫ i) (CatInfty.functor e).hom := by
  obtain ⟨hi, h₀, h₁, E, hE⟩ := h
  let e₀ := MapEdge.component (mapCocone q i hi) (ι₀_mapCocone q i hi) (ι₁_mapCocone q i hi) ⟨k⟩
  let e' : Edge (X := CatInfty.{u}) (q.app (op ⦋0⦌) ⟨k⟩)
      (CoherentNerve.vertexOf (C := CatObj.{u}) T) :=
    Edge.mk e₀.edge e₀.src_eq (e₀.tgt_eq.trans (const_app_zero _ _))
  have he' := MapEdge.component_edge (mapCocone q i hi) (ι₀_mapCocone q i hi)
    (ι₁_mapCocone q i hi) ⟨k⟩
  have hf : (CatInfty.functor e').hom = catElements.inclusion q k ≫ i :=
    functor_mapCocone_edge q i hi k e' he'
  obtain ⟨d, ⟨s⟩, ⟨s'⟩⟩ := exists_compStruct_legs_altSlice E hE ⟨k⟩ he
    (e' := e') (he'.trans (component_eq_app_σ (mapCocone q i hi) ⟨k⟩).symm)
  have hT : Quasicategory (CatInfty.obj (CoherentNerve.vertexOf (C := CatObj.{u}) T)).obj :=
    T.property
  have hs := (congrArg (AreNaturallyEquivalent _) ((congrArg ((CatInfty.functor e).hom ≫ ·)
    (CatTransfer.functor_edgeId _)).trans (Category.comp_id _))).mp
      (CatTransfer.areNaturallyEquivalent_functor_compStruct s)
  have hs' := (congrArg (AreNaturallyEquivalent _) ((congrArg (· ≫ (CatInfty.functor e').hom)
    (CatTransfer.functor_edgeId _)).trans (Category.id_comp _))).mp
      (CatTransfer.areNaturallyEquivalent_functor_compStruct s')
  exact (congrArg (AreNaturallyEquivalent · _) hf).mp (hs'.symm.trans hs)

end InfinityCat
