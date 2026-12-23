import Canon.Lemmas.InfinityCat.CoherentNerveInclusion
import Canon.Lemmas.InfinityCat.CoherentRestrictedCocone
import Canon.Lemmas.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.ReachedObjects
import Canon.Lemmas.InfinityCat.Straightening.Point

/-!
# Objects of colimits of infinity-categories under a fixed one

Every object of a colimit of infinity-categories under a fixed one comes from a member of the
diagram, if there is one: the colimit is a retract of its full part on these objects.

## Main result

* `InfinityCat.CatObj.exists_reaches_of_isColimitCocone`
-/

universe u

open CategoryTheory Simplicial SimplicialCategory MonoidalCategory CartesianMonoidalCategory
  Opposite SSet CoherentNerve
open InfinityCat.Straightening (arrowOfEdge)

noncomputable section

namespace InfinityCat.CatObj

variable {K : SSet.{u + 1}} {P m : CatObj.{u}}
  {h : K ⊗ Δ[1] ⟶ altSliceUnder (CoherentNerve.vertexOf P)}
  {v : (altSliceUnder (CoherentNerve.vertexOf P)) _⦋0⦌}

/-- The edge of the interval. -/
abbrev unitEdge : (Δ[1] : SSet.{u}) _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)

/-- The diagram that a cocone of objects under `P` is. -/
abbrev coconeSquare (h : K ⊗ Δ[1] ⟶ altSliceUnder (CoherentNerve.vertexOf P)) :
    (K ⊗ Δ[1]) ⊗ Δ[1] ⟶ SimplicialNerve CatObj.{u} :=
  (h ▷ Δ[1]) ≫ altSlice.cylinder (CoherentNerve.vertexOf P)

/-- A cocone is constant at its apex. -/
theorem isConstantAtOne_coconeSquare (hv : ι₁ ≫ h = SSet.const v)
    (hm : (altSlice.forget _).app _ v = CoherentNerve.vertexOf m) :
    (ApexTransfer.postcomp (𝟙 m)).IsConstantAtOne (coconeSquare h) (apexMark K) :=
  ⟨fun _ _ => trivial, fun d x hx => by
    have e₁ : x = ι₁.app d x.1 :=
      Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i =>
          le_antisymm (Fin.le_last _) ((hx ⟨i⟩).symm.le.trans (min_le_right _ _))))))
    have e₂ : x.1 = ι₁.app d x.1.1 :=
      Prod.ext rfl (stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _
        (OrderHom.ext _ _ (funext fun i =>
          le_antisymm (Fin.le_last _) ((hx ⟨i⟩).symm.le.trans (min_le_left _ _))))))
    have e : ι₁ ≫ ι₁ ≫ coconeSquare h = SSet.const (CoherentNerve.vertexOf m) := by
      rw [ι₁_comp_assoc, altSlice.ι₁_cylinder, reassoc_of% hv, SSet.const_comp, hm]
    rw [e₁, e₂]
    exact congrArg (fun f : K ⟶ _ => f.app d x.1.1) e⟩

/-- The edge of a leg. -/
abbrev legEdge (k : K _⦋0⦌) : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}) _⦋1⦌ :=
  ι₁.app (op ⦋1⦌) (K.σ 0 k, unitEdge)

/-- What a side from the diagram to the apex reaches is reached by a leg. -/
theorem exists_reaches_leg {c : m.carrier _⦋0⦌} (κ : K _⦋1⦌) (r : (Δ[1] : SSet.{u + 1}) _⦋1⦌)
    (hr : (stdSimplex.objEquiv r).toOrderHom 1 = 1)
    (hc : Reaches ((coconeSquare h).app (op ⦋1⦌) ((κ, unitEdge), r)) c) :
    ∃ k : K _⦋0⦌, Reaches ((coconeSquare h).app _ (legEdge k)) c := by
  let T : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
    ((K.σ 1 κ, (Δ[1] : SSet.{u + 1}).σ 0 unitEdge), (Δ[1] : SSet.{u + 1}).σ 1 r)
  refine ⟨K.δ 0 κ, ?_⟩
  have e₁ : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}).δ 1 T = ((κ, unitEdge), r) :=
    Prod.ext (Prod.ext (SSet.δ_comp_σ_self_apply (n := 1) 1 κ)
      (SSet.δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u + 1})) (n := 1) (0 : Fin 2) unitEdge))
        (SSet.δ_comp_σ_self_apply (n := 1) 1 r)
  have e₀ : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}).δ 0 T = legEdge (K.δ 0 κ) := by
    refine Prod.ext (Prod.ext (SSet.δ_comp_σ_of_le_apply (n := 0) (i := 0) (j := 0) le_rfl κ)
      (SSet.δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u + 1})) (n := 1) (0 : Fin 2) unitEdge)) ?_
    refine stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => ?_)))
    fin_cases i
    · exact hr
    · exact hr
  exact (congrArg (Reaches · c) ((congrArg ((coconeSquare h).app _) e₀).symm.trans
    (δ_naturality_apply (coconeSquare h) 0 T))).mpr (Reaches.last _
      ((congrArg (Reaches · c) ((congrArg ((coconeSquare h).app _) e₁).symm.trans
        (δ_naturality_apply (coconeSquare h) 1 T))).mp hc))

/-- What the square reaches is reached by a leg. -/
theorem exists_reaches_leg_of_mem (hv : ι₁ ≫ h = SSet.const v) (k₀ : K _⦋0⦌)
    {c : m.carrier _⦋0⦌} (hc : c ∈ reached (coconeSquare h) (apexMark K) m) :
    ∃ k : K _⦋0⦌, Reaches ((coconeSquare h).app _ (legEdge k)) c := by
  obtain ⟨⟨⟨κ, t⟩, r⟩, h₀, h₁, hc⟩ := hc
  have hr : (stdSimplex.objEquiv r).toOrderHom 1 = 1 :=
    le_antisymm (Fin.le_last _) (h₁.symm.le.trans (min_le_right _ _))
  have ht : (stdSimplex.objEquiv t).toOrderHom 1 = 1 :=
    le_antisymm (Fin.le_last _) (h₁.symm.le.trans (min_le_left _ _))
  have hext {x y : (Δ[1] : SSet.{u + 1}) _⦋1⦌} (h₀ : (stdSimplex.objEquiv x).toOrderHom 0 =
      (stdSimplex.objEquiv y).toOrderHom 0) (h₁ : (stdSimplex.objEquiv x).toOrderHom 1 =
        (stdSimplex.objEquiv y).toOrderHom 1) : x = y :=
    stdSimplex.objEquiv.injective (SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _
      (funext fun i => by fin_cases i <;> assumption)))
  rcases Fin.exists_fin_two.1 ⟨(stdSimplex.objEquiv t).toOrderHom 0, rfl⟩ with h0 | h0
  · obtain rfl : t = unitEdge := hext h0 ht
    exact exists_reaches_leg κ r hr hc
  · have h0r : (stdSimplex.objEquiv r).toOrderHom 0 = 0 :=
      ((min_eq_right (Fin.le_last _)).symm.trans
        (congrArg (min · ((stdSimplex.objEquiv r).toOrderHom 0)) h0.symm)).trans h₀
    obtain rfl : r = unitEdge := hext h0r hr
    let T : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}) _⦋2⦌ :=
      ((K.σ 0 (K.σ 0 k₀), (Δ[1] : SSet.{u + 1}).σ 1 unitEdge), (Δ[1] : SSet.{u + 1}).σ 0 unitEdge)
    have ha (κ' : K _⦋1⦌) (t' : (Δ[1] : SSet.{u + 1}) _⦋1⦌)
        (h₀' : (stdSimplex.objEquiv t').toOrderHom 0 = 1)
        (h₁' : (stdSimplex.objEquiv t').toOrderHom 1 = 1) :
        (coconeSquare h).app (op ⦋1⦌) ((κ', t'), unitEdge) =
          (altSlice.cylinder (CoherentNerve.vertexOf P)).app (op ⦋1⦌)
            ((altSliceUnder (CoherentNerve.vertexOf P)).map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op v,
              unitEdge) := by
      have e : (κ', t') = ι₁.app (op ⦋1⦌) κ' := Prod.ext rfl (hext h₀' h₁')
      exact congrArg (fun z => (altSlice.cylinder (CoherentNerve.vertexOf P)).app (op ⦋1⦌)
        (z, unitEdge)) ((congrArg (h.app (op ⦋1⦌)) e).trans
          (congrArg (fun f : K ⟶ _ => f.app (op ⦋1⦌) κ') hv))
    have hT : (coconeSquare h).app (op ⦋1⦌) ((κ, t), unitEdge) =
        (SimplicialNerve CatObj.{u}).δ 0 ((coconeSquare h).app (op ⦋2⦌) T) :=
      (ha κ t h0 ht).trans ((ha _ _ rfl rfl).symm.trans
        (δ_naturality_apply (coconeSquare h) 0 T))
    have hP : arrowOfEdge ((SimplicialNerve CatObj.{u}).δ 2 ((coconeSquare h).app (op ⦋2⦌) T)) =
        Arrow.mk (𝟙 P) := by
      have e : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}).δ 2 T = ι₀.app (op ⦋1⦌) (K.σ 0 k₀, unitEdge) :=
        Prod.ext (Prod.ext ((SSet.δ_comp_σ_of_gt_apply (n := 0) (i := (1 : Fin 2))
          (j := (0 : Fin 1)) (by decide) _).trans
            (congrArg (K.σ 0) (SSet.δ_comp_σ_succ_apply (n := 0) (0 : Fin 1) k₀)))
            (SSet.δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u + 1})) (n := 1) (1 : Fin 2) unitEdge))
          (hext rfl rfl)
      have e' : ι₀ ≫ coconeSquare h = SSet.const (CoherentNerve.vertexOf P) :=
        altSliceUnder.ι₀_whiskerRight_cylinder h
      refine (congrArg arrowOfEdge ((δ_naturality_apply (coconeSquare h) 2 T).symm.trans
        ((congrArg ((coconeSquare h).app (op ⦋1⦌)) e).trans
          (congrArg (fun f : K ⊗ Δ[1] ⟶ _ => f.app (op ⦋1⦌) (K.σ 0 k₀, unitEdge)) e')))).trans ?_
      refine (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => arrowOfEdge ((SimplicialNerve CatObj.{u}).map r.op
        (CoherentNerve.vertexOf P))) (Subsingleton.elim _ (SimplexCategory.σ 0))).trans ?_
      exact Straightening.arrowOfEdge_σ (CoherentNerve.vertexOf P)
    refine exists_reaches_leg (K.σ 0 k₀) unitEdge rfl ?_
    have e₁ : ((K ⊗ Δ[1]) ⊗ Δ[1] : SSet.{u + 1}).δ 1 T = ((K.σ 0 k₀, unitEdge), unitEdge) :=
      Prod.ext (Prod.ext (SSet.δ_comp_σ_succ_apply (n := 1) (0 : Fin 2) _)
        (SSet.δ_comp_σ_self_apply (S := (Δ[1] : SSet.{u + 1})) (n := 1) (1 : Fin 2) unitEdge))
          (SSet.δ_comp_σ_succ_apply (S := (Δ[1] : SSet.{u + 1})) (n := 1) (0 : Fin 2) unitEdge)
    exact (congrArg (Reaches · c) ((congrArg ((coconeSquare h).app _) e₁).symm.trans
      (δ_naturality_apply (coconeSquare h) 1 T))).mpr (Reaches.long _ hP
        ((congrArg (Reaches · c) hT).mp hc))

/-- **Every object of a colimit of infinity-categories under a fixed one comes from a member.** -/
theorem exists_reaches_of_isColimitCocone (hh : IsColimitCocone h v) (k₀ : K _⦋0⦌)
    (hm : (altSlice.forget _).app _ v = CoherentNerve.vertexOf m) (c : m.carrier _⦋0⦌) :
    ∃ k : K _⦋0⦌, Reaches ((h ≫ altSlice.forget _).app (op ⦋1⦌) (K.σ 0 k, unitEdge)) c := by
  have : Quasicategory (SimplicialNerve CatObj.{u}) := Straightening.quasicategory_catInfty.{u}
  let E := reached (coconeSquare h) (apexMark K) m
  obtain ⟨t, ht⟩ := exists_section_of_isColimitCocone hh k₀
    (isApexedMap_reached (isConstantAtOne_coconeSquare hh.1 hm)) (isStrictMono_fullPartι m E)
  obtain ⟨s⟩ := (TwoCells.nonempty_compStruct_iff (nerveEdge t) (nerveEdge (fullPartι m E))
    (Edge.id (objVertex m))).2 (ht.trans (Truncated.HomotopyCategory.homMk_id _).symm)
  obtain ⟨e, he₁, he₀⟩ := Straightening.exists_edge_of_arrowOfEdge_eq s.simplex
    ((congrArg arrowOfEdge s.d₂).trans (arrowOfEdge_ofNerve t))
    ((congrArg arrowOfEdge s.d₀).trans (arrowOfEdge_ofNerve (fullPartι m E)))
    ((congrArg arrowOfEdge (s.d₁.trans (nerveEdge_id m).symm)).trans (arrowOfEdge_ofNerve (𝟙 m)))
  have hi := areIsoObjects_of_edge he₁ he₀ c
  have hE : value (t ≫ fullPartι m E) c ∈ E :=
    (vertex_mem_fullSubcomplex_iff _).1 (value t c).2
  obtain ⟨k, A, f, a, hf, ha⟩ := exists_reaches_leg_of_mem hh.1 k₀ hE
  refine ⟨k, A, f, a, ?_, ha.trans hi.symm⟩
  rw [← altSlice.ι₁_cylinder, ← ι₁_comp_assoc]
  exact hf

end InfinityCat.CatObj

end
