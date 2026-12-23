import Canon.Lemmas.DerivedGeometry.AlgebraPushouts
import Canon.Lemmas.InfinityCat.ColimitInterchange
import Canon.Lemmas.InfinityCat.Stable.Additive.ZeroObject
import Canon.Lemmas.InfinityCat.Stable.CofibreExistence
import Canon.Lemmas.InfinityCat.Stable.ExactAdjoint
import Canon.Lemmas.LanglandsSpectral.SL.AlgebraFreeMaps
import Canon.Lemmas.LanglandsSpectral.SL.CoreflectionInvertible
import Canon.Lemmas.LanglandsSpectral.SL.SquareWithSides
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.AlgebraPushforward

/-!
# Free algebras over a semifree algebra are algebras over themselves

An algebra pushed forward from an algebra over the ground ring that restricts from `A₀` over
itself has a restriction to the coproduct of `A₀` with the base, an algebra over itself.  So
restriction to the ground ring is an equivalence on the maps from it to algebras over themselves.

## Main results

* `LanglandsSpectral.exists_cartesianEdge_unitAlgebras_of_free`
* `LanglandsSpectral.isHomotopyEquivalence_mapSpaceMap_of_free`
-/

universe u

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
  DerivedGeometry InfinityCat

noncomputable section

namespace LanglandsSpectral

variable {k : Type u} [CommRing k] [Algebra ℚ k]

/-- The left edge of the span. -/
abbrev spanLowerEdge : (squareSpan : SSet.{u}) _⦋1⦌ :=
  ⟨(unitSquareEdge 0 0 0 1).edge, Or.inl fun l => by fin_cases l <;> rfl⟩

/-- The left edge of the span is the second arm of the horn. -/
theorem spanToHorn_spanLowerEdge :
    spanToHorn.app _ spanLowerEdge.{u} = horn₂₀.ι₀₂.app _ (SSet.yonedaEquiv (𝟙 Δ[1])) := by
  refine Subtype.ext (SSet.stdSimplex.ext _ _ fun l => ?_)
  fin_cases l <;> rfl

/-- Dg algebras have pushout squares on all spans. -/
theorem exists_pushoutSquare_dgAlgebra {v R A : (DGAlgebra k) _⦋0⦌} (w : Edge v R)
    (a : Edge v A) :
    ∃ z : (Δ[1] : SSet.{u + 1}) ⊗ Δ[1] ⟶ DGAlgebra k,
      IsPushoutSquare ((unitSquareTriangle 0 1).map z) ((unitSquareTriangle 1 0).map z) ∧
        z.app _ (unitSquareEdge 0 0 1 0).edge = w.edge ∧
        z.app _ (unitSquareEdge 0 0 0 1).edge = a.edge := by
  have := quasicategory_dgAlgebra k
  let q : (squareSpan : SSet.{u + 1}) ⟶ DGAlgebra k := squareSpanIsoHorn.hom ≫
    horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm w.edge) (SSet.yonedaEquiv.symm a.edge) (by
      refine SSet.yonedaEquiv.injective ?_
      rw [yonedaEquiv_δ_comp, yonedaEquiv_δ_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        w.src_eq, a.src_eq])
  obtain ⟨h, x, h₀, hh⟩ :=
    hasColimitsOfShape_of_iso_shape squareSpanIsoPushout.symm (hasPushouts_dgAlgebra k) q
  obtain ⟨z, hz, -, hpo⟩ := exists_pushoutSquare hh
  rw [h₀] at hz
  refine ⟨z, hpo, ?_, ?_⟩
  · refine (congrArg (fun φ => φ.app _ spanUpperEdge) hz).trans
      ((congrArg ((horn₂₀.isPushout.desc _ _ _).app _) spanToHorn_spanUpperEdge).trans ?_)
    rw [← NatTrans.comp_app_apply, horn₂₀.isPushout.inl_desc]
    exact SSet.yonedaEquiv_symm_app_id _
  · refine (congrArg (fun φ => φ.app _ spanLowerEdge) hz).trans
      ((congrArg ((horn₂₀.isPushout.desc _ _ _).app _) spanToHorn_spanLowerEdge).trans ?_)
    rw [← NatTrans.comp_app_apply, horn₂₀.isPushout.inr_desc]
    exact SSet.yonedaEquiv_symm_app_id _

/-- **A free algebra restricts to an algebra over itself.** -/
theorem exists_cartesianEdge_unitAlgebras_of_free
    {b B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} {A₀ : (DGAlgebra k) _⦋0⦌}
    (η₀ : Edge b ((unitAlgebras k).app _ A₀))
    (hη₀ : SSet.IsCartesianEdge (algebraFamilyProj k) η₀.edge) (c : Edge b B)
    (hc : IsCoCartesianEdge (algebraFamilyProj k) c.edge) :
    ∃ (Q : (DGAlgebra k) _⦋0⦌) (η : Edge B ((unitAlgebras k).app _ Q)),
      SSet.IsCartesianEdge (algebraFamilyProj k) η.edge := by
  obtain ⟨z, hz, hz₁, hz₂⟩ := exists_pushoutSquare_dgAlgebra (c.map (algebraFamilyProj k))
    (η₀.map (algebraFamilyProj k))
  have hlow : ∀ t : Fin 2, SSet.yonedaEquiv
      (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ z) =
        z.app _ (unitSquareEdge 0 t 1 t (Fin.zero_le _) le_rfl).edge := fun t => by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases t <;> fin_cases l <;> rfl
  have hleft : SSet.yonedaEquiv
      (lift (SSet.const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ z) =
        z.app _ (unitSquareEdge 0 0 0 1).edge := by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (z.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  let j : Edge (z.app _ (unitSquareVertex 0 1)) (z.app _ (unitSquareVertex 1 1)) :=
    (unitSquareEdge 0 1 1 1).map z
  have hA : z.app _ (unitSquareVertex 0 1) = A₀ :=
    ((unitSquareEdge 0 0 0 1).map z).tgt_eq.symm.trans ((congrArg ((DGAlgebra k).δ 0) hz₂).trans
      ((η₀.map (algebraFamilyProj k)).tgt_eq.trans
        (congrArg (fun φ => φ.app _ A₀) (unitAlgebras_comp_proj k))))
  let js : Edge ((unitAlgebras k).app _ A₀) ((unitAlgebras k).app _ (z.app _
      (unitSquareVertex 1 1))) :=
    (j.map (unitAlgebras k)).ofEq (congrArg _ hA) rfl
  have hjs : (algebraFamilyProj k).app _ js.edge = j.edge :=
    congrArg (fun φ => φ.app _ j.edge) (unitAlgebras_comp_proj k)
  obtain ⟨zz, hzz, hl, hs⟩ := exists_square_of_coCartesian_sides
    (isCoCartesianFibration_algebraFamilyProj k) z (SSet.yonedaEquiv.symm η₀.edge)
    ![SSet.yonedaEquiv.symm c.edge, SSet.yonedaEquiv.symm js.edge]
    (SSet.yonedaEquiv.injective (by
      rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, hleft, hz₂]
      rfl))
    (fun i => SSet.yonedaEquiv.injective (by
      rw [hlow, SSet.yonedaEquiv_comp]
      fin_cases i
      · exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans hz₁.symm
      · exact (congrArg _ (Equiv.apply_symm_apply _ _)).trans hjs))
    (fun i => by
      fin_cases i
      · exact (SSet.yonedaEquiv_symm_app_vertex_zero c.edge).trans (c.src_eq.trans
          ((SSet.yonedaEquiv_symm_app_vertex_zero η₀.edge).trans η₀.src_eq).symm)
      · exact (SSet.yonedaEquiv_symm_app_vertex_zero js.edge).trans (js.src_eq.trans
          ((SSet.yonedaEquiv_symm_app_vertex_one η₀.edge).trans η₀.tgt_eq).symm))
    (fun i => by
      fin_cases i
      · exact (Equiv.apply_symm_apply _ _).symm ▸ hc
      · exact (Equiv.apply_symm_apply _ _).symm ▸ isCoCartesianEdge_map_unitAlgebras k j)
  have hcart := isCartesianEdge_end_algebraFamily k zz (hzz.symm ▸ hz)
    (fun t => by
      rw [hs]
      fin_cases t
      · exact (Equiv.apply_symm_apply _ _).symm ▸ hc
      · exact (Equiv.apply_symm_apply _ _).symm ▸ isCoCartesianEdge_map_unitAlgebras k j)
    (by rw [hl, Equiv.apply_symm_apply]; exact hη₀)
  have hη : SSet.yonedaEquiv (lift (SSet.const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 _) ≫ zz) =
      zz.app _ (unitSquareEdge 1 0 1 1).edge := by
    rw [SSet.yonedaEquiv_comp]
    refine congrArg (zz.app _) (Prod.ext ?_ ?_) <;> refine SSet.stdSimplex.ext _ _ fun l => ?_ <;>
      fin_cases l <;> rfl
  have hend : ∀ t : Fin 2, (lift (𝟙 _) (SSet.const (stdSimplex.obj₀Equiv.symm t)) ≫ zz).app _
      (stdSimplex.obj₀Equiv.symm 1) = zz.app _ (unitSquareVertex 1 t) := fun t =>
    congrArg (zz.app _) (Prod.ext
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases t <;> fin_cases l <;> rfl)
      (SSet.stdSimplex.ext _ _ fun l => by fin_cases t <;> fin_cases l <;> rfl))
  refine ⟨z.app _ (unitSquareVertex 1 1), ((unitSquareEdge 1 0 1 1).map zz).ofEq ?_ ?_,
    hη ▸ hcart⟩
  · exact (hend 0).symm.trans ((congrArg (fun φ : Δ[1] ⟶ (algebraFamily k : SSet.{u + 1}) =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) (hs 0)).trans
      ((SSet.yonedaEquiv_symm_app_vertex_one c.edge).trans c.tgt_eq))
  · exact (hend 1).symm.trans ((congrArg (fun φ : Δ[1] ⟶ (algebraFamily k : SSet.{u + 1}) =>
      φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1)) (hs 1)).trans
      ((SSet.yonedaEquiv_symm_app_vertex_one js.edge).trans js.tgt_eq))

/-- An algebra with an arrow from one that receives an arrow from the ground ring over itself
receives one from its base over itself, invertible below. -/
theorem exists_edge_unit_of_pushforward {b B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌}
    (c : Edge b B)
    (u₀ : Edge ((unitAlgebras k).app _ (algebraVertex (groundSemifree k))) b) :
    ∃ ι : Edge ((unitAlgebras k).app _ ((algebraFamilyProj k).app _ B)) B,
      InfinityCat.IsInvertibleEdge (ι.map (algebraFamilyProj k)) := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  have := quasicategory_dgAlgebra k
  have hs : ∀ R : (DGAlgebra k) _⦋0⦌,
      (algebraFamilyProj k).app _ ((unitAlgebras k).app _ R) = R := fun R =>
    congrArg (fun φ => φ.app _ R) (unitAlgebras_comp_proj k)
  obtain ⟨d, -⟩ := InfinityCat.exists_compStruct u₀ c
  obtain ⟨w⟩ := (isStronglyInitial_groundSemifree k).nonempty_edge ((algebraFamilyProj k).app _ B)
  obtain ⟨⟨i₀, huniq⟩⟩ := nonempty_unique_hom_of_isStronglyInitial
    (y := (algebraFamilyProj k).app _ B) (isStronglyInitial_groundSemifree k)
  obtain ⟨t⟩ := (TwoCells.nonempty_compStruct_iff w (Edge.id _)
    ((d.map (algebraFamilyProj k)).ofEq (hs _) rfl)).2 ((huniq _).trans (huniq _).symm)
  obtain ⟨σ, hσ₂, hσ₁, hσp⟩ := (isCoCartesianEdge_map_unitAlgebras k w).exists_two_simplex
    d.edge (d.src_eq.trans (w.map (unitAlgebras k)).src_eq.symm) t.simplex
    (t.d₂.trans (congrArg (fun φ => φ.app _ w.edge) (unitAlgebras_comp_proj k)).symm)
    t.d₁
  let ι : Edge ((unitAlgebras k).app _ ((algebraFamilyProj k).app _ B)) B :=
    Edge.mk ((algebraFamily k : SSet.{u + 1}).δ 0 σ)
      ((δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le _) σ).symm.trans
        ((congrArg _ hσ₂).trans (w.map (unitAlgebras k)).tgt_eq))
      ((δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).trans ((congrArg _ hσ₁).trans d.tgt_eq))
  refine ⟨ι, InfinityCat.isInvertibleEdge_of_edge_eq
    (f := Edge.id ((algebraFamilyProj k).app _ B)) ?_
    (InfinityCat.isInvertibleEdge_id _)⟩
  exact (t.d₀.symm.trans ((congrArg _ hσp).symm.trans (δ_naturality_apply _ 0 σ).symm))

/-- **Restriction is an equivalence on the maps out of a free algebra.** -/
theorem isHomotopyEquivalence_mapSpaceMap_of_free
    {U : (algebraFamily k : SSet.{u + 1}) ⟶ (groundAlgebras k : SSet.{u + 1})}
    {H : (algebraFamily k : SSet.{u + 1}) ⊗ Δ[1] ⟶ (algebraFamily k : SSet.{u + 1})}
    (h₀ : ι₀ ≫ H = U ≫ (groundAlgebras k).ι) (h₁ : ι₁ ≫ H = 𝟙 _)
    (hH : ∀ B, SSet.IsCartesianEdge (algebraFamilyProj k) (homotopyTrace H B))
    (hG : InfinityCat.IsFullyFaithful (unitAlgebras k ≫ U))
    {b : (groundAlgebras k : SSet.{u + 1}) _⦋0⦌} {A₀ : (DGAlgebra k) _⦋0⦌}
    (η₀ : Edge ((groundAlgebras k).ι.app _ b) ((unitAlgebras k).app _ A₀))
    (hη₀ : SSet.IsCartesianEdge (algebraFamilyProj k) η₀.edge)
    (u₀ : Edge ((unitAlgebras k).app _ (algebraVertex (groundSemifree k)))
      ((groundAlgebras k).ι.app _ b))
    {B : (algebraFamily k : SSet.{u + 1}) _⦋0⦌} (c : Edge ((groundAlgebras k).ι.app _ b) B)
    (hc : IsCoCartesianEdge (algebraFamilyProj k) c.edge) (y : (DGAlgebra k) _⦋0⦌) :
    InfinityFoundations.IsHomotopyEquivalence (mapSpaceMap U B ((unitAlgebras k).app _ y)) := by
  have := quasicategory_algebraFamily k
  have := innerFibration_algebraFamilyProj k
  obtain ⟨Q, η, hη⟩ := exists_cartesianEdge_unitAlgebras_of_free η₀ hη₀ c hc
  obtain ⟨ι, hι⟩ := exists_edge_unit_of_pushforward c u₀
  exact isHomotopyEquivalence_mapSpaceMap_free k h₀ h₁ hH hG hc ι hι η
    (isInvertibleEdge_map_coreflection h₀ h₁ hH hη) y

end LanglandsSpectral

end
