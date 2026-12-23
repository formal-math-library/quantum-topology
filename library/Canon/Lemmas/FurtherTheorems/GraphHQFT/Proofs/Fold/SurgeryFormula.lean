/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.Proofs.RowHom
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.DualSymm
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.LegPass
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.MiddleMaps
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.MiddleWeight
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.StripPaths
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Fold.Transport
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Strip.Closed
import Canon.Lemmas.FurtherTheorems.GraphHQFT.Proofs.Values.ClosedSum

/-!
# The surgery formula on strips

A surgery presentation of an upright coloured graph in a closed manifold gives a filling, whose
state sum has its triangles on the pages of the coupons.  It is the state sum with triangles on the
strips along the arcs, and so the entry of the matrix of the graph is the surgery formula.

## Main results

* `FurtherTheory.GraphHQFT.RibbonGraph.IsUpright.sum_graphWeight`: the weight of the strips on the
  pages.
* `FurtherTheory.GraphHQFT.SurgeryPresentation.exists_sum_sheetWeight_eq_value`: the state sum of
  the strips.
* `FurtherTheory.GraphHQFT.ColouredXGraph.exists_entry_eq_value`: the entry of the matrix.
-/

open Set CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat DefectTQFT
open HQFT HQFT.StateSum TensorCat.Grading TensorCat.Grading.GCentre CenterInduction
open FurtherProofs.HQFTComparison CategoryTheory.PivotalCategoryB
open FieldTheoryResults.DeltaSurface (sideMiddlePoint)
open scoped Manifold

universe w w' v' v u

noncomputable section

namespace FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

open FurtherTheorems.GraphHQFT (cellNumber exists_middleMaps_label)
open FieldTheoryResults.SurgeryHQFT

attribute [local instance] leftDualPairing summandPairing

variable {W : HQFT.Cobordism.{0} 2} {Γ : FurtherTheory.GraphHQFT.RibbonGraph W} (h : Γ.IsUpright)
  {k : Type w} [Field k] [IsAlgClosed k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  {γ : Grading G C} [RightRigidCategory γ.GCentre] [PivotalCategoryB γ.GCentre]
  {R R' : Reps k γ} [Nonempty R.Label] (D : R.Dual R')
  [∀ (g : G) (V : C), HasBiproduct (summand (R.S g) (duals (R.S g)) V)]
  (hγ : γ.IsGFusion k) {cr : ∀ (g : G) (A : γ.GCentre), Crossing γ g A}
  (hS : IsGCentreConstruction γ (Crossing.structure' (k := k) hγ.anchor cr)) (hR : IsStandard hS R')
  {X : Type v'} [TopologicalSpace X] {x : X} {φ : FundamentalGroup.Concat X x ≃* G}
  {g : C(↥h.cutGraph.supportᶜ, X)}
  (u : h.cutGraph.Colouring (Crossing.structure' (k := k) hγ.anchor cr) φ g)
  {U : Γ.Leg → γ.GCentre} {V₀ : Fin Γ.arcs → γ.GCentre}
  (hV : ∀ l, V₀ l.tip.1 = u.colour (legLabel h u l).2)
  (θ₀ : ∀ l, U l ≅ ((Crossing.structure' (k := k) hγ.anchor cr).action.F (legLabel h u l).1).obj
    (V₀ l.tip.1))
  {κ : ∀ (l : Γ.Leg) (A : C), A ⊗ (GCentre.forget γ).obj (signed (l.tip.2 != false) (V₀ l.tip.1)) ⟶
    (GCentre.forget γ).obj (signed (l.tip.2 != false) (U l)) ⊗ A}
  (hκ : ∀ l A (hA : γ.component (legLabel h u l).1 A),
    κ l A = (hS.inverseBraiding hA (signed (l.tip.2 != false) (V₀ l.tip.1))).hom ≫
      (signedIso ((Crossing.structure' (k := k) hγ.anchor cr).action.F (legLabel h u l).1) (θ₀ l)
        (rfl : (l.tip.2 != false) = (l.tip.2 != false))).inv.f ▷ A)
  (hκ' : ∀ l A, ¬ γ.component (legLabel h u l).1 A → κ l A = 0)
  (θ : ∀ l, signed (l.tip.2 != l.2.1) (U l) ≅
    ((Crossing.structure' (k := k) hγ.anchor cr).action.F (legLabel h u l).1).obj
      (u.colour (legLabel h u l).2))
  (hθ : ∀ l, (θ l).hom ≍ (θ₀ l).hom)
  {f : ∀ c, tensorObj (fun i => signed (((Γ.legs c false).get i).2 != false) (U ⟨c, false, i⟩)) ⟶
    tensorObj fun i => signed (((Γ.legs c true).get i).2 != true) (U ⟨c, true, i⟩)}
  (hf : ∀ c, f c ≫ (rowIso (Crossing.structure' hγ.anchor cr) u.colour (h.2 c).1
      (l := fun j => legLabel h u ⟨c, true, j.cast (h.2 c).1.symm⟩) fun i => θ ⟨c, true, i⟩).hom =
    (rowIso (Crossing.structure' hγ.anchor cr) u.colour rfl
      (l := fun j => legLabel h u ⟨c, false, j⟩) fun i => θ ⟨c, false, i⟩).hom ≫ u.hom c)

include hR hV hκ hκ' hθ hf in
/-- **The state sum with the weight of the strips** on the pages of an upright graph. -/
theorem sum_graphWeight {T : Type} {tri : T → C(stdSimplex ℝ (Fin 3), W.W)}
    {η : ∀ q, Path (g q) x} (hreg : ((h.coloured hγ u).region tri η).IsRegular)
    (hη : ∀ v, (η ⟨h.cutGraph.corner v, h.cutGraph.corner_mem v⟩).Homotopic (u.cornerPath v))
    {m : (h.coloured hγ u).CutSlits R}
    (hD : ∀ σ σ' : (h.coloured hγ u).Splits R, (h.coloured hγ u).value σ m tri η (fun _ _ => 1) =
      (h.coloured hγ u).value σ' m tri η fun _ _ => 1)
    (σ : (h.coloured hγ u).Splits R) :
    ((h.coloured hγ u).region tri η).sum φ R (fun χ s =>
      graphWeight (GCentre.forget γ) U V₀ κ f rises
        (fun l near o i => R'.obj (D.label.symm (χ (h.cutGraph.cellFace (h.cellEquiv.symm
          ((l.tip, !o), near)) (sideMiddlePoint i.rev)))))
        (fun l near o => s (h.cutGraph.cellFace (h.cellEquiv.symm ((l.tip, !o), near))
          stdSimplex.barycenter))) =
      (h.coloured hγ u).value σ m tri η fun _ _ => 1 := by
  have hc : categoryDim k (R.S 1) ≠ 0 := D.categoryDim_eq.trans_ne hR.categoryDim_ne_zero
  choose p q hq hp hspan htr using fun r =>
    exists_middleMaps_label D hγ (u.colour r)
  refine Eq.trans ?_ ((h.coloured hγ u).sum_middleWeight p q rfl hc hreg hη hD
    (N := fun r hi lo => Module.finrank k
      (R'.obj (D.label.symm hi) ⟶ (u.colour r).1 ⊗ R'.obj (D.label.symm lo)))
    (fun r hi lo _ => hspan r hi lo) (fun r hi lo _ => htr r hi lo) σ)
  refine (h.coloured hγ u).sum_congr_slit rfl hreg hη fun χ s _ hlo => ?_
  have hlo' (r : h.cutGraph.Strand) :
      γ.component 1 (R'.obj (D.label.symm (χ (h.cutGraph.slitSide r.1.1 r.1.2 false)))) := by
    rw [R'.component_obj_iff, ← inv_eq_one, ← D.label_fst, Equiv.apply_symm_apply]
    exact hlo r
  have key := h.graphWeight_eq_middleWeight D (funext fun a => funext fun b => funext fun c =>
    funext fun n => hR.B_eq a b c n) (funext fun a => funext fun b => funext fun c =>
    funext fun n => hR.B'_eq a b c n) hγ hS u p q hq hp (D.label.symm ∘ χ) s hlo'
      hR.isPivotal_action hV θ₀ hκ hκ' θ hθ hf
  have hχ : D.label ∘ D.label.symm ∘ χ = χ := funext fun w => D.label.apply_symm_apply (χ w)
  rw [hχ] at key
  have hcell (l : Γ.Leg) (near o : Bool) : h.cellEquiv.symm ((l.tip, !o), near) =
      h.slotOf l (cellNumber near (bif l.2.1 then !o else o)) :=
    (Equiv.symm_apply_eq _).2 (h.stripCell_slotOf l near o).symm
  simp only [hcell, one_mul]
  exact key

end FurtherTheory.GraphHQFT.RibbonGraph.IsUpright

namespace FurtherTheory.GraphHQFT.SurgeryPresentation

open RibbonGraph
open FurtherTheorems.GraphHQFT (ColouredCutGraph)

attribute [local instance] Grading.GCentre.rightRigid Grading.GCentre.pivotal

variable {X : Type v'} [TopologicalSpace X] [PathConnectedSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {φ : FundamentalGroup.Concat X x ≃* G}
  {P : ColouredXGraph
    (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A) φ}

/-- **The surgery formula is the state sum of the strips** of an upright graph in a closed
manifold, for a choice of paths that follow the tracks of the presentation. -/
theorem exists_sum_sheetWeight_eq_value (Q : SurgeryPresentation P.toXGraph) (E : Q.Drawing φ)
    (hP : P.IsFilling) (hW : (𝓡∂ (2 + 1)).boundary P.space.W = ∅)
    {hS : IsGCentreConstruction γ
      (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A)}
    (hR : IsStandard hS R)
    (hZ : IsAnomalyFree (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A)) (hD : hZ.canonicalRank = categoryDim k (R.S 1))
    {N : G → ℕ} {J : ∀ a, Fin (N a) → γ.GCentre}
    (hJ : (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSet k N J) :
    ∃ η : ∀ q, Path (Q.map.1.1 q) x,
      (∀ e, Path.Homotopic.Quotient.mk (η (P.graph.copy e)) =
        (GGraph.image Q.map (E.tracks e).2).symm) ∧
      (P.graph.region Q.map.1.1 η fun a : P.graph.Flank × Bool => sheetFace a.1 (rises a.1) a.2).sum
        φ R (sheetWeight (Grading.GCentre.forget γ)
          (fun l => P.colouring.colour (GGraph.leg (E.tracks (.inr l.1)).2 l.2.1 l.2.2))
          (fun r => P.colouring.colour (E.tracks (.inl r)).2)
          (fun l => P.pass hS (E.tracks (.inl l.tip.1)).2
            (GGraph.leg (E.tracks (.inr l.1)).2 l.2.1 l.2.2) (l.tip.2 != false))
          (fun c => P.colouring.hom (E.tracks (.inr c)).2) rises R
          fun a => sheetFace a.1 (rises a.1) a.2) = Q.value E hZ hJ := by
  have hM : IsEmpty P.space.base₁.M := ⟨fun m => by
    simpa [hW] using P.space.range_union.subset (.inr (mem_range_self m))⟩
  obtain ⟨⟨A, hA⟩, B, hB⟩ := MappedGraph.exists_paths (P := (P.withMap Q.map).toMappedGraph)
    (fun r => MappedGraph.image (E.tracks (.inl r)).2)
    fun c => MappedGraph.image (E.tracks (.inr c)).2
  obtain ⟨R', ⟨D'⟩⟩ := R.exists_dual
  let D : R'.Dual R := D'.symm
  have : Nonempty R'.Label := D.label.symm.nonempty
  have hc : categoryDim k (R'.S 1) ≠ 0 := D.categoryDim_eq.trans_ne hR.categoryDim_ne_zero
  obtain ⟨T, _, f, η', m, hη', hreg, hval⟩ := ColouredCutGraph.exists_value_ofFilling
    (P := (E.toPlainPresentation hP.2).filling hP hA hB) hc hM
      ((E.toPlainPresentation hP.2).byInputs hP hA hB) N J hJ.isRepresentativeSimples
  obtain ⟨η, hη, hv⟩ := exists_paths_strips P Q.map hP hA hB
  refine ⟨η, hη, ?_⟩
  let u := trackColouring P Q.map hP hA hB
  have step := hP.2.sum_graphWeight D hγ hS hR u
    (U := fun l => P.colouring.colour (GGraph.leg (E.tracks (.inr l.1)).2 l.2.1 l.2.2))
    (V₀ := fun r => P.colouring.colour (E.tracks (.inl r)).2)
    (κ := fun l => P.pass hS (E.tracks (.inl l.tip.1)).2
      (GGraph.leg (E.tracks (.inr l.1)).2 l.2.1 l.2.2) (l.tip.2 != false))
    (f := fun c => P.colouring.hom (E.tracks (.inr c)).2) (colour_legLabel P Q.map hP hA hB)
    (legIso P Q.map hP hA hB) (fun l B hB' => pass_leg hS P Q.map hP hA hB l _ hB')
    (fun l B hB' => pass_leg_eq_zero hS P Q.map hP hA hB l _ hB') (strandIso P Q.map hP hA hB)
    (fun l => ?_) (hom_comp_rowIso P Q.map hP hA hB) hreg hη' (m := m)
    (fun σ σ' => (hval σ).trans (hval σ').symm) fun r =>
      (nonempty_colourSplit _ hγ hc _ _ (u.colour_mem r)).some
  · refine (hP.2.sum_strips_eq hW (g := Q.map.1.1)
      (g' := (ColouredCutGraph.ofFilling ((E.toPlainPresentation hP.2).filling hP hA hB)).map)
      (fun _ _ _ => rfl) η (η' := η') (fun v hv' => (hη' v).trans (hv v hv' fun _ _ _ => rfl))
      (T := T) (f := f) hreg D hγ hc fun L S => graphWeight (Grading.GCentre.forget γ) _ _ _ _ rises
        (fun l near o i => R.obj (L ((l.tip, !o), near) i))
          fun l near o => S ((l.tip, !o), near)).trans (step.trans ((hval _).trans ?_))
    rw [SurgeryPresentation.value, hD, ← D.categoryDim_eq]
    exact E.value_byInputs hP hA hB _ hZ.isModularGraded.isGRibbon hJ
  · have key : ∀ {A A' B B' : γ.GCentre} {x : A ≅ B} {y : A' ≅ B'}, A = A' → B = B' → x ≍ y →
        x.hom ≍ y.hom := by
      rintro A _ B _ x y rfl rfl h
      exact heq_of_eq (congrArg Iso.hom (eq_of_heq h))
    exact key (congrArg (signed · _) (tip_bne hP.2 l)) (congrArg _
      (colour_legLabel P Q.map hP hA hB l).symm) (strandIso_heq P Q.map hP hA hB l)

end FurtherTheory.GraphHQFT.SurgeryPresentation

namespace FurtherTheory.GraphHQFT.ColouredXGraph

open RibbonGraph

attribute [local instance] Grading.GCentre.rightRigid Grading.GCentre.pivotal

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k]
  {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsAdditiveSpherical k C] [IsIdempotentComplete C]
  [HasFiniteBiproducts C] [IsAlgClosed k]
  {γ : Grading G C} {hγ : γ.IsGFusion k} {R : Reps k γ} [Nonempty R.Label]
  {T : PointedEilenbergMacLaneOne G X x}
  {P : ColouredXGraph (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A)
    T.fundamentalGroupEquiv}

/-- **The matrix entry of an upright graph in a closed manifold is the surgery formula**, for a
choice that a presentation gives. -/
theorem exists_entry_eq_value (Q : SurgeryPresentation P.toXGraph)
    (E : Q.Drawing T.fundamentalGroupEquiv) (hP : P.IsFilling)
    (hW : (𝓡∂ (2 + 1)).boundary P.space.W = ∅)
    {hS : IsGCentreConstruction γ
      (Crossing.structure' hγ.anchor fun g A => Crossing.ofAnchor (hγ.anchor g) A)}
    (hR : IsStandard hS R)
    (hZ : IsAnomalyFree (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A)) (hD : hZ.canonicalRank = categoryDim k (R.S 1))
    {N : G → ℕ} {J : ∀ a, Fin (N a) → γ.GCentre}
    (hJ : (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A).grading.IsRepresentativeSet k N J)
    (a b : Frame (ColouredSurface.empty (Crossing.structure' hγ.anchor fun g A =>
      Crossing.ofAnchor (hγ.anchor g) A) T.fundamentalGroupEquiv)) :
    ∃ d : (P.toCobordism hW).Choice a b, ∀ j i, d.entry hS R j i = Q.value E hZ hJ := by
  have := T.isEilenbergMacLaneOne.1
  obtain ⟨η, hη, h⟩ := Q.exists_sum_sheetWeight_eq_value E hP hW hR hZ hD hJ
  exact ⟨P.closedChoice hW Q.map hη rises a b, fun j i =>
    (entry_closedChoice hW Q.map hη rises a b hS hR
      (fun c => ⟨false, List.ne_nil_of_length_pos (hP.2.cutGraph.size_pos c)⟩) j i).trans h⟩

end FurtherTheory.GraphHQFT.ColouredXGraph

end
