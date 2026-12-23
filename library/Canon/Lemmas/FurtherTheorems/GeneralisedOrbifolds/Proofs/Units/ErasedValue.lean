/-
Closed values do not change when ribbons of trivial colour are erased.
-/
import Canon.DGGPR.Proofs.Local.PresentedValues
import Canon.DGGPR.StateSpace.Proofs.Closed.Parts
import Canon.DefectTQFT.Proofs.RT.Uniqueness.Components
import Canon.DefectTQFT.RT.Theory
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.UnmarkedGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Units.ErasedGraph
import Canon.Lemmas.FurtherNotions.KirbyValue.ErasedValue
import Canon.Lemmas.SkeinStructure.Interface.IsGraphInvariant

/-!
# Closed values without ribbons of trivial colour

In a strict modular category in which only the unit is a factor of the unit, a closed bordism has
the same map in a Reshetikhin–Turaev theory when the ribbons of its graph whose colour is the unit
are erased.  A surgery presentation of the graph whose link has another colour gives one of the
graph that is left, and for all colours of the link the two diagrams have one value.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.exists_isGraphInvariant_erase`: the common surgery invariant.
* `FurtherTheorems.GeneralisedOrbifolds.closed_map_eq_of_eraseFigure`: closed bordisms.
-/

open scoped Manifold ContDiff
open CategoryTheory DefectTQFT DGGPR MonoidalCategory RibbonGraphB Set
open FurtherNotions.KirbyPlug (IsStrict)
open FurtherNotions.KirbyValue
open FieldTheoryResults.RTDefect (map_eq_of_figure_eq)

universe v u

noncomputable section

namespace FurtherTheorems.GeneralisedOrbifolds

section Diagrams

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

omit [RightRigidCategory V] in
/-- No point of the empty boundary is left. -/
theorem pts_empty_eq : (Boundary.empty : Boundary V).pts =
    {a ∈ (Boundary.empty : Boundary V).pts | a.2.2.1 ≠ 𝟙_ V} :=
  (sep_empty _).symm

variable [IsStrict V] [HasPrimeUnit V] {m : ℕ}

/-- Other colours on annuli commute with erasing the trivial colour. -/
theorem erasedFigure_recolourAnnuli
    {Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty} {κ : Fin m → Fin Λ.graph.ribbons}
    (hκ : Function.Injective κ) (hann : ∀ i, Λ.graph.annular (κ i) = true)
    {κ' : Fin m → Fin (erased pts_empty_eq pts_empty_eq Λ).graph.ribbons}
    (hκ' : ∀ i, (numbering _ (κ' i) : Fin Λ.graph.ribbons) = κ i)
    (hann' : ∀ i, (erased pts_empty_eq pts_empty_eq Λ).graph.annular (κ' i) = true)
    (W : Fin m → V) :
    erasedFigure ((erased pts_empty_eq pts_empty_eq Λ).recolourAnnuli hann' W).figure =
      erasedFigure (Λ.recolourAnnuli hann W).figure := by
  have hinj : Function.Injective κ' := fun i j e => hκ (by rw [← hκ', ← hκ', e])
  have hcol : ∀ r', (erased pts_empty_eq pts_empty_eq Λ).annuliColours κ' W r' =
      Λ.annuliColours κ W (numbering _ r') := by
    intro r'
    by_cases h : ∃ i, κ' i = r'
    · obtain ⟨i, rfl⟩ := h
      rw [Diagram.annuliColours_apply _ hinj, hκ', Λ.annuliColours_apply hκ]
    · push Not at h
      rw [Diagram.annuliColours_of_ne _ _ h, Λ.annuliColours_of_ne _ fun i e => h i
        ((numbering _).injective (Subtype.ext ((hκ' i).trans e)))]
      rfl
  refine Prod.ext (Set.ext fun z => ⟨?_, ?_⟩) ?_
  · rintro ⟨⟨r', s, hs, a, ha, b, hb, c, rfl⟩, h⟩
    exact ⟨⟨(numbering (fun r => Λ.colouring.ribbon r ≠ 𝟙_ V) r').1, s, hs, a, ha, b, hb, c,
      Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hcol r')))⟩, h⟩
  · rintro ⟨⟨r, s, hs, a, ha, b, hb, c, rfl⟩, h⟩
    obtain ⟨r', rfl⟩ : ∃ r', (numbering (fun r => Λ.colouring.ribbon r ≠ 𝟙_ V) r').1 = r := by
      by_cases hr : ∃ i, κ i = r
      · obtain ⟨i, rfl⟩ := hr
        exact ⟨κ' i, hκ' i⟩
      · push Not at hr
        have h' : Λ.colouring.ribbon r ≠ 𝟙_ V := fun e => h ((Λ.annuliColours_of_ne W hr).trans e)
        exact ⟨(numbering _).symm ⟨r, h'⟩, congrArg Subtype.val (Equiv.apply_symm_apply _ _)⟩
    exact ⟨⟨r', s, hs, a, ha, b, hb, c, Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (hcol r').symm))⟩,
      h⟩
  · rw [erasedFigure, erasedFigure, (Diagram.figure_recolourAnnuli _ hinj hann' W).1,
      (Λ.figure_recolourAnnuli hκ hann W).1, figure_erased]
    simp [erasedFigure]

end Diagrams

/-- The erasing of an image is the image of the erasing. -/
theorem eraseFigure_image {V : Type u} [Category.{v} V] [MonoidalCategory V] {M : Type}
    [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (ψ : ℝ × ℝ × ℝ → M)
    (T : Figure V) :
    eraseFigure (Figure.image (𝓡∂ (2 + 1)) ψ T) =
      Figure.image (𝓡∂ (2 + 1)) ψ (erasedFigure T) := by
  refine Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)
  · exact ⟨fun ⟨⟨y, hy, e⟩, h⟩ => ⟨y, ⟨hy, by subst e; exact h⟩, e⟩,
      fun ⟨y, ⟨hy, h⟩, e⟩ => ⟨⟨y, hy, e⟩, by subst e; exact h⟩⟩
  · exact ⟨fun ⟨⟨y, hy, e, hs⟩, h⟩ => ⟨y, ⟨hy, e ▸ h⟩, e, hs⟩,
      fun ⟨y, ⟨hy, h⟩, e, hs⟩ => ⟨⟨y, hy, e, hs⟩, e.symm ▸ h⟩⟩

section Invariant

variable {k : Type v} [Field k] {V : Type u} [Category.{v} V] [Preadditive V] [Linear k V]
  [MonoidalCategory V] [MonoidalPreadditive V] [BraidedCategory V] [RigidCategory V] [IsStrict V]
  [HasPrimeUnit V] {θ : 𝟭 V ≅ 𝟭 V} {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [IsManifold (𝓡∂ (2 + 1)) ∞ M]
  {o : Manifold.Orientation (𝓡∂ (2 + 1)) M}

/-- **The surgery invariant does not see ribbons of trivial colour.** -/
theorem exists_isGraphInvariant_erase [IsAlgClosed k] (hθ : TensorCat.IsModular k θ) {D : k}
    (hD : D ^ 2 = TensorCat.premodularDim k θ) {m : ℕ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m} {Tb : Knot.Tube L}
    {φ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
    {Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty} {κ : Fin m → Fin Λ.graph.ribbons}
    {T T' : InManifold V o} (h : CGP.IsSurgeryPresentation Tb φ Λ κ T)
    (hT' : T'.figure = eraseFigure T.figure) :
    ∃ z, ReshetikhinTuraev.IsGraphInvariant k θ D T 0 z ∧
      ReshetikhinTuraev.IsGraphInvariant k θ D T' 0 z := by
  classical
  obtain ⟨hφ, hκ, hann, -⟩ := id h
  have hfus := hθ.1.1
  have := TensorCat.IsLocallyFinite.hasFiniteBiproducts k V
  have := Limits.hasZeroObject_of_hasFiniteBiproducts V
  have := TensorCat.IsFusion.simple_unit k V
  obtain ⟨A, hA⟩ : ∃ A : V, A ≠ 𝟙_ V := by
    obtain ⟨A, hA⟩ := Limits.HasZeroObject.zero (C := V)
    exact ⟨A, fun e => Simple.not_isZero (𝟙_ V) (e ▸ hA)⟩
  let Λ₁ := Λ.recolourAnnuli (fun i => (hann i).1) fun _ => A
  obtain ⟨-, -, hann₁, hfig⟩ : CGP.IsSurgeryPresentation Tb φ Λ₁ κ T := h.recolourAnnuli fun _ => A
  have hcol : ∀ i, Λ₁.colouring.ribbon (κ i) ≠ 𝟙_ V := fun i e =>
    hA ((Λ.annuliColours_apply hκ (fun _ => A) i).symm.trans e)
  let Λ' := erased pts_empty_eq pts_empty_eq Λ₁
  let κ' : Fin m → Fin Λ'.graph.ribbons := fun i => (numbering _).symm ⟨κ i, hcol i⟩
  have hκ' : ∀ i, (numbering (fun r => Λ₁.colouring.ribbon r ≠ 𝟙_ V) (κ' i)).1 = κ i := fun i =>
    congrArg Subtype.val (Equiv.apply_symm_apply _ _)
  have h' : CGP.IsSurgeryPresentation Tb φ Λ' κ' T' := by
    refine ⟨hφ, fun i j e => hκ (by rw [← hκ', ← hκ', e]), fun i => ?_, ?_⟩
    · obtain ⟨ha, hd, ε, hε, hband⟩ := hann₁ i
      refine ⟨?_, ?_, ε, hε, fun s c hc => ?_⟩
      · change Λ₁.graph.annular (numbering (fun r => Λ₁.colouring.ribbon r ≠ 𝟙_ V) (κ' i)).1 = true
        rw [hκ', ha]
      · change Λ₁.graph.dir (numbering (fun r => Λ₁.colouring.ribbon r ≠ 𝟙_ V) (κ' i)).1 = true
        rw [hκ', hd]
      · rw [← hband s c hc, ← hκ' i]
        rfl
    · rw [hT', hfig, eraseFigure_image]
      have hf := congrArg Prod.fst (figure_erased pts_empty_eq pts_empty_eq Λ₁)
      have hs : ∀ i, Λ'.strand (κ' i) = Λ₁.strand (κ i) := fun i => congrArg Λ₁.strand (hκ' i)
      refine congrArg _ (Prod.ext (Set.ext fun z => ⟨?_, ?_⟩)
        (congrArg Prod.snd (figure_erased _ _ Λ₁)).symm)
      · rintro ⟨⟨hz, ho⟩, hv⟩
        exact ⟨hf.ge ⟨hz, hv⟩, fun i s => (hs i).symm ▸ ho i s⟩
      · rintro ⟨hz, ho⟩
        obtain ⟨hz, hv⟩ := hf.le hz
        exact ⟨⟨hz, fun i s => hs i ▸ ho i s⟩, hv⟩
  have hann' : ∀ i, Λ'.graph.annular (κ' i) = true := fun i => (h'.2.2.1 i).1
  choose E hE using fun col : Fin m → TensorCat.SimpleClass V =>
    (Λ₁.recolourAnnuli (fun i => (hann₁ i).1) fun j => (col j).out).exists_isPresentedBy_expression
  choose E' hE' using fun col : Fin m → TensorCat.SimpleClass V =>
    (Λ'.recolourAnnuli hann' fun j => (col j).out).exists_isPresentedBy_expression
  have hval : ∀ col, RibbonDiagramB.eval θ (E' col) = RibbonDiagramB.eval θ (E col) := by
    have key : ∀ {Λ : Diagram (Boundary.empty : Boundary V) Boundary.empty} {E},
        Λ.IsPresentedBy E → Arrow.mk (RibbonDiagramB.eval θ E) =
          Arrow.mk (Λ.presentedVal hθ.1.2 (RibbonDiagramB.isCentred_boundary .unit)
            (RibbonDiagramB.isCentred_boundary .unit)) := by
      rintro Λ E ⟨D, hD, hdef⟩
      refine (arrow_presentedVal_of_figure hθ.1.2 (X := .unit) (Y := .unit) hD).symm.trans ?_
      exact congrArg Arrow.mk (hdef.presentedVal_eq _ _ _)
    intro col
    refine Arrow.mk_injective _ _ ((key (hE' col)).trans (Eq.trans ?_ (key (hE col)).symm))
    exact congrArg Arrow.mk (presentedVal_eq_of_erasedFigure_eq _ _ _
      (erasedFigure_recolourAnnuli (Λ := Λ₁) hκ (fun i => (hann₁ i).1) hκ' hann' _))
  obtain ⟨hfin, -⟩ := hθ.2
  let _ := Fintype.ofFinite (TensorCat.SimpleClass V)
  let f : (Fin m → TensorCat.SimpleClass V) → k := fun col =>
    TensorCat.endScalar k (RibbonDiagramB.eval θ (E col) : 𝟙_ V ⟶ 𝟙_ V)
  have hf : ∀ col, (RibbonDiagramB.eval θ (E col) : 𝟙_ V ⟶ 𝟙_ V) = f col • 𝟙 (𝟙_ V) := fun col =>
    (TensorCat.endScalar_smul_id_eq TensorCat.IsTensor.unit_end _).symm
  have hmod : TensorCat.IsModular k θ ∧ ∀ X : V, Simple X → IsSimpleObject k X :=
    ⟨hθ, fun Y _ => TensorCat.IsLocallyFinite.bijective_algebraMap_end k Y⟩
  let σ := ((L.linkingMatrix fun j => (Tb.corePair j).sphereLinkingNumber 0 1).map
    (Int.cast : ℤ → ℝ)).signature
  refine ⟨ReshetikhinTuraev.surgeryFactor k θ D σ m *
      ∑ col, (∏ j, TensorCat.ribbonScalarDim k θ (col j).out) * f col,
    ⟨hmod, hD, inferInstance, m, L, Tb, φ, Λ₁, κ, f, h.recolourAnnuli _, fun col =>
      ⟨_, E col, Λ₁.figure_recolourAnnuli hκ _ _, hE col, hf col⟩, ?_⟩,
    ⟨hmod, hD, inferInstance, m, L, Tb, φ, Λ', κ', f, h', fun col =>
      ⟨_, E' col, Λ'.figure_recolourAnnuli h'.2.1 _ _, hE' col, (hval col).trans (hf col)⟩, ?_⟩⟩
  all_goals rw [ReshetikhinTuraev.anomalyFactor, zpow_zero, _root_.one_mul]

end Invariant

/-- **A closed bordism keeps its map when ribbons of trivial colour are erased.** -/
theorem closed_map_eq_of_eraseFigure {k : Type v} [Field k] [IsAlgClosed k] {V : Type (v + 1)}
    [Category.{v} V] [Preadditive V] [Linear k V] [MonoidalCategory V] [MonoidalPreadditive V]
    [MonoidalLinear k V] [BraidedCategory V] [RigidCategory V] [IsStrict V] [HasPrimeUnit V]
    {θ : 𝟭 V ≅ 𝟭 V} {D : k} (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (M : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface V)
      DecoratedSurface.empty)
    (G : CobordismGraph (S := (DecoratedSurface.empty : DecoratedSurface V))
      (S' := DecoratedSurface.empty) M.toBordismB) (hG : G.figure = eraseFigure M.graph.figure) :
    Z.map (S := DecoratedSurface.empty) (T := DecoratedSurface.empty)
      ⟨M.toBordismB, G, M.weight⟩ = Z.map M := by
  have hZ := Z.isGraphTQFT.1
  revert G
  induction M using closed_induction with
  | hempty Y hY =>
    intro G _
    refine map_eq_of_figure_eq hZ (Prod.ext (Set.ext fun z => ?_) (Set.ext fun w => ?_)) _
    · exact isEmptyElim (α := Y.toBordismB.carrier) z.1
    · exact isEmptyElim (α := Y.toBordismB.carrier) (w.1 ⟨(0, 0), by simp [unitSquare]⟩)
  | hconn Y hY =>
    intro G hG
    obtain ⟨T, hT, -, hval⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT Y hY
    obtain ⟨T', hT', -, hval'⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      ⟨Y.toBordismB, G, Y.weight⟩ hY
    obtain ⟨N, f, hf⟩ := Spanning.exists_closedModel Y.toBordismB
    have : ConnectedSpace N.carrier := f.surjective.connectedSpace f.continuous
    obtain ⟨n, L, Tb, φ, Λ, κ, h⟩ := CGP.exists_isSurgeryPresentation (T.mapDiffeomorph f hf)
    have h₁ := h.comp_diffeomorph f.symm hf.diffeomorph_symm
    rw [RibbonSkein.EmbeddedRibbonGraph.mapDiffeomorph_symm_mapDiffeomorph] at h₁
    obtain ⟨z, hz, hz'⟩ := exists_isGraphInvariant_erase hθ hD h₁
      (Eq.trans hT' (hG.trans (congrArg _ hT).symm))
    exact (cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1
      ((hval' z hz').trans (hval z hz).symm))
  | hglue P Q Y hg hP hQ =>
    intro G hG
    let O : DecoratedSurface V := DecoratedSurface.empty
    have hO : O.marks = {p ∈ O.marks | p.colour ≠ 𝟙_ V} := (sep_empty _).symm
    refine (map_eq_of_figure_eq hZ (hG.trans (figure_eraseGraph hO hO Y.graph).symm) _).trans
      ((hZ.map_comp _ _ _ (isGluing_erase hO hO hO hg)).trans
        (Eq.trans ?_ (hZ.map_comp _ _ _ hg).symm))
    exact congr (congrArg CategoryStruct.comp (hP _ (figure_eraseGraph hO hO P.graph)))
      (hQ _ (figure_eraseGraph hO hO Q.graph))

end FurtherTheorems.GeneralisedOrbifolds

end
