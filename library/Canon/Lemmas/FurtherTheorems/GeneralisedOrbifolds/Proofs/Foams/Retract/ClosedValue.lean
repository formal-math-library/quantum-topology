/-
Closed cobordisms coloured by pairs have one value.
-/
import Canon.DefectTQFT.RTDefect.Proofs.Graphs.UnmarkedGraph
import Canon.Lemmas.FurtherTheorems.GeneralisedOrbifolds.Proofs.Foams.Retract.GraphInvariant

/-!
# Closed cobordisms coloured by pairs have one value

A graph coloured by pairs of an object and a retract of it has two images, with the retracts and
with the objects.  When the graph is recoloured in the sense of
`FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecoloured`, every Reshetikhin–Turaev theory gives
the two images of a closed cobordism one number: on connected cobordisms they have one invariant,
and the components of a recoloured graph are recoloured.

## Main results

* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.IsRecoloured.of_isGluing`: the components.
* `FurtherTheorems.GeneralisedOrbifolds.RetractPair.closedValue_small_eq_big`: the two numbers.
-/

open CategoryTheory MonoidalCategory DGGPR RibbonGraphB Set Topology
open scoped Manifold ContDiff
open DefectTQFT DefectTQFT.RT DefectTQFT.RT.Recolour
open LatticeConjectures.Skein (mapGraph)

noncomputable section

universe v u

namespace FurtherTheorems.GeneralisedOrbifolds.RetractPair

section Figures

variable {C : Type u} [Category.{v} C] {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
  [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [TopologicalSpace N] [ChartedSpace H' N]

/-- A part of a recoloured figure on some components is recoloured. -/
theorem IsRecoloured.of_isOpenEmbedding {G : ManifoldFigure (RetractPair C) I' N}
    (hG : IsRecoloured G) {F : ManifoldFigure (RetractPair C) I M} {j : M → N}
    (hj : IsOpenEmbedding j) (hc : IsClosed (range j))
    (h : ∀ p, p ∈ differing F ↔ j p ∈ differing G)
    (hF : ∀ w ∈ F.2, (j ∘ w.1, w.2) ∈ G.2)
    (hF' : ∀ w ∈ G.2, ∀ q, w.1 q ∈ range j → ∃ w' ∈ F.2, (j ∘ w'.1, w'.2) = w) :
    IsRecoloured F := by
  refine ⟨fun w hw => hG.isCut _ (hF w hw), fun b hb hw p hp => ?_⟩
  let b' : N → Bool := Function.extend j b fun _ => true
  have hj' y : b' (j y) = b y := hj.injective.extend_apply _ _ y
  have hn {x} (hx : x ∉ range j) : b' x = true := Function.extend_apply' _ _ x hx
  refine (hj' p).symm.trans
    (hG.eq_true b' (fun x hx => ?_) (fun w hw' he q hq => ?_) _ ((h p).1 hp))
  · by_cases hr : x ∈ range j
    · obtain ⟨y, rfl⟩ := hr
      refine Filter.Tendsto.mono_left ?_ (hj.map_nhdsWithin_preimage_eq _ y).ge
      rw [Filter.tendsto_map'_iff, hj', show b' ∘ j = b from funext hj',
        show j ⁻¹' differing G = differing F from ext fun p => (h p).symm]
      exact hb y ((h y).2 hx)
    · exact (continuousAt_const.congr (Filter.eventually_of_mem (hc.isOpen_compl.mem_nhds hr)
        fun y hy => (hn hy).symm)).continuousWithinAt
  · by_cases hr : w.1 q ∈ range j
    · obtain ⟨v, hv, rfl⟩ := hF' w hw' q hr
      exact (hj' _).trans (hw v hv he q ((h _).2 hq))
    · exact hn hr

/-- The parts of a recoloured figure are recoloured. -/
theorem IsRecoloured.of_sup {X Y Z : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [TopologicalSpace Y]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Y] [TopologicalSpace Z]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) Z] {i : X → Z} {j : Y → Z}
    {F : BordismFigure (RetractPair C) X} {G : BordismFigure (RetractPair C) Y}
    (h : IsRecoloured (F.map i ⊔ G.map j)) (hi : IsOpenEmbedding i) (hc : IsClosed (range i))
    (hd : Disjoint (range i) (range j)) : IsRecoloured F := by
  refine h.of_isOpenEmbedding hi hc (fun p => ⟨?_, ?_⟩) (fun w hw => Or.inl ⟨w, hw, rfl⟩) ?_
  · rintro ⟨z, hz, rfl, hn⟩
    exact ⟨_, Or.inl ⟨z, hz, rfl⟩, rfl, hn⟩
  · rintro ⟨_, ⟨z, hz, rfl⟩ | ⟨z, hz, rfl⟩, he, hn⟩
    · exact ⟨z, hz, hi.injective he, hn⟩
    · exact (disjoint_left.1 hd ⟨p, rfl⟩ ⟨_, he⟩).elim
  · rintro _ (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩) q hq
    · exact ⟨w, hw, rfl⟩
    · exact (disjoint_left.1 hd hq ⟨_, rfl⟩).elim

end Figures

section Graphs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- A diffeomorphism carries recoloured graphs to recoloured graphs. -/
theorem IsRecoloured.mapDiffeomorph {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H]
    [TopologicalSpace H'] {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
    {M N : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N] {o : Manifold.Orientation I M}
    {o' : Manifold.Orientation I' N} {T : InManifold (RetractPair C) o}
    (hT : IsRecoloured T.figure) (f : M ≃ₘ^∞⟮I, I'⟯ N) (hf : o.Preserves o' f) :
    IsRecoloured (T.mapDiffeomorph f hf).figure := by
  refine hT.of_isOpenEmbedding f.symm.toHomeomorph.isOpenEmbedding
    (f.symm.surjective.range_eq ▸ isClosed_univ) (fun p => ⟨?_, ?_⟩) ?_ fun w hw q _ => ?_
  · rintro ⟨_, ⟨z, hz, rfl⟩, rfl, hi⟩
    exact ⟨z, hz, (f.symm_apply_apply _).symm, hi⟩
  · rintro ⟨z, hz, he, hi⟩
    exact ⟨_, ⟨z, hz, rfl⟩, (congrArg f he).trans (f.apply_symm_apply p), hi⟩
  · rintro _ ⟨w, hw, rfl⟩
    have e : (f.symm ∘ f ∘ w.1, w.2) = w := Prod.ext (funext fun q => f.symm_apply_apply _) rfl
    exact e.symm ▸ hw
  · exact ⟨_, ⟨w, hw, rfl⟩, Prod.ext (funext fun q => f.symm_apply_apply _) rfl⟩

variable {S T : DecoratedSurface (RetractPair C)}

/-- The parts of a recoloured graph are recoloured. -/
theorem IsRecoloured.of_isGluing {A : DecoratedCobordism S DecoratedSurface.empty}
    {B : DecoratedCobordism DecoratedSurface.empty T} {X : DecoratedCobordism S T}
    (hX : IsRecoloured X.graph.figure) (h : A.IsGluing B X) :
    IsRecoloured A.graph.figure ∧ IsRecoloured B.graph.figure := by
  obtain ⟨i, j, hg, hfig, -⟩ := FieldTheoryResults.RTDefect.figure_eq_of_isGluing h rfl
  have hi := hg.continuous_left.isClosedEmbedding hg.injective_left
  have hj := hg.continuous_right.isClosedEmbedding hg.injective_right
  have hr : IsCompl (range i) (range j) := by
    refine ⟨disjoint_left.2 ?_, codisjoint_iff.2 hg.range_union⟩
    rintro _ ⟨p, rfl⟩ ⟨q, he⟩
    exact isEmptyElim ((hg.eq_iff p q).1 he.symm).choose
  rw [hfig] at hX
  exact ⟨hX.of_sup ⟨hi.isEmbedding, hr.eq_compl ▸ hj.isClosed_range.isOpen_compl⟩ hi.isClosed_range
      hr.disjoint,
    (sup_comm (A.graph.figure.map i) _ ▸ hX).of_sup
      ⟨hj.isEmbedding, hr.symm.eq_compl ▸ hi.isClosed_range.isOpen_compl⟩ hj.isClosed_range
      hr.disjoint.symm⟩

end Graphs

variable {k : Type v} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RigidCategory C] [IsAlgClosed k] {θ : 𝟭 C ≅ 𝟭 C} {D : k}

/-- **The two images of a closed cobordism have one number.** -/
theorem closedValue_small_eq_big (hθ : TensorCat.IsModular k θ)
    (hD : D ^ 2 = TensorCat.premodularDim k θ) (Z : RTTheory k θ D)
    (X : DecoratedCobordism (DecoratedSurface.empty : DecoratedSurface (RetractPair C))
      DecoratedSurface.empty) (hX : IsRecoloured X.graph.figure) :
    Z.unit.hom ≫ Z.map (cobordism (isStrictOnObjects_small C) X (marks_empty _) (marks_empty _)) ≫
        Z.unit.inv =
      Z.unit.hom ≫ Z.map (cobordism (isStrictOnObjects_big C) X (marks_empty _) (marks_empty _)) ≫
        Z.unit.inv := by
  have hZ := Z.isGraphTQFT.1
  revert hX
  induction X using closed_induction with
  | hempty Y hY =>
    intro _
    obtain ⟨c, hc⟩ := MappingCylinder.exists_weightFactor hZ
    exact (map_of_isEmpty hZ (fun X n => hc X n)
      (cobordism (isStrictOnObjects_small C) Y (marks_empty _) (marks_empty _)) hY).trans
      (map_of_isEmpty hZ (fun X n => hc X n)
        (cobordism (isStrictOnObjects_big C) Y (marks_empty _) (marks_empty _)) hY).symm
  | hconn Y hY =>
    intro hrec
    have : Nonempty Y.toBordismB.carrier := hY.toNonempty
    obtain ⟨T, hT⟩ := Y.exists_hasClosedGraph
    obtain ⟨T₁, hT₁, -, hval₁⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      (cobordism (isStrictOnObjects_small C) Y (marks_empty _) (marks_empty _)) hY
    obtain ⟨T₂, hT₂, -, hval₂⟩ := SkeinStructure.IsGraphTQFT.closed_weightless Z.isGraphTQFT
      (cobordism (isStrictOnObjects_big C) Y (marks_empty _) (marks_empty _)) hY
    obtain rfl : T₁ = mapGraph (isStrictOnObjects_small C) T :=
      InManifold.ext_figure (Eq.trans hT₁ (hasClosedGraph (isStrictOnObjects_small C) hT).symm)
    obtain rfl : T₂ = mapGraph (isStrictOnObjects_big C) T :=
      InManifold.ext_figure (Eq.trans hT₂ (hasClosedGraph (isStrictOnObjects_big C) hT).symm)
    let U : TopologicalSpace.Opens Y.toBordismB.carrier := ⊤
    obtain ⟨N, hN, f₀, hf₀⟩ := BordismB.exists_partModel Y.toBordismB U isClosed_univ
      (connectedSpace_iff_univ.1 hY)
    have : Nonempty U := ⟨⟨Classical.arbitrary _, trivial⟩⟩
    let d : U ≃ₘ^∞⟮𝓡∂ (2 + 1), 𝓡∂ (2 + 1)⟯ Y.toBordismB.carrier :=
      IsLocalDiffeomorph.diffeomorphOfBijective (Manifold.isLocalDiffeomorph_subtype_val U)
        ⟨Subtype.val_injective, fun x => ⟨⟨x, trivial⟩, rfl⟩⟩
    have hd : (Y.toBordismB.orientation.restrictOpens U).Preserves Y.toBordismB.orientation d :=
      Y.toBordismB.orientation.restrictOpens_preserves U
    let f := d.symm.trans f₀
    have hf : Y.toBordismB.orientation.Preserves N.orientation f := fun x =>
      (hf₀ (d.symm x)).comp (hd.diffeomorph_symm x) (f₀.mdifferentiable (by simp) _)
        (d.symm.mdifferentiable (by simp) _)
    have hrec' : IsRecoloured T.figure := hT ▸ hrec
    obtain ⟨z, hz₁, hz₂⟩ := exists_isGraphInvariant hθ hD (T.mapDiffeomorph f hf)
      (hrec'.mapDiffeomorph f hf)
    rw [Recolour.mapGraph_mapDiffeomorph, isGraphInvariant_mapDiffeomorph_iff] at hz₁ hz₂
    exact (hval₁ z hz₁).trans (hval₂ z hz₂).symm
  | hglue P Q Y hg hP hQ =>
    intro hY
    obtain ⟨h₁, h₂⟩ := hY.of_isGluing hg
    replace hP := (cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1 (hP h₁))
    replace hQ := (cancel_mono Z.unit.inv).1 ((cancel_epi Z.unit.hom).1 (hQ h₂))
    have e := hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_small C) (hA := marks_empty _)
      (hB := marks_empty _) (hC := marks_empty _) hg)
    have e' := hZ.map_comp _ _ _ (isGluing (isStrictOnObjects_big C) (hA := marks_empty _)
      (hB := marks_empty _) (hC := marks_empty _) hg)
    exact congrArg (fun φ => Z.unit.hom ≫ φ ≫ Z.unit.inv)
      (e.trans ((congr (congrArg CategoryStruct.comp hP) hQ).trans e'.symm))

end FurtherTheorems.GeneralisedOrbifolds.RetractPair

end
