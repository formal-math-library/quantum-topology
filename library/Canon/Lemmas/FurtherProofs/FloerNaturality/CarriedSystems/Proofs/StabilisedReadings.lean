/-
The chain map of a stabilisation, read in two transitive systems.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.CarriedClasses
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.DiagramNecks
import Canon.Lemmas.FurtherProofs.FloerNaturality.CarriedSystems.Proofs.NeckReadings
import Canon.Lemmas.FurtherProofs.FloerNaturality.ShortNecks.Proofs.OfficialStabilisation

/-!
# Stabilisations in transitive systems

The complex of an analytic diagram is read in a transitive system over a pointed diagram, and a disc
there is carried to the disc of a stabilisation.  With a torus in the place of the disc there is a
second system.  The complex of the stabilised diagram is read in it, and the chain map of the
stabilisation is the bend morphism.

## Main results

* `FurtherProofs.FloerNaturality.isReadVertex_bend`: the reading of the stabilised diagram.
* `FurtherProofs.FloerNaturality.exists_stabilisation_comp`: the chain map.
-/

open CategoryTheory Set Function Metric Filter HeegaardFloer FloerAnalysis
open FurtherTheory.FloerNaturality FloerAnalysis.Stab FloerAnalysis.FlavourLevels
open FloerAnalysis.PairBlend
open FloerAnalysis.Isotopy (IsDiagramFamily withCircles)
open scoped Manifold ContDiff ENNReal NNReal Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold}

/-- The markings of a diagram are carried back. -/
theorem IsDiagramMarking.of_carried {P Q : PointedDiagram} {D : AnalyticDiagram X.orientation}
    {Φ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ Q.Surface} (C : IsCarriedDiagram P Q Φ)
    {κ : Q.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface} (H : IsDiagramMarking Q D κ) :
    IsDiagramMarking P D (Φ.trans κ) where
  orientation := MarkedSurface.isOrientationPreservingOn
    (markedThrough C.surface ⟨D.Surface, κ, H.orientation⟩)
  basepoint m := (congrArg κ (C.basepoint m ⟨0, C.one' ▸ one_pos⟩)).trans (H.basepoint _)
  lower := by
    have h := congrArg (fun s => (κ '' ·) '' s) C.lower
    simp only [← range_comp] at h
    refine Eq.trans ?_ H.lower
    simp only [comp_def, ← range_comp] at h ⊢
    exact h
  upper := by
    have h := congrArg (fun s => (κ '' ·) '' s) C.upper
    simp only [← range_comp] at h
    refine Eq.trans ?_ H.upper
    simp only [comp_def, ← range_comp] at h ⊢
    exact h

/-- There are long necks. -/
theorem exists_exp_neg_half_lt {δ : ℝ} (hδ : 0 < δ) : ∃ t, 0 ≤ t ∧ Real.exp (-t) / 2 < δ :=
  ⟨max 0 (-Real.log δ), le_max_left _ _, (half_lt_self (Real.exp_pos _)).trans_le
    ((Real.exp_le_exp.2 (neg_le.1 (le_max_right _ _))).trans_eq (Real.exp_log hδ))⟩

section Bend

variable [Fact (1 ≤ (3 : ℝ≥0∞))] {f : Flavour} {s : X.SpinClass}
  {n n' : FloerVertex X f s} {E : PointedDiagram} {N : NeckPlace E} {m : Fin E.k}
  {S : TupleSystem E}
  {Q : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily E) → Set (Fin n) → Set (Fin n) → Prop}
  {a₀ b₀ : CircleFamily E} {c : BoundaryCoordinates E.Surface 1}
  {hc : IsShrunkCoordinate c N.coord (1 / 2)} {S' : TupleSystem (N.model hc)}
  {Q' : ∀ {n : ℕ}, Flavour → (Fin n → CircleFamily (N.model hc)) → Set (Fin n) → Set (Fin n) →
    Prop} {a₀' b₀' : CircleFamily (N.model hc)} {hB : N.Bends hc m S Q a₀ b₀ S' Q' a₀' b₀'}

section Read

variable {u : CircleVertex m f S Q a₀ b₀} {hu : u.IsGood N} {P : PointedDiagram}
  {Φ : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ P.Surface}
  (C : IsCarriedDiagram (hu.place.model hc) P Φ)
  {κ : P.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface} (H : IsDiagramMarking P n'.diagram κ)
  {T : Set P.Generator} (hT : ReadsGenerators n'.diagram s κ T)
  (hS : ∀ x ∈ T, C.symm.generatorEquiv x ∈ hu.gens S')

include hT hS in
/-- The reading of a stabilised diagram on the surface of a neck. -/
theorem isReadVertex_bend : IsReadVertex n' (Φ.trans κ)
    (hu.bend hB ((H.of_carried C).vertexDatum (n := n') (hu.gens S'))) where
  marking := H.of_carried C
  mem x y hy := by
    obtain ⟨e, he⟩ := H.exists_spinEquiv hT
    have h₁ := (he x (e x)).2 rfl
    have h₂ := C.symm.carries_iff.2 (Eq.refl (C.symm.generatorEquiv (e x).1))
    have h₃ := (Carries.symm (h := Φ.symm.toHomeomorph) h₂).trans h₁
    have h₄ : y = (C.symm.generatorEquiv (e x).1).1 :=
      (Carries.symm (h := (Φ.trans κ).toHomeomorph) hy).unique
        (Carries.symm (h := (Φ.trans κ).toHomeomorph) h₃)
    exact h₄ ▸ hS _ (e x).2
  path := ⟨Homeomorph.refl _, ⟨mdifferentiable_id, mdifferentiable_id⟩, fun _ => rfl,
    (H.of_carried C).intertwinesPaths n'.path⟩

end Read

variable {hQ' : IsSidedClass (E := N.model hc) m S' Q'}
  {hR' : HasReferences (E := N.model hc) m Q' a₀' b₀'}
  {ψ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n.diagram.Surface}
  (hψ : IsOrientationPreservingOn ψ univ) (hk : E.k = 1) (hm : ψ (E.w m) = n.diagram.basepoint)
  (hE : E.d = n.diagram.genus + 1 - 1) {hd : 0 < n.diagram.genus + 1 - 1}
  {χ : C(n.diagram.Surface, AddCircle (1 : ℝ)) →+ ℝ}
  (hχ : IsChernFunction n.diagram.inclusion X.orientation s χ)
  (C : IsCarriedSystem (P := AnalyticBridge.pointed n.diagram hd) ψ.symm (0 : Fin 1)
    (spinTuples s n.diagram) (fun {_} => IsGuardedSetting χ (0 : Fin 1) n.diagram.lower
      n.diagram.upper) n.diagram.lower n.diagram.upper m S Q a₀ b₀) (hQ : IsSidedClass m S Q)
  (hn : n.diagram.IsAdmissibleFor f s)
  {Z : StabilisationDatum n.diagram n.path} {ε : Ioo (0 : ℝ) (1 / 4)}
  {J' : n'.diagram.StructurePath} {h : Z.ConnectedSum ε ≃ₜ n'.diagram.Surface}
  (hp : Z.IsPlacedBy ε n'.diagram J' h) (hlong : IsLongNeck Z ε s J')
  {φ : n.Chains →ₗ[ZMod 2] n'.Chains} (hφ : IsStabilisationChainMap n n' Z ε J' φ) (h₀ : _)
  {N₂ : NeckPlace (AnalyticBridge.pointed n.diagram hd)}
  (hN₂ : (N₂.coord.coord 0).source = Z.chart.symm '' ball 0 1 ∧
    ∀ x ∈ (N₂.coord.coord 0).source, N₂.coord.coord 0 x = 4 * Z.chart x) {L : NeckPlace E} {r : ℝ}
  (hr : IsShrunkCoordinate N.coord L.coord r) (hL : IsMatched L.coord N₂.coord ψ)
  (hu : (ownVertex hψ hk hm hE hχ C hQ hn).IsGood N)
  {v' : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀'}
  {g : (ownVertex hψ hk hm hE hχ C hQ hn).complex ⟶ v'.complex}
  (hb : IsBendHom hB hQ' hR' hu v' g)

include hp hlong hφ hN₂ hr hL hb in
/-- **The chain map of a stabilisation is the bend morphism.**  The surface of the stabilised
diagram marks that of the second system, old points as old ones and the circles of the torus as the
new circles, and its complex is read there. -/
theorem exists_stabilisation_comp :
    ∃ (ψ' : ModelSurface c ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface)
      (w : CircleVertex (E := N.model hc) m f S' Q' a₀' b₀') (hw : IsReadVertex n' ψ' w),
      (∀ x ∉ (L.coord.coord 0).source, ψ' (oldMap c x) = h (Z.oldPart ε (ψ x))) ∧
      ψ' '' (newMap c '' range torusLower) = h '' (Z.newPart ε '' range Z.lowerCircle) ∧
      ψ' '' (newMap c '' range torusUpper) = h '' (Z.newPart ε '' range Z.upperCircle) ∧
      VariableComplex.homMk (C := vertexComplex n) (C' := vertexComplex n') φ h₀ ≫ hw.hom hk ≫
          (vertexIso hQ' hR' w v').hom =
        (isReadVertex_ownVertex hψ hk hm hE hχ C hQ hn).hom hk ≫ g := by
  obtain ⟨c₁, hr₁, -⟩ := exists_isShrunkCoordinate N₂.coord N₂.target hr.pos hr.le_one
  let N₁ : NeckPlace (AnalyticBridge.pointed n.diagram hd) :=
    ⟨c₁, hr₁.target, disjoint_source_of_shrunk hr₁ N₂.disjoint⟩
  have hN : IsMatched N.coord N₁.coord ψ := hL.shrunk hr hr₁
  set S₀ : Set (AnalyticBridge.pointed n.diagram hd).Generator :=
    {x | ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1}
  have hS₀ : ∀ x, x ∈ S₀ ↔ ∃ y : n.diagram.spinGenerators s, y.1.1 = x.1 := fun x => Iff.rfl
  obtain ⟨P, B, l₀, hP, hl₀, hl⟩ := exists_isShortNeck_homMk_stabilisation hp hlong N₂ hN₂
    (N₁ := N₁) hr₁ hS₀ (U := {y | 3 ≤ ‖centredLift y‖}) fun _ h => h
  obtain ⟨δ, hδ, hb⟩ := hb _ le_norm_centredLift_mem_nhds B 1 ⟨one_pos, le_rfl⟩ P hP
  obtain ⟨t, ht, htb⟩ := exists_exp_neg_half_lt (lt_min hδ hl₀)
  have hpos : 0 < Real.exp (-t) / 2 := by positivity
  obtain ⟨c', hc', -⟩ := exists_isShrunkCoordinate N₁.coord N₁.target hpos (by
    have := Real.exp_le_one_iff.2 (neg_nonpos.2 ht)
    linarith)
  obtain ⟨κ, H, hread, q, hold, hlower, hupper, hshort, hformula⟩ :=
    hl _ (htb.trans_le (min_le_right _ _)) c' hc'
  have hover := IsShortNeck.isNeckOver_imageCircles (N := hu.place) hψ hk hm hE hc hN ht hc'
    (heq_ownVertex hψ hk hm hE hχ C hQ hn).1 (heq_ownVertex hψ hk hm hE hχ C hQ hn).2 le_rfl hshort
  have hread₀ := isReadVertex_ownVertex hψ hk hm hE hχ C hQ hn
  have C₁ := isCarriedDiagram_diagramPlace (N := hu.place) hψ hk hm hE hc hN ht hc'
  have hS₁ : ∀ x ∈ N₁.generators hc' S₀, C₁.symm.generatorEquiv x ∈ hu.gens S' := fun x hx =>
    mem_gens_of_mem (hB := hB) hread₀ C₁
      (fun hx => carries_diagramPlace (N := hu.place) hψ hk hm hE hc hN ht hc' hx) hS₀ hx
  have hF := N.isDiagramFamily_addCircle hc (ownVertex hψ hk hm hE hχ C hQ hn).isLower
    (ownVertex hψ hk hm hE hχ C hQ hn).isUpper (ownVertex hψ hk hm hE hχ C hQ hn).crosses hu.lower
    hu.upper
  have hord := C₁.symm.hasDomainOrder hS₁ ((hQ'.isSided (hB.pair hu.lower hu.upper
    hu.strong)).isStrong (i := 0) (j := 1) (ha := hF.1) (hb := hF.2.1) (hx := hF.2.2) (by simp)
      (by simp)).2
  have hcl := isClassClosed_of_readsGenerators H rfl hread
  obtain ⟨O, hO, hnear⟩ := hb _ ⟨hpos, htb.trans_le (min_le_left _ _)⟩ _ _ hover
    (C₁.exists_data q.data).choose ((C₁.exists_data q.data).choose_spec.1 q.surface q.path q.isPath)
  obtain ⟨O', hO', hf⟩ :=
    mem_comap.1 (hformula hφ h₀ isDiagramMarking_refl (0 : Fin 1) rfl hcl hord)
  obtain ⟨r₁, hr₁O, hr₁O'⟩ := exists_lowPath_mem (D := N₁.model hc') univ q.isPath
    (inter_mem ((continuous_castPath C₁.d_eq).continuousAt hO) hO')
  let r₂ : LowPath q.data 3 (N₁.generators hc' S₀) q.surface := ⟨r₁.1, r₁.2.1, fun x hx y hy =>
    r₁.2.2 x (image_mono (subset_univ _) hx) y (image_mono (subset_univ _) hy)⟩
  obtain ⟨hσ, h₁⟩ := hf (show r₂ ∈ Subtype.val ⁻¹' O' from hr₁O')
  let ρ : PathDatum (D := hu.place.model hc) (hu.gens S') (markedThrough C₁.surface q.surface) :=
    C₁.datum (S := hu.gens S') (S' := univ) (fun _ _ => trivial) ⟨q.data, r₁⟩
  have hnew : ∀ {V : Set AngleTorus}, Disjoint (torusCoordinates.coord 0).source V →
      ((diagramPlace (N := hu.place) hψ hk hm hE hN ht hc').surface hc).map.trans κ ''
        (newMap c '' V) = (κ ∘ newMap c') '' V := fun {V} hV => by
    refine (image_image _ _ _).trans (image_congr fun y hy => congrArg κ
      (diagramPlace_newMap (N := hu.place) hψ hk hm hE hc hN ht hc' ?_))
    rw [newMap_source c hc.target]
    exact notMem_small_disc torusCoordinates (disjoint_right.1 hV hy)
  refine ⟨_, _, isReadVertex_bend (hB := hB) C₁ H hread hS₁, fun x hx => ?_,
    (hnew disjoint_torusCoord_source.1).trans hlower,
    (hnew disjoint_torusCoord_source.2).trans hupper, ?_⟩
  · refine (congrArg κ (diagramPlace_oldMap (N := hu.place) hψ hk hm hE hc hN ht hc'
      fun h => hx ((hr.mem_source x).1 h).1)).trans (hold _ fun h => hx ?_)
    exact ψ.symm_apply_apply x ▸ hL.symm.mem_source _ h
  · exact IsReadVertex.stabilisation_comp hread₀ C₁
      (fun hx => carries_diagramPlace (N := hu.place) hψ hk hm hE hc hN ht hc' hx) hS₀ hS₁
      ⟨q.data, r₂⟩ ρ rfl isDiagramMarking_refl hk H hread h₁ (hnear ρ.2 hr₁O)
      (isReadVertex_bend (hB := hB) C₁ H hread hS₁) fun p =>
        congrArg κ (Diffeomorph.apply_symm_apply _ p)

end Bend

end FurtherProofs.FloerNaturality

end
