/-
Relations between the vertices on one embedded diagram.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.DeformationEdges.Proofs.RecordEdges

/-!
# Vertices on one embedded diagram

Two vertices on one embedded diagram have one surface with two complex structures, and a chain of
smooth families of complex structures joins them.  So a transitive relation holds between them if it
holds for images under the identity, for two paths of one diagram, and for nearby members of every
smooth family.

## Main results

* `FurtherProofs.FloerNaturality.rel_of_isOver`: vertices over one stage are related.
-/

open Set Filter HeegaardFloer FloerAnalysis FloerAnalysis.MOV FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass} {A : Stage X.toClosed}

/-- A record over a marked surface is over the stage of the diagram. -/
theorem isOver_record {D : AnalyticDiagram X.orientation} (h : A.IsOver D)
    (hd : 0 < D.genus + 1 - 1) {Y : MarkedSurface D.Surface}
    (hY : Y.IsSphereFree (crossingTuples D)) : A.IsOver (record D hd Y hY) where
  lowerBody_eq := h.lowerBody_eq
  upperBody_eq := h.upperBody_eq
  lower_eq := by
    convert h.lower_eq using 3 with i
    exact congrArg range (inclusion_comp_record D hd hY (D.lower i))
  upper_eq := by
    convert h.upper_eq using 3 with i
    exact congrArg range (inclusion_comp_record D hd hY (D.upper i))
  basepoint_eq := h.basepoint_eq.trans
    (congrArg (fun p => {D.inclusion p}) (Y.map.symm_apply_apply D.basepoint).symm)

/-- **Vertices over one stage are related** by a transitive relation that holds for images under the
identity, for two paths of one diagram, and both ways for nearby members of every smooth family of
complex structures. -/
theorem rel_of_isOver {R : FloerVertex X f s → FloerVertex X f s → Prop}
    (trans : ∀ {n n' n''}, R n n' → R n' n'' → R n n'')
    (of_isImage : ∀ {n n'}, A.IsOver n.diagram → A.IsOver n'.diagram →
      n.IsImage (BasedDiffeomorphism.id X) n' → R n n')
    (of_diagram_eq : ∀ {n n'}, A.IsOver n.diagram → n.diagram = n'.diagram → R n n')
    {n n' : FloerVertex X f s} (hn : A.IsOver n.diagram) (hn' : A.IsOver n'.diagram)
    (near : ∀ (hd : 0 < n.diagram.genus + 1 - 1) {Z : ℝ → MarkedSurface n.diagram.Surface}
      (hs : ∀ t, (Z t).IsSphereFree (crossingTuples n.diagram)),
      IsSurfaceFamily univ (fun t => (Z t).map) → ∀ᶠ t in 𝓝 0,
        R (recordVertex n hd (Z 0) (hs 0)) (recordVertex n hd (Z t) (hs t)) ∧
          R (recordVertex n hd (Z t) (hs t)) (recordVertex n hd (Z 0) (hs 0))) : R n n' := by
  have hg := IsDiagramOverStage.genus_pos hn.isDiagramOverStage
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  let V (Y : MarkedSurface n.diagram.Surface) (hY : Y.IsSphereFree (crossingTuples n.diagram)) :=
    recordVertex n hd Y hY
  -- one complex structure
  have hsame : ∀ {n n' : FloerVertex X f s} {h : n.diagram.Surface ≃ₜ n'.diagram.Surface},
      A.IsOver n.diagram → A.IsOver n'.diagram →
      IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram h →
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h → MDifferentiable 𝓘(ℂ) 𝓘(ℂ) h.symm → R n n' := by
    intro n n' h hn hn' hI h1 h2
    obtain ⟨J, hJ, J', hJ', hJJ⟩ := exists_intertwinesPaths hI h1 h2
    let m : FloerVertex X f s := { n with path := J, mem_generic := hJ }
    let m' : FloerVertex X f s := { n' with path := J', mem_generic := hJ' }
    have e1 : R n m := of_diagram_eq hn rfl
    have e2 : R m' n' := of_diagram_eq (n := m') hn' rfl
    exact trans e1 (trans (of_isImage (n := m) (n' := m') hn hn' ⟨h, hI, h1, h2, hJJ⟩) e2)
  -- along one family
  have hfam : ∀ (Z : ℝ → MarkedSurface n.diagram.Surface)
      (hs : ∀ t, (Z t).IsSphereFree (crossingTuples n.diagram)),
      IsSurfaceFamily univ (fun t => (Z t).map) → ∀ t t',
        R (V (Z t) (hs t)) (V (Z t') (hs t')) ∧ R (V (Z t') (hs t')) (V (Z t) (hs t)) := by
    intro Z hs hZ t t'
    refine isPreconnected_univ.induction₂ (fun t t' =>
        R (V (Z t) (hs t)) (V (Z t') (hs t')) ∧ R (V (Z t') (hs t')) (V (Z t) (hs t)))
      (fun t _ => ?_) (fun _ _ _ _ _ _ h h' => ⟨trans h.1 h'.1, trans h'.2 h.2⟩)
      (fun _ _ _ _ h => h.symm) (mem_univ t) (mem_univ t')
    have h := near (Z := fun u => Z (t + u)) hd (fun u => hs (t + u))
      (hZ.comp (B' := univ) (c := fun u => t + u) (contDiff_const.add contDiff_id).contDiffOn
        (mapsTo_univ _ _))
    rw [nhdsWithin_univ]
    have ht : Tendsto (fun t' => t' - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_sub_right t).tendsto t
    filter_upwards [ht.eventually h] with t' h'
    simpa only [add_zero, add_sub_cancel] using h'
  -- along a chain of families
  have hchain : ∀ Y Z : MarkedSurface n.diagram.Surface,
      Relation.EqvGen (MarkedSurface.IsJoined (crossingTuples n.diagram)) Y Z →
      (Y.IsSphereFree (crossingTuples n.diagram) ↔ Z.IsSphereFree (crossingTuples n.diagram)) ∧
        ∀ hY hZ, R (V Y hY) (V Z hZ) ∧ R (V Z hZ) (V Y hY) := by
    intro Y Z h
    induction h with
    | rel _ _ h =>
      obtain ⟨Z, hZ, rfl, rfl, hs⟩ := h
      exact ⟨iff_of_true (hs 0) (hs 1), fun _ _ => hfam Z hs hZ 0 1⟩
    | refl => exact ⟨Iff.rfl, fun hY _ => ⟨of_diagram_eq (isOver_record hn hd hY) rfl,
        of_diagram_eq (isOver_record hn hd hY) rfl⟩⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun hY hZ => (ih.2 hZ hY).symm⟩
    | trans _ _ _ _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hY hZ => ⟨trans (ih.2 hY (ih.1.1 hY)).1 (ih'.2 _ hZ).1,
        trans (ih'.2 (ih.1.1 hY) hZ).2 (ih.2 hY _).2⟩⟩
  obtain ⟨φ, hφ, hI⟩ := exists_isImageDiagram hn hn'
  have hI₀ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n.diagram
      (Homeomorph.refl _) :=
    ⟨rfl, image_id _, image_id _, rfl, congrArg range (funext fun _ => image_id _),
      congrArg range (funext fun _ => image_id _), rfl⟩
  have h₀ := isSphereFree_of_isImageDiagram
    (MarkedSurface.refl n.diagram.Surface).isOrientationPreservingOn hI₀
  have h₁ := isSphereFree_of_isImageDiagram hφ hI
  have e₀ : R n (V (MarkedSurface.refl _) h₀) := hsame hn (isOver_record hn hd h₀)
    (isImageDiagram_symm (isImageDiagram_record hd hI₀ h₀ (k := Homeomorph.refl _) fun _ => rfl))
    mdifferentiable_id mdifferentiable_id
  have e₁ : R (V _ h₁) n' := hsame (isOver_record hn hd h₁) hn'
    (isImageDiagram_record hd hI h₁ (k := Homeomorph.refl _) fun _ => rfl)
    mdifferentiable_id mdifferentiable_id
  exact trans e₀ (trans ((hchain _ _ (MarkedSurface.eqvGen_isJoined
    (AnalyticBridge.pointed n.diagram hd).isOfType (finite_crossingTuples _)
      (fun _ => injective_of_mem_crossingTuples _) h₀ h₁)).2 h₀ h₁).1 e₁)

end FurtherProofs.FloerNaturality

end
