/-
Records of one embedded diagram reach one another when deformations follow smooth families.
-/
import Canon.Lemmas.FurtherTheory.FloerNaturality.Proofs.SameStructure
import Canon.Lemmas.FloerAnalysis.Naturality.Proofs.CircleStep
import Canon.Lemmas.HeegaardFloer.Invariance.Proofs.StageSurface
import Canon.Lemmas.FurtherProofs.FloerNaturality.DeformationEdges.HasDeformation
import Canon.Lemmas.FurtherProofs.FloerNaturality.Joined.Proofs.RecordFamily
import Canon.Lemmas.FurtherProofs.FloerNaturality.MarkedData.ImageGenerators

/-!
# Records of one embedded diagram

Two records of one embedded diagram have the same surface with two complex structures.  Both are
sphere-free at the generators, so a chain of smooth families of sphere-free structures joins them.
If generic deformations lead between the members of every such family that are near each other,
then edges lead from every vertex on the one record to every vertex on the other.

## Main results

* `FurtherProofs.FloerNaturality.exists_isImageDiagram`: the surfaces of two records.
* `FurtherProofs.FloerNaturality.hasRecordEdges_of_hasDeformation`: the edges.
-/

open Set Filter Function HeegaardFloer FloerAnalysis FurtherTheory.FloerNaturality
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {X : BasedThreeManifold} {f : Flavour} {s : X.SpinClass}

/-- **Two records of one embedded diagram have one surface**: the identity of the embedded surface
is an orientation preserving diffeomorphism of the two. -/
theorem exists_isImageDiagram {A : MOV.Stage X.toClosed} {n n' : FloerVertex X f s}
    (h : A.IsOver n.diagram) (h' : A.IsOver n'.diagram) :
    ∃ φ : n.diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ n'.diagram.Surface,
      IsOrientationPreservingOn φ univ ∧
        IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n'.diagram
          φ.toHomeomorph := by
  have hg := IsDiagramOverStage.genus_pos h.isDiagramOverStage
  have hg' := IsDiagramOverStage.genus_pos h'.isDiagramOverStage
  have hid : ∀ t : Set X.carrier, (Diffeomorph.refl (𝓡 3) X.carrier ∞) '' t = t := image_id
  have hside : (n'.stage hg').side = (n.stage hg).side :=
    congrArg interior (h'.lowerBody_eq.trans h.lowerBody_eq.symm)
  obtain ⟨φ, hφ, he⟩ := MOV.exists_diffeomorph_of_isPlaced_isSide (n.isOver_stage hg).isSide
    (n.stage hg).placed (hside ▸ (n'.stage hg').placed)
  refine ⟨φ, hφ, h'.isDiagramOverStage.1.trans h.isDiagramOverStage.1.symm,
    (hid _).trans (h.lowerBody_eq.trans h'.lowerBody_eq.symm),
    (hid _).trans (h.upperBody_eq.trans h'.upperBody_eq.symm), funext he,
    (congrArg range (funext fun i => hid _)).trans (h.lower_eq.trans h'.lower_eq.symm),
    (congrArg range (funext fun i => hid _)).trans (h.upper_eq.trans h'.upper_eq.symm),
    n'.diagram.isDiagram.complexStructure.isEmbedding.injective ((he _).trans ?_)⟩
  exact n.inclusion_basepoint.trans n'.inclusion_basepoint.symm

section Diagrams

variable {D E : AnalyticDiagram X.orientation}

/-- The complex structure of another record of the embedded diagram is sphere-free at the
generators. -/
theorem isSphereFree_of_isImageDiagram {φ : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ E.Surface}
    (hφ : IsOrientationPreservingOn φ univ)
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E φ.toHomeomorph) :
    (⟨E.Surface, φ, hφ⟩ : MarkedSurface D.Surface).IsSphereFree (crossingTuples D) := by
  -- the number of points has two names
  have key : ∀ {d : ℕ}, E.genus + 1 - 1 = d → ∀ (q : Fin d → E.Surface) (y : E.Generator)
      (σ : Fin (E.genus + 1 - 1) ≃ Fin d), SymmetricProductSpace.mk (q ∘ σ) = y.1 →
      ∀ u v : ℂ → SymmetricProductSpace E.Surface d, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) u →
        MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin d → ℂ) v → (∀ z : ℂ, z ≠ 0 → u z = v z⁻¹) →
        u 0 = SymmetricProductSpace.mk q → ∀ z, u z = u 0 := by
    rintro _ rfl q y σ hy u v hu hv huv h0
    refine E.sphere_eq_const u v hu hv huv ?_
    rw [h0, (SymmetricProductSpace.mk_eq_mk_iff q (q ∘ σ)).2 ⟨σ, rfl⟩, hy]
    exact y.2
  intro c hc u v hu hv huv h0
  obtain ⟨y, p, σ, hp, hy⟩ := exists_carries hI ⟨_, hc⟩
  obtain ⟨τ, rfl⟩ := (SymmetricProductSpace.mk_eq_mk_iff c p).1 hp.symm
  refine key (by rw [hI.1]) (φ ∘ c) y (σ.trans τ) hy u v hu hv huv h0

variable (hd : 0 < D.genus + 1 - 1)

/-- A record over a marked surface records every diagram that the diagram records. -/
theorem isImageDiagram_record {h : D.Surface ≃ₜ E.Surface}
    (hI : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) D E h) {Y : MarkedSurface D.Surface}
    (hY : Y.IsSphereFree (crossingTuples D)) {k : Y.Carrier ≃ₜ E.Surface}
    (hk : ∀ x, k (Y.map x) = h x) :
    IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) (record D hd Y hY) E k := by
  obtain ⟨hg, hlow, hup, hinc, hα, hβ, hz⟩ := hI
  refine ⟨hg, hlow, hup, funext fun y => ?_, ?_, ?_, (hk _).trans hz⟩
  · obtain ⟨x, rfl⟩ := Y.map.surjective y
    exact (congrArg E.inclusion (hk x)).trans ((congrFun hinc x).trans
      (congrArg D.inclusion (Y.map.symm_apply_apply x)).symm)
  · rw [← hα]
    exact congrArg range (funext fun i => congrArg (image _)
      (congrArg range (inclusion_comp_record D hd hY (D.lower i))))
  · rw [← hβ]
    exact congrArg range (funext fun i => congrArg (image _)
      (congrArg range (inclusion_comp_record D hd hY (D.upper i))))

end Diagrams

section Vertices

variable (n : FloerVertex X f s) (hd : 0 < n.diagram.genus + 1 - 1)

/-- A vertex on the record over a marked surface. -/
def recordVertex (Y : MarkedSurface n.diagram.Surface)
    (hY : Y.IsSphereFree (crossingTuples n.diagram)) : FloerVertex X f s where
  diagram := record n.diagram hd Y hY
  path := (FloerTheory.GenericPaths.nonempty_genericPaths (record n.diagram hd Y hY)).some
  inclusion_basepoint := (congrArg n.diagram.inclusion (Y.map.symm_apply_apply _)).trans
    n.inclusion_basepoint
  isAdmissible := (isAdmissibleFor_record_iff n.diagram hd hY).2 n.isAdmissible
  mem_generic := (FloerTheory.GenericPaths.nonempty_genericPaths _).some_mem

variable {n hd}

/-- Generic deformations are followed by edges. -/
theorem isReachable_recordVertex {Y Z : MarkedSurface n.diagram.Surface}
    {hY : Y.IsSphereFree (crossingTuples n.diagram)}
    {hZ : Z.IsSphereFree (crossingTuples n.diagram)}
    (h : HasDeformation (record n.diagram hd Y hY) (record n.diagram hd Z hZ)) :
    (recordVertex n hd Y hY).IsReachable (recordVertex n hd Z hZ) := by
  obtain ⟨J, hJ, J', hJ', h⟩ := h
  let a : FloerVertex X f s := { recordVertex n hd Y hY with path := J, mem_generic := hJ }
  let b : FloerVertex X f s := { recordVertex n hd Z hZ with path := J', mem_generic := hJ' }
  have ha : (recordVertex n hd Y hY).IsReachable a := FloerVertex.isReachable_of_diagram_eq rfl
  have hb : b.IsReachable (recordVertex n hd Z hZ) := FloerVertex.isReachable_of_diagram_eq rfl
  exact ha.trans (.trans (.of_move (.deformation a b h)) hb)

end Vertices

/-- **Records of one embedded diagram reach one another**, when generic deformations lead between
the members of every smooth family of complex structures that are near each other. -/
theorem hasRecordEdges_of_hasDeformation {X : BasedThreeManifold} (f : Flavour) (s : X.SpinClass)
    (H : ∀ (D : AnalyticDiagram X.orientation) (hd : 0 < D.genus + 1 - 1)
      (Z : ℝ → MarkedSurface D.Surface) (hs : ∀ t, (Z t).IsSphereFree (crossingTuples D)),
      IsSurfaceFamily univ (fun t => (Z t).map) → ∀ᶠ t in 𝓝 0,
        HasDeformation (record D hd (Z 0) (hs 0)) (record D hd (Z t) (hs t)) ∧
        HasDeformation (record D hd (Z t) (hs t)) (record D hd (Z 0) (hs 0))) :
    HasRecordEdges X f s := by
  refine ⟨FloerTheory.GenericPaths.nonempty_genericPaths, fun A n n' hn hn' => ?_⟩
  have hg := IsDiagramOverStage.genus_pos hn.isDiagramOverStage
  have hd : 0 < n.diagram.genus + 1 - 1 := by omega
  -- along one family
  have hfam : ∀ (Z : ℝ → MarkedSurface n.diagram.Surface)
      (hs : ∀ t, (Z t).IsSphereFree (crossingTuples n.diagram)),
      IsSurfaceFamily univ (fun t => (Z t).map) → ∀ t t',
        (recordVertex n hd (Z t) (hs t)).IsReachable (recordVertex n hd (Z t') (hs t')) ∧
        (recordVertex n hd (Z t') (hs t')).IsReachable (recordVertex n hd (Z t) (hs t)) := by
    intro Z hs hZ t t'
    refine isPreconnected_univ.induction₂ (fun t t' =>
        (recordVertex n hd (Z t) (hs t)).IsReachable (recordVertex n hd (Z t') (hs t')) ∧
        (recordVertex n hd (Z t') (hs t')).IsReachable (recordVertex n hd (Z t) (hs t)))
      (fun t _ => ?_) (fun _ _ _ _ _ _ h h' => ⟨h.1.trans h'.1, h'.2.trans h.2⟩)
      (fun _ _ _ _ h => h.symm) (mem_univ t) (mem_univ t')
    have h := H n.diagram hd (fun u => Z (t + u)) (fun u => hs (t + u))
      (hZ.comp (B' := univ) (c := fun u => t + u) (contDiff_const.add contDiff_id).contDiffOn
        (mapsTo_univ _ _))
    rw [nhdsWithin_univ]
    have ht : Tendsto (fun t' => t' - t) (𝓝 t) (𝓝 0) := by
      simpa using (continuous_sub_right t).tendsto t
    filter_upwards [ht.eventually h] with t' h'
    simp only [add_zero, add_sub_cancel] at h'
    exact ⟨isReachable_recordVertex h'.1, isReachable_recordVertex h'.2⟩
  -- along a chain of families
  have hchain : ∀ Y Z : MarkedSurface n.diagram.Surface,
      Relation.EqvGen (MarkedSurface.IsJoined (crossingTuples n.diagram)) Y Z →
      (Y.IsSphereFree (crossingTuples n.diagram) ↔ Z.IsSphereFree (crossingTuples n.diagram)) ∧
        ∀ hY hZ, (recordVertex n hd Y hY).IsReachable (recordVertex n hd Z hZ) ∧
          (recordVertex n hd Z hZ).IsReachable (recordVertex n hd Y hY) := by
    intro Y Z h
    induction h with
    | rel _ _ h =>
      obtain ⟨Z, hZ, rfl, rfl, hs⟩ := h
      exact ⟨iff_of_true (hs 0) (hs 1), fun _ _ => hfam Z hs hZ 0 1⟩
    | refl => exact ⟨Iff.rfl, fun _ _ => ⟨.refl _, .refl _⟩⟩
    | symm _ _ _ ih => exact ⟨ih.1.symm, fun hY hZ => (ih.2 hZ hY).symm⟩
    | trans _ _ _ _ _ ih ih' =>
      exact ⟨ih.1.trans ih'.1, fun hY hZ => ⟨(ih.2 hY (ih.1.1 hY)).1.trans (ih'.2 _ hZ).1,
        (ih'.2 (ih.1.1 hY) hZ).2.trans (ih.2 hY _).2⟩⟩
  obtain ⟨φ, hφ, hI⟩ := exists_isImageDiagram hn hn'
  have hI₀ : IsImageDiagram (Diffeomorph.refl (𝓡 3) X.carrier ∞) n.diagram n.diagram
      (Homeomorph.refl _) :=
    ⟨rfl, image_id _, image_id _, rfl, congrArg range (funext fun _ => image_id _),
      congrArg range (funext fun _ => image_id _), rfl⟩
  have h₀ := isSphereFree_of_isImageDiagram
    (MarkedSurface.refl n.diagram.Surface).isOrientationPreservingOn hI₀
  have h₁ := isSphereFree_of_isImageDiagram hφ hI
  have e₀ : n.IsReachable (recordVertex n hd (MarkedSurface.refl _) h₀) :=
    isReachable_of_isImageDiagram (isImageDiagram_symm
      (isImageDiagram_record hd hI₀ h₀ (k := Homeomorph.refl _) fun _ => rfl))
      mdifferentiable_id mdifferentiable_id
  have e₁ : (recordVertex n hd _ h₁).IsReachable n' :=
    isReachable_of_isImageDiagram (isImageDiagram_record hd hI h₁ (k := Homeomorph.refl _)
      fun _ => rfl) mdifferentiable_id mdifferentiable_id
  exact e₀.trans (((hchain _ _ (MarkedSurface.eqvGen_isJoined
    (AnalyticBridge.pointed n.diagram hd).isOfType (finite_crossingTuples _)
      (fun _ => injective_of_mem_crossingTuples _) h₀ h₁)).2 h₀ h₁).1.trans e₁)

end FurtherProofs.FloerNaturality

end
