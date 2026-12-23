/-
Floer vertices on a given diagram of a rational homology sphere.
-/
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerTheory.HFInvariance.Proofs.DiagramData
import Canon.Lemmas.FloerTheory.InvolutiveCobordism.Proofs.BasedDiagrams
import Canon.Lemmas.FloerTheory.TorsionGrading.Proofs.Indeterminacy
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ReadFamilies
import Canon.Lemmas.FurtherProofs.FloerNaturality.Readings.Proofs.Marking
import Canon.Lemmas.FurtherProofs.FloerNaturality.Sides.Proofs.ComplexReading
import Canon.Lemmas.FurtherProofs.FloerNaturality.Surgeries.Proofs.SurgeryPairs

/-!
# Vertices on a given diagram

A pointed diagram of a based three-manifold has analytic data, and a diffeomorphism of the manifold
moves its basepoint to that of the manifold.  Over a rational homology sphere the diagram is
admissible for all `Spin^c` structures, and all generators have the label zero.  So one diagram with
one path is a vertex for all structures, with the same pair of handlebodies.

## Main definitions

* `FurtherProofs.FloerNaturality.CommonDiagram`: one diagram for all structures.

## Main results

* `FurtherProofs.FloerNaturality.exists_analyticDiagram_of_isDiagramOf`: analytic data;
* `FurtherProofs.FloerNaturality.nonempty_commonDiagram`: the vertices.
-/

noncomputable section

open Set Function Canon HeegaardFloer FloerAnalysis Bruschlinsky
open FloerTheory FloerTheory.InvolutiveCobordism
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

open BasedSurface

variable {X : BasedThreeManifold} {D : PointedDiagram} {F : BasedSurface}

/-- **Analytic data at the basepoint** exist over every diagram of a based manifold. -/
theorem exists_analyticDiagram_of_isDiagramOf (hk : D.k = 1) (hD : D.IsDiagramOf X.orientation)
    (m : Fin D.k) : ∃ (E : AnalyticDiagram X.orientation)
      (φ : E.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ D.Surface) (h : E.genus + 1 - 1 = D.d),
      E.inclusion E.basepoint = X.basepoint ∧ IsOrientationPreservingOn φ univ ∧
        φ E.basepoint = D.w m ∧ (∀ i, φ ∘ E.lower i = D.lower (Fin.cast h i)) ∧
        ∀ i, φ ∘ E.upper i = D.upper (Fin.cast h i) := by
  obtain ⟨H₁, H₂, ι, h⟩ := hD
  have key : ∀ {g k : ℕ}, k = 1 → ∀ {α β : Fin (g + k - 1) → Circle → X.carrier}
      {w : Fin k → X.carrier} (m : Fin k),
      IsComplexHeegaardDiagram X.orientation g k H₁ H₂ α β w ι →
        ∃ (E : AnalyticDiagram X.orientation) (h : E.genus + 1 - 1 = g + k - 1),
          E.lowerBody = H₁ ∧ E.inclusion E.basepoint = w m ∧
            (∀ i, E.inclusion ∘ E.lower i = α (Fin.cast h i)) ∧
            ∀ i, E.inclusion ∘ E.upper i = β (Fin.cast h i) := by
    rintro g _ rfl α β w m h
    rw [show w = fun _ => w m from funext fun i => congrArg w (Subsingleton.elim i m)] at h
    obtain ⟨E, rfl, h₁, -, hw, hα, hβ⟩ := exists_analyticDiagram_of_isComplexHeegaardDiagram h
    exact ⟨E, rfl, h₁, hw, congrFun (eq_of_heq hα), congrFun (eq_of_heq hβ)⟩
  obtain ⟨E, hg, h₁, hw, hα, hβ⟩ := key hk m h
  have hE := E.isDiagram.complexStructure
  have hinj := h.complexStructure.isEmbedding.injective
  have hd : E.genus + 1 - 1 = D.d := hg.trans D.genus_add_k_sub_one
  have hside : MOV.IsSide (M := X.toClosed) (interior E.lowerBody) :=
    BP.isSide_interior_fst hE.isHeegaardSplitting hE.contMDiff hE.isEmbedding
      hE.injective_mfderiv hE.range_eq
  have hpE := MOV.isPlaced_of_isComplexHeegaardDiagram (M := X.toClosed)
    (D := AnalyticBridge.pointed E (hd ▸ D.d_pos)) E.isDiagram
  have hpD := MOV.isPlaced_of_isComplexHeegaardDiagram (M := X.toClosed) h
  rw [← h₁] at hpD
  obtain ⟨φ, hφ, hι⟩ := MOV.exists_diffeomorph_of_isPlaced_isSide hside hpE hpD
  obtain ⟨ψ, hψ, ho⟩ := exists_move_to_basepoint X (E.inclusion E.basepoint)
  exact ⟨pushforwardDiagram E ψ ho, φ, hd, hψ, hφ, hinj ((hι _).trans hw),
    fun i => funext fun t => hinj ((hι _).trans (congrFun (hα i) t)),
    fun i => funext fun t => hinj ((hι _).trans (congrFun (hβ i) t))⟩

variable (X) in
/-- A diagram of a based manifold with the pair of handlebodies `P` and a path, which is a vertex
for all `Spin^c` structures. -/
structure CommonDiagram (f : Flavour) (P : BodyPair F) where
  /-- The diagram. -/
  diagram : AnalyticDiagram X.orientation
  /-- The path. -/
  path : diagram.StructurePath
  inclusion_basepoint : diagram.inclusion diagram.basepoint = X.basepoint
  isAdmissible (s : X.SpinClass) : diagram.IsAdmissibleFor f s
  mem_genericPaths : path ∈ FloerAnalysis.GenericPaths diagram
  /-- The surface of the diagram, read on the based surface. -/
  chart : diagram.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F
  isDiagramPair (s : X.SpinClass) : IsDiagramPair s diagram chart P

/-- **The vertices of a diagram**: a diagram of a rational homology sphere whose circles are
complete systems of the handlebodies of a pair gives vertices with this pair, one for each
structure, with one path. -/
theorem nonempty_commonDiagram (hY : Manifold3.IsRationalHomologySphere (𝓡 3) X.carrier)
    (hk : D.k = 1) (hD : D.IsDiagramOf X.orientation) {m : Fin D.k}
    {d : D.Surface ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ F} (hd : F.IsReadOn (D.w m) d) {P : BodyPair F}
    (hP : P.IsTorsion) (hl : P.lower.IsReadBy d D.lower) (hu : P.upper.IsReadBy d D.upper)
    (f : Flavour) : Nonempty (CommonDiagram X f P) := by
  obtain ⟨E, φ, h, hb, hφ, hw, hα, hβ⟩ := exists_analyticDiagram_of_isDiagramOf hk hD m
  obtain ⟨J, hJ⟩ := GenericPaths.nonempty_genericPaths E
  have hE : 0 < E.genus := by
    have := D.d_pos
    omega
  have key : ∀ {V : Body F} {γ : Fin D.d → Circle → D.Surface}
      {γ' : Fin (E.genus + 1 - 1) → Circle → E.Surface}, V.IsReadBy d γ →
        (∀ i, φ ∘ γ' i = γ (Fin.cast h i)) → V.IsReadBy (φ.trans d) γ' := fun {_ _ γ'} hV hγ => by
    convert hV.comp_symm (d := φ.trans d) h with i
    rw [← hγ]
    funext t
    exact (φ.symm_apply_apply (γ' i t)).symm.trans (congrArg φ.symm (d.symm_apply_apply _).symm)
  refine ⟨⟨E, J, hb, fun s => RationalGrading.isAdmissibleFor hY E f s, hJ, φ.trans d, fun s =>
    ⟨(hw.symm ▸ hd).comp hφ, key hl hα, key hu hβ, 0, hP.label_eq,
      fun x hx ψ μ n p _ hμ hn _ => ?_⟩⟩⟩
  rw [map_zero, map_zero]
  exact TorsionGrading.shiftedIndex_loop_eq_zero
    (hasTorsionChernClass_of_isRationalHomologySphere _ hY s) E hx hE hμ
    ((hn _ (RationalGrading.basepoint_mem_offCurves E) _).2 rfl)

end FurtherProofs.FloerNaturality

end
