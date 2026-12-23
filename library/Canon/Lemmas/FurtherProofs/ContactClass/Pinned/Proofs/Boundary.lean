/-
Contact generators whose classes vanish at the vertices are boundaries for generic paths.
-/
import Canon.Lemmas.FloerTheory.ContactClass.Proofs.GeneratorClass
import Canon.Lemmas.FloerTheory.GenericPaths.Proofs.Nonempty
import Canon.Lemmas.FloerAnalysis.Diagram.AnalyticAdmissible
import Canon.Lemmas.FloerAnalysis.Flavours.LevelMapLaws
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Vertex
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.ClassPartition
import Canon.Lemmas.FurtherProofs.LightFloer.Proofs.FloerAnalysis.SpinClass.GeneratorClasses

/-!
# Null-homologous contact generators

If at every vertex with a contact diagram the classes on the distinguished generator are zero,
then the distinguished generator of an admissible contact diagram is a boundary for a generic path.

## Main results

* `FurtherProofs.ContactClass.holdsForGenericPath_isBoundaryGenerator`.
-/

open Set Function HeegaardFloer FloerAnalysis FloerAnalysis.FlavourLevels
open scoped Manifold ContDiff Polynomial

noncomputable section

namespace FurtherProofs.ContactClass

section Algebra

variable {R : Type*} [CommRing R] {G : Type*} {c : G → G → ℤ → R}

/-- A generator of the hat complex whose class is zero is a boundary. -/
theorem single_mem_range_of_isGeneratorClass {x : G} (h : IsGeneratorClass (c := c) x 0) :
    Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : R) ∈
      LinearMap.range (levelDifferential c Flavour.hat.levels) := by
  obtain ⟨hx, h0⟩ := h
  have hU : lowerLevel R G Flavour.hat.levels = 0 := Finsupp.lhom_ext fun p r => by
    rw [lowerLevel, Finsupp.linearCombination_single, dif_neg, smul_zero, LinearMap.zero_apply]
    intro h
    have hp : (p.2 : ℤ) = 0 := p.2.2
    have hp' : (p.2 : ℤ) - 1 = 0 := h
    omega
  have hspan := (Submodule.Quotient.mk_eq_zero _).1 h0
  have key : ∀ v ∈ Submodule.span R[X] (Module.AEval'.of (lowerLevel R G Flavour.hat.levels) ''
      (LinearMap.range (levelDifferential c Flavour.hat.levels) : Set _)),
      (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)).symm v ∈
        LinearMap.range (levelDifferential c Flavour.hat.levels) := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨w, hw, rfl⟩ := hv
      rwa [LinearEquiv.symm_apply_apply]
    | zero =>
      rw [map_zero]
      exact Submodule.zero_mem _
    | add v w _ _ hv hw =>
      rw [map_add]
      exact Submodule.add_mem _ hv hw
    | smul P v _ hv =>
      obtain ⟨v, rfl⟩ := (Module.AEval'.of (lowerLevel R G Flavour.hat.levels)).surjective v
      rw [LinearEquiv.symm_apply_apply] at hv
      rw [← Module.AEval.of_aeval_smul, LinearEquiv.symm_apply_apply, hU,
        ← Polynomial.coeff_zero_eq_aeval_zero']
      exact Submodule.smul_mem _ (P.coeff 0) hv
  exact key _ hspan

/-- A generator out of which nothing is counted at multiplicity zero is a cycle of the hat
complex. -/
theorem levelDifferential_hat_single {x : G} (h : ∀ y, c x y 0 = 0) :
    levelDifferential c Flavour.hat.levels
      (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) 1) = 0 := by
  rw [levelDifferential, Finsupp.linearCombination_single, one_smul]
  refine finsum_eq_zero_of_forall_eq_zero fun q => ?_
  have hq : ((q.2 : Flavour.hat.levels) : ℤ) = 0 := q.2.2
  simp only [hq, sub_zero, h q.1, Finsupp.single_zero]

/-- The differential of the complex on some generators is that of the whole complex, if nothing is
counted from these generators to others. -/
theorem levelDifferential_mapDomain [Finite G] {S : Set G} {L : Set ℤ} (hL : L.Finite)
    (hc : ∀ x ∈ S, ∀ y ∉ S, ∀ n, c x y n = 0) (v : S × L →₀ R) :
    levelDifferential c L (Finsupp.mapDomain (Prod.map Subtype.val id) v) =
      Finsupp.mapDomain (Prod.map Subtype.val id)
        (levelDifferential (fun x y : S => c x y) L v) := by
  have hinj : Injective (Prod.map Subtype.val id : S × L → G × L) :=
    Subtype.val_injective.prodMap injective_id
  have hfin : IsSummable c L := fun x y i _ => hL.subset fun k hk => hk.1
  have hfinS : IsSummable (fun x y : S => c x y) L := fun x y => hfin x y
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w hv hw => rw [Finsupp.mapDomain_add, map_add, map_add, Finsupp.mapDomain_add, hv, hw]
  | single p r =>
    obtain ⟨x, i⟩ := p
    rw [Finsupp.mapDomain_single]
    refine Finsupp.ext fun q => ?_
    obtain ⟨y, k⟩ := q
    refine (levelMap_single_apply hfin x.1 i r y k).trans ?_
    by_cases hy : y ∈ S
    · exact ((Finsupp.mapDomain_apply hinj _ (⟨y, hy⟩, k)).trans
        (levelMap_single_apply hfinS x i r ⟨y, hy⟩ k)).symm
    · rw [hc x x.2 y hy, mul_zero, Finsupp.mapDomain_of_notMem_range]
      rintro ⟨q, hq⟩
      have h1 : q.1.1 = y := congrArg Prod.fst hq
      exact hy (h1 ▸ q.1.2)

end Algebra

/-- **A generic path is a path of a vertex.** -/
theorem holdsForGenericPath_mem_genericPaths {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
    {o : Manifold.Orientation (𝓡 3) M} (D : AnalyticDiagram o) :
    D.HoldsForGenericPath fun J => J ∈ GenericPaths D := by
  obtain ⟨U, hU⟩ := FloerTheory.GenericPaths.exists_isNeighbourhoodFor D
  obtain ⟨W, hW, rfl⟩ := hU.1
  have hP : D.HoldsForGenericPath fun J =>
      IsNearlySymmetricPathFor SymmetricProductSpace.mk D.nearDiagonal D.metric J ∧
        ∀ r ∈ Icc (0 : ℝ) 1, J r ∈
          {F | IsNearlySymmetric (range ∘ D.lower) (range ∘ D.upper) D.marked D.nearDiagonal
            D.metric F} ∩ W :=
    ⟨W, hW, hU.2.1.2, univ, IsGδ.univ, dense_univ, fun J _ => ⟨J.2.1, J.2.2⟩⟩
  rcases Nat.eq_zero_or_pos (D.genus + 1 - 1) with hd | hd
  · have : Subsingleton D.SymProduct := by
      refine ⟨fun x y => ?_⟩
      obtain ⟨p, rfl⟩ := SymmetricProductSpace.mk_surjective x
      obtain ⟨q, rfl⟩ := SymmetricProductSpace.mk_surjective y
      exact congrArg _ (funext fun k => (Fin.cast hd k).elim0)
    exact AnalyticDiagram.holdsForGenericPath_mono hP fun J hJ => ⟨hJ.1, ⟨_, hU, hJ.2⟩,
      fun _ _ φ => PointModel.isTransverseClass (d := D.genus + 1 - 1) _ _ _ hd _ φ⟩
  · exact AnalyticDiagram.holdsForGenericPath_mono
      (AnalyticBridge.holdsForGenericPath_and_data hd hP
        (FloerTheory.GenericPaths.holdsForGenericPath_isTransverse (AnalyticBridge.data D hd)))
      fun J hJ => ⟨hJ.1.1, ⟨_, hU, hJ.1.2⟩, hJ.2⟩

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (x : Y) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- **Contact generators with vanishing classes.**  If at every vertex with an admissible contact
diagram the classes on the distinguished generator are zero, then the distinguished generator of an
admissible contact diagram is a boundary for a generic path. -/
theorem holdsForGenericPath_isBoundaryGenerator {D : AnalyticDiagram (-o)} {x : D.Generator}
    (hx : IsContactDiagram o α D x) (hadm : D.IsAdmissible)
    (h : ∀ s (n : FloerVertex (reversedBased o (D.inclusion D.basepoint)) Flavour.hat s)
      (y : n.diagram.Generator), IsContactDiagram o α n.diagram y → n.diagram.IsAdmissible →
        ∀ e, IsVertexClassOn n {y} e → e = 0) :
    D.HoldsForGenericPath fun J =>
      IsBoundaryGenerator (range ∘ D.lower) (range ∘ D.upper) D.basepoint J x := by
  refine AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_mem_genericPaths D)
    fun J hJ => ?_
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators' D x
  let n : FloerVertex (reversedBased o (D.inclusion D.basepoint)) Flavour.hat s :=
    ⟨D, J, rfl, ⟨fun h => absurd h (by simp [Flavour.hat]),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm s⟩, hJ⟩
  obtain ⟨e, he, -⟩ := FloerTheory.ContactClass.existsUnique_isGeneratorClass n x hx hadm hs
  obtain rfl : e = 0 := h s n x hx hadm e (isClassOn_of_isGeneratorClass he rfl)
  have := AnalyticBridge.finite_generator D
  have hL : Flavour.hat.levels.Finite := finite_singleton 0
  obtain ⟨v, hv⟩ := single_mem_range_of_isGeneratorClass he
  refine ⟨levelDifferential_hat_single fun y => hx.levelCount_zero_eq_zero hadm hJ.1 y,
    Finsupp.mapDomain (Prod.map Subtype.val id) v, ?_⟩
  refine (levelDifferential_mapDomain hL (fun x hx y hy k =>
    SpinClass.levelCount_eq_zero_of_notMem_spinGenerators' D hx hy J k) v).trans ?_
  rw [hv, Finsupp.mapDomain_single]
  rfl

end FurtherProofs.ContactClass
