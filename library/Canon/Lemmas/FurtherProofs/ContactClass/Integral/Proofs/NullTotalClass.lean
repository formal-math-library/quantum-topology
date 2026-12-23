/-
Null generators over the integers have class zero in the group of all structures, for generic paths.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.NullGenerators
import Canon.Lemmas.FurtherProofs.ContactClass.Pinned.Proofs.Boundary

/-!
# The class of a null generator in the whole group

The hat group over the integers of a diagram, with all generators, is the sum of the groups of the
`Spin^c` structures.  So if the distinguished generators of a contact structure are null at all
vertices, then the class of the distinguished generator of an admissible contact diagram is zero for
a generic path and every system of orientations.

## Main results

* `FurtherProofs.ContactClass.isGeneratorClass_univ_zero`: from some generators to all.
* `FurtherProofs.ContactClass.holdsForGenericPath_isGeneratorClass_zero`: contact diagrams.
-/

open Set Function HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

/-- A generator whose class is zero in the complex on some generators has the class zero in the
whole complex, if nothing is counted from these generators to others. -/
theorem isGeneratorClass_univ_zero {R G : Type*} [CommRing R] [Finite G] {c : G → G → ℤ → R}
    {S : Set G} (hc : ∀ x ∈ S, ∀ y ∉ S, ∀ n, c x y n = 0) {x : S}
    (h : IsGeneratorClass (c := fun x y : S => c x y) x 0) :
    IsGeneratorClass (c := fun x y : (univ : Set G) => c x y) ⟨x, trivial⟩ 0 := by
  have hL : Flavour.hat.levels.Finite := finite_singleton 0
  let E : S × Flavour.hat.levels → ↥(univ : Set G) × Flavour.hat.levels :=
    fun p => (⟨p.1, trivial⟩, p.2)
  have hinj : Injective (Prod.map Subtype.val id :
      ↥(univ : Set G) × Flavour.hat.levels → G × Flavour.hat.levels) :=
    Subtype.val_injective.prodMap injective_id
  have hd : ∀ v : S × Flavour.hat.levels →₀ R,
      levelDifferential (fun x y : (univ : Set G) => c x y) Flavour.hat.levels (v.mapDomain E) =
        (levelDifferential (fun x y : S => c x y) Flavour.hat.levels v).mapDomain E := fun v => by
    refine Finsupp.mapDomain_injective hinj ?_
    refine (levelDifferential_mapDomain (c := c) (S := univ) hL
      (fun _ _ y hy => absurd (mem_univ y) hy) _).symm.trans ?_
    rw [← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
    exact levelDifferential_mapDomain hL hc v
  have hx : Finsupp.mapDomain E (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) (1 : R)) =
      Finsupp.single (⟨x, trivial⟩, ⟨0, rfl⟩) 1 := Finsupp.mapDomain_single
  obtain ⟨v, hv⟩ := single_mem_range_of_isGeneratorClass h
  have hcyc := hd (Finsupp.single (x, (⟨0, rfl⟩ : Flavour.hat.levels)) 1)
  rw [HasClass.cycle h, hx, Finsupp.mapDomain_zero] at hcyc
  refine (hasClass_zero.iff_of_cycle hcyc).2 ⟨v.mapDomain E, ?_⟩
  rw [hd, hv, hx, sub_zero]

variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {o : Manifold.Orientation (𝓡 3) M} {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}

/-- No disc leads out of a `Spin^c` structure, so none is counted over the integers. -/
theorem integralCount_eq_zero_of_notMem {D : AnalyticDiagram o} {x y : D.Generator}
    {s : Manifold.VectorFieldClass (𝓡 3) M} (hx : x ∈ D.spinGenerators s)
    (hy : y ∉ D.spinGenerators s) (J : D.StructurePath)
    (ε : WhitneyClass (torus (range ∘ D.lower)) (torus (range ∘ D.upper)) x.1 y.1 →
      Set C(Metric.closedBall (0 : ℂ) 1, D.SymProduct) → ℤ) (k : ℤ) :
    AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint J x.1 y.1 ε k = 0 := by
  unfold AnalyticDiagram.integralHomology.count
  split_ifs
  · rfl
  · exact finsum_eq_zero_of_forall_eq_zero fun φ =>
      absurd ((SpinClass.mem_spinGenerators_iff_joined' D hx).2 ⟨φ⟩) hy

/-- A null generator with a class has the class zero among all generators. -/
theorem IsNullGenerator.isGeneratorClass_univ {X : BasedThreeManifold} {s : X.SpinClass}
    {n : FloerVertex X Flavour.hat s} {x : n.diagram.Generator} (h : IsNullGenerator n x)
    (hx : x ∈ n.diagram.spinGenerators s) (or : n.diagram.Orientations)
    {a : n.diagram.integralHomology or n.path Flavour.hat (n.diagram.spinGenerators s)}
    (ha : IsGeneratorClass (⟨x, hx⟩ : n.diagram.spinGenerators s) a) :
    IsGeneratorClass (⟨x, trivial⟩ : (univ : Set n.diagram.Generator))
      (0 : n.diagram.integralHomology or n.path Flavour.hat univ) := by
  obtain rfl := h hx or a ha
  have := AnalyticBridge.finite_generator n.diagram
  exact isGeneratorClass_univ_zero (S := n.diagram.spinGenerators s) (x := ⟨x, hx⟩)
    (c := fun y z : n.diagram.Generator =>
      AnalyticDiagram.integralHomology.count SymmetricProductSpace.mk (range ∘ n.diagram.lower)
        (range ∘ n.diagram.upper) n.diagram.basepoint n.path y.1 z.1
        fun φ O => CoherentOrientation.diskSign or n.path φ O)
    (fun y hy z hz k => integralCount_eq_zero_of_notMem hy hz n.path _ k) ha

/-- **Contact generators that are null.**  If the distinguished generators of the contact diagrams
are null at all vertices, then the class over the integers of that of an admissible contact diagram
is zero for a generic path and every system of orientations. -/
theorem holdsForGenericPath_isGeneratorClass_zero [ConnectedSpace M] {D : AnalyticDiagram (-o)}
    {x : D.Generator} (hx : IsContactDiagram o α D x) (hadm : D.IsAdmissible)
    (h : ∀ s (n : FloerVertex (reversedBased o (D.inclusion D.basepoint)) Flavour.hat s)
      (y : n.diagram.Generator), IsContactDiagram o α n.diagram y → IsNullGenerator n y) :
    D.HoldsForGenericPath fun J => ∀ or : D.Orientations,
      IsGeneratorClass (⟨x, trivial⟩ : (univ : Set D.Generator))
        (0 : D.integralHomology or J Flavour.hat univ) := by
  refine AnalyticDiagram.holdsForGenericPath_mono (holdsForGenericPath_mem_genericPaths D)
    fun J hJ or => ?_
  obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators' D x
  let n : FloerVertex (reversedBased o (D.inclusion D.basepoint)) Flavour.hat s :=
    ⟨D, J, rfl, ⟨fun h => absurd h (by simp [Flavour.hat]),
      fun _ => AnalyticAdmissible.isWeaklyAdmissible_of_isAdmissible hadm s⟩, hJ⟩
  obtain ⟨e, he, -⟩ :=
    FloerTheory.ContactClass.existsUnique_isGeneratorClass_integral n x hx hadm hs or
  exact (h s n x hx).isGeneratorClass_univ hs or he

end FurtherProofs.ContactClass

end
