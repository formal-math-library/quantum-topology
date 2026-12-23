/-
The bundle of the sections of the tangent bundle along the fixed maps with one graph.
-/
import Canon.Lemmas.GromovWitten.CurveGraph.ConstantRepresentation
import Canon.Lemmas.GromovWitten.ToricMaps.CoverWeights
import Canon.Lemmas.GromovWitten.ToricMaps.SectionFibre

/-!
# The bundle of sections of the pulled back tangent bundle

Let a torus fix a stable map `f : C → X` to a toric threefold.  The sections of `f^*TX` are given by
vectors at the vertices of the graph of `f` and sections on the spheres of its edges, which agree at
the ends.  So they depend on the graph alone, and for all maps with this graph they form a bundle
with constant fibres.

## Main definition

* `GromovWitten.ToricTriangulation.MapGraph.kernelAction`: the torus on the fibre.

## Main result

* `GromovWitten.ToricTriangulation.MapGraph.hasBundle_sections`: the bundle is constant.
-/

open Filter Module Topology

noncomputable section

/-- Vectors of a finite-dimensional space converge when all linear forms do so. -/
theorem Module.tendsto_iff_forall_dual {𝕜 K α : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
    [AddCommGroup K] [Module 𝕜 K] [FiniteDimensional 𝕜 K] [TopologicalSpace K]
    [IsTopologicalAddGroup K] [ContinuousSMul 𝕜 K] [T2Space K] {l : Filter α} {x : α → K} {x₀ : K} :
    Tendsto x l (𝓝 x₀) ↔ ∀ φ : Dual 𝕜 K, Tendsto (fun k => φ (x k)) l (𝓝 (φ x₀)) :=
  ⟨fun h φ => (φ.continuous_of_finiteDimensional.tendsto x₀).comp h, fun h =>
    (finBasis 𝕜 K).equivFun.toContinuousLinearEquiv.toHomeomorph.isInducing.tendsto_nhds_iff.2
      (tendsto_pi_nhds.2 fun i => h ((finBasis 𝕜 K).coord i))⟩

namespace GromovWitten.ToricTriangulation.MapGraph

open CurveGraph CurveObjects.Representation

variable {X : ToricTriangulation} {V E : Type} {n : ℕ} (Γ : X.MapGraph V E n) (u : Fin 3 → ℂ)

/-- The torus on the vectors and sections that agree at the ends of the edges. -/
def kernelAction : End ℂ (LinearMap.ker Γ.endDifference) :=
  (Γ.partAction u).restrict fun x hx => by
    rw [LinearMap.mem_ker, endDifference_partAction, LinearMap.mem_ker.1 hx, map_zero]

/-- Isomorphisms respect the points at the vertices. -/
theorem domain_mem_vertexSet [DecidableEq V] {Γ : X.MapGraph V E n}
    {A A' : JoinedCurve Γ.toCurveGraph} (I : A.Iso A') {v : V} {y : A.domain.carrier}
    (hy : y ∈ vertexSet Γ A.curve A.cover v) :
    I.domain.toEquiv y ∈ vertexSet Γ A'.curve A'.cover v := by
  rcases hy with ⟨hv, x, rfl⟩ | ⟨s, hs, rfl⟩
  · exact .inl ⟨hv, _, (I.domain_curve v hv x).symm⟩
  · exact .inr ⟨s, hs, (I.domain_cover _ _).symm⟩

variable [Finite V] [Finite E]

/-- The fibre has a basis of eigenvectors. -/
theorem iSup_eigenspace_kernelAction :
    ⨆ c, End.eigenspace (M := LinearMap.ker Γ.endDifference) (Γ.kernelAction u) c = ⊤ := by
  obtain ⟨b, hb⟩ := Γ.exists_partBasis u
  exact End.genEigenspace_restrict_eq_top _ (End.iSup_eigenspace_eq_top b hb)

variable {Γ} [DecidableEq V] (hp : ∀ v, Γ.IsPoint v → ∃ s, Γ.slotVertex (.inl s) = v)
  (hΓ : Γ.IsConnected) (v : V)

include hp in
/-- **The sections of the pulled back tangent bundle** form a bundle with constant fibres. -/
theorem hasBundle_sections : (Γ.sections hΓ u).HasBundle
    (.const (K := LinearMap.ker Γ.endDifference) v (Γ.kernelAction u)) := by
  refine HasBundle.congr (HasBundle.const v (Γ.iSup_eigenspace_kernelAction u))
    (fun A => (isAssembly_toMap A).sectionEquiv hp) (fun A w => Subtype.ext ?_)
    (fun {A A'} I w => Subtype.ext (Prod.ext (funext₂ fun v l => ?_) (funext fun k =>
      Subtype.ext (funext₂ fun σ l => funext fun z => ?_)))) fun {A D _} _ w w₀ => ?_
  · exact (isAssembly_toMap A).sectionParts_tangentSectionAction hp (Γ.mdifferentiable_toMap A)
      (isTorusField_toMap A hΓ u) (A.isRotation hΓ _) w
  · obtain ⟨y, hy⟩ := nonempty_vertexSet (i := A'.curve) (j := A'.cover) hp v
    exact ((isAssembly_toMap A').sectionParts_fst_eq hp _ hy l).trans
      ((isAssembly_toMap A).sectionParts_fst_eq hp w (domain_mem_vertexSet I.symm hy) l).symm
  · exact congrArg (w.1 σ l) (I.symm.domain_cover k z)
  · have h := tendsto_iff_forall_dual (𝕜 := ℂ) (l := atTop)
      (x := fun k => (isAssembly_toMap (D k)).sectionEquiv hp (w k))
      (x₀ := (isAssembly_toMap A).sectionEquiv hp w₀)
    exact (tendsto_section_iff hp _ w w₀).trans (tendsto_subtype_rng.symm.trans h)

end GromovWitten.ToricTriangulation.MapGraph
