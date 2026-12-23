/-
The pointed diagram of a bordered diagram with a sphere as boundary.
-/
import Canon.Bridge.Proofs.Surface.Genus
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.ComplexCharts
import Canon.Bridge.Proofs.Sutured.Nice.Polygonal.Unfingered
import Canon.Lemmas.BorderedFloer.DiagramExistence.Admissibility
import Canon.Lemmas.Manifold.ImmersionCriterion

/-!
# The pointed diagram of a diagram with sphere boundary

A bordered diagram whose boundary is a sphere has no arcs.  So its circles, with the puncture as
basepoint, are a pointed diagram on the closed surface.

## Main definitions

* `FurtherProofs.BorderedSphere.surfaceFrame`: the closed surface with its charts in the plane.
* `FurtherProofs.BorderedSphere.pointed`: the pointed diagram.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function HeegaardFloer BorderedFloer
open Canon.Floer.Heegaard

noncomputable section

namespace FurtherProofs.BorderedSphere

/-- Smoothly embedded circles are so in the charts in the plane. -/
theorem isSmoothEmbedding_plane {M : Type*} {F : Sutured.Nice.Frame M} {c : Circle → F.Closed}
    (hc : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c) :
    Manifold.IsSmoothEmbedding (𝓡 1) (𝓡 2) ∞ c := by
  have := SmoothEmbedding.isManifold_real F.Closed
  obtain ⟨h1, h2, h3⟩ := (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).1 hc
  have hs : ContMDiff (𝓡 1) (𝓡 2) ∞ c := F.contMDiff_id_complex_plane.comp h1
  refine (Manifold.isSmoothEmbedding_iff_injective_mfderiv (by simp)).2 ⟨hs, h2, fun x => ?_⟩
  have h := mfderiv_comp x (F.contMDiff_id_plane_complex.mdifferentiable (by simp) (c x))
    (hs.mdifferentiable (by simp) x)
  have h3' := h3 x
  rw [show c = id ∘ c from rfl, h] at h3'
  exact fun v w hvw => h3' (congrArg (mfderiv (𝓡 2) 𝓘(ℝ, ℂ) id (c x)) hvw)

variable {Z : PointedMatchedCircle 0} (H : AnalyticBorderedDiagram Z)

/-- The frame of the surface of a diagram: all of it, with nothing completed. -/
def surfaceFrame : Sutured.Nice.Frame H.Surface where
  Closed := H.Surface
  surface := univ
  isOpen_surface := isOpen_univ
  embedding := id
  num := 0
  added _ i := i.elim0
  contMDiff_added _ i := i.elim0
  pad i := i.elim0
  pad_mem _ i := i.elim0
  pad_notMem i := i.elim0
  crossing_notMem i := i.elim0
  region := ∅
  isClosed_region := isClosed_empty
  subset_closure_interior := empty_subset _
  frontier_region := by simp
  disjoint_interior _ i := i.elim0

/-- The α-circles, numbered as the β-circles. -/
def alphaCircle (i : Fin H.genus) : Circle → H.Surface :=
  H.alpha (i.cast (Nat.zero_add _))

/-- The charts of the surface in the plane. -/
instance : ChartedSpace (EuclideanSpace ℝ (Fin 2)) H.Surface :=
  inferInstanceAs (ChartedSpace (EuclideanSpace ℝ (Fin 2)) (surfaceFrame H).Closed)

/-- The surface is smooth in these charts. -/
instance : IsManifold (𝓡 2) ∞ H.Surface :=
  inferInstanceAs (IsManifold (𝓡 2) ∞ (surfaceFrame H).Closed)

/-- The α-circles and the circles `b`, with the puncture as basepoint. -/
def system (b : Fin H.genus → Circle → H.Surface) : CurveSystem H.Surface H.genus 1 :=
  ⟨fun i => range (alphaCircle H i), fun j => range (b j), fun _ => H.puncture⟩

/-- The points of the α-circles. -/
theorem alphaUnion_system (b : Fin H.genus → Circle → H.Surface) :
    (system H b).alphaUnion = ⋃ i, range (H.alpha i) :=
  (finCongr (Nat.zero_add H.alphaCount)).surjective.iUnion_comp fun i => range (H.alpha i)

/-- There are no arcs. -/
theorem alphaSet_eq : H.alphaSet = {H.puncture} ∪ ⋃ i, range (H.alpha i) := by
  have h : (⋃ i, range (H.arc i)) = ∅ := iUnion_eq_empty.2 fun i => i.elim0
  rw [AnalyticBorderedDiagram.alphaSet, h, union_empty]

/-- The pair of families. -/
theorem exists_curvePair : ∃ P : FloerAnalysis.Cells.CurvePair H.Surface H.genus,
    (∀ i, P.curve false i = alphaCircle H i) ∧ (∀ i, P.curve true i = H.beta i) ∧
      ∀ a i, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (P.path a i) := by
  obtain ⟨hβ, hα, hβd, hαd⟩ := H.circle_spec
  have hfam : ∀ f : Fin H.genus → Circle → H.Surface,
      (∀ i, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f i)) →
      (Pairwise fun i i' => Disjoint (range (f i)) (range (f i'))) → CurveFamily.IsCurveFamily f :=
    fun f hs hd => ⟨fun i => (hs i).isEmbedding.injective, hd,
      fun i => ((hs i).comp_circleExp (by simp)).1.of_le (by simp),
      fun i s => BorderedFloer.DomainFiniteness.velocity_ne_zero (hs i) s⟩
  refine ⟨⟨fun a => bif a then H.beta else alphaCircle H, ?_, ?_⟩, fun _ => rfl,
    fun _ => rfl, fun a i => ?_⟩
  · rintro (_ | _)
    · exact hfam _ (fun i => (hα _).1) fun _ _ h => hαd ((Fin.cast_injective _).ne h)
    · exact hfam _ (fun i => (hβ _).1) hβd
  · exact fun i i' s t h => H.transverse.1 _ i' s t h
  · cases a
    exacts [((hα _).1.comp_circleExp (by simp)).1, ((hβ _).1.comp_circleExp (by simp)).1]

/-- The circles of the diagram cross. -/
theorem isTransverse_system : (system H H.beta).IsTransverse (surfaceFrame H).orientation := by
  obtain ⟨P, hl, hu, hsm⟩ := exists_curvePair H
  have h := Sutured.Nice.isTransverse_pairSystem (F := surfaceFrame H) P
    (fun _ : Fin 1 => H.puncture) hsm
  have e : Sutured.Nice.pairSystem (F := surfaceFrame H) P (fun _ : Fin 1 => H.puncture) =
      system H H.beta := by
    simp only [Sutured.Nice.pairSystem, system, hl, hu]
    rfl
  exact e ▸ h

/-- The α-circles alone do not separate. -/
theorem isPreconnected_compl_alpha : IsPreconnected (⋃ i, range (H.alpha i))ᶜ := by
  have hd : Dense ({H.puncture} : Set H.Surface)ᶜ :=
    FloerAnalysis.Isotopy.dense_compl_of_finite 𝓘(ℝ, ℂ) (finite_singleton _)
  have hc : IsPreconnected H.alphaSetᶜ := H.connected.1.isPreconnected
  rw [alphaSet_eq] at hc
  refine hc.subset_closure (compl_subset_compl.2 subset_union_right) ?_
  rw [compl_union, inter_comm]
  exact hd.open_subset_closure_inter (isCompact_iUnion fun i =>
    isCompact_range (H.circle_spec.2.1 i).1.isEmbedding.continuous).isClosed.isOpen_compl

/-- The puncture is on no circle. -/
theorem puncture_notMem : H.puncture ∉ ⋃ i, range (H.alpha i) ∧ H.puncture ∉ H.betaSet := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨i, hi⟩ := mem_iUnion.1 h
  exacts [Set.disjoint_left.1 (H.circle_spec.2.1 i).2 hi H.endChart_spec.1,
    Set.disjoint_left.1 (H.circle_spec.1 i).2 hi H.endChart_spec.1]

/-- The puncture is the only basepoint of each part off one family. -/
theorem existsUnique_base :
    (∀ z ∈ (system H H.beta).alphaUnionᶜ, ∃! i, (system H H.beta).base i ∈
      connectedComponentIn (system H H.beta).alphaUnionᶜ z) ∧
    ∀ z ∈ (system H H.beta).betaUnionᶜ, ∃! i, (system H H.beta).base i ∈
      connectedComponentIn (system H H.beta).betaUnionᶜ z := by
  rw [alphaUnion_system]
  exact ⟨fun z hz => ⟨0, (isPreconnected_compl_alpha H).subset_connectedComponentIn hz Subset.rfl
      (puncture_notMem H).1, fun _ _ => Subsingleton.elim _ _⟩,
    fun z hz => ⟨0, H.isPreconnected_compl_betaSet.subset_connectedComponentIn hz Subset.rfl
      (puncture_notMem H).2, fun _ _ => Subsingleton.elim _ _⟩⟩

/-- **The pointed diagram** of the circles with the puncture as basepoint. -/
def pointed : PointedHeegaardDiagram where
  surface := (surfaceFrame H).Closed
  orientation := (surfaceFrame H).orientation
  genus := H.genus
  numBasepoints := 1
  isSurfaceOfGenus := by
    have : ConnectedSpace (surfaceFrame H).Closed := H.connectedSpace
    obtain ⟨e⟩ := H.genus_spec
    exact Surface.IsOfType.isSurfaceOfType_other
      (T := { carrier := (surfaceFrame H).Closed, orientation := (surfaceFrame H).orientation })
      ((Manifold3.isOfType_frontier_handlebody _).of_homeomorph e.symm)
  numBasepoints_pos := one_pos
  curves := system H H.beta
  alpha_circle i := ⟨alphaCircle H i,
    isSmoothEmbedding_plane (F := surfaceFrame H) (H.circle_spec.2.1 _).1, rfl⟩
  beta_circle i := ⟨H.beta i,
    isSmoothEmbedding_plane (F := surfaceFrame H) (H.circle_spec.1 _).1, rfl⟩
  alpha_disjoint _ _ h := H.circle_spec.2.2.2 ((Fin.cast_injective _).ne h)
  beta_disjoint _ _ h := H.circle_spec.2.2.1 h
  isTransverse := isTransverse_system H
  base_mem_complement _ h := h.elim (fun h => (puncture_notMem H).1 (alphaUnion_system H _ ▸ h))
    (puncture_notMem H).2
  existsUnique_base_alpha := (existsUnique_base H).1
  existsUnique_base_beta := (existsUnique_base H).2

end FurtherProofs.BorderedSphere

end
