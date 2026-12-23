/-
Orbifolds which are diffeomorphic to a manifold with a surface of cone angle `π`.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.Orbifold.Atlas.CoverForm
import Canon.Lemmas.FurtherProofs.Orbifold.GivenLift

/-!
# Orbifolds over a manifold

An orbifold is mapped onto a manifold, such that it has the cone angle `π` along a submanifold of
codimension two.  Then it is a manifold off this submanifold.

## Main results

* `FurtherProofs.Orbifold.ConeStructure.mem_regular_iff`,
  `FurtherProofs.Orbifold.ConeStructure.isLocallyDouble`: the points of the orbifold.
* `FurtherProofs.Orbifold.ConeStructure.exists_regularChart`: parts of the manifold off the
  submanifold are parts of the orbifold.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Manifold

noncomputable section

namespace FurtherProofs.Orbifold.ConeStructure

open OrbifoldSpace

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] {K : Type*}
  [TopologicalSpace K] {J : ModelWithCorners ℝ F K} [J.Boundaryless] {M : Type}
  [TopologicalSpace M] [ChartedSpace K M] [IsManifold J ∞ M] [T2Space M] [SigmaCompactSpace M]
  {D : ConeStructure J M} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*}
  [TopologicalSpace X] [OrbifoldSpace I X] {q : X ≃ₜ M}
  (hq : ∀ x, OrbifoldSpace.IsLocalDiffeomorphAt (Y := ConeManifold D) I 𝓘(ℝ, F) q x)
include hq

/-- Lifts near each point. -/
private theorem exists_lift (y : Cover I X) :
    ∃ g : OpenPartialHomeomorph (Cover I X) (Cover 𝓘(ℝ, F) (ConeManifold D)), y ∈ g.source ∧
      ContMDiffOn I 𝓘(ℝ, F) ∞ g g.source ∧ ContMDiffOn 𝓘(ℝ, F) I ∞ g.symm g.target ∧
        ∀ z ∈ g.source, (proj (g z) : ConeManifold D) = q (proj z) ∧
          (g z ∈ regular ↔ z ∈ regular) := by
  obtain ⟨g, hy, -, h⟩ := (hq (proj y)).exists_lift
    (w := lift (X := ConeManifold D) (q (proj y))) (proj_lift _)
  exact ⟨g, hy, h⟩

/-- The projection to the manifold is smooth. -/
theorem contMDiff_comp_proj : ContMDiff I J ∞ (q ∘ proj : Cover I X → M) := fun y => by
  obtain ⟨g, hy, hg, -, h⟩ := exists_lift hq y
  refine ((ConeManifold.contMDiff_toManifold _).comp y
    (hg.contMDiffAt (g.open_source.mem_nhds hy))).congr_of_eventuallyEq ?_
  filter_upwards [g.open_source.mem_nhds hy] with z hz using (h z hz).1.symm

/-- The regular points lie over the points off the submanifold. -/
theorem mem_regular_iff {y : Cover I X} : y ∈ regular ↔ q (proj y) ∉ D.zeros := by
  obtain ⟨g, hy, -, -, h⟩ := exists_lift hq y
  rw [← (h y hy).2, ConeManifold.mem_regular_iff, (h y hy).1]
  exact .rfl

/-- The local groups have at most two elements. -/
theorem isLocallyDouble : IsLocallyDouble I X := fun y => by
  obtain ⟨g, hy, -, -, h⟩ := exists_lift hq y
  obtain ⟨W, hW, h1⟩ := ConeManifold.isLocallyDouble (D := D) (g y)
  refine ⟨g.source ∩ g ⁻¹' W, inter_mem (g.open_source.mem_nhds hy)
    ((g.continuousAt hy).preimage_mem_nhds hW), fun u hu => ?_⟩
  refine le_trans ?_ (h1 _ hu.2)
  exact encard_le_encard_of_injOn (f := g) (fun z hz => ⟨hz.1.2, (h z hz.1.1).1.trans
    ((congrArg q hz.2).trans (h u hu.1).1.symm)⟩) (g.injOn.mono fun z hz => hz.1.1)

/-- The projection to the manifold is a local diffeomorphism at regular points. -/
theorem isLocalDiffeomorphAt_comp_proj {y : Cover I X} (hy : y ∈ regular) :
    _root_.IsLocalDiffeomorphAt I J ∞ (q ∘ proj : Cover I X → M) y := by
  obtain ⟨g, hyg, hg, hg', h⟩ := exists_lift hq y
  have h1 : _root_.IsLocalDiffeomorphAt I 𝓘(ℝ, F) ∞ g y :=
    ⟨⟨g.toPartialEquiv, g.open_source, g.open_target, hg, hg'⟩, hyg, fun _ _ => rfl⟩
  refine isLocalDiffeomorphAt_congr_of_eventuallyEq
    (h1.comp _ _ (ConeManifold.isLocalDiffeomorphAt_toManifold ((h y hyg).2.2 hy))) ?_
  filter_upwards [g.open_source.mem_nhds hyg] with z hz using (h z hz).1

/-- **Parts of the manifold** off the submanifold are parts of the orbifold. -/
theorem exists_regularChart {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {β : P → M}
    {Z : Set P} (hZ : IsOpen Z) (hne : Z.Nonempty)
    (hβ : ∀ p ∈ Z, _root_.IsLocalDiffeomorphAt 𝓘(ℝ, P) J ∞ β p) (hi : InjOn β Z)
    (h0 : ∀ p ∈ Z, β p ∉ D.zeros) :
    ∃ b : OpenPartialHomeomorph P (RegularPart I X), b.source = Z ∧
      ContMDiffOn 𝓘(ℝ, P) I ∞ b b.source ∧ ContMDiffOn I 𝓘(ℝ, P) ∞ b.symm b.target ∧
        ∀ p ∈ Z, (b p).1 = q.symm (β p) := by
  let r (x : RegularPart I X) : M := q x.1
  have hr (x : RegularPart I X) : _root_.IsLocalDiffeomorphAt I J ∞ r x := by
    obtain ⟨e, he, hxe, hex⟩ := RegularPart.exists_isSheet (proj_lift (I := I) x.1)
    have h1 : _root_.IsLocalDiffeomorphAt I I ∞ e x :=
      ⟨⟨e.toPartialEquiv, e.open_source, e.open_target, he.contMDiffOn, he.contMDiffOn_symm⟩, hxe,
        fun _ _ => rfl⟩
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (h1.comp _ _ (isLocalDiffeomorphAt_comp_proj hq (hex ▸ x.2))) ?_
    filter_upwards [e.open_source.mem_nhds hxe] with z hz using congrArg q (he z hz)
  have hri : Injective r := q.injective.comp Subtype.val_injective
  have hZr {p : P} (hp : p ∈ Z) : ∃ x, r x = β p := by
    refine ⟨⟨q.symm (β p), (mem_regular_iff hq).2 ?_⟩, q.apply_symm_apply _⟩
    rw [proj_lift, q.apply_symm_apply]
    exact h0 p hp
  have : Nonempty P := ⟨hne.some⟩
  have : Nonempty (RegularPart I X) := ⟨(hZr hne.some_mem).choose⟩
  obtain ⟨e, rfl, -, rfl, he, he'⟩ := exists_openPartialHomeomorph_of_injOn hZ hi hβ
  obtain ⟨a, has, hat, har, ha, ha'⟩ := exists_openPartialHomeomorph_of_injOn isOpen_univ
    hri.injOn fun x _ => hr x
  have hea {p : P} (hp : p ∈ e.source) : e p ∈ a.target := by
    rw [hat, image_univ]
    exact hZr hp
  refine ⟨e.trans a.symm, ?_, ha'.comp' he, he'.comp' ha, fun p hp => ?_⟩
  · exact (inter_eq_left.2 fun p hp => hea hp)
  · exact (q.symm_apply_eq.2 ((congrFun har _).symm.trans (a.right_inv (hea hp))).symm).symm

end FurtherProofs.Orbifold.ConeStructure
