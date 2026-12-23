/-
Connections over manifolds and over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Charge.Density
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.SliceTerm
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.One
import Canon.Lemmas.FurtherProofs.Orbifold.Plain.Sections
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Connections over manifolds and orbifolds

If an orbifold with a bundle of quaternion algebras is a manifold with such a bundle, then the
connections, their curvature and the gauge transformations are the same.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isConnection_iff`: connections.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.gaugeTransform_eq`: gauge transformations.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.curvature_eq`: the curvature.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle.IsPlain

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}
  {T : MetricFrame I M n} {S : InstantonKnot.MetricFrame I M n}

theorem divergence_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V}
    (h : F.IsPlain G) {a : M → PiLp 2 fun _ : Fin n => V} (ha : F.forms.IsSmooth a) :
    F.divergence a = G.divergence a := by
  funext x
  simp only [divergence, InstantonKnot.MetricBundle.divergence, h.forms.deriv_eq ha]

/-- The metric of the frames themselves. -/
theorem stretch_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V}
    (h : F.IsPlain G) : (F.stretch 1).IsPlain (G.stretch 1) where
  isOpenEmbedding := h.isOpenEmbedding
  exists_sheet {x y} hy := by
    by_contra hG
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet hy
    let i := ((OpenPartialHomeomorph.ofSet (univ : Set M) isOpen_univ).symm.trans j).trans
      (.ofSet univ isOpen_univ)
    have hi : i.source ⊆ j.source := fun z hz => hz.1.2
    exact hG ⟨i, ⟨⟨mem_univ _, h1⟩, mem_univ _⟩, h2, fun z hz => h3 z (hi hz),
      ((G.isIdentification_stretch (G := 1) isOpen_univ fun _ _ => rfl).symm.trans h4).trans
        (F.cover.isIdentification_stretch (G := (1 : T.Stretch).cover) isOpen_univ fun _ _ => rfl)⟩
  regular_eq := h.regular_eq

variable {F : QuaternionBundle T} {G : InstantonKnot.QuaternionBundle S}
  (h : F.toMetricBundle.IsPlain G.toMetricBundle) {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
include h

omit [I.Boundaryless] in
theorem imaginaryForms : F.imaginaryForms.IsPlain G.imaginaryForms := h.forms.restrict _ _

/-- **The connections** are the same. -/
theorem isConnection_iff : F.IsConnection A ↔ G.IsConnection A :=
  and_congr_left fun _ => h.forms.isSmooth_iff

theorem isConnectionPath_iff {A : ℝ → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} :
    F.IsConnectionPath A ↔ G.IsConnectionPath A :=
  ⟨fun hA => ⟨h.forms.cylinder.isSmooth_iff.1 hA.1, hA.2⟩,
    fun hA => ⟨h.forms.cylinder.isSmooth_iff.2 hA.1, hA.2⟩⟩

/-- **The gauge transformations** are the same. -/
theorem gaugeGroup_eq : F.gaugeGroup = G.gaugeGroup :=
  Submonoid.ext fun _ => and_congr_left fun _ => h.isSmooth_iff

theorem gaugeTransform_eq {u : M → ℍ[ℝ]} (hu : u ∈ F.gaugeGroup) :
    F.gaugeTransform u A = G.gaugeTransform u A := by
  funext x
  ext i : 1
  rw [QuaternionBundle.gaugeTransform_apply, InstantonKnot.QuaternionBundle.gaugeTransform_apply,
    h.deriv_eq hu.1]

theorem isGaugeEquivalent_iff {B : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} :
    F.IsGaugeEquivalent A B ↔ G.IsGaugeEquivalent A B := by
  refine exists_congr fun u => ?_
  rw [← h.gaugeGroup_eq]
  exact and_congr_right fun hu => by rw [h.gaugeTransform_eq hu]

/-- **The curvature** is the same. -/
theorem curvature_eq (hA : F.IsConnection A) : F.curvature A = G.curvature A := by
  funext i j x
  obtain ⟨e, h1, h2, h3⟩ := h.isBelow x
  have h4 := InstantonKnot.QuaternionBundle.curvature_comp (F := F.onCover) (F' := G)
    (A := A ∘ proj) h3 h1 (InstantonKnot.MetricBundle.IsSmooth.isDiffAt hA.1 _) i j
  have h5 : A =ᶠ[𝓝 x] (A ∘ proj) ∘ e := by
    filter_upwards [e.open_source.mem_nhds h1] with y hy using congrArg A (h2 y hy).symm
  rw [InstantonKnot.QuaternionBundle.curvature_congr h5, h4, F.curvature_proj (hA.1.isDiffAt _),
    h2 x h1]
  rfl

end FurtherProofs.Orbifold.MetricBundle.IsPlain
