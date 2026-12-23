/-
Open parts of an orbifold which are given as manifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.IdentifiedFamilies
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Below
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Family
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Bundle

/-!
# Windows of an orbifold

An open part of an orbifold without singular points is a manifold.  A window is a manifold with an
open embedding into the orbifold, and a bundle over it which is that of the orbifold.  Families of
sections over the orbifold have restrictions, and families over the window which vanish off a
compact set are extended by zero.

## Main definition

* `FurtherProofs.Orbifold.MetricBundle.IsWindow`: windows of an orbifold with a bundle.

## Main results

* `FurtherProofs.Orbifold.MetricBundle.isWindow_onRegular`: the regular part is a window.
* `FurtherProofs.Orbifold.MetricBundle.IsWindow.isSmoothFamily_comp`,
  `FurtherProofs.Orbifold.MetricBundle.IsWindow.isSmoothFamily_extend`: restrictions and
  extensions of smooth families.
-/

open scoped Manifold ContDiff Topology
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold.MetricBundle

open OrbifoldSpace RegularPart

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  [IsManifold I' ∞ N] {n : ℕ} {T : MetricFrame I X n} {S : InstantonKnot.MetricFrame I' N n}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The open embedding `e` of a manifold into an orbifold lifts near each point, and through each
point over it, to the manifold over the orbifold, and the lifts identify the bundles. -/
structure IsWindow (F : MetricBundle T V) (G : InstantonKnot.MetricBundle S V) (e : N → X) :
    Prop where
  isOpenEmbedding : Topology.IsOpenEmbedding e
  exists_sheet {x : N} {y : Cover I X} : proj y = e x → ∃ j : OpenPartialHomeomorph N (Cover I X),
    x ∈ j.source ∧ j x = y ∧ (∀ z ∈ j.source, proj (j z) = e z) ∧ G.IsIdentification F.cover j

/-- **The regular part is a window.** -/
theorem isWindow_onRegular [FiniteDimensional ℝ V] (F : MetricBundle T V) :
    F.IsWindow F.onRegular val where
  isOpenEmbedding := isOpenEmbedding_val
  exists_sheet h := by
    obtain ⟨j, hj, hx, hy⟩ := exists_isSheet h
    exact ⟨j, hx, hy, hj, F.isIdentification_sheet hj⟩

namespace IsWindow

variable {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} {e : N → X}
  (h : F.IsWindow G e)
include h

/-- Sections over the orbifold restrict to the window. -/
theorem isBelow : F.IsBelow G e := fun x => by
  obtain ⟨j, h1, -, h2⟩ := h.exists_sheet (proj_lift (e x))
  exact ⟨j, h1, h2⟩

/-- The cylinder over a window. -/
theorem cylinder : F.cylinder.IsWindow G.cylinder (Prod.map (id : ℝ → ℝ) e) where
  isOpenEmbedding := Topology.IsOpenEmbedding.id.prodMap h.isOpenEmbedding
  exists_sheet {x y} hy := by
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet (x := x.2) (y := y.2) (congrArg Prod.snd hy)
    exact ⟨(OpenPartialHomeomorph.refl ℝ).prod j, ⟨mem_univ _, h1⟩,
      Prod.ext (congrArg Prod.fst hy).symm h2, fun z hz => Prod.ext rfl (h3 z.2 hz.2), h4.cylinder⟩

variable [FiniteDimensional ℝ V]

/-- The one-forms over a window. -/
theorem forms [CompleteSpace E'] : F.forms.IsWindow G.forms e where
  isOpenEmbedding := h.isOpenEmbedding
  exists_sheet hy := by
    have : CompleteSpace E := FiniteDimensional.complete ℝ E
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet hy
    exact ⟨j, h1, h2, h3, h4.forms⟩

section Family

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {U : Set P}

/-- **The restrictions of a smooth family.** -/
theorem isSmoothFamily_comp {B : P → X → V} (hB : F.IsSmoothFamily U B) :
    G.IsSmoothFamily U fun p => B p ∘ e := by
  rintro l ⟨p, x⟩ ⟨hp, hl⟩
  obtain ⟨j, h1, h2, h3⟩ := h.isBelow x
  have h4 {z : P × N} (hz : z.2 ∈ j.source) :
      G.read l (B z.1 ∘ e) z.2 = G.read l ((B z.1 ∘ proj) ∘ j) z.2 :=
    congrArg (fun v => G.turn l z.2 (B z.1 v)) (h2 z.2 hz).symm
  have h5 := (j.open_source.preimage (continuous_snd (X := P))).mem_nhds (x := (p, x)) h1
  refine ((h3.contMDiffOn_read hB l (p, x) ⟨hp, h1, hl⟩).mono_of_mem_nhdsWithin
    (t := U ×ˢ S.source l) ?_).congr_of_eventuallyEq ?_ (h4 (z := (p, x)) h1)
  · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h5] with z hz hz'
    exact ⟨hz.1, hz', hz.2⟩
  · filter_upwards [nhdsWithin_le_nhds h5] with z hz using h4 hz

/-- **Extensions by zero** of a smooth family whose members vanish off a set with closed image. -/
theorem isSmoothFamily_extend {K : Set N} (hK : IsClosed (e '' K)) {g : P → N → V}
    (hg : G.IsSmoothFamily U g) (h0 : ∀ p ∈ U, ∀ x ∉ K, g p x = 0) :
    F.IsSmoothFamily U fun p => Function.extend e (g p) 0 := by
  rintro k ⟨p, y⟩ ⟨hp, hk⟩
  by_cases hy : proj y ∈ range e
  · obtain ⟨x, hx⟩ := hy
    obtain ⟨j, h1, rfl, h3, h4⟩ := h.exists_sheet hx.symm
    have h5 {z : P × Cover I X} (hz : z.2 ∈ j.target) :
        F.cover.read k (Function.extend e (g z.1) 0 ∘ proj) z.2 =
          F.cover.read k (g z.1 ∘ j.symm) z.2 := by
      refine congrArg (F.cover.turn k z.2) ?_
      have h7 := h3 _ (j.map_target hz)
      rw [j.right_inv hz] at h7
      rw [Function.comp_apply, h7, h.isOpenEmbedding.injective.extend_apply, Function.comp_apply]
    have h6 := (j.open_target.preimage (continuous_snd (X := P))).mem_nhds (x := (p, j x))
      (j.map_source h1)
    have h7 := h4.symm.contMDiffOn_read hg k (p, j x) ⟨hp, j.map_source h1, hk⟩
    refine (h7.mono_of_mem_nhdsWithin (t := U ×ˢ T.cover.source k) ?_).congr_of_eventuallyEq ?_
      (h5 (z := (p, j x)) (j.map_source h1))
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h6] with z hz hz'
      exact ⟨hz.1, hz', hz.2⟩
    · filter_upwards [nhdsWithin_le_nhds h6] with z hz using h5 hz
  · have h5 {z : P × Cover I X} (hz : z.1 ∈ U) (hz' : proj z.2 ∉ e '' K) :
        F.cover.read k (Function.extend e (g z.1) 0 ∘ proj) z.2 = 0 := by
      refine (congrArg (F.cover.turn k z.2) ?_).trans (map_zero _)
      rw [Function.comp_apply]
      by_cases h7 : ∃ x, e x = proj z.2
      · obtain ⟨x, hx⟩ := h7
        rw [← hx, h.isOpenEmbedding.injective.extend_apply]
        exact h0 _ hz x fun hxK => hz' ⟨x, hxK, hx⟩
      · exact Function.extend_apply' _ _ _ h7
    have h6 : proj y ∉ e '' K := fun h' => hy (image_subset_range _ _ h')
    refine (contMDiffWithinAt_const (c := (0 : V))).congr_of_eventuallyEq ?_
      (h5 (z := (p, y)) hp h6)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds ((hK.isOpen_compl.preimage
      (continuous_proj.comp continuous_snd)).mem_nhds h6)] with z hz hz' using h5 hz.1 hz'

end Family

/-- **The extension by zero** of a smooth section which vanishes off a set with closed image. -/
theorem isSmooth_extend {K : Set N} (hK : IsClosed (e '' K)) {g : N → V} (hg : G.IsSmooth g)
    (h0 : ∀ x ∉ K, g x = 0) : F.IsSmooth (Function.extend e g 0) :=
  (h.isSmoothFamily_extend (P := ℝ) (U := univ) hK hg.isSmoothFamily fun _ _ => h0).isSmooth
    (mem_univ 0)

end IsWindow

end FurtherProofs.Orbifold.MetricBundle
