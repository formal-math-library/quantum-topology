/-
Manifolds with bundles as orbifolds with bundles.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.ImaginaryForms
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Identification
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Trivial
import Canon.Lemmas.FurtherProofs.Orbifold.Regular.Window

/-!
# Manifolds as orbifolds

A manifold is an orbifold: it lies over itself, and the identity is the only move.  Bundles with
connections over it are bundles over this orbifold.  Whether an orbifold with a bundle is a given
manifold with a given bundle does not depend on the manifold by which the orbifold is presented.

## Main definitions

* `FurtherProofs.Orbifold.plainSpace I M`: the orbifold structure of a manifold.
* `FurtherProofs.Orbifold.plainFrame`, `FurtherProofs.Orbifold.plainBundle`: frames and bundles.
* `FurtherProofs.Orbifold.MetricBundle.IsPlain F G`: the bundle `F` over an orbifold is the bundle
  `G` over a manifold.

## Main results

* `FurtherProofs.Orbifold.isPlain_plainBundle`
* `FurtherProofs.Orbifold.MetricBundle.IsPlain.isIdentification`: identifications of manifolds
  with bundles are ones of orbifolds.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Filter Manifold

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {n : ℕ} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V]

section IsPlain

variable {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M] [ChartedSpace H M]
  [IsManifold I ∞ M] {T : MetricFrame I M n} {S : InstantonKnot.MetricFrame I M n}

/-- The orbifold is a manifold, and the bundle `F` over it is the bundle `G`. -/
structure MetricBundle.IsPlain (F : MetricBundle T V) (G : InstantonKnot.MetricBundle S V) : Prop
    extends F.IsWindow G id where
  regular_eq : (regular : Set (Cover I M)) = univ

namespace MetricBundle.IsPlain

variable {F : MetricBundle T V} {G : InstantonKnot.MetricBundle S V} (h : F.IsPlain G)
include h

theorem cylinder : F.cylinder.IsPlain G.cylinder where
  toIsWindow := by
    have h1 := h.toIsWindow.cylinder
    rwa [Prod.map_id] at h1
  regular_eq := (congrArg (univ ×ˢ ·) h.regular_eq).trans univ_prod_univ

theorem forms [FiniteDimensional ℝ V] : F.forms.IsPlain G.forms where
  toIsWindow := have := FiniteDimensional.complete ℝ E; h.toIsWindow.forms
  regular_eq := h.regular_eq

theorem restrict [FiniteDimensional ℝ V] {V₀ : Submodule ℝ V} (h₀ : F.IsInvariant V₀)
    (h₀' : G.IsInvariant V₀) :
    (MetricBundle.restrict h₀).IsPlain (InstantonKnot.MetricBundle.restrict h₀') where
  isOpenEmbedding := h.isOpenEmbedding
  exists_sheet hy := by
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet hy
    exact ⟨j, h1, h2, h3, h4.restrict _ _⟩
  regular_eq := h.regular_eq

theorem trivial (W : Type*) [NormedAddCommGroup W] [InnerProductSpace ℝ W] :
    (MetricBundle.trivial T W).IsPlain (InstantonKnot.MetricBundle.trivial S W) where
  isOpenEmbedding := h.isOpenEmbedding
  exists_sheet hy := by
    obtain ⟨j, h1, h2, h3, h4⟩ := h.exists_sheet hy
    exact ⟨j, h1, h2, h3, h4.toIsIdentification.trivial⟩
  regular_eq := h.regular_eq

/-- The manifold over the orbifold near a chosen point. -/
theorem exists_symm_eq_proj (x : M) : ∃ a : OpenPartialHomeomorph M (Cover I M), x ∈ a.source ∧
    a x = lift x ∧ (∀ y ∈ a.target, a.symm y = proj y) ∧ G.IsIdentification F.cover a := by
  obtain ⟨a, h1, h2, h3, h4⟩ := h.exists_sheet (x := x) (proj_lift x)
  refine ⟨a, h1, h2, fun y hy => ?_, h4⟩
  have h5 := h3 _ (a.map_target hy)
  rw [a.right_inv hy] at h5
  exact h5.symm

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {M' : Type*}
  [TopologicalSpace M'] [OrbifoldSpace I' M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {T' : MetricFrame I' M' n} {S' : InstantonKnot.MetricFrame I' M' n} {F' : MetricBundle T' V}
  {G' : InstantonKnot.MetricBundle S' V} (h' : F'.IsPlain G') {j : OpenPartialHomeomorph M' M}
include h'

/-- **Partial diffeomorphisms of manifolds** lift to the orbifolds. -/
theorem exists_isLift (hj : ContMDiffOn I' I ∞ j j.source)
    (hj' : ContMDiffOn I I' ∞ j.symm j.target) {x : M'} (hx : x ∈ j.source) :
    ∃ (a : OpenPartialHomeomorph M' (Cover I' M')) (b : OpenPartialHomeomorph M (Cover I M)),
      G'.IsIdentification F'.cover a ∧ G.IsIdentification F.cover b ∧
        OrbifoldSpace.IsLift j x ((a.symm.trans j).trans b) := by
  obtain ⟨a, ha, hax, hap, hai⟩ := h'.exists_symm_eq_proj x
  obtain ⟨b, hb, hbx, hbp, hbi⟩ := h.exists_symm_eq_proj (j x)
  have h1 : (lift x : Cover I' M') ∈ a.target := hax ▸ a.map_source ha
  have h2 : a.symm (lift x) = x := (hap _ h1).trans (proj_lift x)
  refine ⟨a, b, hai, hbi,
    { contMDiffOn := hbi.contMDiffOn.comp (hj.comp (hai.contMDiffOn_symm.mono fun _ hy => hy.1.1)
        fun _ hy => hy.1.2) fun _ hy => hy.2
      contMDiffOn_symm := hai.contMDiffOn.comp (hj'.comp (hbi.contMDiffOn_symm.mono
        fun _ hy => hy.1) fun _ hy => hy.2.1) fun _ hy => hy.2.2
      lift_mem_source := ⟨⟨h1, (congrArg (· ∈ j.source) h2).mpr hx⟩,
        (congrArg (fun z => j z ∈ b.source) h2).mpr hb⟩
      apply_lift := (congrArg (fun z => b (j z)) h2).trans hbx
      proj_mem_source := fun {y} hy => hap y hy.1.1 ▸ hy.1.2
      proj_apply := fun {y} hy => ?_
      mem_regular_iff := fun _ => iff_of_true (h.regular_eq ▸ mem_univ _)
        (h'.regular_eq ▸ mem_univ _) }⟩
  rw [← hap y hy.1.1]
  exact (hbp _ (b.map_source hy.2)).symm.trans (b.left_inv hy.2)

/-- **Identifications of manifolds with bundles** are ones of orbifolds. -/
theorem isIdentification [FiniteDimensional ℝ V] (hj : G'.IsIdentification G j) :
    F'.IsIdentification F j := fun x hx => by
  obtain ⟨a, b, hai, hbi, hl⟩ := h.exists_isLift h' hj.contMDiffOn hj.contMDiffOn_symm hx
  have he := (hai.symm.trans hj).trans hbi
  set e := (a.symm.trans j).trans b
  refine ⟨e, ⟨⟨hl, fun i y hy _ => he.mfderiv_frame i y hy⟩, he.restrOpen _, _, ?_,
    EventuallyEq.rfl⟩⟩
  filter_upwards [e.open_source.mem_nhds hl.lift_mem_source, (T'.cover.isOpen_source _).mem_nhds
    (T'.cover.mem_source_index (lift x)), (e.continuousAt hl.lift_mem_source).eventually_mem
      ((T.cover.isOpen_source (T.cover.index (lift (j x)))).mem_nhds
        (hl.apply_lift.symm ▸ T.cover.mem_source_index _))]
    with y hy hy' hy''
  exact he.contMDiffAt_transition hy hy'' hy'

end

end MetricBundle.IsPlain

end IsPlain

section Plain

variable (I) (M : Type) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

/-- **A manifold is an orbifold**, presented by itself. -/
abbrev plainSpace : OrbifoldSpace I M :=
  let _ : MeasurableSpace M := borel M
  have : BorelSpace M := ⟨rfl⟩
  { Cover := M
    proj := id
    continuous_proj := continuous_id
    isOpenMap_proj := .id
    Move := Unit
    move _ := .refl M
    contMDiffOn_move _ := contMDiffOn_id
    contMDiffOn_move_symm _ := contMDiffOn_id
    proj_move _ _ _ := rfl
    regular := univ
    isOpen_regular := isOpen_univ
    move_mem_regular_iff _ _ _ := Iff.rfl
    null_compl_regular _ := by simp
    exists_orbit _ := ⟨univ, isOpen_univ, mem_univ _, {()}, fun _ _ => ⟨subset_rfl, mapsTo_id _⟩,
      fun _ _ _ hz => ⟨(), by simp, hz.2.symm⟩, fun _ _ => by simp⟩
    lift := id
    proj_lift _ := rfl
    measurable_lift := by
      intro _ h
      exact measurable_id'' h.measurable_eq.ge
    base _ := ()
    measurableSet_base _ := .const _
    lift_mem_source _ := mem_univ _
    move_base _ := rfl
    base_lift _ := .of_forall fun _ => rfl }

attribute [local instance] plainSpace

/-- A closed manifold is the quotient by the identity. -/
theorem isInvolutive_plainSpace [CompactSpace M] : IsInvolutive I M where
  isLocallyDouble _ := ⟨univ, univ_mem, fun u _ => by
    refine (encard_le_encard (t := {u}) fun z hz => hz.2).trans ?_
    rw [encard_singleton]
    exact one_le_two⟩
  isSharp _ _ := mem_univ _
  compactSpace_cover := ‹CompactSpace M›
  exists_isUniformized := ⟨{()}, ⟨isOpen_univ, fun _ => subset_rfl, fun _ => mapsTo_id _,
    fun _ _ hz => ⟨(), by simp, hz.2.symm⟩, fun _ _ => by simp⟩, by simp, fun _ _ _ => rfl, (),
      by simp, fun _ => rfl⟩

variable {I M}

/-- The frames of a Riemannian manifold as frames of an orbifold. -/
def plainFrame (T : InstantonKnot.MetricFrame I M n) : MetricFrame I M n where
  cover := T
  carry _ k := k
  mem_source_carry _ h := h
  mfderiv_gauge i h hk := by
    show mfderiv I I (id : M → M) _ _ = _
    rw [mfderiv_id]
    rfl
  turn_carry _ _ := rfl

variable {T : InstantonKnot.MetricFrame I M n}

/-- A bundle over a manifold as a bundle over an orbifold. -/
def plainBundle (G : InstantonKnot.MetricBundle T V) : MetricBundle (plainFrame T) V where
  cover := G
  turn_carry _ _ := rfl
  form_carry _ _ _ := rfl

/-- A bundle of quaternion algebras over a manifold as one over an orbifold. -/
def plainQuaternions (G : InstantonKnot.QuaternionBundle T) : QuaternionBundle (plainFrame T) where
  toMetricBundle := plainBundle G.toMetricBundle
  turn_mul := G.turn_mul
  form_mul := G.form_mul

theorem isPlain_plainBundle [FiniteDimensional ℝ V] (G : InstantonKnot.MetricBundle T V) :
    (plainBundle G).IsPlain G where
  isOpenEmbedding := .id
  exists_sheet {x _} hy := ⟨.ofSet univ isOpen_univ, mem_univ x, hy.symm, fun _ _ => rfl,
    G.isIdentification_ofSet isOpen_univ⟩
  regular_eq := rfl

end Plain

end FurtherProofs.Orbifold
