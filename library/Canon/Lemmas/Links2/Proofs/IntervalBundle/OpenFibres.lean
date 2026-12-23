/-
The interior of an official bundle of closed intervals is an interval bundle of the proofs.
-/
import Canon.Lemmas.Manifold.IBundleTotalSpace
import Canon.Lemmas.Manifold.IntervalBundle
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Lemmas.Skein.Fibred.ZeroSection
import Canon.Other.Proofs.Skein.IntervalBundle

/-!
# Interval bundles with open and with closed fibres

The fibres of the interval bundles of the proofs (`Canon.IsIntervalBundleWithZeroSection`) are open
intervals, those of the official ones (`Manifold.IsIBundleWithZeroSection`) closed intervals.  The
points of an official bundle that are no end points of their fibre form an interval bundle of the
proofs, with the same zero section.

## Main definitions

* `Published2.Links.IntervalBundle.openFibres q`: the points that are no end points of their fibre.

## Main results

* `Published2.Links.IntervalBundle.isIntervalBundleWithZeroSection_openFibres`: they form an
  interval bundle of the proofs.
-/

open Bundle Set
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published2.Links.IntervalBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {q : N → F} {z : F → N}

/-- The points of a bundle of closed intervals that are no end points of their fibre: those with a
height strictly between `0` and `1` in some local trivialisation. -/
def openFibres (q : N → F) : TopologicalSpace.Opens N where
  carrier := {x | ∃ e : Trivialization unitInterval q,
    x ∈ e.source ∧ ((e x).2 : ℝ) ∈ Ioo (0 : ℝ) 1}
  is_open' := by
    have h : {x | ∃ e : Trivialization unitInterval q,
        x ∈ e.source ∧ ((e x).2 : ℝ) ∈ Ioo (0 : ℝ) 1} =
        ⋃ e : Trivialization unitInterval q,
          e.source ∩ e ⁻¹' {y | (y.2 : ℝ) ∈ Ioo (0 : ℝ) 1} := by
      ext x
      simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    rw [h]
    exact isOpen_iUnion fun e => e.continuousOn_toFun.isOpen_inter_preimage e.open_source
      (isOpen_Ioo.preimage (continuous_subtype_val.comp continuous_snd))

/-- Whether a point is an end point of its fibre can be read in every local trivialisation. -/
theorem mem_openFibres_iff (e : Trivialization unitInterval q) {x : N} (hx : x ∈ e.source) :
    x ∈ openFibres q ↔ ((e x).2 : ℝ) ∈ Ioo (0 : ℝ) 1 :=
  ⟨fun ⟨e', hx', h⟩ => e'.snd_mem_Ioo_of_snd_mem_Ioo e (e'.mem_source.1 hx') (e.mem_source.1 hx)
    h.1 h.2, fun h => ⟨e, hx, h⟩⟩

/-- The zero section consists of no end points. -/
theorem section_mem_openFibres (h : Manifold.IsIBundleWithZeroSection J I q z) (y : F) :
    z y ∈ openFibres q := by
  obtain ⟨e, hb, -, -, hs⟩ := h y
  refine ⟨e, e.mem_source.2 ((hs y hb).1.symm ▸ hb), ?_⟩
  rw [(hs y hb).2]
  norm_num

/-- The projection of the points that are no end points of their fibre. -/
def openProj (q : N → F) (x : openFibres q) : F := q x

/-- The zero section among the points that are no end points of their fibre. -/
def openSection (h : Manifold.IsIBundleWithZeroSection J I q z) (y : F) : openFibres q :=
  ⟨z y, section_mem_openFibres h y⟩

/-- The projection of the points that are no end points is smooth. -/
theorem contMDiff_openProj (h : Manifold.IsIBundleWithZeroSection J I q z) :
    ContMDiff J I ∞ (openProj q) :=
  h.contMDiff_proj.comp contMDiff_subtype_val

/-- The height of an inner point in a local trivialisation, as a point of the open interval. -/
def openHeight (T : Trivialization unitInterval q) (x : openFibres q) (hx : q x ∈ T.baseSet) :
    Canon.openUnitInterval :=
  ⟨(T x).2, (mem_openFibres_iff T (T.mem_source.2 hx)).1 x.2⟩

/-- The inner point over `y` at the height `t` in a local trivialisation. -/
def openPoint (T : Trivialization unitInterval q) (y : F) (hy : y ∈ T.baseSet)
    (t : Canon.openUnitInterval) : openFibres q :=
  ⟨T.toOpenPartialHomeomorph.symm (y, ⟨t, t.2.1.le, t.2.2.le⟩), T,
    T.toOpenPartialHomeomorph.map_target (T.mem_target.2 hy), by
      rw [T.apply_symm_apply (T.mem_target.2 hy)]
      exact t.2⟩

/-- A smooth local trivialisation of an official bundle as one of an interval bundle of the
proofs. -/
def openTrivialisation (h : Manifold.IsIBundleWithZeroSection J I q z)
    (T : Trivialization unitInterval q) (hT : ContMDiffOn J (I.prod (𝓡∂ 1)) ∞ T T.source)
    (hT' : ContMDiffOn (I.prod (𝓡∂ 1)) J ∞ T.toOpenPartialHomeomorph.symm T.target) :
    (⟨openProj q ⁻¹' T.baseSet, T.open_baseSet.preimage (contMDiff_openProj h).continuous⟩ :
      TopologicalSpace.Opens (openFibres q)) ≃ₘ^∞⟮J, I.prod 𝓘(ℝ)⟯
        (⟨T.baseSet, T.open_baseSet⟩ : TopologicalSpace.Opens F) × Canon.openUnitInterval where
  toFun x := (⟨q x, x.2⟩, openHeight T x x.2)
  invFun w := ⟨openPoint T w.1 w.1.2 w.2, by
    show q (T.toOpenPartialHomeomorph.symm _) ∈ T.baseSet
    rw [T.proj_symm_apply (T.mem_target.2 w.1.2)]
    exact w.1.2⟩
  left_inv x := by
    refine Subtype.ext (Subtype.ext ?_)
    show T.toOpenPartialHomeomorph.symm (q x, (T x).2) = x
    exact T.symm_apply_mk_proj (T.mem_source.2 x.2)
  right_inv w := by
    have hw : ((w.1 : F), (⟨w.2, w.2.2.1.le, w.2.2.2.le⟩ : unitInterval)) ∈ T.target :=
      T.mem_target.2 w.1.2
    refine Prod.ext (Subtype.ext (T.proj_symm_apply hw)) (Subtype.ext ?_)
    exact congrArg (fun r : F × unitInterval => (r.2 : ℝ)) (T.apply_symm_apply hw)
  contMDiff_toFun := by
    have h1 : ContMDiff J (I.prod (𝓡∂ 1)) ∞ fun x : (⟨openProj q ⁻¹' T.baseSet,
        T.open_baseSet.preimage (contMDiff_openProj h).continuous⟩ :
          TopologicalSpace.Opens (openFibres q)) => T (x : openFibres q) :=
      hT.comp_contMDiff (contMDiff_subtype_val.comp contMDiff_subtype_val) fun x =>
        T.mem_source.2 x.2
    refine ContMDiff.prodMk (Manifold.contMDiff_opens_iff.2 ?_) (Manifold.contMDiff_opens_iff.2 ?_)
    · exact (contMDiff_openProj h).comp contMDiff_subtype_val
    · exact contMDiff_subtypeVal_Icc.comp (contMDiff_snd.comp h1)
  contMDiff_invFun := by
    have h1 : ContMDiff (I.prod 𝓘(ℝ)) (I.prod (𝓡∂ 1)) ∞
        fun w : (⟨T.baseSet, T.open_baseSet⟩ : TopologicalSpace.Opens F) × Canon.openUnitInterval =>
          ((w.1 : F), (⟨w.2, w.2.2.1.le, w.2.2.2.le⟩ : unitInterval)) :=
      (contMDiff_subtype_val.comp contMDiff_fst).prodMk (contMDiff_iff_comp_subtypeVal_Icc.2
        ⟨(continuous_subtype_val.comp continuous_snd).subtype_mk _,
          contMDiff_subtype_val.comp contMDiff_snd⟩)
    exact Manifold.contMDiff_opens_iff.2 (Manifold.contMDiff_opens_iff.2
      (hT'.comp_contMDiff h1 fun w => T.mem_target.2 w.1.2))

/-- The points of an official bundle of closed intervals with zero section that are no end points of
their fibre form an interval bundle of the proofs, with the same projection and the same zero
section. -/
theorem isIntervalBundleWithZeroSection_openFibres
    (h : Manifold.IsIBundleWithZeroSection J I q z) :
    Canon.IsIntervalBundleWithZeroSection I J (openProj q) (openSection h) := by
  refine ⟨contMDiff_openProj h, Manifold.contMDiff_opens_iff.2 h.contMDiff_section,
    h.proj_section, fun b => ?_⟩
  obtain ⟨T, hb, hT, hT', hs⟩ := h b
  refine ⟨⟨T.baseSet, T.open_baseSet⟩, openTrivialisation h T hT hT', hb, fun _ => rfl,
    fun y hy => Prod.ext (Subtype.ext (hs y y.2).1) (Subtype.ext ?_)⟩
  exact (hs y y.2).2

end Published2.Links.IntervalBundle

end
