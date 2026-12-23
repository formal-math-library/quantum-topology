/-
The bordered diagram on the surface of a bend.
-/
import Canon.Lemmas.BorderedFloer.DomainFiniteness
import Canon.Lemmas.BorderedFloer.Invariance.Stabilisation.Basic
import Canon.Lemmas.FloerTheory.BorderedSides.Proofs.CrossGenus
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.StabilisedFamilies
import Canon.Lemmas.Surface.DiscTheorem
import Canon.Lemmas.Manifold3.HandlebodySurface

/-!
# Stabilised bordered diagrams from cross maps

A cross map takes the surface of a bordered diagram, without a point of the region of the
basepoint, to a closed surface without two circles crossing once, holomorphically on the chart at
the puncture.  It gives a bordered diagram on that surface: the carried curves and the two
circles.  That diagram is a stabilisation of the first in the region of the basepoint.

## Main definitions

* `FloerTheory.BorderedSides.IsCrossMap`: cross maps.
* `FloerTheory.BorderedSides.IsCrossMap.stabilised`: the diagram on the target.

## Main results

* `FloerTheory.BorderedSides.IsCrossMap.baseStabilisation`: it is a stabilisation.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter HeegaardFloer BorderedFloer FloerAnalysis

noncomputable section

namespace FloerTheory.BorderedSides

variable {k : ℕ} {Z : PointedMatchedCircle k} {H : AnalyticBorderedDiagram Z}
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- The map `f` takes the surface of `H` without the point `q` of the region of the basepoint to
a surface without the circles `a` and `b`, which cross once, holomorphically on the chart at the
puncture. -/
structure IsCrossMap (H : AnalyticBorderedDiagram Z) (f : OpenPartialHomeomorph H.Surface S)
    (q : H.Surface) (a b : Circle → S) : Prop where
  /-- The point is in the region of the basepoint. -/
  point_mem : q ∈ H.baseRegion
  /-- It is off the chart at the puncture. -/
  point_notMem : q ∉ H.endChart.source
  /-- The map is defined off the point. -/
  source_eq : f.source = {q}ᶜ
  /-- Its values are the points off the circles. -/
  target_eq : f.target = (range a ∪ range b)ᶜ
  /-- It is smooth. -/
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f f.source
  /-- So is its inverse. -/
  smooth_symm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f.symm f.target
  /-- It preserves orientation. -/
  positive : IsOrientationPreservingOn f f.source
  /-- The first circle is embedded. -/
  embedding_left : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ a
  /-- So is the second. -/
  embedding_right : Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ b
  /-- They meet once. -/
  meets : ∃ s, range a ∩ range b = {a s}
  /-- They cross there. -/
  crosses : ∀ s t, a s = b t → (conj (velocity a s) * velocity b t).im ≠ 0
  /-- The map is holomorphic in the chart at the puncture. -/
  holomorphic : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (f ∘ H.endChart.symm) H.endChart.target
  /-- So is the chart in the new surface. -/
  holomorphic_symm :
    MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (H.endChart ∘ f.symm) (f '' H.endChart.source)

/-- The velocity of a carried curve which is smooth at a point. -/
theorem velocity_comp_of_contMDiffAt {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X]
    {c : Circle → X} {s : Circle} (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) {f : X → S}
    (hf : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s)) :
    velocity (f ∘ c) s = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c s) (velocity c s) := by
  have h0 : s * Circle.exp 0 = s := by rw [Circle.exp_zero, mul_one]
  have hang : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) (fun θ => c (s * Circle.exp θ)) 0 := by
    rw [← h0] at hc
    exact (hc.comp (0 : ℝ)
      ((contMDiff_const.mul contMDiff_circleExp) 0)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (c (s * Circle.exp 0)) := by rwa [h0]
  rw [MOV.velocity_eq_mfderiv
      (MDifferentiableAt.comp (f := fun θ => c (s * Circle.exp θ)) (g := f) 0 hf' hang),
    MOV.velocity_eq_mfderiv hang]
  have h := mfderiv_comp (I := 𝓘(ℝ, ℝ)) (f := fun θ => c (s * Circle.exp θ)) (g := f) 0 hf' hang
  rw [h0] at h
  exact congrArg (fun L => L (1 : ℝ)) h

omit [ChartedSpace ℂ S] in
/-- Carried sets in the domain are disjoint from carried disjoint sets. -/
theorem disjoint_image_carried {f : OpenPartialHomeomorph H.Surface S} {s t : Set H.Surface}
    (hs : s ⊆ f.source) (ht : t ⊆ f.source)
    (hst : Disjoint s t) : Disjoint (f '' s) (f '' t) :=
  disjoint_left.2 fun _ ⟨_, hx, hxy⟩ ⟨_, hy, hyz⟩ => disjoint_left.1 hst hx
    (f.injOn (hs hx) (ht hy) (hxy.trans hyz.symm) ▸ hy)

namespace IsCrossMap

variable {f : OpenPartialHomeomorph H.Surface S} {q : H.Surface} {a b : Circle → S}
  (h : IsCrossMap H f q a b)
include h

/-- The point is off all curves. -/
theorem point_notMem_curves : q ∉ H.alphaSet ∪ H.betaSet := fun hq =>
  BaseStabilisation.notMem_baseRegion H hq h.point_mem

/-- The chart is in the domain. -/
theorem source_endChart : H.endChart.source ⊆ f.source := fun _ hx =>
  h.source_eq ▸ fun hxq => h.point_notMem (mem_singleton_iff.1 hxq ▸ hx)

/-- The puncture is in the domain. -/
theorem puncture_mem : H.puncture ∈ f.source := h.source_endChart H.endChart_spec.1

/-- The curves are in the domain. -/
theorem mem_source {x : H.Surface} (hx : x ∈ H.alphaSet ∪ H.betaSet) : x ∈ f.source :=
  h.source_eq ▸ fun hxq => h.point_notMem_curves (mem_singleton_iff.1 hxq ▸ hx)

/-- The arcs are in the domain. -/
theorem arc_mem (i : Fin (2 * k)) (u : Circle) : H.arc i u ∈ f.source :=
  h.mem_source (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩)))

/-- The α-circles are in the domain. -/
theorem alpha_mem (i : Fin H.alphaCount) (u : Circle) : H.alpha i u ∈ f.source :=
  h.mem_source (Or.inl (Or.inl (Or.inr (mem_iUnion.2 ⟨i, mem_range_self u⟩))))

/-- The β-circles are in the domain. -/
theorem beta_mem (j : Fin H.genus) (u : Circle) : H.beta j u ∈ f.source :=
  h.mem_source (Or.inr (mem_iUnion.2 ⟨j, mem_range_self u⟩))

/-- The values miss the two circles. -/
theorem map_notMem {x : H.Surface} (hx : x ∈ f.source) : f x ∉ range a ∧ f x ∉ range b := by
  have hmem := f.map_source hx
  rw [h.target_eq] at hmem
  exact ⟨fun e => hmem (Or.inl e), fun e => hmem (Or.inr e)⟩

/-- Carried crossings stay crossings. -/
theorem crosses_carried {c d : Circle → H.Surface} {s t : Circle} (hcs : c s ∈ f.source)
    (hds : d t ∈ f.source) (hst : f (c s) = f (d t))
    (hc : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ c s) (hd : ContMDiffAt (𝓡 1) 𝓘(ℝ, ℂ) ∞ d t)
    (hx : c s = d t → (conj (velocity c s) * velocity d t).im ≠ 0) :
    (conj (velocity (f ∘ c) s) * velocity (f ∘ d) t).im ≠ 0 := by
  have heq := f.injOn hcs hds hst
  have hm : ∀ x ∈ f.source, MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x := fun x hx =>
    (h.smooth.contMDiffAt (f.open_source.mem_nhds hx)).mdifferentiableAt (by simp)
  rw [velocity_comp_of_contMDiffAt hc (hm _ hcs), velocity_comp_of_contMDiffAt hd (hm _ hds), heq]
  exact (MOV.im_conj_mul_apply (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f (d t) : ℂ →L[ℝ] ℂ)
    (velocity c s) (velocity d t)).trans_ne (mul_ne_zero (h.positive _ hds).ne' (hx heq))

variable [RiemannSurface S]

/-- The circles have dense complement. -/
theorem dense_target : Dense f.target := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hd : ∀ {c : Circle → S}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c →
      IsClosed (range c) ∧ Dense (range c)ᶜ := fun {c} hc => by
    refine ⟨(isCompact_range hc.contMDiff.continuous).isClosed, fun y => ?_⟩
    by_cases hy : y ∈ range c
    · simpa using MOV.sdiff_subset_closure_compl hc.contMDiff isClosed_empty ⟨hy, id⟩
    · exact subset_closure hy
  rw [h.target_eq, compl_union]
  exact (hd h.embedding_left).2.inter_of_isOpen_left (hd h.embedding_right).2
    (hd h.embedding_left).1.isOpen_compl

/-- The target surface is connected. -/
theorem connectedSpace : ConnectedSpace S := by
  have : T1Space H.Surface := inferInstance
  have hc : IsPreconnected f.target := by
    rw [← f.image_source_eq_target, h.source_eq]
    refine IsPreconnected.image ?_ f (h.source_eq ▸ f.continuousOn)
    rw [compl_eq_univ_sdiff]
    exact MOV.isPreconnected_sdiff_singleton isOpen_univ isPreconnected_univ q
  exact { toPreconnectedSpace := ⟨h.dense_target.closure_eq ▸ hc.closure⟩
          toNonempty := ⟨f H.puncture⟩ }

/-- Carried connected complements: the complement of a carried closed set and one of the circles
is connected, as the other circle is nowhere dense. -/
theorem isConnected_compl_carried {A : Set H.Surface} (hA : IsClosed A) (hAs : A ⊆ f.source)
    (hc : IsConnected Aᶜ) {x : H.Surface} (hx : x ∉ A) (hxs : x ∈ f.source) {R : Set S}
    (hR : IsClosed R) (hRt : R ⊆ range a ∪ range b) : IsConnected (f '' A ∪ R)ᶜ := by
  have hsub : Aᶜ \ {q} ⊆ f.source := fun y hy => h.source_eq ▸ hy.2
  have hpre : IsPreconnected (f '' (Aᶜ \ {q})) :=
    (MOV.isPreconnected_sdiff_singleton hA.isOpen_compl hc.isPreconnected q).image f
      (f.continuousOn.mono hsub)
  have hin : f '' (Aᶜ \ {q}) ⊆ (f '' A ∪ R)ᶜ := by
    rintro _ ⟨y, hy, rfl⟩ (⟨z, hz, hzy⟩ | hR')
    · exact hy.1 (f.injOn (hAs hz) (hsub hy) hzy ▸ hz)
    · exact (hRt hR').elim (h.map_notMem (hsub hy)).1 (h.map_notMem (hsub hy)).2
  refine ⟨⟨f x, hin (mem_image_of_mem f ⟨hx, ?_⟩)⟩, hpre.subset_closure hin fun y hy => ?_⟩
  · exact (h.source_eq ▸ hxs : x ∈ ({q}ᶜ : Set H.Surface))
  · have ho : IsOpen (f '' A ∪ R)ᶜ := by
      have : CompactSpace H.Surface := inferInstance
      exact ((hA.isCompact.image_of_continuousOn (f.continuousOn.mono hAs)).isClosed.union
        hR).isOpen_compl
    refine mem_closure_iff.2 fun N hN hyN => ?_
    obtain ⟨z, ⟨hzN, hzo⟩, hzt⟩ := h.dense_target.inter_open_nonempty _ (hN.inter ho) ⟨y, hyN, hy⟩
    refine ⟨z, hzN, f.symm z, ⟨fun hzA => hzo (Or.inl ⟨_, hzA, f.right_inv hzt⟩), ?_⟩,
      f.right_inv hzt⟩
    exact (h.source_eq ▸ f.map_target hzt : f.symm z ∈ ({q}ᶜ : Set H.Surface))

variable [CompactSpace S]

/-- The genus of the target. -/
theorem genus_spec :
    Nonempty (S ≃ₜ frontier (Manifold3.handlebody (k + (H.alphaCount + 1)))) := by
  obtain ⟨g⟩ := H.genus_spec
  obtain ⟨s, hs⟩ := h.meets
  obtain ⟨t, ht⟩ : a s ∈ range b := (hs.symm.subset rfl).2
  exact Surface.nonempty_homeomorph_of_isOfType
    (isOfType_of_crossMap ((Manifold3.isOfType_frontier_handlebody _).of_homeomorph g.symm)
      h.source_eq h.target_eq h.smooth h.positive h.embedding_left h.embedding_right ht.symm hs
      (h.crosses s t ht.symm)) (Manifold3.isOfType_frontier_handlebody _)

/-- **The stabilised diagram** on the target: the chart, the curves and the arcs are carried, the
two circles come first. -/
@[reducible] def stabilised : AnalyticBorderedDiagram Z where
  Surface := S
  connectedSpace := h.connectedSpace
  alphaCount := H.alphaCount + 1
  genus_spec := h.genus_spec
  puncture := f H.puncture
  endChart := f.symm.trans H.endChart
  endChart_spec := by
    obtain ⟨hp, hp0, htgt, -, -⟩ := H.endChart_spec
    refine ⟨⟨f.map_source h.puncture_mem, ?_⟩, ?_, ?_, h.holomorphic_symm.mono ?_,
      h.holomorphic.mono inter_subset_left⟩
    · show f.symm (f H.puncture) ∈ H.endChart.source
      rwa [f.left_inv h.puncture_mem]
    · show H.endChart (f.symm (f H.puncture)) = 0
      rwa [f.left_inv h.puncture_mem]
    · rw [← htgt]
      ext z
      exact ⟨fun hz => hz.1, fun hz => ⟨hz, h.source_endChart (H.endChart.map_target hz)⟩⟩
    · rintro x ⟨hx, hxs⟩
      exact ⟨_, hxs, f.right_inv hx⟩
  angle := H.angle
  angle_spec := H.angle_spec
  beta := Fin.cons b fun j => f ∘ H.beta j
  alpha := Fin.cons a fun i => f ∘ H.alpha i
  arc i := f ∘ H.arc i
  circle_spec := by
    have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
    have : IsManifold 𝓘(ℝ, ℂ) ∞ H.Surface := HeegaardFloer.SmoothEmbedding.isManifold_real _
    have hnew : ∀ {c : Circle → S}, range c ⊆ range a ∪ range b →
        Disjoint (range c) (f.symm.trans H.endChart).source := fun hc =>
      disjoint_left.2 fun y hy hys => (h.target_eq ▸ hys.1 : y ∈ (range a ∪ range b)ᶜ) (hc hy)
    have hold : ∀ {c : Circle → H.Surface}, Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ c ∧
        Disjoint (range c) H.endChart.source → (∀ u, c u ∈ f.source) →
        Manifold.IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℂ) ∞ (f ∘ c) ∧
          Disjoint (range (f ∘ c)) (f.symm.trans H.endChart).source := fun {c} hc hcs => by
      refine ⟨MOV.isSmoothEmbedding_comp_of_source h.smooth h.positive hc.1 hcs,
        disjoint_left.2 ?_⟩
      rintro _ ⟨u, rfl⟩ hy
      exact disjoint_left.1 hc.2 (mem_range_self u) (f.left_inv (hcs u) ▸ hy.2)
    refine ⟨Fin.cases ⟨h.embedding_right, hnew subset_union_right⟩ fun j =>
        hold (H.circle_spec.1 j) (h.beta_mem j),
      Fin.cases ⟨h.embedding_left, hnew subset_union_left⟩ fun i =>
        hold (H.circle_spec.2.1 i) (h.alpha_mem i), fun i j hij => ?_, fun i j hij => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          refine disjoint_right.2 ?_
          rintro _ ⟨u, rfl⟩
          exact (h.map_notMem (h.beta_mem j u)).2
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          refine disjoint_left.2 ?_
          rintro _ ⟨u, rfl⟩
          exact (h.map_notMem (h.beta_mem i u)).2
        | succ j =>
          simp only [Fin.cons_succ, range_comp]
          exact disjoint_image_carried (range_subset_iff.2 (h.beta_mem i))
            (range_subset_iff.2 (h.beta_mem j))
            (H.circle_spec.2.2.1 fun e => hij (congrArg Fin.succ e))
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j =>
          refine disjoint_right.2 ?_
          rintro _ ⟨u, rfl⟩
          exact (h.map_notMem (h.alpha_mem j u)).1
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          refine disjoint_left.2 ?_
          rintro _ ⟨u, rfl⟩
          exact (h.map_notMem (h.alpha_mem i u)).1
        | succ j =>
          simp only [Fin.cons_succ, range_comp]
          exact disjoint_image_carried (range_subset_iff.2 (h.alpha_mem i))
            (range_subset_iff.2 (h.alpha_mem j))
            (H.circle_spec.2.2.2 fun e => hij (congrArg Fin.succ e))
  arc_spec := by
    refine ⟨fun i => ?_, fun i i' hii => ?_⟩
    · obtain ⟨hemb, hone, hsm, hdisj⟩ := H.arc_spec.1 i
      refine ⟨((f.continuousOn.comp_continuous hemb.continuous (h.arc_mem i)).isClosedEmbedding
        fun u v e => hemb.injective (f.injOn (h.arc_mem i u) (h.arc_mem i v) e)).isEmbedding,
        congrArg f hone, fun s hs => ?_, Fin.cases ?_ fun i' => ?_⟩
      · obtain ⟨hc, hv⟩ := hsm s hs
        have hm := h.smooth.contMDiffAt (f.open_source.mem_nhds (h.arc_mem i s))
        refine ⟨hm.comp s hc, ?_⟩
        rw [velocity_comp_of_contMDiffAt hc (hm.mdifferentiableAt (by simp))]
        exact fun e => hv ((fun (L : ℂ →L[ℝ] ℂ) (hL : L.det ≠ 0) =>
          (L.toContinuousLinearEquivOfDetNeZero hL).injective) _
          (h.positive _ (h.arc_mem i s)).ne' (e.trans (map_zero _).symm))
      · refine disjoint_left.2 ?_
        rintro _ ⟨u, rfl⟩
        exact (h.map_notMem (h.arc_mem i u)).1
      · simp only [Fin.cons_succ, range_comp]
        exact disjoint_image_carried (range_subset_iff.2 (h.arc_mem i))
          (range_subset_iff.2 (h.alpha_mem i')) (hdisj i')
    · rw [range_comp, range_comp, ← f.injOn.image_inter (range_subset_iff.2 (h.arc_mem i))
        (range_subset_iff.2 (h.arc_mem i')), H.arc_spec.2 i i' hii, image_singleton]
  arc_rays i z hz := by
    rw [← H.arc_rays i z hz, range_comp]
    exact f.injOn.mem_image_iff (range_subset_iff.2 (h.arc_mem i))
      (h.source_endChart (H.endChart.map_target (H.endChart_spec.2.2.1 ▸ hz)))
  transverse := by
    refine ⟨fun i j s t e => ?_, fun i j s t e => ?_⟩
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact h.crosses s t e
        | succ j => exact absurd ⟨s, e⟩ (h.map_notMem (h.beta_mem j t)).1
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd ⟨t, e.symm⟩ (h.map_notMem (h.alpha_mem i s)).2
        | succ j =>
          exact h.crosses_carried (h.alpha_mem i s) (h.beta_mem j t) e
            ((H.circle_spec.2.1 i).1.contMDiff s) ((H.circle_spec.1 j).1.contMDiff t)
            (H.transverse.1 i j s t)
    · induction j using Fin.cases with
      | zero => exact absurd ⟨t, e.symm⟩ (h.map_notMem (h.arc_mem i s)).2
      | succ j =>
        have he := f.injOn (h.arc_mem i s) (h.beta_mem j t) e
        have hne : s ≠ 1 := fun h1 => by
          rw [h1, (H.arc_spec.1 i).2.1] at he
          exact disjoint_left.1 (H.circle_spec.1 j).2 (mem_range_self t) (he ▸ H.endChart_spec.1)
        exact h.crosses_carried (h.arc_mem i s) (h.beta_mem j t) e
          ((H.arc_spec.1 i).2.2.1 s hne).1 ((H.circle_spec.1 j).1.contMDiff t)
          (H.transverse.2 i j s t)
  connected := by
    obtain ⟨hs, hα⟩ := DomainFiniteness.baseRay_subset H
      (show H.endChart.symm ((1 / 2 : ℝ) : ℂ) ∈ H.baseRay from ⟨1 / 2, by norm_num, rfl⟩)
    set x := H.endChart.symm ((1 / 2 : ℝ) : ℂ)
    have hxs := h.source_endChart hs
    have hβc : IsClosed ({H.puncture} ∪ H.betaSet) :=
      isClosed_singleton.union (DomainFiniteness.isClosed_betaSet H)
    refine ⟨?_, ?_⟩
    · have := h.isConnected_compl_carried (DomainFiniteness.isClosed_alphaSet H)
        (fun y hy => h.mem_source (Or.inl hy)) H.connected.1 hα hxs
        (R := range a) (isCompact_range h.embedding_left.contMDiff.continuous).isClosed
        subset_union_left
      show IsConnected ({f H.puncture} ∪
        (⋃ i, range ((Fin.cons a fun i => f ∘ H.alpha i : Fin (H.alphaCount + 1) → Circle → S) i)) ∪
        ⋃ i, range (f ∘ H.arc i))ᶜ
      rw [MOV.iUnion_range_cons_comp]
      convert this using 2
      simp only [AnalyticBorderedDiagram.alphaSet, image_union, image_singleton, image_iUnion,
        range_comp]
      ac_rfl
    · have := h.isConnected_compl_carried hβc
        (union_subset (singleton_subset_iff.2 h.puncture_mem) fun y hy => h.mem_source (Or.inr hy))
        H.connected.2 (fun hx => hx.elim (fun e => hα (Or.inl (Or.inl e))) fun hb => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 hb
          exact disjoint_left.1 (H.circle_spec.1 j).2 hj hs) hxs
        (R := range b) (isCompact_range h.embedding_right.contMDiff.continuous).isClosed
        subset_union_right
      show IsConnected ({f H.puncture} ∪
        ⋃ i, range ((Fin.cons b fun j => f ∘ H.beta j : Fin (H.genus + 1) → Circle → S) i))ᶜ
      rw [MOV.iUnion_range_cons_comp, ← union_assoc, ← image_singleton, ← image_union]
      exact this

/-- **The diagram on the target is a stabilisation** of the first. -/
def baseStabilisation : BaseStabilisation H h.stabilised where
  point := q
  point_mem := h.point_mem
  point_notMem := h.point_notMem
  map := f
  alphaEquiv := (finSuccEquiv H.alphaCount).symm
  betaEquiv := (finSuccEquiv H.genus).symm
  crossing := a h.meets.choose
  crossing_eq := by simpa using h.meets.choose_spec
  source_eq := h.source_eq
  target_eq := by simpa using h.target_eq
  smooth := h.smooth
  smooth_symm := h.smooth_symm
  positive := h.positive
  angle_eq := rfl
  chart_image := by
    ext y
    refine ⟨?_, fun hy => ⟨_, hy.2, f.right_inv hy.1⟩⟩
    rintro ⟨x, hx, rfl⟩
    refine ⟨f.map_source (h.source_endChart hx), ?_⟩
    show f.symm (f x) ∈ H.endChart.source
    rwa [f.left_inv (h.source_endChart hx)]
  chart_eq x hx := congrArg H.endChart (f.left_inv (h.source_endChart hx))
  alpha_image i := by simp [stabilised, range_comp]
  beta_image j := by simp [stabilised, range_comp]
  arc_image i := (range_comp _ _).symm

end IsCrossMap

end FloerTheory.BorderedSides

end
