/-
Pairs on four-manifolds which are unions of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Count.Cylinder
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Limits.NeckGauge

/-!
# Pairs on unions of cylinders

A pair on a four-manifold which is a union of cylinders is a family of pairs on the cylinders.  We
compare smoothness, gauge transformations and limits.

## Main results

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_comp_eq`: functions on the
  cylinders as functions on their union.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.isSmooth_iff`: smooth pairs.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.isGaugeEquivalent_of_forall`: gauge
  transformations.
* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.isAsymptotic_comp`: limits.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function MonopoleFloer

noncomputable section

namespace FurtherProofs.MonopoleKnot

open InstantonKnot

namespace SpincBundle.Cobordism.IsCylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c)
include h

theorem mem_source (i : ι) (p : ℝ × (N i).Slice) : p ∈ (c i).source :=
  h.source_eq i ▸ mem_univ p

/-- Every point lies on one of the cylinders. -/
theorem exists_eq (x : M) : ∃ i p, c i p = x := by
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.iUnion_target.symm ▸ mem_univ x)
  exact ⟨i, _, (c i).right_inv hi⟩

/-- **Functions on the cylinders** are one function on their union. -/
theorem exists_comp_eq {X : Type*} (u : ∀ i, ℝ × (N i).Slice → X) :
    ∃ v : M → X, ∀ i, v ∘ c i = u i := by
  choose i p hp using h.exists_eq
  have h1 (k l : ι) (q : ℝ × (N k).Slice) (q' : ℝ × (N l).Slice) (hq : c k q = c l q') :
      u k q = u l q' := by
    obtain rfl : k = l := by
      by_contra hkl
      exact (h.disjoint hkl).le_bot ⟨(c k).map_source (h.mem_source k q),
        hq ▸ (c l).map_source (h.mem_source l q')⟩
    rw [(c k).injOn (h.mem_source k q) (h.mem_source k q') hq]
  exact ⟨fun x => u (i x) (p x), fun k => funext fun q => h1 _ _ _ _ (hp _)⟩

variable {u v : M → PairSpace}

/-- **Smooth pairs.** -/
theorem isSmooth_iff : S.pairs.IsSmooth v ↔ ∀ i, (N i).spinc.pairs.IsSmooth (v ∘ c i) := by
  have h1 (i : ι) := isIdentification_pairs (h.isIdentification_plus i)
  refine ⟨fun hv i => MetricBundle.isSmooth_iff.2 fun p =>
    ((h1 i).isSmoothAt_comp_iff (h.mem_source i p)).2 (hv.isSmoothAt _), fun hv =>
      MetricBundle.isSmooth_iff.2 fun x => ?_⟩
  obtain ⟨i, p, rfl⟩ := h.exists_eq x
  exact ((h1 i).isSmoothAt_comp_iff (h.mem_source i p)).1 ((hv i).isSmoothAt _)

/-- **Gauge transformations on the cylinders** are one gauge transformation on their union. -/
theorem isGaugeEquivalent_of_forall
    (huv : ∀ i, IsGaugeEquivalent (N i).metric.cylinder (u ∘ c i) (v ∘ c i)) :
    IsGaugeEquivalent T u v := by
  choose g hg h1 h2 using huv
  obtain ⟨f, hf⟩ := h.exists_comp_eq g
  have hi (i : ι) := (h.isIdentification_plus i).toIsIdentification
  have hs : ContMDiff I 𝓘(ℝ, ℂ) ∞ f := fun x => by
    obtain ⟨i, p, rfl⟩ := h.exists_eq x
    have hp := h.mem_source i p
    refine ((hg i).contMDiffAt.comp (c i p) ((hi i).contMDiffAt_symm hp)).congr_of_eventuallyEq ?_
    filter_upwards [(c i).open_target.mem_nhds ((c i).map_source hp)] with y hy
    exact (congrArg f ((c i).right_inv hy).symm).trans (congrFun (hf i) _)
  refine ⟨f, hs, fun x => ?_, funext fun x => ?_⟩
  · obtain ⟨i, p, rfl⟩ := h.exists_eq x
    exact (congrArg norm (congrFun (hf i) p)).trans (h1 i p)
  · obtain ⟨i, p, rfl⟩ := h.exists_eq x
    have h3 := gauge_comp (hi i) (h.mem_source i p) (hs.mdifferentiable (by simp) (c i p)) u
    rw [hf i, h2 i] at h3
    exact h3.symm

/-- **The limits** on the cylinders. -/
theorem isAsymptotic_comp {x y : ∀ i, MonopoleFloer.Field (N i).Slice}
    (hv : IsAsymptotic W.toEnd v fun | .inl i => x i | .inr i => y i) (i : ι) :
    IsAsymptotic (N i).cylinder.toEnd (v ∘ c i) fun | .inl _ => x i | .inr _ => y i := by
  obtain ⟨r, -, hr⟩ := h.exists_slice_eq
  have h1 (a : ℝ) := (N i).pathEquiv_symm_translate (v ∘ c i) a
  refine ⟨h.isSmooth_iff.1 hv.1 i, ?_⟩
  rintro (k | k)
  · refine End.hasLimit_iff.1 ((End.hasLimit_iff.2 (hv.2 (.inl i))).shift
      ((W.toEnd (.inl i)).sign_mul_self) (R := r - 1) (a := r - 1) fun t ht => ?_)
    have ht : r - 1 < -1 * t := ht
    obtain ⟨h3, h4⟩ := (hr i v (t + (r - 1))).1 (by linarith)
    have h5 : t + (r - 1) - r = t + -1 := by ring
    refine (congrArg₂ (fun a b => _ = a ∧ _ = b) h3 h4).mpr ?_
    rw [h5]
    exact ⟨congrFun (congrArg Prod.fst (h1 (-1))) t, congrFun (congrArg Prod.snd (h1 (-1))) t⟩
  · refine End.hasLimit_iff.1 ((End.hasLimit_iff.2 (hv.2 (.inr i))).shift
      ((W.toEnd (.inr i)).sign_mul_self) (R := r - 1) (a := 1 - r) fun t ht => ?_)
    have ht : r - 1 < 1 * t := ht
    obtain ⟨h3, h4⟩ := (hr i v (t + (1 - r))).2 (by linarith)
    have h5 : t + (1 - r) + r = t + 1 := by ring
    refine (congrArg₂ (fun a b => _ = a ∧ _ = b) h3 h4).mpr ?_
    rw [h5]
    exact ⟨congrFun (congrArg Prod.fst (h1 1)) t, congrFun (congrArg Prod.snd (h1 1)) t⟩

/-- **Constant pairs** tend to their values on the slices. -/
theorem isAsymptotic_of_comp_eq {x : ∀ i, MonopoleFloer.Field (N i).Slice}
    (hx : ∀ i, IsSmoothField (x i)) (hv : ∀ i, v ∘ c i = (N i).pathEquiv (0, fun _ => x i)) :
    IsAsymptotic W.toEnd v fun | .inl i => x i | .inr i => x i := by
  obtain ⟨r, -, hr⟩ := h.exists_slice_eq
  have h1 (i : ι) (t : ℝ) : (h.neck i).time v t = 0 ∧ (h.neck i).slice v t = x i :=
    (h.neck i).time_slice_eq (c := 0) (z := fun _ => x i) fun y => congrFun (hv i) (t, y)
  refine ⟨h.isSmooth_iff.2 fun i => hv i ▸ (N i).isSmooth_pathEquiv_const (hx i), ?_⟩
  rintro (i | i)
  · refine ⟨0, 1, one_pos, End.isAsymptotic_of_eq (fun t ht => ?_) 1⟩
    obtain ⟨h2, h3⟩ := (hr i v t).1 (by simpa using ht)
    exact ⟨h2.trans (h1 i _).1, h3.trans (h1 i _).2⟩
  · refine ⟨0, 1, one_pos, End.isAsymptotic_of_eq (fun t ht => ?_) 1⟩
    obtain ⟨h2, h3⟩ := (hr i v t).2 (by simpa using ht)
    exact ⟨h2.trans (h1 i _).1, h3.trans (h1 i _).2⟩

end SpincBundle.Cobordism.IsCylinder

end FurtherProofs.MonopoleKnot
