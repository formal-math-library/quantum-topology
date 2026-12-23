/-
The pushed pairs of a line field near compact parts of the surface.
-/
import Canon.Lemmas.FurtherTheory.RegionGleam.IndexExists
import Canon.Topology.PiecewiseLinear.Shadow.Gleam

/-!
# Pairs near compact parts

Away from the singular points the pairs of a line field lift near each point to two continuous
pushes, and over a compact part of the surface short pushes stay in given neighbourhoods.  So at
a fixed short time a symmetric continuous function of the pairs is continuous, and along a
segment the pairs lift to two curves.

## Main results

* `FurtherTheory.RegionGleam.exists_lift_near`: lifts near a point.
* `FurtherTheory.RegionGleam.eventually_pair_forall`: pushes over compact parts.
* `FurtherTheory.RegionGleam.continuousOn_pairFun`: symmetric functions of the pairs.
* `FurtherTheory.RegionGleam.exists_lift_segment`: lifts along segments.
-/

noncomputable section

open Set Metric Filter Topology Geometry Geometry.SimplicialComplex

namespace FurtherTheory.RegionGleam

open HandleCalculus HandleCalculus.LineField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {k : ℕ} {W X : Set E}
  {C B : Set (Fin k → ℝ)} {f : (Fin k → ℝ) → E} {P : (Fin k → ℝ) → ℝ → Sym2 E} {y : Fin k → ℝ}

/-- Near a point where pairs are pushes off the sheet they are the values of two continuous
pushes, of the manifold, off the polyhedron away from the boundary. -/
theorem exists_lift_near (h : IsPushOffAt W X C B f P y) :
    ∃ N ∈ 𝓝[C] y, N ⊆ C ∧ ∃ ε > (0 : ℝ), ∃ α β : (Fin k → ℝ) × ℝ → E,
      ContinuousOn α (N ×ˢ Icc 0 ε) ∧ ContinuousOn β (N ×ˢ Icc 0 ε) ∧
      (∀ z ∈ N, α (z, 0) = f z ∧ β (z, 0) = f z) ∧
      ∀ z ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, P z s = s(α (z, s), β (z, s)) ∧
        α (z, s) ∈ W ∧ β (z, s) ∈ W ∧ (z ∈ B → α (z, s) ∈ X ∧ β (z, s) ∈ X) ∧
          (z ∉ B → α (z, s) ∉ X ∧ β (z, s) ∉ X) := by
  obtain ⟨g, N, ε, a, b, ⟨hg, hW, -, -, hNC, hN, -, -, -⟩, -, hε, hc, h0, hs⟩ := h
  have hm : ∀ z ∈ N, ∀ s ∈ Icc (0 : ℝ) ε, a z s ∈ Icc (-1) 1 ∧ b z s ∈ Icc (-1) 1 :=
    fun z hz s hs' => by
      rcases hs'.1.eq_or_lt with rfl | hlt
      · exact ⟨(h0 z hz).1, (h0 z hz).2.1⟩
      · exact ⟨(hs z hz s ⟨hlt, hs'.2⟩).1, (hs z hz s ⟨hlt, hs'.2⟩).2.1⟩
  refine ⟨N, hN, hNC, ε, hε, fun p => g (a p.1 p.2), fun p => g (b p.1 p.2),
    hg.continuousOn.comp (continuous_fst.comp_continuousOn hc) fun p hp => (hm _ hp.1 _ hp.2).1,
    hg.continuousOn.comp (continuous_snd.comp_continuousOn hc) fun p hp => (hm _ hp.1 _ hp.2).2,
    fun z hz => ⟨(h0 z hz).2.2.1, (h0 z hz).2.2.2⟩, fun z hz s hs' => ?_⟩
  obtain ⟨ha, hb, hP, -, -, hbd, hint⟩ := hs z hz s hs'
  exact ⟨hP, hW (mem_image_of_mem g ha), hW (mem_image_of_mem g hb),
    fun hzB => ⟨(hbd hzB).1, (hbd hzB).2.1⟩, fun hzB =>
    ⟨(hint hzB).1, fun hX => by have := hint hzB; tauto⟩⟩

variable {A : Set (Fin k → ℝ)}

/-- **Short pushes over a compact part.**  A property holding, within the manifold, near the
points of a compact part of the sheet holds for all short pushes over it, and these are off the
polyhedron away from the boundary and in it on the boundary. -/
theorem eventually_pair_forall (hA : IsCompact A) (hAC : A ⊆ C)
    (hP : ∀ z ∈ A, IsPushOffAt W X C B f P z) {p : (Fin k → ℝ) → E → Prop}
    (hp : ∀ z ∈ A, ∀ᶠ q in 𝓝[C] z ×ˢ 𝓝[W] f z, p q.1 q.2) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ∀ e ∈ P z s,
      p z e ∧ e ∈ W ∧ (e ∈ X ↔ z ∈ B) := by
  refine hA.induction_on (p := fun A' => ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ A', ∀ e ∈ P z s,
    p z e ∧ e ∈ W ∧ (e ∈ X ↔ z ∈ B)) (Eventually.of_forall fun s z hz => absurd hz (notMem_empty z))
    (fun A' A'' hsub h => h.mono fun s hs z hz => hs z (hsub hz))
    (fun A' A'' h h' => (h.and h').mono fun s hs z hz => hz.elim (hs.1 z) (hs.2 z)) fun z hz => ?_
  obtain ⟨N, hN, hNC, ε, hε, α, β, hα, hβ, h0, hs⟩ := exists_lift_near (hP z hz)
  have hzN : z ∈ N := mem_of_mem_nhdsWithin (hAC hz) hN
  have hev : ∀ {c : (Fin k → ℝ) × ℝ → E}, ContinuousOn c (N ×ˢ Icc 0 ε) → c (z, 0) = f z →
      (∀ w ∈ N, ∀ s ∈ Ioc (0 : ℝ) ε, c (w, s) ∈ W) →
        ∀ᶠ q in 𝓝[N] z ×ˢ 𝓝[>] (0 : ℝ), p q.1 (c q) := by
    intro c hc hc0 hcW
    have hI : ∀ᶠ q in 𝓝[N] z ×ˢ 𝓝[>] (0 : ℝ), q.1 ∈ N ∧ q.2 ∈ Ioc (0 : ℝ) ε :=
      prod_mem_prod (self_mem_nhdsWithin : N ∈ 𝓝[N] z) (Ioc_mem_nhdsGT hε)
    have hle : 𝓝[N] z ×ˢ 𝓝[>] (0 : ℝ) ≤ 𝓝[N ×ˢ Icc 0 ε] (z, (0 : ℝ)) := by
      rw [nhdsWithin_prod_eq]
      exact Filter.prod_mono le_rfl (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT hε))
    have ht : Tendsto c (𝓝[N] z ×ˢ 𝓝[>] (0 : ℝ)) (𝓝[W] f z) := tendsto_nhdsWithin_iff.2
      ⟨(hc0 ▸ (hc _ ⟨hzN, left_mem_Icc.2 hε.le⟩).tendsto).mono_left hle,
        hI.mono fun q hq => hcW _ hq.1 _ hq.2⟩
    exact ((tendsto_fst.mono_right (nhdsWithin_mono z hNC) |>.prodMk ht)
      |>.eventually (hp z hz)).mono fun q hq => hq
  have hle' : 𝓝[A] z ≤ 𝓝[N] z := (nhdsWithin_mono z hAC).trans (nhdsWithin_le_iff.2 hN)
  have hall : ∀ᶠ q in 𝓝[A] z ×ˢ 𝓝[>] (0 : ℝ), (p q.1 (α q) ∧ p q.1 (β q)) ∧
      (q.1 ∈ N ∧ q.2 ∈ Ioc (0 : ℝ) ε) :=
    (((hev hα (h0 z hzN).1 fun w hw s hs' => (hs w hw s hs').2.1).and
      (hev hβ (h0 z hzN).2 fun w hw s hs' => (hs w hw s hs').2.2.1)).and
        (prod_mem_prod (self_mem_nhdsWithin : N ∈ 𝓝[N] z) (Ioc_mem_nhdsGT hε))).filter_mono
          (Filter.prod_mono hle' le_rfl)
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hall
  refine ⟨{w | pa w}, hpa, hpb.mono fun s hs' w hw e he => ?_⟩
  obtain ⟨⟨h1, h2⟩, hwN, hsI⟩ := hab hw hs'
  obtain ⟨hPe, haW, hbW, hbd, hint⟩ := hs w hwN s hsI
  rw [hPe, Sym2.mem_iff] at he
  rcases he with rfl | rfl
  · exact ⟨h1, haW, fun hX => not_not.1 fun hB => (hint hB).1 hX, fun hB => (hbd hB).1⟩
  · exact ⟨h2, hbW, fun hX => not_not.1 fun hB => (hint hB).2 hX, fun hB => (hbd hB).2⟩

omit [NormedSpace ℝ E] in
/-- At a fixed short time a symmetric function continuous at the pushed points is continuous
along the pairs. -/
theorem continuousOn_pairFun {F : Type*} [TopologicalSpace F] {V : Set E} {s : ℝ}
    (Ψ : E → E → F) (hΨs : ∀ e e', Ψ e e' = Ψ e' e)
    (hΨ : ContinuousOn (fun p : E × E => Ψ p.1 p.2) (V ×ˢ V))
    (hlift : ∀ z ∈ A, ∃ N ∈ 𝓝[A] z, ∃ α β : (Fin k → ℝ) → E, ContinuousOn α N ∧ ContinuousOn β N ∧
      ∀ w ∈ N, P w s = s(α w, β w)) (hV : ∀ z ∈ A, ∀ e ∈ P z s, e ∈ V) :
    ContinuousOn (fun z => Sym2.lift ⟨Ψ, hΨs⟩ (P z s)) A := by
  intro z hz
  obtain ⟨N, hN, α, β, hα, hβ, he⟩ := hlift z hz
  obtain ⟨hzA, hzN⟩ : z ∈ A ∧ z ∈ N := ⟨hz, mem_of_mem_nhdsWithin hz hN⟩
  have hAN : A ∩ N ∈ 𝓝[A] z := inter_mem self_mem_nhdsWithin hN
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin ?_ hAN
  have hVa : ∀ w ∈ A ∩ N, α w ∈ V ∧ β w ∈ V := fun w hw =>
    ⟨hV w hw.1 _ (he w hw.2 ▸ Sym2.mem_mk_left _ _),
      hV w hw.1 _ (he w hw.2 ▸ Sym2.mem_mk_right _ _)⟩
  refine ((hΨ.comp ((hα.mono inter_subset_right).prodMk (hβ.mono inter_subset_right))
    fun w hw => hVa w hw).congr fun w hw => ?_) z ⟨hzA, hzN⟩
  simp only [he w hw.2, Sym2.lift_mk, Function.comp_apply]

/-- For all short times the pairs have continuous lifts near each point of a compact part. -/
theorem eventually_lifts (hA : IsCompact A) (hAC : A ⊆ C)
    (hP : ∀ z ∈ A, IsPushOffAt W X C B f P z) :
    ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ A, ∃ N ∈ 𝓝[A] z, ∃ α β : (Fin k → ℝ) → E,
      ContinuousOn α N ∧ ContinuousOn β N ∧ ∀ w ∈ N, P w s = s(α w, β w) := by
  refine hA.induction_on (p := fun A' => ∀ᶠ s in 𝓝[>] (0 : ℝ), ∀ z ∈ A',
      ∃ N ∈ 𝓝[A] z, ∃ α β : (Fin k → ℝ) → E,
      ContinuousOn α N ∧ ContinuousOn β N ∧ ∀ w ∈ N, P w s = s(α w, β w))
    (Eventually.of_forall fun s z hz => absurd hz (notMem_empty z))
    (fun A' A'' hsub h => h.mono fun s hs z hz => hs z (hsub hz))
    (fun A' A'' h h' => (h.and h').mono fun s hs z hz => hz.elim (hs.1 z) (hs.2 z)) fun z hz => ?_
  obtain ⟨N, hN, -, ε, hε, α, β, hα, hβ, -, hs⟩ := exists_lift_near (hP z hz)
  have hmem : N ∈ 𝓝[A] z := nhdsWithin_mono z hAC hN
  refine ⟨{w | N ∈ 𝓝[A] w}, eventually_eventually_nhdsWithin.2 hmem, ?_⟩
  filter_upwards [Ioc_mem_nhdsGT hε] with s hs' w hw
  refine ⟨N, hw, fun v => α (v, s), fun v => β (v, s),
    hα.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv =>
      ⟨hv, Ioc_subset_Icc_self hs'⟩,
    hβ.comp (continuous_id.prodMk continuous_const).continuousOn fun v hv =>
      ⟨hv, Ioc_subset_Icc_self hs'⟩, fun v hv => (hs v hv s hs').1⟩

omit [NormedSpace ℝ E] in
/-- Along a segment the pairs at a fixed time lift to two continuous curves. -/
theorem exists_lift_segment {v w : Fin k → ℝ} (hseg : segment ℝ v w ⊆ A) {s : ℝ}
    (hlift : ∀ z ∈ A, ∃ N ∈ 𝓝[A] z, ∃ α β : (Fin k → ℝ) → E, ContinuousOn α N ∧ ContinuousOn β N ∧
      ∀ w ∈ N, P w s = s(α w, β w)) :
    ∃ α β : unitInterval → E, Continuous α ∧ Continuous β ∧
      ∀ t : unitInterval, P ((1 - (t : ℝ)) • v + (t : ℝ) • w) s = s(α t, β t) := by
  set c : ℝ → Fin k → ℝ := fun t => (1 - t) • v + t • w
  have hc : Continuous c := by fun_prop
  have hcm : MapsTo c (Icc 0 1) A := fun t ht =>
    hseg ⟨1 - t, t, sub_nonneg.2 ht.2, ht.1, by ring, rfl⟩
  obtain ⟨D, hD, hDP⟩ := exists_continuousOn_lift_sym2 (P := fun t => P (c t) s)
    (zero_le_one (α := ℝ)) fun t ht => by
      obtain ⟨N, hN, α, β, hα, hβ, he⟩ := hlift (c t) (hcm ht)
      obtain ⟨O, hO, hct, hON⟩ := mem_nhdsWithin.1 hN
      refine ⟨c ⁻¹' O, (hO.preimage hc).mem_nhds hct, fun u => (α (c u), β (c u)), ?_,
        fun u hu => he _ (hON ⟨hu.1, hcm hu.2⟩)⟩
      exact (hα.comp hc.continuousOn fun u hu => hON ⟨hu.1, hcm hu.2⟩).prodMk
        (hβ.comp hc.continuousOn fun u hu => hON ⟨hu.1, hcm hu.2⟩)
  exact ⟨fun t => (D t).1, fun t => (D t).2,
    (continuous_fst.comp_continuousOn hD).comp_continuous continuous_subtype_val fun t => t.2,
    (continuous_snd.comp_continuousOn hD).comp_continuous continuous_subtype_val fun t => t.2,
    fun t => hDP t t.2⟩

end FurtherTheory.RegionGleam

end
