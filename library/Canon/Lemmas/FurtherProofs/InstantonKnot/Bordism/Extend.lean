/-
Metrics and connections which are prescribed near the ends of a manifold.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Bordism.Agree

/-!
# Prescribed metrics and connections

Let a bundle agree with others along disjoint open pieces of a manifold, as far as its sections are
concerned.  Then there are a metric and a connection on it which are those of the others near given
closed parts of the pieces.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_extension_of_agreesAlong`: one piece.
* `FurtherProofs.InstantonKnot.QuaternionBundle.exists_forall_isIdentification`: several pieces.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [CompleteSpace E'] {H' : Type*}
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {n : ℕ} {T : MetricFrame I M n}
  {F : QuaternionBundle T}

section

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold I' ∞ N]
  {T' : MetricFrame I' N n} {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph N M} {C : Set M}

/-- **A metric and a connection which are prescribed along a piece.**  The sections are kept. -/
theorem exists_extension_of_agreesAlong (h : F'.AgreesAlong F.toMetricBundle j) (hC : IsClosed C)
    (hCj : C ⊆ j.target) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁) (s : Set N) (hs : IsOpen s) (D : Set M)
      (hD : IsOpen D), F.AgreesAlong F₁.toMetricBundle (.refl M) ∧
        C ⊆ (j.restrOpen s hs).target ∧ j.targetᶜ ⊆ D ∧
          F'.IsIdentification F₁.toMetricBundle (j.restrOpen s hs) ∧
            F.IsIdentification F₁.toMetricBundle (OpenPartialHomeomorph.ofSet D hD) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have hcut {O : Set M} (hO : IsOpen O) (hCO : C ⊆ O) : ∃ (φ : M → ℝ) (W : Set M),
      ContMDiff I 𝓘(ℝ) ∞ φ ∧ (∀ y, φ y ∈ Icc 0 1) ∧ tsupport φ ⊆ O ∧ IsOpen W ∧ C ⊆ W ∧
        ∀ y ∈ W, φ y = 1 := by
    obtain ⟨f, h0, h1, h2⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (I := I)
      (n := (⊤ : ℕ∞)) hO.isClosed_compl hC (disjoint_compl_left_iff_subset.2 hCO)
    obtain ⟨W, hW, hCW, hW1⟩ := eventually_nhdsSet_iff_exists.1 h1
    exact ⟨f, W, f.contMDiff, h2, fun y hy => by_contra fun h =>
      notMem_tsupport_iff_eventuallyEq.2 (eventually_nhdsSet_iff_forall.1 h0 y h) hy, hW, hCW, hW1⟩
  obtain ⟨φ, O, hφ, hφ1, hφs, hO, hCO, hO1⟩ := hcut j.open_target hCj
  obtain ⟨ψ, W, hψ, -, hψs, hW, hCW, hW1⟩ := hcut hO hCO
  have hOj : O ⊆ j.target := fun y hy => hφs (subset_tsupport φ
    (show φ y ≠ 0 by rw [hO1 y hy]; exact one_ne_zero))
  have hWO : W ⊆ O := fun y hy => hψs (subset_tsupport ψ
    (show ψ y ≠ 0 by rw [hW1 y hy]; exact one_ne_zero))
  -- the metric
  obtain ⟨G, hG1, hG⟩ := MetricFrame.exists_isIsometry_stretch h.isPositive hφ (fun y => (hφ1 y).1)
    (fun y => (hφ1 y).2) hφs
  have hs := j.isOpen_inter_preimage hO
  have hs' := j.isOpen_inter_preimage hW
  obtain ⟨S, hS, hm, hT, hS1⟩ := (hG hs fun x hx => hO1 _ hx.2.2).exists_regauge
  -- the connection
  let F₀ := (F.stretch G).regauge hS hm (fun _ => .refl ℝ ℍ[ℝ]) (fun k p => F.measurable_turn k p)
    fun _ _ _ => rfl
  have hF₀ : F'.IsIsomorphism F₀.toMetricBundle (j.restrOpen _ hs) :=
    ⟨hT, fun {k l x} hx hk hl => h.isCovered k l x hx.1 hk hl⟩
  have hOt : O ⊆ (j.restrOpen _ hs).target := fun y hy => ⟨hOj hy, j.map_target (hOj hy), by
    rwa [mem_preimage, j.right_inv (hOj hy)]⟩
  obtain ⟨F₁, ht, hf, h1⟩ := exists_interpolation hF₀ hψ (hψs.trans hOt)
  have hD := (isClosed_tsupport φ).isOpen_compl
  have hDO {y : M} (hy : y ∈ (tsupport φ)ᶜ) : y ∉ O := fun hyO =>
    hy (subset_tsupport φ (show φ y ≠ 0 by rw [hO1 y hyO]; exact one_ne_zero))
  have hD1 {y : M} (hy : y ∈ (tsupport φ)ᶜ) : S y = 1 ∧ G.toFun y = 1 :=
    ⟨hS1 y fun h => hDO hy (by simpa only [mem_preimage, j.right_inv h.1] using h.2.2),
      (hG1 y).2 (image_eq_zero_of_notMem_tsupport hy)⟩
  have hpos : ((T.stretch G).regauge S hS hm).IsPositive T (.refl M) :=
    ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn, fun x _ => ⟨S x * G.toFun x, by
      rw [Matrix.det_mul, (Matrix.mem_specialOrthogonalGroup_iff.1 (hS x)).2, one_mul]
      exact G.det_pos x, fun i => by
        show mfderiv I I id x (∑ l, S x i l • ∑ m, G.toFun x l m • T.frame m x) = _
        rw [mfderiv_id, ← sum_mul_smul]
        rfl⟩⟩
  refine ⟨_, F₁, _, hs', _, hD, ⟨hpos.symm, fun k l x _ hk hl => ?_⟩, fun y hy => ⟨hCj hy,
    j.map_target (hCj hy), ?_⟩, compl_subset_compl.2 hφs,
    (h1 hs' fun x hx => hW1 _ hx.2).of_eqOnSource ⟨?_, fun x _ => rfl⟩,
    MetricBundle.isIdentification_of_gauge ⟨contMDiff_id.contMDiffOn, contMDiff_id.contMDiffOn,
      fun i x hx => ?_⟩ id (fun k x hx hk => hk) (fun k x _ => congrFun (congrFun ht k) x)
        fun k i x hx => ?_⟩
  · unfold MetricBundle.readMap
    rw [ht]
    exact F.contMDiffAt_change hk hl
  · rw [mem_preimage, j.right_inv (hCj hy)]
    exact hCW hy
  · show j.source ∩ (j.source ∩ j ⁻¹' W) = j.source ∩ (j.source ∩ j ⁻¹' O) ∩ (j.source ∩ j ⁻¹' W)
    ext x
    exact ⟨fun h => ⟨⟨h.1, h.1, hWO h.2.2⟩, h.2⟩, fun h => ⟨h.1.1, h.2⟩⟩
  · show mfderiv I I id x (T.frame i x) = ∑ l, S x i l • ∑ m, G.toFun x l m • T.frame m x
    rw [mfderiv_id, (hD1 hx).1, (hD1 hx).2]
    simp [Matrix.one_apply]
  · refine (hf k i x (image_eq_zero_of_notMem_tsupport fun h => hDO hx (hψs h))).trans ?_
    show ∑ l, S x i l • ∑ m, G.toFun x l m • F.form k m x = F.form k i x
    rw [(hD1 hx).1, (hD1 hx).2]
    simp [Matrix.one_apply]

end

/-- **Metrics and connections which are prescribed along disjoint pieces.**  The sections are
kept. -/
theorem exists_forall_isIdentification {κ : Type*} [Finite κ] {N : κ → Type*}
    [∀ k, TopologicalSpace (N k)] [∀ k, ChartedSpace H' (N k)] [∀ k, IsManifold I' ∞ (N k)]
    {T' : ∀ k, MetricFrame I' (N k) n} {F' : ∀ k, QuaternionBundle (T' k)}
    {j : ∀ k, OpenPartialHomeomorph (N k) M} (h : ∀ k, (F' k).AgreesAlong F.toMetricBundle (j k))
    (hd : Pairwise (Function.onFun Disjoint fun k => (j k).target)) {C : κ → Set M}
    (hC : ∀ k, IsClosed (C k)) (hCj : ∀ k, C k ⊆ (j k).target) :
    ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁),
      F.AgreesAlong F₁.toMetricBundle (.refl M) ∧ ∀ k, ∃ (s : Set (N k)) (hs : IsOpen s),
        C k ⊆ ((j k).restrOpen s hs).target ∧
          (F' k).IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) := by
  classical
  have := Fintype.ofFinite κ
  suffices H : ∀ A : Finset κ, ∃ (T₁ : MetricFrame I M n) (F₁ : QuaternionBundle T₁),
      F.AgreesAlong F₁.toMetricBundle (.refl M) ∧ ∀ k ∈ A, ∃ (s : Set (N k)) (hs : IsOpen s),
        C k ⊆ ((j k).restrOpen s hs).target ∧
          (F' k).IsIdentification F₁.toMetricBundle ((j k).restrOpen s hs) by
    obtain ⟨T₁, F₁, h1, h2⟩ := H Finset.univ
    exact ⟨T₁, F₁, h1, fun k => h2 k (Finset.mem_univ k)⟩
  intro A
  induction A using Finset.cons_induction with
  | empty => exact ⟨T, F, .refl _, fun k hk => absurd hk (Finset.notMem_empty k)⟩
  | cons l A hl ih =>
    obtain ⟨T₀, F₀, hF₀, hA⟩ := ih
    have hl₀ := (h l).trans hF₀
    rw [OpenPartialHomeomorph.trans_refl] at hl₀
    obtain ⟨T₁, F₁, s, hs, D, hD, hF₁, hCs, hDj, hid, hid₀⟩ :=
      exists_extension_of_agreesAlong hl₀ (hC l) (hCj l)
    refine ⟨T₁, F₁, (OpenPartialHomeomorph.refl_trans (.refl M)) ▸ hF₀.trans hF₁, fun k hk => ?_⟩
    rcases Finset.mem_cons.1 hk with rfl | hk
    · exact ⟨s, hs, hCs, hid⟩
    · obtain ⟨s', hs', hCs', hid'⟩ := hA k hk
      have hkl : k ≠ l := fun h => hl (h ▸ hk)
      refine ⟨_, ((j k).restrOpen s' hs').isOpen_inter_preimage hD, fun y hy => ⟨hCj k hy,
        ⟨⟨(j k).map_target (hCj k hy), (hCs' hy).2⟩, ?_⟩⟩, (hid'.trans hid₀).of_eqOnSource
          ⟨?_, fun x _ => rfl⟩⟩
      · show j k ((j k).symm y) ∈ D
        rw [(j k).right_inv (hCj k hy)]
        exact hDj fun hy' => disjoint_left.1 (hd hkl) (hCj k hy) hy'
      · exact inter_eq_right.2 fun x hx => hx.1.1

end FurtherProofs.InstantonKnot.QuaternionBundle
