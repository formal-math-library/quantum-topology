/-
Countably many perturbations of a slab which detect the cokernel of the monopole equations on a
union of cylinders.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Cylinder.Families
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.FormSpace
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.SlabDetection
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Generic.Transverse

/-!
# Detection on unions of cylinders

On a union of cylinders over regular data we consider a slab of the cylinders, the points whose time
lies in an interval.  Countably many perturbations with support in the slab are enough to detect the
cokernel of the linearised equations at all monopoles of all families: the self-dual forms of a
sequence, and the products of perturbations of the slices with smooth functions of the time, which
are dense in all of them.

## Main result

* `FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder.exists_seq_detects`: such a
  sequence.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Manifold MeasureTheory MonopoleFloer Filter

noncomputable section

namespace FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder

open InstantonKnot

/-- Countably many smooth functions with support in an interval are dense in all of them. -/
private theorem exists_seq_contDiff (a b : ℝ) : ∃ β : ℕ → ℝ → ℝ,
    (∀ n, ContDiff ℝ ∞ (β n) ∧ tsupport (β n) ⊆ Ioo a b) ∧ ∀ β', ContDiff ℝ ∞ β' →
      tsupport β' ⊆ Ioo a b → ∀ δ > 0, ∃ n, ∀ t, |β n t - β' t| ≤ δ := by
  let D : Set C(Icc a b, ℝ) :=
    {f | ∃ β : ℝ → ℝ, (ContDiff ℝ ∞ β ∧ tsupport β ⊆ Ioo a b) ∧ ∀ t, f t = β t}
  have : Nonempty D := ⟨0, 0, ⟨contDiff_const, by simp⟩, fun _ => rfl⟩
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq D
  choose β hβ hfβ using fun n => (f n).2
  refine ⟨β, hβ, fun β' h1 h2 δ hδ => ?_⟩
  obtain ⟨n, hn⟩ := hf.exists_dist_lt
    ⟨⟨fun t => β' t, h1.continuous.comp continuous_subtype_val⟩, β', ⟨h1, h2⟩, fun _ => rfl⟩ hδ
  refine ⟨n, fun t => ?_⟩
  by_cases ht : t ∈ Icc a b
  · have h3 := (ContinuousMap.dist_apply_le_dist (⟨t, ht⟩ : Icc a b)).trans hn.le
    rw [dist_comm, Real.dist_eq] at h3
    exact (congrArg (|· - β' t|) (hfβ n ⟨t, ht⟩)).symm.trans_le h3
  · have h3 {g : ℝ → ℝ} (hg : tsupport g ⊆ Ioo a b) : g t = 0 :=
      image_eq_zero_of_notMem_tsupport fun h => ht (Ioo_subset_Icc_self (hg h))
    rw [h3 (hβ n).2, h3 h2, sub_zero, abs_zero]
    exact hδ.le

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} {ι : Type}
  {N : ι → SliceDatum} {W : S.Cobordism N N} {c : ∀ i, OpenPartialHomeomorph (ℝ × (N i).Slice) M}
  (h : W.IsCylinder c) {i : ι}
  {q : MonopoleFloer.Field (N i).Slice → MonopoleFloer.Field (N i).Slice}

/-- A perturbation of one of the slices with a weight. -/
private def perturbation (hq : IsTame (N i).isLocalFrameOn (N i).field q) {β : ℝ → ℝ}
    (hβ : ContDiff ℝ ∞ β) : S.NeckTerm where
  toNeck := (h.neck i).perturb hq
  weight := β
  contDiff_weight := hβ
  tsupport_weight_subset := subset_univ _
  isClosed_image := h.isClosed_image i ((isClosed_tsupport β).prod isClosed_univ)

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]
  [BoundarylessManifold I M] [T2Space M]

/-- Countably many weights are enough to detect a perturbation of a slice. -/
private theorem integral_term_eq_zero (hq : IsTame (N i).isLocalFrameOn (N i).field q)
    {u : M → PairSpace} (hu : S.pairs.IsSmooth u) {a b : ℝ} (hab : a < b) {β : ℕ → ℝ → ℝ}
    (hβ : ∀ n, ContDiff ℝ ∞ (β n) ∧ tsupport (β n) ⊆ Ioo a b) {β' : ℝ → ℝ} (hβ' : ContDiff ℝ ∞ β')
    (hβ0 : tsupport β' ⊆ Ioo a b) (hd : ∀ δ > 0, ∃ n, ∀ t, |β n t - β' t| ≤ δ)
    {p : Lp PairSpace 2 T.volume}
    (hp : ∀ n, ∫ x, ⟪p x, ((h.neck i).perturb hq).term (β n) u x⟫ ∂T.volume = 0) :
    ∫ x, ⟪p x, ((h.neck i).perturb hq).term β' u x⟫ ∂T.volume = 0 := by
  set Q := (h.neck i).perturb hq
  have h1 {β : ℝ → ℝ} (hβ : ContDiff ℝ ∞ β) (hc : HasCompactSupport β) :
      Integrable (fun x => ⟪p x, Q.term β u x⟫) T.volume :=
    integrable_inner_of_memLp (Lp.memLp p) (((h.perturbation hq hβ).isSmooth_term hu).memLp 2
      (.intro (K := (h.perturbation hq hβ).support) (NeckTerm.isCompact_support hc)
        fun x hx => (h.perturbation hq hβ).term_eq_zero u hx))
  let χ : ContDiffBump ((a + b) / 2) := ⟨(b - a) / 2, b - a, by linarith, by linarith⟩
  have h2 {β : ℝ → ℝ} (hβ : tsupport β ⊆ Ioo a b) (x : M) :
      ⟪p x, Q.term β u x⟫ = β (Q.map.symm x).1 * ⟪p x, Q.term χ u x⟫ := by
    rw [Q.term_eq_smul, Q.term_eq_smul χ, real_inner_smul_right, real_inner_smul_right]
    by_cases hx : (Q.map.symm x).1 ∈ Ioo a b
    · rw [χ.one_of_mem_closedBall, one_mul]
      rw [Real.closedBall_eq_Icc, show χ.rIn = (b - a) / 2 from rfl]
      exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · rw [image_eq_zero_of_notMem_tsupport fun h => hx (hβ h), zero_mul, zero_mul]
  have hc {β : ℝ → ℝ} (hβ : tsupport β ⊆ Ioo a b) : HasCompactSupport β :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport β) (hβ.trans Ioo_subset_Icc_self)
  have h3 := h1 χ.contDiff χ.hasCompactSupport
  set f := fun x => ⟪p x, Q.term χ u x⟫
  have h4 (δ : ℝ) (hδ : 0 < δ) :
      |∫ x, ⟪p x, Q.term β' u x⟫ ∂T.volume| ≤ δ * ∫ x, ‖f x‖ ∂T.volume := by
    obtain ⟨n, hn⟩ := hd δ hδ
    rw [← abs_neg, ← zero_sub, ← hp n, ← integral_sub (h1 (hβ n).1 (hc (hβ n).2)) (h1 hβ' (hc hβ0)),
      ← integral_const_mul, ← Real.norm_eq_abs]
    refine norm_integral_le_of_norm_le (h3.norm.const_mul δ) (ae_of_all _ fun x => ?_)
    rw [h2 (hβ n).2, h2 hβ0, ← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right (hn _) (norm_nonneg _)
  exact abs_nonpos_iff.1 (ge_of_tendsto (x := 𝓝[>] 0) (((continuous_mul_const
    (∫ x, ‖f x‖ ∂T.volume)).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds)
      (eventually_mem_nhdsWithin.mono h4))

/-- **Countably many perturbations of a slab** detect the cokernel of the linearised equations at
all monopoles.  They consist of self-dual forms and of perturbations of the slices with weights. -/
theorem exists_seq_detects [SigmaCompactSpace M] [Finite ι] [Nonempty ι]
    (hN : ∀ i, (N i).IsRegular) {a b : ℝ} (hab : a < b) :
    ∃ (R : ℕ → S.NeckTerm) (η : ℕ → M → PairSpace), (∀ j, tsupport (R j).weight ⊆ Icc a b) ∧
      (∀ j, ∃ i, (h.neck i).IsPerturbation (R j).toNeck) ∧ (∀ j, S.IsForm (η j)) ∧
      (∀ j, tsupport (η j) ⊆ ⋃ i, c i '' Icc a b ×ˢ univ) ∧
      ∀ {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [FiniteDimensional ℝ Λ]
        {P : S.Family Λ}, h.IsOn P → ∀ {x l}, ∀ u ∈ withLimits W.toEnd x, P.IsCentre u →
        (P.problem fun _ _ => ()).IsSolution (l, u) →
        ∀ {L : Λ × S.pairs.jets →L[ℝ] Lp PairSpace 2 T.volume × Unit},
        (P.problem fun _ _ => ()).IsLinearization (l, u) L → ∀ p : Lp PairSpace 2 T.volume,
        (∀ J, ⟪p, (L (0, J)).1⟫ = 0) →
        (∀ j, ∫ x, ⟪p x, η j x + (R j).term (R j).weight u x⟫ ∂T.volume = 0) → p = 0 := by
  choose q hq hq' using fun i => (N i).exists_detects
  obtain ⟨β, hβ, hβd⟩ := exists_seq_contDiff a b
  obtain ⟨η, hη, hηd⟩ := S.exists_seq_isForm (⋃ i, c i '' Icc a b ×ˢ univ)
  have i₀ := Classical.arbitrary ι
  obtain ⟨f, hf⟩ := exists_surjective_nat ((ι × ℕ × ℕ) ⊕ ℕ)
  let R : (ι × ℕ × ℕ) ⊕ ℕ → S.NeckTerm := Sum.elim
    (fun k => h.perturbation (hq k.1 k.2.1) (hβ k.2.2).1)
    fun _ => h.perturbation (hq i₀ 0) (β := 0) contDiff_const
  let η' : (ι × ℕ × ℕ) ⊕ ℕ → M → PairSpace := Sum.elim 0 η
  have h1 (k) : tsupport (R k).weight ⊆ Icc a b := Sum.rec
    (fun k => (hβ k.2.2).2.trans Ioo_subset_Icc_self) (fun _ => by simp [R, perturbation]) k
  have h2 (k) : ∃ i, (h.neck i).IsPerturbation (R k).toNeck := Sum.rec
    (fun k => ⟨k.1, _, hq k.1 k.2.1, rfl⟩) (fun _ => ⟨i₀, _, hq i₀ 0, rfl⟩) k
  have h3 (k) : S.IsForm (η' k) := Sum.rec
    (fun _ => ⟨MetricBundle.isSmooth_zero, HasCompactSupport.zero, fun _ => ⟨rfl, rfl⟩⟩)
    (fun n => (hη n).1) k
  have h4 (k) : tsupport (η' k) ⊆ ⋃ i, c i '' Icc a b ×ˢ univ := Sum.rec
    (fun _ => by simp [η']) (fun n => (hη n).2) k
  refine ⟨R ∘ f, η' ∘ f, fun j => h1 _, fun j => h2 _, fun j => h3 _, fun j => h4 _, ?_⟩
  intro Λ _ _ _ P hP x l u hx hu hz L hL p hp hpj
  have hpk (k) : ∫ x, ⟪p x, η' k x + (R k).term (R k).weight u x⟫ ∂T.volume = 0 :=
    (hf k).elim fun j hj => hj ▸ hpj j
  obtain ⟨r, hr⟩ := W.isEndSystem.exists_isCurvatureBound fun k =>
    (W.toEnd k).isSliceBundle_targets
  have h5 (i : ι) (p : ℝ × (N i).Slice) : p ∈ (c i).source := h.source_eq i ▸ mem_univ p
  have h6 (i : ι) : ∀ᵐ x ∂T.volume, x ∈ (c i).target → p x = 0 := by
    refine (hP.isNeckSystem l).ae_eq_zero_of_slab hu hz.equation_eq_zero hL
      W.isEndSystem.isExhaustion hr (fun V => Ends.exists_snd_ne_zero (fun _ => h.exists_lt_time 0)
        (Sum.rec hN hN) hP.isCylindrical.hasEnds hz hx) (k := i) (h.neck i) subset_rfl
      (fun _ _ => rfl) (isOpen_Ioo (a := a) (b := b)) (nonempty_Ioo.2 hab) (subset_univ _)
      (image_subset_iff.2 fun p _ => (c i).map_source (h5 i p)) (hq i) (hq' i) hp
      (fun ζ hζ hζ' => hηd p (fun n => ?_) ζ hζ fun x hx => mem_iUnion.2 ⟨i, (c i).symm x,
        ⟨Ioo_subset_Icc_self (hζ' hx).2, mem_univ _⟩, (c i).right_inv (hζ' hx).1⟩)
      (fun β' hβ' _ hβ0 j => h.integral_term_eq_zero (hq i j) hu.isSmooth hab hβ hβ' hβ0
        (hβd β' hβ' hβ0) fun n => ?_) (D := (c i).target) ?_
      ⟨c i (0, Classical.arbitrary _), (c i).map_source (h5 i _), (c i).map_source (h5 i _)⟩
    · refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hpk (.inr n))
      refine congrArg (inner ℝ (p x)) (add_eq_left.2 ?_).symm
      exact (Neck.term_eq_smul _ u x).trans (zero_smul ℝ _)
    · refine (integral_congr_ae (ae_of_all _ fun x => ?_)).trans (hpk (.inl (i, j, n)))
      exact congrArg (inner ℝ (p x)) (zero_add _).symm
    · rw [← (c i).image_source_eq_target]
      exact (h.source_eq i ▸ isPreconnected_univ).image _ (c i).continuousOn
  refine Lp.ext ?_
  filter_upwards [ae_all_iff.2 h6, Lp.coeFn_zero PairSpace 2 T.volume] with x h7 h8
  obtain ⟨i, hi⟩ := mem_iUnion.1 (h.iUnion_target.superset (mem_univ x))
  exact (h7 i hi).trans h8.symm

end FurtherProofs.MonopoleKnot.SpincBundle.Cobordism.IsCylinder
