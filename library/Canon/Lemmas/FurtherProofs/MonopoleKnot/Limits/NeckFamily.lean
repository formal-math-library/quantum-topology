/-
The perturbations on a neck of a four-manifold as a tame family.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CarriedFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.PathFamilies
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.TameFamily
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Ends.Perturbed
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Slice
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.ExactPerturbation
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.CarriedFamily

/-!
# Perturbations on necks

On a neck of a four-manifold the Seiberg-Witten equations are perturbed by a self-dual form and by
the perturbation of the slices, with a weight that depends on the time.  Both may depend smoothly on
parameters.  For parameters that converge these terms are a tame family of perturbations.

## Main results

* `FurtherProofs.MonopoleKnot.isTameFamily_form`: families of one-forms on the slice.
* `FurtherProofs.MonopoleKnot.IsTameFamily.smul_family`: products with families of functions.
* `FurtherProofs.MonopoleKnot.SpincBundle.Neck.exists_isTameFamily`: the terms on a neck.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold MeasureTheory Filter MonopoleFloer SeibergWitten

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Λ : Type*} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]

/-- The derivatives of a smooth family of functions of the time form smooth families. -/
theorem contDiff_iteratedDeriv_family {γ : Λ → ℝ → ℝ}
    (hγ : ContDiff ℝ ∞ fun z : Λ × ℝ => γ z.1 z.2) (k : ℕ) :
    ContDiff ℝ ∞ fun z : Λ × ℝ => iteratedDeriv k (γ z.1) z.2 := by
  induction k with
  | zero => simpa using hγ
  | succ k ih =>
    have h (z : Λ × ℝ) : iteratedDeriv (k + 1) (γ z.1) z.2 =
        fderiv ℝ (fun z : Λ × ℝ => iteratedDeriv k (γ z.1) z.2) z (0, 1) := by
      rw [iteratedDeriv_succ]
      exact ((ih.differentiable (by simp) z).hasFDerivAt.comp_hasDerivAt z.2
        ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))).deriv
    simp only [h]
    exact (ih.fderiv_right (by simp)).clm_apply contDiff_const

section Form

variable {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {J : Set ℝ} (hJ : IsCompact J) {l : ℕ → Λ} {l₀ : Λ}
  (hl : Tendsto l atTop (𝓝 l₀))
include hJ hl

/-- **Families of one-forms** which do not depend on the pair are tame. -/
theorem isTameFamily_form {m : ℕ∞} {b : Λ → ℝ → Y → Fin 3 → ℝ}
    (hb : ContMDiff (𝓘(ℝ, Λ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
      fun p : (Λ × ℝ) × Y => b p.1.1 p.1.2 p.2) (h0 : ∀ l, ∀ t ∉ J, b l t = 0) :
    IsTameFamily he u m fun n t _ => (b (l n) t, 0) := by
  have hs (l : Λ) (s : ℝ) : IsSmoothFamily (Y := Y) fun t => (b l (t + s), 0) :=
    ⟨hb.comp ((contMDiff_const.prodMk_space (contMDiff_fst.add contMDiff_const)).prodMk
      contMDiff_snd), contMDiff_const⟩
  have hK := hl.isCompact_insert_range
  have hK' (n : ℕ) : l n ∈ insert l₀ (range l) := mem_insert_of_mem _ ⟨n, rfl⟩
  refine ⟨fun n z _ => by simpa using hs (l n) 0, fun n t g _ x _ => ?_, ?_, fun R => ?_,
    fun j s k z _ _ hk _ _ => ?_⟩
  · exact Prod.ext rfl (funext fun y => by simp [turnField, spinorSMul])
  · have h1 : IsSmoothFamily (Y := Y) fun q : Λ × ℝ => (b q.1 q.2, 0) := ⟨hb, contMDiff_const⟩
    obtain ⟨C, hC⟩ := (hK.prod hJ).exists_bound_of_continuousOn
      (continuous_fieldNorm_family he h1 0).continuousOn
    refine ⟨|C|, fun n t x _ => ?_⟩
    have h2 : fieldNorm e 0 (b (l n) t, 0) ≤ |C| := by
      by_cases ht : t ∈ J
      · exact (le_abs_self _).trans ((hC (l n, t) ⟨hK' n, ht⟩).trans (le_abs_self C))
      · rw [h0 _ t ht]
        exact (fieldNorm_zero_right 0).trans_le (abs_nonneg C)
    exact h2.trans (le_mul_of_one_le_right (abs_nonneg C) (by simp))
  · let G (q : Λ × ℝ) (y : Y) : ℝ := ∑ i, b q.1 q.2 y i ^ 2 +
      ∑ i, deriv (fun s => b q.1 s y i) q.2 ^ 2 +
      ∑ i, ∑ j, frameDeriv e j (fun p => b q.1 q.2 p i) y ^ 2
    have hG : Continuous fun p : (Λ × ℝ) × Y => G p.1 p.2 := by
      have h1 := (isSmoothFamily_timeDeriv_family (Z := fun l t => (b l t, (0 : Y → ℍ[ℝ])))
        ⟨hb, contMDiff_const⟩ 1).1
      have h2 (i : Fin 3) (p : (Λ × ℝ) × Y) : deriv (fun s => b p.1.1 s p.2 i) p.1.2 =
          (timeDeriv 1 (fun t => (b p.1.1 t, (0 : Y → ℍ[ℝ]))) p.1.2).1 p.2 i := by
        have h3 := hs p.1.1 0
        simp only [add_zero] at h3
        exact (hasDerivAt_pi.1 (hasDerivAt_timeDeriv h3 p.1.2 p.2).1 i).deriv
      simp only [G, h2]
      exact ((continuous_finsetSum _ fun i _ => ((continuous_apply i).comp hb.continuous).pow 2).add
        (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp h1.continuous).pow 2)).add
        (continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
          (contMDiff_frameDeriv_family he j (F := fun (q : Λ × ℝ) y => b q.1 q.2 y i)
            (contMDiff_pi_space.1 hb i)).continuous.pow 2)
    obtain ⟨C, hC⟩ := ((hK.prod hJ).prod isCompact_univ).exists_bound_of_continuousOn
      hG.continuousOn
    refine ⟨cylinderIntegral e fun _ => |C|, fun n s c z _ _ _ => ?_⟩
    have h1 (t : ℝ) (y : Y) : covariantSq he u c (fun t => (z t).1)
        (fun t => (b (l n) (t + s), 0)) t y = G (l n, t + s) y := by
      have h1 (j : Fin 3) : frameDeriv e j (0 : Y → ℍ[ℝ]) y = 0 := frameDeriv_fun_const e j 0 y
      simp only [covariantSq, G, ← deriv_comp_add_const]
      simp [spinorSMul, spinorDeriv, h1]
    have h2 (t : ℝ) (y : Y) : G (l n, t) y ≤ |C| := by
      by_cases ht : t ∈ J
      · exact (le_abs_self _).trans
          ((hC ((l n, t), y) ⟨⟨hK' n, ht⟩, trivial⟩).trans (le_abs_self C))
      · have h3 : ∀ᶠ s in 𝓝 t, b (l n) s = 0 := by
          filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds ht] with s hs using h0 _ s hs
        have h4 (i : Fin 3) : deriv (fun s => b (l n) s y i) t = 0 :=
          (EventuallyEq.deriv_eq (h3.mono fun s hs => by rw [hs]; rfl)).trans
            (deriv_const t (0 : ℝ))
        have h5 (i j : Fin 3) : frameDeriv e j (fun p => b (l n) t p i) y = 0 := by
          rw [h0 _ t ht]
          exact frameDeriv_fun_const e j 0 y
        simp only [G, h4, h5]
        simp [h0 _ t ht]
    refine (le_of_eq ?_).trans (cylinderIntegral_mono he (G := fun p => G (l n, p.1 + s) p.2)
      (hG.comp ((continuous_const.prodMk (continuous_fst.add continuous_const)).prodMk
        continuous_snd)) continuous_const fun p => h2 _ _)
    exact congrArg (cylinderIntegral e) (funext fun p => h1 p.1 p.2)
  · let Z (p : Λ × Λ) : ℝ → MonopoleFloer.Field Y :=
      (fun t => (b p.1 (t + s), 0)) - fun t => (b p.2 (t + s), 0)
    have h3 : IsSmoothFamily fun p : (Λ × Λ) × ℝ => Z p.1 p.2 := by
      have h4 (f : Λ × Λ →L[ℝ] Λ) : ContMDiff (𝓘(ℝ, (Λ × Λ) × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
          fun p : ((Λ × Λ) × ℝ) × Y => b (f p.1.1) (p.1.2 + s) p.2 :=
        hb.comp (((((f.comp (.fst ℝ _ _)).contDiff.prodMk (contDiff_snd.add
          contDiff_const)).contMDiff).comp contMDiff_fst).prodMk contMDiff_snd)
      exact ⟨(h4 (.fst ℝ _ _)).sub (h4 (.snd ℝ _ _)), contMDiff_const.sub contMDiff_const⟩
    have h5 := (hl.comp hk).prodMap (hl.comp hk)
    rw [prod_atTop_atTop_eq, ← nhds_prod_eq] at h5
    have h4 := ((continuous_pathNormNat_family he h3 j).tendsto (l₀, l₀)).comp h5
    rwa [show Z (l₀, l₀) = 0 from sub_self _, pathNormNat_zero_right] at h4

/-- **Products of tame families** with smooth families of functions of the time. -/
theorem IsTameFamily.smul_family [T2Space Y]
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    {m : ℕ∞} {p : ℕ → ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
    (hp : IsTameFamily he u m p)
    {γ : Λ → ℝ → ℝ} (hγ : ContDiff ℝ ∞ fun z : Λ × ℝ => γ z.1 z.2)
    (h0 : ∀ l, ∀ t ∉ J, γ l t = 0) : IsTameFamily he u m fun n t x => γ (l n) t • p n t x := by
  have hc (k : ℕ) := (contDiff_iteratedDeriv_family hγ k).continuous
  refine hp.smul hu hu0 (β₀ := γ l₀) (fun n => hγ.comp (contDiff_const.prodMk contDiff_id))
    (fun k => ?_) fun k => tendstoLocallyUniformly_iff_forall_tendsto.2 fun t => ?_
  · obtain ⟨C, hC⟩ := (hl.isCompact_insert_range.prod hJ).exists_bound_of_continuousOn
      (hc k).continuousOn
    refine ⟨|C|, fun n t => ?_⟩
    by_cases ht : t ∈ J
    · exact (hC (l n, t) ⟨mem_insert_of_mem _ ⟨n, rfl⟩, ht⟩).trans (le_abs_self C)
    · have h1 : γ (l n) =ᶠ[𝓝 t] fun _ => 0 := by
        filter_upwards [hJ.isClosed.isOpen_compl.mem_nhds ht] with s hs using h0 _ s hs
      rw [h1.iteratedDeriv_eq]
      simp
  · have h1 : Tendsto (fun y : ℕ × ℝ => (l y.1, y.2)) (atTop ×ˢ 𝓝 t) (𝓝 (l₀, t)) :=
      (hl.comp tendsto_fst).prodMk_nhds tendsto_snd
    have h2 : Tendsto (fun y : ℕ × ℝ => (l₀, y.2)) (atTop ×ˢ 𝓝 t) (𝓝 (l₀, t)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_snd
    exact ((((hc k).tendsto _).comp h2).prodMk_nhds (((hc k).tendsto _).comp h1)).mono_right
      (nhds_le_uniformity _)

end Form

open InstantonKnot

namespace SpincBundle.Neck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] {T : MetricFrame I M 4} {S : SpincBundle T} (N : S.Neck)
  {r : Λ → M → PairSpace}

/-- On a neck the forms of a smooth family are smooth functions. -/
theorem contMDiffAt_fst_comp (hr : ∀ k : T.Index, ContMDiffOn (𝓘(ℝ, Λ).prod I) 𝓘(ℝ, PairSpace) ∞
      (fun z : Λ × M => S.targets.read k (r z.1) z.2) (univ ×ˢ T.source k)) (l : Λ)
    {p : ℝ × N.datum.Slice} (hp : p ∈ N.map.source) :
    ContMDiffAt (𝓘(ℝ, Λ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) 𝓘(ℝ, PiLp 2 fun _ : Fin 4 => ℝ) ∞
      (fun z : Λ × (ℝ × N.datum.Slice) => (r z.1 (N.map z.2)).fst) (l, p) := by
  have h1 : (MetricBundle.trivial T ℝ).values.IsSmoothFamily univ fun l x => (r l x).fst :=
    fun k => (WithLp.fstL 2 ℝ (PiLp 2 fun _ : Fin 4 => ℝ) ℍ[ℝ]).contMDiff.comp_contMDiffOn (hr k)
  obtain ⟨k, hk⟩ := N.datum.metric.cylinder.exists_mem_source p
  have h2 := (N.isIdentification_plus.toIsIdentification.trivial (V := ℝ)).values.contMDiffOn_read
    h1 k
  have h3 (q : ℝ × N.datum.Slice) (a : PiLp 2 fun _ : Fin 4 => ℝ) :
      (MetricBundle.trivial N.datum.metric.cylinder ℝ).values.turn k q a = a := by
    rw [← MetricBundle.cylinder_trivial, MetricBundle.cylinder_values,
      MetricBundle.cylinder_trivial]
    exact forms_turn_cylinder _ _ _ k q a
  refine ((h2 (l, p) ⟨trivial, hp, hk⟩).contMDiffAt ?_).congr_of_eventuallyEq
    (.of_forall fun z => (h3 _ _).symm)
  exact prod_mem_nhds univ_mem ((N.map.open_source.inter
    (N.datum.metric.cylinder.isOpen_source k)).mem_nhds ⟨hp, hk⟩)

/-- **The perturbations on a neck** are a tame family of perturbations of the slices. -/
theorem exists_isTameFamily {ι : Type*} [Fintype ι]
    {q : ι → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice}
    (hq : ∀ i, IsTame N.datum.isLocalFrameOn N.datum.field (q i)) {a b : ℝ}
    (hN : Icc a b ⊆ N.times) {β : ι → Λ → ℝ → ℝ}
    (hβ : ∀ i, ContDiff ℝ ∞ fun z : Λ × ℝ => β i z.1 z.2) {l : ℕ → Λ} {l₀ : Λ}
    (hl : Tendsto l atTop (𝓝 l₀)) (hr : ∀ k : T.Index, ContMDiffOn (𝓘(ℝ, Λ).prod I)
      𝓘(ℝ, PairSpace) ∞ (fun z : Λ × M => S.targets.read k (r z.1) z.2) (univ ×ˢ T.source k))
    (hr' : ∀ l x, (r l x).fst 0 = 0 ∧ (r l x).snd = 0) {a' b' : ℝ} (ha : a < a') (hb : b' < b) :
    ∃ p : ℕ → ℝ → MonopoleFloer.Field N.datum.Slice → MonopoleFloer.Field N.datum.Slice,
      IsTameFamily N.datum.isLocalFrameOn N.datum.field ⊤ p ∧ ∀ n v, ∀ t ∈ Icc a' b', ∀ y,
        r (l n) (N.map (t, y)) + ∑ i, (N.perturb (hq i)).term (β i (l n)) v (N.map (t, y)) =
          N.datum.pathEquiv (0, fun t => p n t (N.slice v t)) (t, y) := by
  classical
  have he := N.datum.isLocalFrameOn
  have hu := N.datum.contMDiff_field
  have h0 := N.datum.field_ne_zero
  have hc (t : ℝ) (ht : t ∈ Icc a b) (y : N.datum.Slice) : (t, y) ∈ N.map.source :=
    N.source_map ▸ ⟨hN ht, trivial⟩
  obtain ⟨χ, h1, h2, -⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := (⊤ : ℕ∞))
    𝓘(ℝ, ℝ) (isClosed_Icc (a := a') (b := b')) (t := Icc a b)
      (by rw [interior_Icc]; exact Icc_subset_Ioo ha hb)
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have h3 (t : ℝ) (ht : t ∈ Icc a' b') : χ t = 1 := show t ∈ {t | χ t = 1} from
    mem_of_mem_nhds (mem_nhdsSet_iff_forall.1 h1 t ht)
  have hJ := isCompact_Icc (a := a) (b := b)
  induction (Finset.univ : Finset ι) using Finset.induction_on with
  | empty =>
    -- the forms
    let f (l : Λ) (t : ℝ) (y : N.datum.Slice) (i : Fin 3) : ℝ :=
      χ t * (2 * (r l (N.map (t, y))).fst i.succ)
    have hf : ContMDiff (𝓘(ℝ, Λ × ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞
        fun p : (Λ × ℝ) × N.datum.Slice => f p.1.1 p.1.2 p.2 := by
      refine contMDiff_pi_space.2 fun i => ?_
      rintro ⟨⟨l, t⟩, y⟩
      by_cases ht : t ∈ Icc a b
      · have h3 : ContMDiff (𝓘(ℝ, Λ × ℝ).prod (𝓡 3)) (𝓘(ℝ, Λ).prod (𝓘(ℝ, ℝ).prod (𝓡 3))) ∞
            fun p : (Λ × ℝ) × N.datum.Slice => (p.1.1, (p.1.2, p.2)) :=
          ((ContinuousLinearMap.fst ℝ Λ ℝ).contMDiff.comp contMDiff_fst).prodMk
            (((ContinuousLinearMap.snd ℝ Λ ℝ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
        have h4 := (N.contMDiffAt_fst_comp hr l (hc t ht y)).comp ((l, t), y) (h3 _)
        have h5 : ContDiff ℝ ∞ fun a : PiLp 2 fun _ : Fin 4 => ℝ => 2 * a i.succ :=
          contDiff_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i.succ).contDiff
        exact ((hχ.comp contDiff_snd).contMDiff.comp contMDiff_fst _).mul (h5.comp_contMDiffAt h4)
      · refine contMDiffAt_const (c := 0) |>.congr_of_eventuallyEq ?_
        filter_upwards [(continuousAt_fst.snd (x := ((l, t), y))).preimage_mem_nhds
          (isClosed_Icc.isOpen_compl.mem_nhds ht)] with p hp
        simp [f, h2 _ hp]
    refine ⟨_, isTameFamily_form (he := he) hJ hl hf fun l t ht => ?_, fun n v t ht y => ?_⟩
    · funext y i
      simp [f, h2 t ht]
    · rw [Finset.sum_empty, add_zero]
      refine WithLp.ofLp_injective 2 (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · refine Fin.cases (hr' _ _).1 (fun i => ?_) i
        refine Eq.trans ?_ (congrArg (· / 2) (?_ : 2 * (r (l n) (N.map (t, y))).fst i.succ =
          f (l n) t y i))
        · exact (mul_div_cancel_left₀ _ two_ne_zero).symm
        · simp [f, h3 t ht]
      · obtain ⟨q, -, hq⟩ := exists_toSpinor_eq he hu h0 y
        exact (hr' _ _).2.trans ((hq 0).trans (zero_mul _)).symm
  | insert i s hi ih =>
    obtain ⟨p, hp, hpr⟩ := ih
    refine ⟨_, hp.add hu h0 ((isTameFamily_const he hu h0 (hq i)).smul_family hJ hl hu h0
      (γ := fun l t => χ t * β i l t) ((hχ.comp contDiff_snd).mul (hβ i)) fun l t ht => ?_),
      fun n v t ht y => ?_⟩
    · simp [h2 t ht]
    · have hy := hc t ⟨ha.le.trans ht.1, ht.2.trans hb.le⟩ y
      have h4 := toPath_add he hu h0 0 0 (fun t => p n t (N.slice v t))
        (fun t => (χ t * β i (l n) t) • q i (N.slice v t)) (t, y)
      rw [add_zero] at h4
      have h5 := toPath_smul he hu h0 0 (fun t => q i (N.slice v t)) (t, y)
        fun t => χ t * β i (l n) t
      simp only [Pi.zero_apply, smul_zero, h3 t ht, one_mul] at h5
      rw [Finset.sum_insert hi, add_left_comm, hpr n v t ht y, add_comm]
      exact (congrArg (_ + ·) ((N.term_perturb_map (hq i) _ v hy).trans h5.symm)).trans h4.symm

end SpincBundle.Neck

end FurtherProofs.MonopoleKnot
