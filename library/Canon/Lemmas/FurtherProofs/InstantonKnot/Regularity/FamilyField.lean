/-
Derivatives of images under small fields of linear maps.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.Family
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.EllipticOrder

/-!
# Families of fields of linear maps

In a smooth family of fields of linear maps between two metric bundles, the fields near one which
vanishes are small on compact sets with all their derivatives.  So the covariant derivatives of the
images of sections are small multiples of those of the sections.

## Main results

* `FurtherProofs.InstantonKnot.eventually_enorm_foldr_field_le`: for functions on a manifold with
  a smooth frame.
* `FurtherProofs.InstantonKnot.MetricBundle.eventually_orderSize_field_le`: for sections.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter
open FurtherProofs.PropertyP (foldr_frameDeriv_add)

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- **Derivatives of images** under the fields of linear maps of a smooth family are small on
compact sets for the fields near one which vanishes. -/
theorem eventually_enorm_foldr_field_le {ι V W : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {e : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ) {L : Set M}
    (hL : IsCompact L) (m : ℕ) {Φ : P → M → V →L[ℝ] W}
    (hΦ : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞ fun z : P × M => Φ z.1 z.2) {s₀ : P}
    (h0 : Φ s₀ = 0) {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ u : M → V, ContMDiff I 𝓘(ℝ, V) ∞ u →
      ∀ x ∈ L, ∀ B : ℝ≥0∞, (∀ l : List ι, l.length ≤ m → ‖l.foldr (frameDeriv e) u x‖ₑ ≤ B) →
        ∀ l : List ι, l.length ≤ m →
          ‖l.foldr (frameDeriv e) (fun y => Φ s y (u y)) x‖ₑ ≤ ε * B := by
  induction m generalizing Φ ε with
  | zero =>
    have h1 : ∀ᶠ s in 𝓝 s₀, ∀ x ∈ L, ‖Φ s x‖ₑ < ε :=
      hL.eventually_forall_of_forall_eventually fun x _ =>
        hΦ.continuous.enorm.continuousAt.eventually_lt continuousAt_const (by simp [h0, hε])
    filter_upwards [h1] with s hs u _ x hx B hB l hl
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    exact ((Φ s x).le_opENorm (u x)).trans (mul_le_mul' (hs x hx).le (hB [] le_rfl))
  | succ m ih =>
    have hs (s : P) : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (Φ s) :=
      hΦ.comp (contMDiff_const.prodMk contMDiff_id)
    have hd (i : ι) : ContMDiff (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
        fun z : P × M => frameDeriv e i (Φ z.1) z.2 := fun z => contMDiffAt_clm_of_apply fun p => by
      refine (contMDiffOn_univ.1 (contMDiffOn_mvfderiv_snd isOpen_univ
        (hΦ.clm_apply (contMDiff_const (c := p))).contMDiffOn isOpen_univ (he.contMDiffOn i)
          fun z _ => mem_univ z.2) z).congr_of_eventuallyEq (.of_eq (funext fun z => ?_))
      exact (frameDeriv_clm_apply e i (ContinuousLinearMap.apply ℝ W p)
        ((hs z.1).mdifferentiableAt (by simp))).symm
    have h0d (i : ι) : frameDeriv e i (Φ s₀) = 0 := by
      rw [h0]
      exact funext fun x => frameDeriv_fun_const e i 0 x
    filter_upwards [ih hΦ h0 (half_pos hε), eventually_all.2 fun i =>
      ih (Φ := fun s => frameDeriv e i (Φ s)) (hd i) (h0d i) (half_pos hε)]
      with s hC hD u hu x hx B hB l hl
    have hB' (l : List ι) (hl : l.length ≤ m) := hB l (hl.trans m.le_succ)
    obtain rfl | ⟨l, i, rfl⟩ := l.eq_nil_or_concat'
    · exact (hC u hu x hx B hB' [] (Nat.zero_le m)).trans
        (mul_le_mul_left (ENNReal.coe_le_coe.2 (half_le_self hε.le)) B)
    · rw [List.length_append, List.length_singleton] at hl
      have hdu : ContMDiff I 𝓘(ℝ, V) ∞ (frameDeriv e i u) :=
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) hu
      have hdΦ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ (frameDeriv e i (Φ s)) :=
        contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hs s)
      have h1 : frameDeriv e i (fun y => Φ s y (u y)) =
          fun y => Φ s y (frameDeriv e i u y) + frameDeriv e i (Φ s) y (u y) := funext fun y => by
        rw [add_comm]
        exact frameDeriv_fun_bilin e i (ContinuousLinearMap.id ℝ (V →L[ℝ] W))
          ((hs s).mdifferentiableAt (by simp)) (hu.mdifferentiableAt (by simp))
      rw [List.foldr_append, List.foldr_cons, List.foldr_nil, h1,
        foldr_frameDeriv_add he l ((hs s).clm_apply hdu) (hdΦ.clm_apply hu), ← add_halves ε,
        ENNReal.coe_add, add_mul]
      exact (enorm_add_le _ _).trans (add_le_add (hC _ hdu x hx B (fun l' hl' => by
        simpa using hB (l' ++ [i]) (by simpa using hl')) l (by omega))
          (hD i u hu x hx B hB' l (by omega)))

namespace MetricBundle

variable [FiniteDimensional ℝ E] {n : ℕ} {T : MetricFrame I M n} {V W : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W] {F : MetricBundle T V} {F' : MetricBundle T W}
  {Y : P → M → V →L[ℝ] W} {s₀ : P}
  (hY : ∀ (k : T.Index) (p : V), ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, W) ∞ (fun z : P × M =>
    F'.turn k z.2 (Y z.1 z.2 ((F.turn k z.2).symm p))) (univ ×ˢ T.source k)) (h0 : Y s₀ = 0)
include hY h0

/-- Derivatives of images under the fields of a family, in a gauge. -/
private theorem eventually_orderSize_piece_le {k : T.Index} {L : Set (T.piece k)} (hL : IsCompact L)
    (m : ℕ) {ε : ℝ≥0} (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ u, F.IsSmooth u → ∀ x ∈ L,
      F'.orderSize m (fun y => Y s y (u y)) x ≤ ε * F.orderSize m u x := by
  let Φ (l : T.Index) (s : P) (x : M) : V →L[ℝ] W :=
    (F'.turn l x).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y s x ∘L
      (F.turn l x).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hΦ (l : T.Index) : ContMDiffOn (𝓘(ℝ, P).prod I) 𝓘(ℝ, V →L[ℝ] W) ∞
      (fun z : P × M => Φ l z.1 z.2) (univ ×ˢ T.source l) := fun z hz =>
    (contMDiffAt_clm_of_apply fun p => (hY l p).contMDiffAt
      ((isOpen_univ.prod (T.isOpen_source l)).mem_nhds hz)).contMDiffWithinAt
  have hr (l : T.Index) (s : P) (u : M → V) (x : M) :
      Φ l s x (F.read l u x) = F'.read l (fun y => Y s y (u y)) x := by simp [Φ, MetricBundle.read]
  obtain ⟨C, hC⟩ := F.exists_enorm_foldr_read_le hL m
  obtain ⟨D, hD⟩ := F'.exists_orderSize_le_of_read hL m
  have hδ : 0 < ε / (D * C + 1) := by positivity
  filter_upwards [eventually_enorm_foldr_field_le (T.isLocalFrameOn_gaugeFrame k) hL m
    (Φ := fun s (x : T.piece k) => Φ k s x) ((hΦ k).comp_contMDiff (contMDiff_fst.prodMk
      (contMDiff_subtype_val.comp contMDiff_snd)) fun z => ⟨mem_univ _, z.2.2⟩)
    (funext fun x => by simp [Φ, h0]) hδ] with s hs u hu x hx
  have h1 := hs _ (fun y => contMDiffAt_subtype_iff.2 (hu.contMDiffAt y.2)) x hx _ (hC u hu x hx)
  simp only [hr] at h1
  have h2 : F'.IsSmooth fun y => Y s y (u y) := fun l => (((hΦ l).comp
    (contMDiff_const.prodMk contMDiff_id).contMDiffOn fun x hx => ⟨mem_univ s, hx⟩).clm_apply
      (hu l)).congr fun x _ => (hr l s u x).symm
  refine (hD _ h2 x hx _ h1).trans ?_
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_left ?_ _
  have h3 : D * (ε / (D * C + 1)) * C ≤ ε := by
    rw [mul_right_comm, mul_div_left_comm]
    exact mul_le_of_le_one_right' (div_le_one_of_le₀ le_self_add zero_le)
  exact_mod_cast h3

/-- **Derivatives of images** under a smooth family of fields of linear maps are small where the
fields are near zero. -/
theorem eventually_orderSize_field_le {K : Set M} (hK : IsCompact K) (m : ℕ) {ε : ℝ≥0}
    (hε : 0 < ε) : ∀ᶠ s in 𝓝 s₀, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F'.orderSize m (fun y => Y s y (u y)) x ≤ ε * F.orderSize m u x := by
  refine hK.induction_on (p := fun K => ∀ᶠ s in 𝓝 s₀, ∀ u, F.IsSmooth u → ∀ x ∈ K,
      F'.orderSize m (fun y => Y s y (u y)) x ≤ ε * F.orderSize m u x)
    (.of_forall fun s u _ x hx => hx.elim)
    (fun s t h ht => ht.mono fun r hr u hu x hx => hr u hu x (h hx))
    (fun s t hs ht => (hs.and ht).mono fun r hr u hu x hx => hx.elim (hr.1 u hu x) (hr.2 u hu x))
    fun x _ => ?_
  have : LocallyCompactSpace (T.piece (T.index x)) := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds (⟨x, T.mem_source_index x⟩ : T.piece (T.index x))
  refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds ((T.isOpen_source _
    ).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx), ?_⟩
  refine (eventually_orderSize_piece_le hY h0 hL m hε).mono ?_
  rintro s hs u hu _ ⟨y, hy, rfl⟩
  exact hs u hu y hy

end MetricBundle

end FurtherProofs.InstantonKnot
