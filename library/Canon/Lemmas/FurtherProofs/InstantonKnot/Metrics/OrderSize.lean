/-
Covariant derivatives of all orders for two Riemannian metrics.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.IdentificationValues
import Canon.Lemmas.FurtherProofs.InstantonKnot.Metrics.Spaces
import Canon.Lemmas.FurtherProofs.InstantonKnot.Regularity.OrderSize

/-!
# Covariant derivatives of all orders for two metrics

Let a Riemannian metric be changed on a compact set.  The covariant derivatives of one-forms and of
the values of the deformation operator, up to a given order, for one metric are bounded by those for
the other one.

## Main results

* `FurtherProofs.InstantonKnot.exists_enorm_foldr_frame_le`: derivatives along two frames.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_le_components`: one-forms.
* `FurtherProofs.InstantonKnot.MetricBundle.exists_orderSize_values_le`: values.
-/

open scoped Manifold ContDiff Topology ENNReal NNReal
open Set Manifold Filter

noncomputable section

namespace FurtherProofs.InstantonKnot

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

private theorem enorm_le_sum {ι V : Type*} [Fintype ι] [NormedAddCommGroup V] (v : ι → V) :
    ‖v‖ₑ ≤ ∑ i, ‖v i‖ₑ := by
  have h : ‖v‖₊ ≤ ∑ i, ‖v i‖₊ := pi_nnnorm_le_iff.2 fun i =>
    Finset.single_le_sum (f := fun i => ‖v i‖₊) (fun _ _ => zero_le) (Finset.mem_univ i)
  simp only [enorm_eq_nnnorm]
  exact_mod_cast h

/-- **Derivatives along two frames**: on compact sets those along the first frame bound those along
the second one, up to each order. -/
theorem exists_enorm_foldr_frame_le {ι V : Type*} [Fintype ι] [NormedAddCommGroup V]
    [NormedSpace ℝ V] {e e' : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {L : Set M} (hL : IsCompact L) (m : ℕ) :
    ∃ C : ℝ≥0, ∀ u : M → V, ContMDiff I 𝓘(ℝ, V) ∞ u → ∀ x ∈ L, ∀ B : ℝ≥0∞,
      (∀ l : List ι, l.length ≤ m → ‖l.foldr (frameDeriv e) u x‖ₑ ≤ B) →
        ∀ l : List ι, l.length ≤ m → ‖l.foldr (frameDeriv e') u x‖ₑ ≤ C * B := by
  induction m with
  | zero =>
    refine ⟨1, fun u _ x _ B hB l hl => ?_⟩
    obtain rfl := List.length_eq_zero_iff.1 (Nat.le_zero.1 hl)
    rw [ENNReal.coe_one, one_mul]
    exact hB [] le_rfl
  | succ m ih =>
    obtain ⟨C, hC⟩ := ih
    let Φ (i : ι) (x : M) : (ι → V) →L[ℝ] V :=
      ∑ j, frameMatrix he e' x i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => V) j
    have hΦ (i) : ContMDiff I 𝓘(ℝ, (ι → V) →L[ℝ] V) ∞ (Φ i) := contMDiff_finsetSum fun j _ =>
      (contMDiff_frameMatrix he he' i j).smul contMDiff_const
    choose P hP using fun i => exists_enorm_foldr_field_le he hL m (hΦ i)
    refine ⟨1 + C * ((∑ i, P i) * Fintype.card ι), fun u hu x hx B hB l hl => ?_⟩
    rw [ENNReal.coe_add, add_mul, ENNReal.coe_one, one_mul]
    obtain rfl | ⟨l, i, rfl⟩ := l.eq_nil_or_concat'
    · exact (hB [] (Nat.zero_le _)).trans le_self_add
    rw [List.length_append, List.length_singleton] at hl
    have hd : ContMDiff I 𝓘(ℝ, ι → V) ∞ fun x j => frameDeriv e j u x := contMDiff_pi_space.2
      fun j => contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hu
    have h1 : frameDeriv e' i u = fun y => Φ i y fun j => frameDeriv e j u y := funext fun y => by
      simp [Φ, frameDeriv_eq_sum_frameMatrix_smul he e' i u y]
    rw [List.foldr_append, List.foldr_cons, List.foldr_nil, ENNReal.coe_mul, mul_assoc]
    refine (hC _ (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he' i) hu) x hx
      (((∑ i, P i) * Fintype.card ι : ℝ≥0) * B) (fun l' hl' => ?_) l (by omega)).trans le_add_self
    rw [h1]
    refine (hP i _ hd x hx (Fintype.card ι * B) (fun l'' hl'' => ?_) l' hl').trans ?_
    · refine (enorm_le_sum _).trans ((Finset.sum_le_sum (g := fun _ => B) fun j _ => ?_).trans_eq
        (by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]))
      have h2 := congrFun (PropertyP.foldr_frameDeriv_clm_apply he l''
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => V) j) hd) x
      refine (congrArg (‖·‖ₑ) h2.symm).trans_le ?_
      simpa using hB (l'' ++ [j]) (by simpa using hl'')
    · rw [ENNReal.coe_mul, mul_assoc, ENNReal.coe_natCast]
      refine mul_le_mul' ?_ le_rfl
      exact_mod_cast Finset.single_le_sum (f := P) (fun _ _ => zero_le) (Finset.mem_univ i)

/-- Derivatives of images under a smooth field of linear maps, along another frame. -/
private theorem exists_enorm_foldr_field_frame_le {ι V W : Type*} [Fintype ι]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {e e' : ι → (x : M) → TangentSpace I x} (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I E ∞ e' univ) {L : Set M} (hL : IsCompact L) (m : ℕ)
    {Φ : M → V →L[ℝ] W} (hΦ : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ Φ) :
    ∃ C : ℝ≥0, ∀ u : M → V, ContMDiff I 𝓘(ℝ, V) ∞ u → ∀ x ∈ L, ∀ B : ℝ≥0∞,
      (∀ l : List ι, l.length ≤ m → ‖l.foldr (frameDeriv e) u x‖ₑ ≤ B) →
        ∀ l : List ι, l.length ≤ m →
          ‖l.foldr (frameDeriv e') (fun y => Φ y (u y)) x‖ₑ ≤ C * B := by
  obtain ⟨C, hC⟩ := exists_enorm_foldr_field_le he hL m hΦ
  obtain ⟨D, hD⟩ := exists_enorm_foldr_frame_le (V := W) he he' hL m
  refine ⟨D * C, fun u hu x hx B hB => ?_⟩
  rw [ENNReal.coe_mul, mul_assoc]
  exact hD _ (hΦ.clm_apply hu) x hx _ (hC u hu x hx B hB)

section Bundles

variable [FiniteDimensional ℝ E] [T2Space M] {n : ℕ} {T : MetricFrame I M n} {G : T.Stretch}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace MetricBundle

/-- A field of linear maps which carries smooth sections to smooth sections, in a gauge. -/
private theorem contMDiff_turn_comp {n' : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I M n'}
    {F : MetricBundle T V} {F' : MetricBundle T' W} {Y : M → V →L[ℝ] W}
    (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x)) {k : T.Index} {k' : T'.Index}
    (hk : T.source k ⊆ T'.source k') : ContMDiff I 𝓘(ℝ, V →L[ℝ] W) ∞ fun x : T.piece k =>
      (F'.turn k' x).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y x ∘L
        (F.turn k x).symm.toContinuousLinearEquiv.toContinuousLinearMap := fun x => by
  refine contMDiffAt_clm_of_apply fun p => ?_
  obtain ⟨u, hu, h⟩ := F.exists_read_eventuallyEq x.2 p
  have h1 := contMDiffAt_subtype_iff.2 ((hY u hu).contMDiffAt (hk x.2))
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [continuous_subtype_val.continuousAt.eventually h] with y hy
  rw [← hy]
  simp [MetricBundle.read]

variable [FiniteDimensional ℝ W] {Y : M → V →L[ℝ] W} {k : T.Index} {L : Set (T.piece k)}

/-- The sizes for a second metric in a gauge. -/
private theorem exists_orderSize_stretch_le {F : MetricBundle T V}
    {F' : MetricBundle (T.stretch G) W} (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x))
    (hL : IsCompact L) (m : ℕ) : ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x ∈ L,
      F'.orderSize m (fun y => Y y (f y)) x ≤ C * F.orderSize m f x := by
  obtain ⟨C, hC⟩ := F.exists_enorm_foldr_read_le hL m
  obtain ⟨D, hD⟩ := exists_enorm_foldr_field_frame_le (T.isLocalFrameOn_gaugeFrame k)
    ((T.stretch G).isLocalFrameOn_gaugeFrame k) hL m (contMDiff_turn_comp hY (k' := k) subset_rfl)
  obtain ⟨P, hP⟩ := exists_orderSize_le_of_read (T := T.stretch G) (k := k) (L := L) F' hL m
  refine ⟨P * (D * C), fun f hf x hx => ?_⟩
  have h1 := hD _ (fun y => contMDiffAt_subtype_iff.2 (hf.contMDiffAt y.2)) x hx _ (hC f hf x hx)
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  have h2 (y : T.piece k) : ((F'.turn k y).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y y ∘L
      (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap) (F.read k f y) =
        F'.read k (fun y => Y y (f y)) y := by simp [MetricBundle.read]
  simp only [h2] at h1
  exact hP _ (hY f hf) x hx _ h1

/-- The sizes for the first metric in a gauge. -/
private theorem exists_orderSize_le_stretch {F : MetricBundle (T.stretch G) V}
    {F' : MetricBundle T W} (hY : ∀ u, F.IsSmooth u → F'.IsSmooth fun x => Y x (u x))
    (hL : IsCompact L) (m : ℕ) : ∃ C : ℝ≥0, ∀ f, F.IsSmooth f → ∀ x ∈ L,
      F'.orderSize m (fun y => Y y (f y)) x ≤ C * F.orderSize m f x := by
  obtain ⟨C, hC⟩ := exists_enorm_foldr_read_le (T := T.stretch G) (k := k) (L := L) F hL m
  obtain ⟨D, hD⟩ := exists_enorm_foldr_field_frame_le ((T.stretch G).isLocalFrameOn_gaugeFrame k)
    (T.isLocalFrameOn_gaugeFrame k) hL m
    (contMDiff_turn_comp (T := T.stretch G) (k := k) hY (k' := k) subset_rfl)
  obtain ⟨P, hP⟩ := F'.exists_orderSize_le_of_read hL m
  refine ⟨P * (D * C), fun f hf x hx => ?_⟩
  have h1 := hD _ (fun y => contMDiffAt_subtype_iff.2 (hf.contMDiffAt y.2)) x hx _ (hC f hf x hx)
  rw [ENNReal.coe_mul, ENNReal.coe_mul, mul_assoc, mul_assoc]
  have h2 (y : T.piece k) : ((F'.turn k y).toContinuousLinearEquiv.toContinuousLinearMap ∘L Y y ∘L
      (F.turn k y).symm.toContinuousLinearEquiv.toContinuousLinearMap) (F.read k f y) =
        F'.read k (fun y => Y y (f y)) y := by simp [MetricBundle.read]
  refine hP _ (hY f hf) x hx _ fun l hl => le_trans (le_of_eq ?_) (h1 l hl)
  exact congrArg (fun u : T.piece k → W => ‖l.foldr (frameDeriv (T.gaugeFrame k)) u x‖ₑ)
    (funext fun y => (h2 y).symm)

omit [T2Space M] in
/-- Sizes which bound each other on compact sets in gauges and agree off a compact set. -/
private theorem exists_forall_le {𝒜 : Type*} {p : 𝒜 → Prop} {P Q : 𝒜 → M → ℝ≥0∞}
    (h : ∀ (k : T.Index) (L : Set (T.piece k)), IsCompact L →
      ∃ C : ℝ≥0, ∀ a, p a → ∀ x ∈ L, P a x ≤ C * Q a x) {K : Set M} (hK : IsCompact K)
    (h' : ∀ a, p a → ∀ x ∉ K, P a x = Q a x) : ∃ C : ℝ≥0, ∀ a, p a → ∀ x, P a x ≤ C * Q a x := by
  have h1 {a x} {C C' : ℝ≥0} (h : C ≤ C') (h' : P a x ≤ C * Q a x) : P a x ≤ C' * Q a x :=
    h'.trans (mul_le_mul_left (ENNReal.coe_le_coe.2 h) _)
  obtain ⟨C, hC⟩ : ∃ C : ℝ≥0, ∀ x ∈ K, ∀ a, p a → P a x ≤ C * Q a x := by
    refine hK.induction_on (p := fun K => ∃ C : ℝ≥0, ∀ x ∈ K, ∀ a, p a → P a x ≤ C * Q a x)
      ⟨0, fun x hx => hx.elim⟩ (fun s t h ⟨C, hC⟩ => ⟨C, fun x hx => hC x (h hx)⟩)
      (fun s t ⟨C, hC⟩ ⟨C', hC'⟩ => ⟨max C C', fun x hx a ha => hx.elim
        (fun h => h1 (le_max_left _ _) (hC x h a ha))
        fun h => h1 (le_max_right _ _) (hC' x h a ha)⟩) fun x _ => ?_
    have : LocallyCompactSpace (T.piece (T.index x)) :=
      Manifold.locallyCompact_of_finiteDimensional I
    obtain ⟨L, hL, hx⟩ := exists_compact_mem_nhds (⟨x, T.mem_source_index x⟩ : T.piece (T.index x))
    obtain ⟨C, hC⟩ := h _ L hL
    refine ⟨Subtype.val '' L, mem_nhdsWithin_of_mem_nhds
      ((T.isOpen_source _).isOpenEmbedding_subtypeVal.isOpenMap.image_mem_nhds hx), C, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ a ha
    exact hC a ha y hy
  refine ⟨1 + C, fun a ha x => ?_⟩
  by_cases hx : x ∈ K
  · exact h1 le_add_self (hC x hx a ha)
  · exact h1 le_self_add ((h' a ha x hx).trans_le (by simp))

variable {K : Set M} (hK : IsCompact K) (h : ∀ x ∉ K, G.toFun x = 1) (m : ℕ)
  (F : MetricBundle T V)
include h hK

/-- The sizes of a one-form where the metrics agree. -/
private theorem orderSize_components_of_notMem {a : M → PiLp 2 fun _ : Fin n => V}
    (ha : F.forms.IsSmooth a) {x : M} (hx : x ∉ K) :
    (F.stretch G).forms.orderSize m (G.components a) x = F.forms.orderSize m a x := by
  have hU := hK.isClosed.isOpen_compl
  refine ((F.isIdentification_stretch hU h).forms.orderSize_comp m (f := G.components a) (x := x) hx
    (isSmooth_iff.1 ((F.isSmooth_components G).2 ha) x)).symm.trans
      (orderSize_congr_of_eventuallyEq m ?_)
  filter_upwards [hU.mem_nhds hx] with y hy
  show G.components a y = a y
  ext i : 1
  rw [G.components_apply, h y hy]
  simp [Matrix.one_apply]

/-- **The covariant derivatives of a one-form** for the first metric are bounded by those for the
second one. -/
theorem exists_orderSize_le_components : ∃ C : ℝ≥0, ∀ a, F.forms.IsSmooth a → ∀ x,
    F.forms.orderSize m a x ≤ C * (F.stretch G).forms.orderSize m (G.components a) x := by
  refine exists_forall_le (T := T) (p := F.forms.IsSmooth) (fun k L hL => ?_) hK
    fun a ha x hx => (F.orderSize_components_of_notMem hK h m ha hx).symm
  have h1 (a : M → PiLp 2 fun _ : Fin n => V) :
      (fun x => G.inv.componentMap V x (G.components a x)) = a := by
    simp only [G.inv.componentMap_apply, G.components_inv]
  obtain ⟨C, hC⟩ := exists_orderSize_le_stretch (F := (F.stretch G).forms) (F' := F.forms)
    (Y := G.inv.componentMap V) (fun a ha => by
      simp only [G.inv.componentMap_apply]
      rw [← F.isSmooth_components G, G.components_components_inv]
      exact ha) hL m
  exact ⟨C, fun a ha x hx => by simpa only [h1] using hC _ ((F.isSmooth_components G).2 ha) x hx⟩

end MetricBundle

end Bundles

section Values

variable [FiniteDimensional ℝ E] [T2Space M] {T : MetricFrame I M 4} {G : T.Stretch} {V : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The covariant derivatives of the values** of the deformation operator for the second metric
are bounded by those for the first one. -/
theorem MetricBundle.exists_orderSize_values_le {K : Set M} (hK : IsCompact K)
    (h : ∀ x ∉ K, G.toFun x = 1) (m : ℕ) (F : MetricBundle T V) : ∃ C : ℝ≥0, ∀ b,
      F.values.IsSmooth b → ∀ x,
        (F.stretch G).values.orderSize m b x ≤ C * F.values.orderSize m b x :=
  exists_forall_le (fun _ _ hL => exists_orderSize_stretch_le (F := F.values)
    (F' := (F.stretch G).values) (Y := fun _ => ContinuousLinearMap.id ℝ _) (fun _ hb => hb) hL m)
      hK fun b hb x hx => ((F.isIdentification_stretch hK.isClosed.isOpen_compl
        h).values.orderSize_comp m (f := b) (x := x) hx (isSmooth_iff.1
          (show (F.stretch G).values.IsSmooth b from hb) x)).symm

end Values

end FurtherProofs.InstantonKnot
