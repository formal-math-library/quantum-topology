/-
The linearised equation on decaying forms over four-orbifolds with cylindrical ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.DecayingSections
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.EndDecay
import Canon.Lemmas.FurtherProofs.Orbifold.Linear.Dimension
import Canon.Lemmas.FurtherProofs.Orbifold.Metrics.SmoothKernel

/-!
# The linearised equation on decaying forms

Over a four-orbifold with finitely many cylindrical ends let a connection tend exponentially to
non-degenerate connections of the slices.  The linearised equation of anti-self-duality with gauge
fixing acts on the one-forms which decay exponentially with all their derivatives.  There it has the
kernel and the cokernel of the Fredholm operator on the one-forms of class `L²_1`.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.decayingForms`: the one-forms.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.decayingValues`: the right sides.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.formJet`,
  `FurtherProofs.Orbifold.QuaternionBundle.Ends.valueClass`: both as square integrable sections.

## Main results

* `FurtherProofs.Orbifold.exists_orderSize_le_exp_of_hasCompactSupport`: sections with compact
  support decay.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.exists_kernel_cokernel`: the index.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.surjective_iff`: surjective operators.
-/

open scoped Manifold ContDiff ENNReal NNReal Quaternion Topology
open Set MeasureTheory Module
open ContinuousLinearMap (IsFredholm)
open FurtherProofs.InstantonKnot
  (ImaginaryForm imaginaryPart norm_imaginaryPart_le re_toForm toForm toForm_imaginaryPart)
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

section Spaces

variable {X Y E F : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  {U : Submodule ℝ X} {V : Submodule ℝ Y} {i : U →ₗ[ℝ] E} {j : V →ₗ[ℝ] F} {D : X → Y}
  {L : E →L[ℝ] F} (hL : IsFredholm L) (hj : DenseRange j)
  (h : ∀ (u : U) (v : V), D u = v ↔ L (i u) = j v) (h' : ∀ x (v : V), L x = j v → ∃ u, i u = x)

include hL hj

/-- Good right sides represent the cokernel of a Fredholm operator. -/
private theorem surjective_mkQ : Function.Surjective (L.range.mkQ ∘ₗ j) := by
  have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
  have : IsClosed (L.range : Set F) := hL.isClosed_range
  have h1 : IsClosed (LinearMap.range (L.range.mkQ ∘ₗ j) : Set (F ⧸ L.range)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 : DenseRange (L.range.mkQ ∘ₗ j) :=
    L.range.mkQ_surjective.denseRange.comp hj continuous_quot_mk
  exact range_eq_univ.1 (h1.closure_eq.symm.trans h2.closure_range)

include h h'

/-- Kernel and cokernel of a map which a Fredholm operator extends. -/
private theorem exists_kernel_cokernel_of_extends (hi : Function.Injective i) :
    ∃ (k m : ℕ) (u : Fin k → X) (z : Fin m → Y), (k : ℤ) - m = L.toLinearMap.index ∧
      LinearIndependent ℝ u ∧ (∀ l, u l ∈ U ∧ D (u l) = 0) ∧
      (∀ r ∈ U, D r = 0 → r ∈ Submodule.span ℝ (range u)) ∧ (∀ l, z l ∈ V) ∧
      ∀ y ∈ V, ∃! c : Fin m → ℝ, ∃ r ∈ U, D r = y - ∑ l, c l • z l := by
  have := hL.finite_ker
  have : FiniteDimensional ℝ (F ⧸ L.range) := hL.finite_coker
  let b := finBasis ℝ L.ker
  have hb (l) : L (b l) = j 0 := (b l).2.trans (map_zero _).symm
  choose u hu using fun l => h' (b l) 0 (hb l)
  let e := finBasis ℝ (F ⧸ L.range)
  choose z hz using fun l => surjective_mkQ hL hj (e l)
  have hs : LinearIndependent ℝ u := by
    refine LinearIndependent.of_comp i ?_
    have h1 : i ∘ u = L.ker.subtype ∘ b := funext hu
    rw [h1]
    exact b.linearIndependent.map' _ (Submodule.ker_subtype _)
  refine ⟨_, _, fun l => u l, fun l => z l, rfl, hs.map' U.subtype (Submodule.ker_subtype _),
    fun l => ⟨(u l).2, (h (u l) 0).2 ((congrArg L (hu l)).trans (hb l))⟩, fun r hr h0 => ?_,
    fun l => (z l).2, fun y hy => ?_⟩
  · have h1 := (h ⟨r, hr⟩ 0).1 h0
    set w : L.ker := ⟨i ⟨r, hr⟩, h1.trans (map_zero _)⟩
    have h2 : (⟨r, hr⟩ : U) = ∑ l, b.repr w l • u l := hi <| by
      have h3 := congrArg L.ker.subtype (b.sum_repr w)
      rw [map_sum] at h3 ⊢
      refine h3.symm.trans (Finset.sum_congr rfl fun l _ => ?_)
      rw [map_smul, map_smul, hu]
      rfl
    have h3 : r = ∑ l, b.repr w l • (u l : X) := (congrArg U.subtype h2).trans (by simp)
    rw [h3]
    exact sum_mem fun l _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨l, rfl⟩)
  · have h1 (c : Fin _ → ℝ) : (∃ r ∈ U, D r = y - ∑ l, c l • (z l : Y)) ↔
        L.range.mkQ (j ⟨y, hy⟩) = ∑ l, c l • e l := by
      have h2 : L.range.mkQ (j (⟨y, hy⟩ - ∑ l, c l • z l)) =
          L.range.mkQ (j ⟨y, hy⟩) - ∑ l, c l • e l := by
        simp only [map_sub, map_sum, map_smul, ← hz]
        rfl
      have h3 : ((⟨y, hy⟩ - ∑ l, c l • z l : V) : Y) = y - ∑ l, c l • (z l : Y) := by simp
      rw [← sub_eq_zero, ← h2, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, ← h3]
      constructor
      · rintro ⟨r, hr, h4⟩
        exact ⟨_, (h ⟨r, hr⟩ _).1 h4⟩
      · rintro ⟨x, hx⟩
        obtain ⟨r, rfl⟩ := h' x _ hx
        exact ⟨r, r.2, (h r _).2 hx⟩
    simp only [h1]
    refine ⟨e.repr (L.range.mkQ (j ⟨y, hy⟩)), (e.sum_repr _).symm, fun c hc => ?_⟩
    rw [hc]
    exact (e.repr_sum_self c).symm

/-- Maps onto, and operators which extend them. -/
private theorem surjective_iff_of_extends :
    (∀ y ∈ V, ∃ r ∈ U, D r = y) ↔ Function.Surjective L := by
  refine ⟨fun hD f => ?_, fun hS y hy => ?_⟩
  · obtain ⟨w, hw⟩ := surjective_mkQ hL hj (L.range.mkQ f)
    obtain ⟨r, hr, h1⟩ := hD w w.2
    have h2 : j w - f ∈ L.range := (Submodule.Quotient.eq _).1 hw
    have h3 := sub_mem (show j w ∈ L.range from ⟨_, (h ⟨r, hr⟩ w).1 h1⟩) h2
    rwa [sub_sub_cancel] at h3
  · obtain ⟨x, hx⟩ := hS (j ⟨y, hy⟩)
    obtain ⟨r, rfl⟩ := h' x _ hx
    exact ⟨r, r.2, (h r ⟨y, hy⟩).2 hx⟩

end Spaces

variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless] {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
  [T2Space M] {T : MetricFrame I M 4} {F : QuaternionBundle T}

variable {κ : Type*} {N : κ → SliceDatum J} {ε : κ → ℝ}

omit [T2Space M] [I.Boundaryless] [J.Boundaryless] in
/-- Bounds which decay exponentially with the time, at a lower rate. -/
private theorem exists_le_exp (W : F.Ends N ε) {δ δ' : ℝ} (h : δ ≤ δ') {C : ℝ≥0} {s : M → ℝ≥0∞}
    (hs : ∀ x, s x ≤ C * ENNReal.ofReal (Real.exp (-δ' * W.time x))) :
    ∃ C' : ℝ≥0, ∀ x, s x ≤ C' * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  obtain ⟨c, hc⟩ := ((W.isEndSystem.isCompact_le 0).image
    W.isEndSystem.contMDiff.continuous).bddBelow
  have hc' (x : M) : min c 0 ≤ W.time x := by
    rcases le_or_gt (W.time x) 0 with hx | hx
    · exact (min_le_left _ _).trans (hc ⟨x, hx, rfl⟩)
    · exact (min_le_right _ _).trans hx.le
  refine ⟨C * (Real.exp ((δ' - δ) * -min c 0)).toNNReal, fun x => (hs x).trans ?_⟩
  rw [ENNReal.coe_mul, mul_assoc, ← ENNReal.ofReal, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add]
  gcongr
  nlinarith [hc' x]

omit [T2Space M] [J.Boundaryless] in
/-- Sums of sections which decay exponentially. -/
private theorem exists_orderSize_add_le (W : F.Ends N ε) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V} {w v : M → V}
    (hw : G.IsSmooth w) (hv : G.IsSmooth v)
    (h : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m w x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x)))
    (h' : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m v x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m (w + v) x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  obtain ⟨δ, hδ, h⟩ := h
  obtain ⟨δ', hδ', h'⟩ := h'
  refine ⟨min δ δ', lt_min hδ hδ', fun m => ?_⟩
  obtain ⟨C, hC⟩ := exists_le_exp W (min_le_left δ δ') (h m).choose_spec
  obtain ⟨C', hC'⟩ := exists_le_exp W (min_le_right δ δ') (h' m).choose_spec
  refine ⟨C + C', fun x => (MetricBundle.orderSize_add_le m hw hv x).trans ?_⟩
  rw [ENNReal.coe_add, add_mul]
  exact add_le_add (hC x) (hC' x)

omit [T2Space M] [J.Boundaryless] in
/-- Multiples of sections which decay exponentially. -/
private theorem exists_orderSize_smul_le (W : F.Ends N ε) {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V} {w : M → V}
    (hw : G.IsSmooth w) (c : ℝ)
    (h : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m w x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x))) :
    ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x, G.orderSize m (c • w) x ≤
      C * ENNReal.ofReal (Real.exp (-δ * W.time x)) :=
  h.imp fun δ h => ⟨h.1, fun m => by
    obtain ⟨C, hC⟩ := h.2 m
    refine ⟨‖c‖₊ * C, fun x => (MetricBundle.orderSize_const_smul m hw c x).trans_le ?_⟩
    rw [ENNReal.coe_mul, mul_assoc]
    exact mul_le_mul_right (hC x) _⟩

omit [T2Space M] [J.Boundaryless] in
/-- Sections with compact support decay exponentially. -/
theorem exists_orderSize_le_exp_of_hasCompactSupport [Finite κ] (W : F.Ends N ε) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {G : MetricBundle T V}
    {z : M → V} (hz : G.IsSmooth z) (hc : HasCompactSupport z) : ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x,
      G.orderSize m z x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x)) := by
  obtain ⟨R, hR⟩ := (hc.isCompact.image W.isEndSystem.contMDiff.continuous).bddAbove
  refine ⟨1, one_pos, fun m => exists_orderSize_le_exp hz one_pos (fun _ => le_rfl) fun k =>
    ⟨0, max R 0 + 1, fun p hp => (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m
      fun hx => ?_).trans_le zero_le⟩⟩
  have h1 : max R 0 < ε k * p.1 := by linarith
  have h2 : W.time ((W.endAt k).map p) = ε k * p.1 := W.isEndSystem.apply_map k p
    (((W.endAt k).mem_source_map p).2 ((le_max_right R 0).trans_lt h1))
  exact (h2.symm.trans_le (hR ⟨_, hx, rfl⟩)).not_gt ((le_max_left R 0).trans_lt h1)

namespace QuaternionBundle.Ends

/-- The one-forms which decay exponentially on the ends with all their derivatives. -/
def decayingForms (W : F.Ends N ε) : Submodule ℝ (M → FormSpace) where
  carrier := {w | F.IsConnection w ∧ ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x,
    F.forms.orderSize m w x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))}
  add_mem' hw hv := ⟨hw.1.add hv.1, exists_orderSize_add_le W hw.1.1 hv.1.1 hw.2 hv.2⟩
  zero_mem' := ⟨⟨MetricBundle.isSmooth_zero, fun _ _ => rfl⟩, 1, one_pos, fun m => ⟨0, fun x =>
    (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)).trans_le zero_le⟩⟩
  smul_mem' c _ hw := ⟨hw.1.const_smul c, exists_orderSize_smul_le W hw.1.1 c hw.2⟩

/-- The right sides of the linearised equation which decay exponentially. -/
def decayingValues (W : F.Ends N ε) : Submodule ℝ (M → FormSpace) where
  carrier := {v | F.values.IsSmooth v ∧ (∀ x k, (v x k).re = 0) ∧ ∃ δ > 0, ∀ m, ∃ C : ℝ≥0, ∀ x,
    F.values.orderSize m v x ≤ C * ENNReal.ofReal (Real.exp (-δ * W.time x))}
  add_mem' hw hv := ⟨hw.1.add hv.1, fun x k => by simp [hw.2.1 x k, hv.2.1 x k],
    exists_orderSize_add_le W hw.1 hv.1 hw.2.2 hv.2.2⟩
  zero_mem' := ⟨MetricBundle.isSmooth_zero, fun _ _ => rfl, 1, one_pos, fun m => ⟨0, fun x =>
    (MetricBundle.orderSize_eq_zero_of_notMem_tsupport m (by simp)).trans_le zero_le⟩⟩
  smul_mem' c _ hw := ⟨hw.1.const_smul c, fun x k => by simp [hw.2.1 x k],
    exists_orderSize_smul_le W hw.1 c hw.2.2⟩

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [Finite κ]
  {W : F.Ends N ε}

/-- Forms which decay exponentially are of class `L²_1`. -/
private theorem exists_isJet_imaginaryPart {w : M → FormSpace} (hw : w ∈ W.decayingForms) :
    MemLp w 2 T.volume ∧ ∃ K : F.imaginaryForms.jets,
      F.imaginaryForms.IsJet K.1 fun x => imaginaryPart (w x) := by
  obtain ⟨hw, δ, hδ, h⟩ := hw
  obtain ⟨C, hC⟩ := h 1
  exact ⟨(exists_isJet_of_exp hw.1 hδ hC).1, (exists_isJet_of_exp hw.isSmooth_imaginaryPart hδ
    fun x => ((isParallel_imaginaryPart (F := F)).orderSize_le norm_imaginaryPart_le 1 hw.1
      x).trans (hC x)).2⟩

variable (W) in
/-- The forms which decay exponentially in the space of sections of class `L²_1`. -/
def formJet : W.decayingForms →ₗ[ℝ] F.imaginaryForms.jets :=
  F.imaginaryForms.smoothJet ∘ₗ LinearMap.codRestrict F.imaginaryForms.smoothSections
    ((imaginaryPart (n := 4)).toLinearMap.compLeft M ∘ₗ W.decayingForms.subtype)
      fun w => (exists_isJet_imaginaryPart w.2).2

theorem isJet_formJet (w : W.decayingForms) :
    F.imaginaryForms.IsJet (formJet W w).1 fun x => imaginaryPart (w.1 x) :=
  MetricBundle.isJet_smoothJet _

private theorem memLp_imaginaryPart {v : M → FormSpace} (hv : v ∈ W.decayingValues) :
    MemLp (fun x => imaginaryPart (v x)) 2 T.volume := by
  obtain ⟨hv, -, δ, hδ, h⟩ := hv
  obtain ⟨C, hC⟩ := h 1
  exact (imaginaryPart (n := 4)).comp_memLp' (exists_isJet_of_exp hv hδ hC).1

variable (W) in
/-- The right sides which decay exponentially as square integrable functions. -/
def valueClass : W.decayingValues →ₗ[ℝ] Lp (ImaginaryForm 4) 2 T.volume where
  toFun v := (memLp_imaginaryPart v.2).toLp
  map_add' v v' := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_forall fun x => map_add _ _ _)
  map_smul' c v := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_forall fun x =>
      (imaginaryPart (n := 4)).map_smul c (v.1 x))

theorem toForm_valueClass (v : W.decayingValues) :
    ∀ᵐ x ∂T.volume, toForm (valueClass W v x) = v.1 x := by
  filter_upwards [(memLp_imaginaryPart v.2).coeFn_toLp] with x hx
  exact (congrArg toForm hx).trans (toForm_imaginaryPart (v.2.2.1 x))

theorem injective_formJet : Function.Injective (formJet W) := fun w w' h => by
  refine Subtype.ext (funext fun x => ?_)
  have hw := isJet_formJet w
  have hw' := isJet_formJet w'
  have h1 := MetricBundle.eqOn_of_ae_eq isOpen_univ (fun x _ => hw.isSmooth.isSmoothAt x)
    (fun x _ => hw'.isSmooth.isSmoothAt x) (by
      filter_upwards [hw.fst_ae_eq, hw'.fst_ae_eq] with y h1 h2 _
      rw [← h1, ← h2, h]) (mem_univ x)
  rw [← toForm_imaginaryPart (w.2.1.2 x), ← toForm_imaginaryPart (w'.2.1.2 x)]
  exact congrArg toForm h1

/-- **Right sides which decay exponentially are dense.** -/
theorem denseRange_valueClass : DenseRange (valueClass W) := by
  have h1 : (LinearMap.range (valueClass W))ᗮ = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun f hf => Lp.ext ?_
    have h2 := MetricBundle.ae_eq_zero_of_integral_inner (F := F.imaginaryValues) isOpen_univ
      (((Lp.memLp f).locallyIntegrable one_le_two).locallyIntegrableOn _) fun b hb hc _ => ?_
    · filter_upwards [h2, Lp.coeFn_zero (ImaginaryForm 4) 2 T.volume] with x h3 h4
      exact (h3 (mem_univ x)).trans h4.symm
    · have hs : F.values.IsSmooth fun x => toForm (b x) := isParallel_toForm_values.isSmooth hb
      have hv : (fun x => toForm (b x)) ∈ W.decayingValues := ⟨hs, fun x k => re_toForm _ k,
        exists_orderSize_le_exp_of_hasCompactSupport W hs (hc.comp_left (map_zero toForm))⟩
      rw [← (Submodule.mem_orthogonal' _ f).1 hf _ ⟨⟨_, hv⟩, rfl⟩, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [toForm_valueClass ⟨_, hv⟩] with x hx
      exact congrArg _ (toForm.injective hx.symm)
  exact (Submodule.dense_iff_topologicalClosure_eq_top
    (s := LinearMap.range (valueClass W))).2 (Submodule.topologicalClosure_eq_top_iff.2 h1)

variable {P : Perturbation F} {R : ℝ} {A A₁ : M → FormSpace}
  {B : ∀ k, (N k).Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hN : ∀ k, (N k).term.IsRegular) (hP : ∀ k, (W.toEnd k).IsSliceTermAfter P.toFun R)
  (hB : ∀ k, (N k).term.IsCritical (B k)) (hA₁ : F.IsConnection A₁)
  (hA₁B : ∀ k t y, R < ε k * t → A₁ ((W.endAt k).map (t, y)) = liftForm (B k y))
  (hA : F.IsConnection A) (hd : A - A₁ ∈ W.decayingForms) (hb : ∃ K, ∀ x, ‖A x‖ ≤ K) {C : ℝ≥0}
  (hC : F.imaginaryForms.IsEmbedded C)

/-- The linearised equation at smooth forms of class `L²_1`. -/
theorem equation_iff {w : M → FormSpace} (hw : F.IsConnection w)
    {K : F.imaginaryForms.jets} (hK : F.imaginaryForms.IsJet K.1 fun x => imaginaryPart (w x))
    (v : W.decayingValues) : (fun x => F.deformation A w x + P.deriv A w x) = v ↔
      P.sliceDeriv hA hb hC 0 K = valueClass W v := by
  have h1 := P.toForm_sliceDeriv hA hb hC hK
  simp only [toForm_imaginaryPart (hw.2 _)] at h1
  refine ⟨fun h => Lp.ext ?_, fun h => funext fun x => ?_⟩
  · filter_upwards [h1, toForm_valueClass v] with x h3 h4
    exact toForm.injective (h3.trans ((congrFun h x).trans h4.symm))
  · refine MetricBundle.eqOn_of_ae_eq (F := F.values) isOpen_univ (fun x _ =>
      (isSmoothAt_deformation (hA.1.isSmoothAt x) (hw.1.isSmoothAt x)).add
        ((P.isSmooth_deriv hA hw).isSmoothAt x)) (fun x _ => v.2.1.isSmoothAt x) ?_ (mem_univ x)
    filter_upwards [h1, toForm_valueClass v] with x h3 h4 _
    rw [← h4, ← h, h3]

include hN hP hB hA₁ hA₁B hd

/-- **Solutions of the linearised equation decay exponentially** if the right side does. -/
theorem exists_formJet_eq {K : F.imaginaryForms.jets} {v : W.decayingValues}
    (hK : P.sliceDeriv hA hb hC 0 K = valueClass W v) : ∃ w, formJet W w = K := by
  obtain ⟨u, hu⟩ : ∃ u, F.imaginaryForms.IsJet K.1 u := by
    obtain _ | _ := isEmpty_or_nonempty M
    · exact ⟨0, MetricBundle.isSmooth_zero, ae_of_all _ isEmptyElim, ae_of_all _ isEmptyElim⟩
    · refine P.exists_isJet_of_sliceDeriv T.finrank_eq hA hb hC v.2.1 ?_
      rw [hK]
      exact toForm_valueClass v
  have hw := isConnection_toForm hu.isSmooth
  have hu' : F.imaginaryForms.IsJet K.1 fun x => imaginaryPart (toForm (u x)) := by
    simpa only [InstantonKnot.imaginaryPart_toForm] using hu
  have hwf := (equation_iff (W := W) hA hb hC hw hu' v).2 hK
  have hw2 : MemLp (fun x => toForm (u x)) 2 T.volume :=
    (toForm (n := 4)).toContinuousLinearMap.comp_memLp' ((memLp_congr_ae hu.fst_ae_eq).1
      (Lp.memLp _))
  obtain ⟨δ, hδ, hd'⟩ := hd.2
  obtain ⟨hv, -, δ', hδ', hvd⟩ := v.2
  have h1 (k : κ) := (W.toEnd k).exists_orderSize_le W.isEndSystem.contMDiff
    (fun p hp => W.isEndSystem.apply_map k p hp) (hP k) (hB k).1 (hN k _ (hB k)) hA hA₁ (hA₁B k)
    (lt_min hδ hδ') (fun m => (hd' m).elim fun C hC => exists_le_exp W (min_le_left δ δ') hC) hw hw2
    (P.ae_majorant_toForm_ne_top hu) (congrFun hwf) hv
    fun m => (hvd m).elim fun C hC => exists_le_exp W (min_le_right δ δ') hC
  choose η hη h1 using h1
  obtain ⟨η₀, hη₀', hη₀⟩ : ∃ η₀, (∀ k, η₀ ≤ η k) ∧ 0 < η₀ :=
    ((Filter.eventually_all.2 fun k => Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (Iic_mem_nhds (hη k))).and self_mem_nhdsWithin).exists (f := 𝓝[>] (0 : ℝ))
  have hwd : (fun x => toForm (u x)) ∈ W.decayingForms :=
    ⟨hw, η₀, hη₀, fun m => exists_orderSize_le_exp hw.1 hη₀ hη₀' fun k => h1 k m⟩
  exact ⟨⟨_, hwd⟩, Subtype.ext ((isJet_formJet ⟨_, hwd⟩).eq hu')⟩

/-- The operator of the linearised equation is Fredholm. -/
theorem isFredholm_of_mem_decayingForms : (P.sliceDeriv hA hb hC 0).IsFredholm := by
  have hb₁ := W.isEndSystem.exists_norm_le_of_isConnection (Φ := W.toEnd) hA₁
    (fun k => (hB k).1) hA₁B
  have h1 := W.isEndSystem.isFredholm_sliceDeriv (Φ := W.toEnd) (P := P) (R := max 1 R)
    (lt_max_of_lt_left one_pos)
    (fun k A hA t y ht => hP k A hA t y ((le_max_right _ _).trans_lt ht)) hA₁ hC (b := B)
    (fun k => (hB k).1) hb₁ (fun k t y ht => hA₁B k t y ((le_max_right _ _).trans_lt ht))
    fun k v hv => hN k _ (hB k) v hv
  obtain ⟨δ, hδ, h⟩ := hd.2
  obtain ⟨D, hD⟩ := h 1
  have hn : T.IsNear A A₁ :=
    ⟨(exists_isJet_of_exp hd.1.1 hδ hD).1, (exists_norm_le_of_exp hd.1.1 hδ hD).2⟩
  have h2 := (FloerAnalysis.isFredholm_add_compact h1 (Perturbation.isCompactOperator_sliceDeriv_sub
    (P := P) hA₁ hA hb₁ hb hC hn.memLp_four)).1
  rwa [add_sub_cancel] at h2

/-- **Kernel and cokernel** of the linearised equation on the decaying forms. -/
theorem exists_kernel_cokernel : (P.sliceDeriv hA hb hC 0).IsFredholm ∧
    ∃ (k m : ℕ) (u : Fin k → M → FormSpace) (z : Fin m → M → FormSpace),
      (k : ℤ) - m = (P.sliceDeriv hA hb hC 0).toLinearMap.index ∧ LinearIndependent ℝ u ∧
      (∀ j, u j ∈ W.decayingForms ∧ ∀ x, F.deformation A (u j) x + P.deriv A (u j) x = 0) ∧
      (∀ r ∈ W.decayingForms, (∀ x, F.deformation A r x + P.deriv A r x = 0) →
        r ∈ Submodule.span ℝ (range u)) ∧ (∀ j, z j ∈ W.decayingValues) ∧
      ∀ y ∈ W.decayingValues, ∃! c : Fin m → ℝ, ∃ r ∈ W.decayingForms,
        (fun x => F.deformation A r x + P.deriv A r x) = y - ∑ j, c j • z j := by
  have hF := isFredholm_of_mem_decayingForms hN hP hB hA₁ hA₁B hA hd hb hC
  obtain ⟨k, m, u, z, hk, hu, hu0, hs, hz, hy⟩ := exists_kernel_cokernel_of_extends hF
    (U := W.decayingForms) denseRange_valueClass
    (D := fun r x => F.deformation A r x + P.deriv A r x)
    (fun w v => equation_iff (W := W) hA hb hC w.2.1 (isJet_formJet w) v)
    (fun _ _ hK => exists_formJet_eq hN hP hB hA₁ hA₁B hA hd hb hC hK) injective_formJet
  exact ⟨hF, k, m, u, z, hk, hu, fun j => ⟨(hu0 j).1, congrFun (hu0 j).2⟩,
    fun r hr h => hs r hr (funext h), hz, hy⟩

/-- The linearised equation is onto on the decaying forms if and only if its operator is. -/
theorem surjective_iff : (∀ y ∈ W.decayingValues, ∃ r ∈ W.decayingForms,
    (fun x => F.deformation A r x + P.deriv A r x) = y) ↔
      Function.Surjective (P.sliceDeriv hA hb hC 0) :=
  surjective_iff_of_extends (isFredholm_of_mem_decayingForms hN hP hB hA₁ hA₁B hA hd hb hC)
    denseRange_valueClass (D := fun r x => F.deformation A r x + P.deriv A r x)
    (fun w v => equation_iff (W := W) hA hb hC w.2.1 (isJet_formJet w) v)
    (fun _ _ hK => exists_formJet_eq hN hP hB hA₁ hA₁B hA hd hb hC hK)

end QuaternionBundle.Ends

end FurtherProofs.Orbifold
