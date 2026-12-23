/-
Every Hopf map has a bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Double
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Cover
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Flat
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Roots
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.SignBundle
import Canon.Lemmas.FurtherProofs.Orbifold.Hopf.Unique
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Oriented

/-!
# The bundle of a Hopf map

A manifold with a Hopf map is the quotient of the manifold of the square roots by two signs.  A
metric and the trivial bundle of quaternions upstairs, on which the signs act, give the orbifold,
its metric and the bundle.

## Main results

* `FurtherProofs.Orbifold.IsHopfMap.exists_isFlatBy`,
  `FurtherProofs.Orbifold.IsHopfMap.exists_isHopfBy`: the orbifold and the bundle, which has a
  flat connection.
-/

open scoped Manifold ContDiff Quaternion
open Set Module Topology

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] {ψ : M → ℂ × ℂ}
  {N : Type} [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N]
  [SigmaCompactSpace N] {q : N → M × ℂ × ℂ} {n : ℕ}

namespace IsRootCover

variable (h : IsRootCover I ψ q) (hψ : IsHopfMap I ψ)

/-- The orbifold. -/
@[implicit_reducible]
def orbifoldSpace [MeasurableSpace N] [BorelSpace N] : OrbifoldSpace I M :=
  letI := h.mulAction
  (h.isFiniteQuotient hψ).orbifoldSpace

theorem mem_regular_iff [MeasurableSpace N] [BorelSpace N] {y : N} :
    letI := h.orbifoldSpace hψ
    (y : Cover I M) ∈ (regular : Set (Cover I M)) ↔ (q y).2.1 ≠ 0 ∧ (q y).2.2 ≠ 0 := by
  let _ := h.mulAction
  refine ⟨fun (h1 : ∀ g : ℤˣ × ℤˣ, g • y = y → g = 1) => ⟨fun h2 => ?_, fun h2 => ?_⟩,
    fun h1 (g : ℤˣ × ℤˣ) hg => ?_⟩
  · exact absurd (congrArg Prod.fst (h1 (-1, 1) (h.smul_eq_iff.2 ⟨.inr h2, .inl rfl⟩))) (by decide)
  · exact absurd (congrArg Prod.snd (h1 (1, -1) (h.smul_eq_iff.2 ⟨.inl rfl, .inr h2⟩))) (by decide)
  · obtain ⟨h2, h3⟩ := h.smul_eq_iff.1 hg
    exact Prod.ext (h2.resolve_right h1.1) (h3.resolve_right h1.2)

/-- The square roots are smooth. -/
theorem isHopfSpace [MeasurableSpace N] [BorelSpace N] : letI := h.orbifoldSpace hψ
    IsHopfSpace I ψ := by
  let _ := h.orbifoldSpace hψ
  exact ⟨h.contMDiff_proj, (h.mem_regular_iff hψ).trans (h.ne_zero_iff _), fun y => ⟨univ,
    fun z : N => (q z).2, mem_univ _, ⟨isOpen_univ, h.contMDiff_root.contMDiffOn,
      fun {y} _ => h.sq_eq y⟩, fun z _ => h.injective_mfderiv z⟩⟩

theorem isLocallyDouble [MeasurableSpace N] [BorelSpace N] : letI := h.orbifoldSpace hψ
    IsLocallyDouble I M := by
  let _ := h.mulAction
  exact (h.isFiniteQuotient hψ).isLocallyDouble (h.card_stabilizer_le hψ)

theorem isInvolutive [MeasurableSpace N] [BorelSpace N] [CompactSpace M] :
    letI := h.orbifoldSpace hψ
    IsInvolutive I M := by
  let _ := h.mulAction
  have : CompactSpace N :=
    isCompact_univ_iff.1 ((h.isProperMap_proj hψ).isCompact_preimage isCompact_univ)
  exact (h.isFiniteQuotient hψ).isInvolutive (by rw [Nat.card_eq_fintype_card]; decide) (by decide)
    (h.card_stabilizer_le hψ)

include h hψ in
/-- **The orientation** of the manifold of the square roots. -/
private theorem exists_orientation (o : Manifold.Orientation I M) :
    ∃ o' : Manifold.Orientation I N, ∀ y, (q y).2.1 ≠ 0 ∧ (q y).2.2 ≠ 0 →
      o'.PreservesAt o (fun y => (q y).1) y := by
  borelize N
  have hR : Dense {y : N | (q y).2.1 ≠ 0 ∧ (q y).2.2 ≠ 0} := by
    let _ := h.orbifoldSpace hψ
    exact (OrbifoldSpace.dense_regular (I := I) (X := M)).mono fun y hy =>
      (h.mem_regular_iff hψ).1 hy
  refine exists_preservesAt_of_isSimpleRoot o (h.contMDiff_proj.of_le (by simp)) hR
    (fun y hy => h.injective_mfderiv_proj hψ hy.1 hy.2) fun x hx => ?_
  obtain h0 | h0 := not_and_or.1 hx
  · exact ⟨_, _, h.isSimpleRoot_fst hψ, not_not.1 h0, fun y hy => hy.1⟩
  · exact ⟨_, _, h.isSimpleRoot_snd hψ, not_not.1 h0, fun y hy => hy.2⟩

end IsRootCover

/-- A sign which carries one square root to another one. -/
private theorem eq_mul_rootSign {a : ℤˣ} {u v : ℂ} (e : a • u = v) (hv : v ≠ 0) :
    a = rootSign u * rootSign v := by
  have hu : u ≠ 0 := fun h => hv (by rw [← e, h, smul_zero])
  rw [← e, Units.smul_def, zsmul_eq_mul, rootSign_mul (.inr hu), mul_left_comm, Int.units_mul_self,
    mul_one]

/-- Near a point where they do not vanish, the signs of two continuous square roots of a function
have a constant product. -/
private theorem eventually_rootSign_mul {X : Type*} [TopologicalSpace X] {a b : X → ℂ} {x : X}
    (ha : ContinuousAt a x) (hb : ContinuousAt b x) (h : ∀ᶠ z in 𝓝 x, a z ^ 2 = b z ^ 2)
    (h0 : b x ≠ 0) :
    ∀ᶠ z in 𝓝 x, rootSign (a z) * rootSign (b z) = rootSign (a x) * rootSign (b x) := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℤˣ, ε • a x = b x := by
    obtain h1 | h1 := sq_eq_sq_iff_eq_or_eq_neg.1 h.self_of_nhds
    · exact ⟨1, by simp [h1]⟩
    · exact ⟨-1, by simp [h1, Units.smul_def]⟩
  have h1 : ∀ᶠ z in 𝓝 x, ε • a z + b z ≠ 0 := by
    refine ((ha.const_smul ε).add hb).eventually_ne ?_
    show ε • a x + b x ≠ 0
    rw [hε, ← two_mul]
    exact mul_ne_zero two_ne_zero h0
  filter_upwards [h, h1, hb.eventually_ne h0] with z hz hz' hz0
  rw [← eq_mul_rootSign hε h0, ← eq_mul_rootSign (a := ε) _ hz0]
  have h2 : (ε • a z - b z) * (ε • a z + b z) = 0 := by
    rw [← sub_eq_zero] at hz
    rw [← hz, Units.smul_def]
    obtain rfl | rfl := Int.units_eq_one_or ε <;> simp <;> ring
  exact sub_eq_zero.1 ((mul_eq_zero.1 h2).resolve_right hz')

omit [I.Boundaryless] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] in
/-- Sections over a quotient are parallel if they are parallel for the given bundle. -/
private theorem isParallelAt_coverBundle {G : Type} [Group G] [Finite G] [MulAction G N]
    [MeasurableSpace N] [BorelSpace N] {p : N → M} {h : IsFiniteQuotient I G p}
    {T : InstantonKnot.MetricFrame I N n} {hT : ∀ g, T.IsIsometry T (h.move g)} {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {F : InstantonKnot.MetricBundle T V} {U : G → N → V ≃ₗᵢ[ℝ] V}
    (hU : IsFiniteQuotient.IsAction hT F U) {φ : N → V} {y : N}
    (hφ : F.IsParallelAt (fun z => U (h.base z) ((h.base z)⁻¹ • z) (φ z)) y) :
    hU.coverBundle.IsParallelAt φ y := by
  have h1 := (IsFiniteQuotient.IsAction.isSmoothAt_coverBundle (hU := hU)).2 hφ.1
  refine ⟨h1, PiLp.ext fun i => (U (h.base y) ((h.base y)⁻¹ • y)).injective ?_⟩
  refine (IsFiniteQuotient.IsAction.deriv_coverBundle h1.isDiffAt i).trans
    ((Finset.sum_eq_zero fun j _ => ?_).trans (map_zero _).symm)
  exact (congrArg (_ • ·) (congrArg (fun a : PiLp 2 fun _ : Fin n => V => a j) hφ.2)).trans
    (smul_zero _)

namespace IsRootCover

variable [MeasurableSpace N] [BorelSpace N] (h : IsRootCover I ψ q) (hψ : IsHopfMap I ψ)

/-- The signs which carry the chosen point of an orbit to a regular point. -/
private theorem base_eq : letI := h.mulAction; letI := h.orbifoldSpace hψ
    ∀ {y : N}, y ∈ insert ((h.isFiniteQuotient hψ).lift (q y).1) (regular : Set (Cover I M)) →
      (h.isFiniteQuotient hψ).base y =
        (rootSign (q ((h.isFiniteQuotient hψ).lift (q y).1)).2.1 * rootSign (q y).2.1,
          rootSign (q ((h.isFiniteQuotient hψ).lift (q y).1)).2.2 * rootSign (q y).2.2) := by
  let _ := h.mulAction
  let _ := h.orbifoldSpace hψ
  have hq := h.isFiniteQuotient hψ
  intro y hy
  obtain hy | hy := hy
  · rw [← hy, Int.units_mul_self, Int.units_mul_self]
    exact (congrArg hq.base hy).trans (hq.base_lift _)
  · obtain ⟨h1, h2⟩ := (h.mem_regular_iff hψ).1 hy
    have h3 := (h.apply_smul _ _).symm.trans (congrArg q (hq.base_smul_lift y))
    exact Prod.ext (eq_mul_rootSign (congrArg (fun w => w.2.1) h3) h1)
      (eq_mul_rootSign (congrArg (fun w => w.2.2) h3) h2)

/-- For continuous square roots of the functions the frames are parallel. -/
private theorem isFlatBy {T : InstantonKnot.MetricFrame I N n} :
    letI := h.mulAction; letI := h.orbifoldSpace hψ
    ∀ hT : ∀ g, T.IsIsometry T ((h.isFiniteQuotient hψ).move g),
      (IsFiniteQuotient.signBundle hT).IsFlatBy ψ fun x =>
        signTurn (rootSign (q ((h.isFiniteQuotient hψ).lift x)).2.1)
          (rootSign (q ((h.isFiniteQuotient hψ).lift x)).2.2) := by
  let _ := h.mulAction
  let _ := h.orbifoldSpace hψ
  have hq := h.isFiniteQuotient hψ
  intro hT W r hW hr hrψ c y hy
  set e := RegularPart.sheetAt y
  have he : RegularPart.IsSheet e := RegularPart.isSheet_sheetAt y
  have hye : y ∈ e.source := RegularPart.mem_source_sheetAt y
  have hey := e.map_source hye
  have hy' : e.symm (e y) = y := e.left_inv hye
  have hW' : W ∈ 𝓝 (e.symm (e y)) := hy'.symm ▸ hW.mem_nhds hy
  have hF := (IsFiniteQuotient.signBundle hT).toMetricBundle.isIdentification_sheet he
  set s : RegularPart I M → ℍ[ℝ] := fun z =>
    signTurn (rootSign (q (hq.lift z.1)).2.1) (rootSign (q (hq.lift z.1)).2.2)
      (signTurn (rootSign (r z).1) (rootSign (r z).2) c)
  have h1 : ∀ᶠ z in 𝓝 (e y), z ∈ e.target ∧ e.symm z ∈ W :=
    (e.open_target.eventually_mem hey).and ((e.continuousAt_symm hey).eventually_mem hW')
  have hrc : ContinuousAt (fun z => r (e.symm z)) (e y) :=
    (hr.continuousAt hW').comp (e.continuousAt_symm hey)
  have hval {z : N} (hz : z ∈ e.target) : (q z).1 = (e.symm z).1 :=
    (congrArg proj (e.right_inv hz)).symm.trans (he _ (e.map_target hz))
  have hsq {z : N} (hz : z ∈ e.target ∧ e.symm z ∈ W) :
      ((r (e.symm z)).1 ^ 2, (r (e.symm z)).2 ^ 2) = ((q z).2.1 ^ 2, (q z).2.2 ^ 2) :=
    (hrψ _ hz.2).trans ((congrArg ψ (hval hz.1).symm).trans (h.sq_eq z).symm)
  have hreg {z : N} (hz : z ∈ e.target) : (z : Cover I M) ∈ (regular : Set (Cover I M)) :=
    lift_mem_regular_iff.1 ((congrArg (fun x : M => lift x ∈ (regular : Set (Cover I M)))
      (hval hz)).mpr (e.symm z).2)
  have h2 := (h.mem_regular_iff hψ).1 (hreg hey)
  have h3 := eventually_rootSign_mul (a := fun z : N => (r (e.symm z)).1)
    (b := fun z : N => (q z).2.1) (x := e y) hrc.fst h.contMDiff_root.continuous.fst.continuousAt
    (h1.mono fun z hz => congrArg Prod.fst (hsq hz)) h2.1
  have h4 := eventually_rootSign_mul (a := fun z : N => (r (e.symm z)).2)
    (b := fun z : N => (q z).2.2) (x := e y) hrc.snd h.contMDiff_root.continuous.snd.continuousAt
    (h1.mono fun z hz => congrArg Prod.snd (hsq hz)) h2.2
  have key : (IsFiniteQuotient.isAction_signTurn hT).coverBundle.IsParallelAt (s ∘ e.symm)
      (e y) := by
    refine isParallelAt_coverBundle _ (InstantonKnot.MetricBundle.IsParallelAt.congr_of_eventuallyEq
      (s := fun _ => signTurn (rootSign (r (e.symm (e y))).1 * rootSign (q (e y)).2.1)
        (rootSign (r (e.symm (e y))).2 * rootSign (q (e y)).2.2) c)
      ⟨InstantonKnot.MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const, PiLp.ext fun i =>
        (InstantonKnot.MetricBundle.deriv_trivial i _ _).trans
          (Manifold.frameDeriv_fun_const T.frame i _ _)⟩ ?_)
    filter_upwards [h1, h3, h4] with z hz h5 h6
    have h7 (a b d : ℤˣ) : a * b * a * d = d * b := by
      rw [mul_right_comm a, Int.units_mul_self, one_mul, mul_comm]
    show signTurn (hq.base z).1 (hq.base z).2 (signTurn (rootSign (q (hq.lift (e.symm z).1)).2.1)
      (rootSign (q (hq.lift (e.symm z).1)).2.2) (signTurn _ _ c)) = _
    rw [h.base_eq hψ (.inr (hreg hz.1)), hval hz.1, signTurn_signTurn, signTurn_signTurn, h7, h7,
      h5, h6]
  refine InstantonKnot.MetricBundle.IsParallelAt.congr_of_eventuallyEq
    (s := (s ∘ e.symm) ∘ e) ⟨(hF.isSmoothAt_comp_iff hye).2 key.1,
      (hF.gradient_comp hye key.1.isDiffAt).trans key.2⟩ ?_
  filter_upwards [e.open_source.mem_nhds hye] with z hz
  exact congrArg s (e.left_inv hz).symm

end IsRootCover

/-- **The bundle of a Hopf map** has a flat connection. -/
theorem IsHopfMap.exists_isFlatBy {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {ψ : M → ℂ × ℂ} (hψ : IsHopfMap I ψ)
    (o : Manifold.Orientation I M) (hn : finrank ℝ E = n) (h0 : 0 < n) :
    ∃ _ : OrbifoldSpace I M, IsHopfSpace I ψ ∧ IsLocallyDouble I M ∧
      (CompactSpace M → CompactSpace (Cover I M) ∧ IsInvolutive I M) ∧
      ∃ (T : MetricFrame I M n) (F : QuaternionBundle T) (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]),
        T.IsOver o ∧ F.IsHopfBy ψ U ∧ F.IsFlatBy ψ U := by
  obtain ⟨N, _, _, _, q, h1, h2, h3, h4⟩ := hψ.exists_isClosedEmbedding
  have h : IsRootCover I ψ q := ⟨h1, h2, h3, h4⟩
  have := h1.isEmbedding.t2Space
  have := h1.sigmaCompactSpace
  borelize N
  let _ := h.mulAction
  have hq := h.isFiniteQuotient hψ
  obtain ⟨o', ho⟩ := h.exists_orientation hψ o
  obtain ⟨T, hT, hTo⟩ := hq.exists_isOver (o' := o') (fun y hy =>
    ⟨h.contMDiff_proj.mdifferentiable (by simp) y, ho y ((h.mem_regular_iff hψ).1 hy)⟩) hn h0
  let _ := h.orbifoldSpace hψ
  refine ⟨h.orbifoldSpace hψ, h.isHopfSpace hψ, h.isLocallyDouble hψ,
    fun _ => ⟨(h.isInvolutive hψ).compactSpace_cover, h.isInvolutive hψ⟩,
    IsFiniteQuotient.metricFrame hT, IsFiniteQuotient.signBundle hT,
    fun x => signTurn (rootSign (q (hq.lift x)).2.1) (rootSign (q (hq.lift x)).2.2), hTo,
    ⟨fun x => signTurn_map_mul _ _, fun x => ⟨univ, fun y : N => (q y).2,
      fun y : N => signTurn (hq.base y).1 (hq.base y).2, mem_univ _, ⟨isOpen_univ,
        h.contMDiff_root.contMDiffOn, fun {y} _ => h.sq_eq y⟩, fun v (y : N) _ => ?_,
          fun (y : N) _ hy => ?_⟩⟩, h.isFlatBy hψ hT⟩
  · have h5 (z : N) : signTurn (hq.base z).1 (hq.base z).2
        (signTurn (hq.base z).1 (hq.base z).2 v) = v := by
      rw [signTurn_signTurn, Int.units_mul_self, Int.units_mul_self, signTurn_one]
      rfl
    refine (IsFiniteQuotient.IsAction.isSmoothAt_coverBundle
      (hU := IsFiniteQuotient.isAction_signTurn hT)).2 ?_
    simp only [h5]
    exact InstantonKnot.MetricBundle.isSmoothAt_trivial.2 contMDiffAt_const
  · refine LinearIsometryEquiv.ext fun v => ?_
    have h5 : y ∈ insert (hq.lift (q y).1) (regular : Set (Cover I M)) := by
      obtain (hy : y = hq.lift x) | hy := hy
      · refine .inl ?_
        rw [hy]
        exact congrArg hq.lift (hq.proj_lift x).symm
      · exact .inr hy
    show signTurn (hq.base y).1 (hq.base y).2 v = _
    rw [h.base_eq hψ h5]
    exact (signTurn_signTurn _ _ _ _ v).symm

/-- **The bundle of a Hopf map.** -/
theorem IsHopfMap.exists_isHopfBy {M : Type} [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [SigmaCompactSpace M] {ψ : M → ℂ × ℂ} (hψ : IsHopfMap I ψ)
    (o : Manifold.Orientation I M) (hn : finrank ℝ E = n) (h0 : 0 < n) :
    ∃ _ : OrbifoldSpace I M, IsHopfSpace I ψ ∧ IsLocallyDouble I M ∧
      (CompactSpace M → IsInvolutive I M) ∧ ∃ (T : MetricFrame I M n) (F : QuaternionBundle T)
        (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]), T.IsOver o ∧ F.IsHopfBy ψ U := by
  obtain ⟨_, h1, h2, h3, T, F, U, hT, hF, -⟩ := hψ.exists_isFlatBy o hn h0
  exact ⟨_, h1, h2, fun h => (h3 h).2, T, F, U, hT, hF⟩

end FurtherProofs.Orbifold
