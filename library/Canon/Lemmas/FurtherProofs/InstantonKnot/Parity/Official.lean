/-
The gradings of the generators of the instanton complex.
-/
import Canon.Lemmas.InstantonFloer.Admissible.DegreePart
import Canon.Lemmas.Supplements.InstantonWeb.GoodOver
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Euler
import Canon.Lemmas.FurtherProofs.AdmissibleFloer.Parity
import Canon.Lemmas.FurtherProofs.InstantonKnot.Good.Official.RegularFlowLines
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.CarriedIndex
import Canon.Lemmas.FurtherProofs.InstantonKnot.Official.Regular
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Degree

/-!
# Gradings of the generators

The linearised equation along a path of connections between generators of the instanton complex has
an index.  The generators have degrees modulo eight whose differences are these indices.  So there
are gradings modulo two, and the homology is the sum of its even and its odd part.

## Main results

* `InstantonFloer.Admissible.OrientationData.exists_isDegree`: degrees modulo eight.
* `InstantonFloer.Admissible.OrientationData.exists_isParity`: gradings modulo two.
* `InstantonFloer.Admissible.OrientationData.isCompl_parityPart`: the even and the odd part.
* `InstantonFloer.Admissible.OrientationData.finrank_parityPart_add`: the Euler characteristic.
-/

open scoped Manifold ContDiff Quaternion NNReal
open Set Manifold Module InstantonWeb GaugeAnalysis GaugeAnalysis.Marking GaugeAnalysis.BifoldConnection
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.InstantonKnot.Official

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M]

section Path

variable {A : BifoldAtlas 3 I M (∅ : Set M)} {P : BifoldBundle A} (g : BifoldMetric A)
  (ho : A.IsOriented) (hA : ∀ i, Convex ℝ (A.domain i)) {B α β : FrameOneForm A}
  (hB : P.IsConnection B) {C : ℝ → FrameOneForm A}

omit [I.Boundaryless] [T2Space M] in
include hB in
/-- A path of connections tends exponentially to its ends. -/
private theorem exists_norm_sub_le (hC : ∀ t, P.IsConnection (C t)) (hα : P.IsConnection α)
    {s : Set ℝ} (hs : IsExpSmall s fun t => ((0 : FrameZeroForm A), C t - α)) : ∃ K : ℝ, ∃ δ > 0,
      ∀ t ∈ s, ∀ y, ‖pathForm (fun t => toForm (I := I) g ho hA (C t - B)) (t, y) -
        liftForm (toForm (I := I) g ho hA (α - B) y)‖ ≤ K * Real.exp (-δ * |t|) := by
  obtain ⟨δ, hδ, hs⟩ := hs
  obtain ⟨K, hK⟩ := exists_norm_toForm_le_mul (I := I) g ho hA hB (b := fun t : s => C t - α)
    (fun t => isOneForm_sub (hC t) hα) (fun t => (Real.exp_pos (-δ * |(t : ℝ)|)).le)
    fun i K hK hKi => (hs i K hK hKi 0).imp fun c hc t x hx μ => by
      simpa only [norm_iteratedFDeriv_zero] using (hc t t.2 x hx).2 μ
  refine ⟨K, δ, hδ, fun t ht y => ?_⟩
  have h1 := toForm_add (I := I) g ho hA (C t - α) (α - B)
  rw [sub_add_sub_cancel] at h1
  have h2 (a b : PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) : ‖liftForm a - liftForm b‖ = ‖a - b‖ := by
    simp [liftForm, PiLp.norm_eq_of_L2, Fin.sum_univ_succ]
  exact (h2 _ _).trans_le ((congrArg norm (sub_eq_of_eq_add (congrFun h1 y))).trans_le
    (hK ⟨t, ht⟩ y))

end Path

variable {w : Set M} (a : FloerData I (∅ : Set M) univ w) (hA : ∀ i, Convex ℝ (a.atlas.domain i))

/-- The index along paths between critical connections of one marked bundle. -/
private theorem exists_hasIndex_of_isIndexDegree (c : MarkedConnection a.atlas univ w) :
    letI := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    ∀ {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c.isConnection)}
      {δ : S.CriticalClass → ZMod 8}, S.IsRegular →
      IsTermOf a.metric a.isOriented hA a.perturbation c.spin c.isConnection S →
      SliceDatum.IsIndexDegree ⟨M, _, _, S⟩ δ → ∀ (X Y : {b // S.IsCritical b}) (α β) C,
        toForm (I := I) a.metric a.isOriented hA (α - c.form) = X.1 →
        toForm (I := I) a.metric a.isOriented hA (β - c.form) = Y.1 →
        c.bundle.IsConnection α → c.bundle.IsConnection β → IsPathBetween c.bundle α β C →
        ∃ n, HasIndex a.metric a.perturbation c.spin C n ∧ (n : ZMod 8) = δ ⟦X⟧ - δ ⟦Y⟧ := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  intro S δ hS hS' hδ
  rintro ⟨X, hX⟩ ⟨Y, hY⟩ α β C rfl rfl hα hβ h
  have h1 {γ : FrameOneForm a.atlas} (hγ : c.bundle.IsConnection γ)
      (hS : S.IsCritical (toForm (I := I) a.metric a.isOriented hA (γ - c.form))) :
      IsNondegenerate a.metric a.perturbation c.spin γ :=
    (Supplements.isGoodOver a.isGood ⟨c.bundle, γ, hγ, c.spin, c.isMarking⟩
      ((isCritical_toForm_iff a.metric a.isOriented hA c.isConnection hS' hγ).1 hS)).1
  have hp := (isConnectionPath_toForm (I := I) a.metric a.isOriented hA c.isConnection
    h.isConnection h.contDiffOn).isConnection_pathForm
  obtain ⟨b, hb⟩ := h.exists_orderSize_le a.metric a.isOriented hA c.isConnection hα hβ 0
  have hb : ∃ K, ∀ p, ‖pathForm (fun t => toForm (I := I) a.metric a.isOriented hA
      (C t - c.form)) p‖ ≤ K :=
    ⟨b, fun p => (norm_pathForm _ _).trans_le (enorm_le_coe.1 (hb p))⟩
  obtain ⟨K, hK⟩ := (SliceDatum.cylinder ⟨M, _, _, S⟩).isEndSystem.exists_isSobolevPiece_univ
  have hK := (quaternionBundle (I := I) a.metric a.isOriented hA
    c.isConnection).cylinder.imaginaryForms.isEmbedded hK
  obtain ⟨h2, h3⟩ := hδ.index_eq hS (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩) hp hb hK
    (exists_norm_sub_le a.metric a.isOriented hA c.isConnection h.isConnection hα h.left)
    (exists_norm_sub_le a.metric a.isOriented hA c.isConnection h.isConnection hβ h.right)
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H M
  exact ⟨_, hasIndex_of_realises (h.realises a.metric a.isOriented hA c.isConnection hS' hα hβ
    (h1 hα hX) (h1 hβ hY) hp hb hK (fun _ => rfl) fun _ => rfl) h2, h3⟩

/-- The function `δ` is a degree modulo eight: a path of connections between generators has an
index, the difference of the degrees of its ends. -/
def IsDegree (δ : a.CriticalClass → ZMod 8) : Prop :=
  ∀ (c : a.CriticalPoint) (β : FrameOneForm a.atlas)
    (hβ : β ∈ criticalForms a.metric a.perturbation c.1.spin) (C : ℝ → FrameOneForm a.atlas),
    IsPathBetween c.1.bundle c.1.form β C → ∃ n, HasIndex a.metric a.perturbation c.1.spin C n ∧
      (n : ZMod 8) = δ (Quot.mk _ c) -
        δ (Quot.mk _ ⟨⟨c.1.bundle, β, hβ.1, c.1.spin, c.1.isMarking⟩, hβ⟩)

/-- **The degrees of the critical connections** on one bundle are degrees of the generators. -/
theorem isDegree_of_isIndexDegree {θ : M → ℂ}
    (hw : InstantonFloer.Admissible.IsTransverseCurve I θ w)
    (c₀ : MarkedConnection a.atlas univ w) :
    letI := borel M
    haveI : BorelSpace M := ⟨rfl⟩
    ∀ {S : SliceTerm (quaternionBundle (I := I) a.metric a.isOriented hA c₀.isConnection)}
      {δ : S.CriticalClass → ZMod 8}, S.IsRegular →
      ∀ hS' : IsTermOf a.metric a.isOriented hA a.perturbation c₀.spin c₀.isConnection S,
        SliceDatum.IsIndexDegree ⟨M, _, _, S⟩ δ →
          IsDegree a fun x => δ ((classEquiv a hA hw c₀ hS').symm x) := by
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  intro S δ hS hS' hδ c β hβ C h
  obtain ⟨τ, hτ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hw c.1.isMarking c₀.isMarking
  obtain ⟨hx, hx'⟩ := exists_classEquiv_carriedForm a hA hw hS' c hτ hL
  obtain ⟨hy, hy'⟩ := exists_classEquiv_carriedForm a hA hw hS'
    ⟨⟨c.1.bundle, β, hβ.1, c.1.spin, c.1.isMarking⟩, hβ⟩ hτ hL
  have h1 := h.carriedForm c.1.isConnection hβ.1 hτ
  obtain ⟨n, hn, hn'⟩ := exists_hasIndex_of_isIndexDegree a hA c₀ hS hS' hδ ⟨_, hx⟩ ⟨_, hy⟩ _ _ _
    rfl rfl (isConnection_carriedForm hτ c.1.isConnection) (isConnection_carriedForm hτ hβ.1) h1
  refine ⟨n, hasIndex_of_carries (FarTopology.Excision.FrameHolonomy.isBundleIso_star hτ)
    (isCompatible_symm hτ hL) h1.isConnection h.isConnection
      (fun t => carries_symm hτ.1 hτ.2.1 (carries_carriedForm hτ)) hn, hn'.trans ?_⟩
  exact congrArg₂ (fun s t => δ s - δ t) ((Equiv.eq_symm_apply _).2 hx')
    ((Equiv.eq_symm_apply _).2 hy')

include hA in
/-- **Degrees modulo eight** exist. -/
theorem exists_degree {θ : M → ℂ} (hw : InstantonFloer.Admissible.IsTransverseCurve I θ w) :
    ∃ δ, IsDegree a δ := by
  rcases isEmpty_or_nonempty a.CriticalPoint with h0 | ⟨⟨c₀⟩⟩
  · exact ⟨fun _ => 0, fun c => h0.elim c⟩
  let _ := borel M
  have : BorelSpace M := ⟨rfl⟩
  obtain ⟨S, -, hS, hS'⟩ := exists_isRegular a hA c₀.1
  obtain ⟨δ, hδ⟩ := SliceDatum.exists_isIndexDegree ⟨M, _, _, S⟩ finrank_euclideanSpace_fin hS
  exact ⟨_, isDegree_of_isIndexDegree a hA hw c₀.1 hS hS' hδ⟩

end FurtherProofs.InstantonKnot.Official

namespace InstantonFloer.Admissible

/-- An operator whose matrix changes the parity by `q` carries chains of one parity to such. -/
theorem operatorOfMatrix_mem_supported {α : Type*} {ε : α → ZMod 2} {n : α → α → ℂ} {p q : ZMod 2}
    (hn : ∀ x y, n x y ≠ 0 → ε y = ε x + q) {v : α →₀ ℂ}
    (hv : v ∈ Finsupp.supported ℂ ℂ {x | ε x = p}) :
    operatorOfMatrix n v ∈ Finsupp.supported ℂ ℂ {x | ε x = p + q} := by
  refine Submodule.sum_mem _ fun x hx => Submodule.smul_mem _ _ (finsum_induction (· ∈ _)
    (zero_mem _) (fun _ _ => add_mem) fun y => ?_)
  by_cases h : n x y = 0
  · rw [h, Finsupp.single_zero]
    exact zero_mem _
  · exact Finsupp.single_mem_supported _ _ ((hn x y h).trans (congrArg (· + q) (hv hx)))

namespace OrientationData

open FurtherProofs.InstantonKnot.Official FurtherProofs.AdmissibleFloer

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  [I.Boundaryless] {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] {o : Manifold.Orientation I M} {w : Set M}
  {a : InstantonFloer.Admissible.FloerData o w} (d : OrientationData a)
  {δ : a.CriticalClass → ZMod 8}

section Degree

omit [I.Boundaryless] [CompactSpace M]

variable (hδ : IsDegree a.toWebData δ) {x y : a.CriticalClass}
include hδ

/-- The index along a path of connections is the difference of the degrees. -/
theorem exists_hasIndex {τ : FrameZeroForm a.atlas} {β : FrameOneForm a.atlas}
    {C : ℝ → FrameOneForm a.atlas} (h : d.IsEnd x y τ β)
    (hC : IsPathBetween (d.rep x).bundle (d.rep x).form β C) :
    (∃ n, HasIndex a.metric a.perturbation (d.rep x).spin C n) ∧
      ∀ n, HasIndex a.metric a.perturbation (d.rep x).spin C n → (n : ZMod 8) = δ x - δ y := by
  have hτ : (d.rep y).IsIso ⟨(d.rep x).bundle, β, h.1, (d.rep x).spin, (d.rep x).isMarking⟩ τ := h.2
  have h1 := mem_criticalSet_of_isIso a.metric a.perturbation hτ (d.representative y).1.2
  obtain ⟨n, hn, hn'⟩ := hδ (d.representative x).1 β h1 C hC
  refine ⟨⟨n, hn⟩, fun k hk => ?_⟩
  rw [hasIndex_unique_of_isConnection _ _ _ hC.isConnection hk hn]
  exact hn'.trans (congrArg₂ (fun s t => δ s - δ t) (d.representative x).2
    ((Quot.sound ⟨τ, hτ⟩).symm.trans (d.representative y).2))

/-- **The degrees of the limits of a trajectory.** -/
theorem eq_sub_of_isDegree {k : ℤ} (h : (d.trajectories x y k).Nonempty) : δ y = δ x - k := by
  obtain ⟨C, τ, β, h, hC, hk⟩ := h
  rw [(d.exists_hasIndex hδ h (isPathBetween_of_isFlowLine hC)).2 k hk, sub_sub_cancel]

/-- The degrees modulo two. -/
theorem castHom_sub_eq {p : ZMod 2} (h : d.HasParityDifference x y p) :
    ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (δ y - δ x) = p := by
  obtain ⟨C, τ, k, hC, hs, hc, h, hk, hp⟩ := h
  rw [← neg_sub, ← (d.exists_hasIndex hδ h (isPathBetween_of_isConstantAtEnds hC hs hc)).2 k hk,
    map_neg, map_intCast, hp, CharTwo.neg_eq]

end Degree

variable {θ : M → ℂ} (hw : IsTransverseCurve I θ w)
include hw

/-- **The generators have degrees modulo eight.** -/
theorem exists_isDegree : ∃ δ, IsDegree a.toWebData δ :=
  exists_degree a.toWebData (fun i => (a.isPositive i).1) hw

/-- The degrees of the limits of a trajectory. -/
theorem exists_degree_eq_sub : ∃ δ : a.CriticalClass → ZMod 8, ∀ x y k,
    (d.trajectories x y k).Nonempty → δ y = δ x - k :=
  let ⟨δ, hδ⟩ := exists_isDegree hw
  ⟨δ, fun _ _ _ => d.eq_sub_of_isDegree hδ⟩

/-- All generators have a difference of degrees modulo two. -/
theorem exists_hasParityDifference (x y : a.CriticalClass) : ∃ p, d.HasParityDifference x y p := by
  obtain ⟨δ, hδ⟩ := exists_isDegree hw
  obtain ⟨τ, hτ, hL⟩ := exists_isBundleIso_of_isTransverseCurve hw (d.rep y).isMarking
    (d.rep x).isMarking
  have hβ := isConnection_carriedForm hτ (d.rep y).isConnection
  obtain ⟨C, hC, hs, hc⟩ := exists_isConstantAtEnds (d.rep x).isConnection hβ
  have h1 : C 1 = carriedForm τ (d.rep y).form := hc.2 1 le_rfl
  have h2 : d.IsEnd x y τ (C 1) :=
    ⟨hC 1, hτ, (congrArg (Carries τ (d.rep y).form) h1).mpr (carries_carriedForm hτ), hL⟩
  obtain ⟨n, hn⟩ := (d.exists_hasIndex hδ h2 (isPathBetween_of_isConstantAtEnds hC hs (h1 ▸ hc))).1
  exact ⟨n, C, τ, n, hC, hs, h1 ▸ hc, h2, hn, rfl⟩

/-- **Gradings modulo two exist.** -/
theorem exists_isParity : ∃ ε, d.IsParity ε := by
  obtain ⟨δ, hδ⟩ := exists_isDegree hw
  exact ⟨fun x => ZMod.castHom (by norm_num) (ZMod 2) (δ x), fun x y p h => by
    rw [← d.castHom_sub_eq hδ h, map_sub]⟩

variable {d} {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε)
include hε

/-- The grading modulo two is the reduction of the degrees, up to a shift. -/
theorem IsParity.sub_eq (hδ : IsDegree a.toWebData δ) (x y : a.CriticalClass) :
    ε y - ε x = ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (δ y - δ x) := by
  obtain ⟨p, hp⟩ := d.exists_hasParityDifference hw x y
  rw [hε x y p hp, d.castHom_sub_eq hδ hp]

/-- The index of a trajectory is the difference of the degrees of its limits. -/
theorem IsParity.eq_add {x y : a.CriticalClass} {k : ℤ} (h : (d.trajectories x y k).Nonempty) :
    ε y = ε x + k := by
  obtain ⟨δ, hδ⟩ := exists_isDegree hw
  rw [← sub_eq_iff_eq_add', IsParity.sub_eq hw hε hδ, d.eq_sub_of_isDegree hδ h,
    sub_sub_cancel_left, map_neg, map_intCast, CharTwo.neg_eq]

/-- The differential changes the parity. -/
theorem differential_mem_supported (p : ZMod 2) : ∀ v ∈ Finsupp.supported ℂ ℂ {x | ε x = p},
    d.differential ℂ v ∈ Finsupp.supported ℂ ℂ {x | ε x = p + 1} := fun v hv =>
  operatorOfMatrix_mem_supported (fun x y h => by
    have h2 := IsParity.eq_add hw hε (x := x) (y := y) (k := 1)
      (nonempty_iff_ne_empty.2 fun h1 => h (by simp [count, signedCount, Closed.signedSum, h1]))
    rwa [Int.cast_one] at h2) hv

/-- **The homology is the sum of its even and its odd part.** -/
theorem isCompl_parityPart : IsCompl (d.degreePart ε 0) (d.degreePart ε 1) :=
  isCompl_classesIn (isCompl_supported ε) (differential_mem_supported hw hε 0)
    (differential_mem_supported hw hε 1)

/-- **The Euler characteristic** counts the generators. -/
theorem finrank_parityPart_add [Finite a.CriticalClass]
    (hD : ∀ v, d.differential ℂ (d.differential ℂ v) = 0) :
    finrank ℂ ↥(d.degreePart ε 0) + Nat.card {x // ε x = 1} =
      finrank ℂ ↥(d.degreePart ε 1) + Nat.card {x // ε x = 0} := by
  have h (p : ZMod 2) :
      finrank ℂ ↥(Finsupp.supported ℂ ℂ {x | ε x = p}) = Nat.card {x // ε x = p} := by
    have : Fintype ↑{x | ε x = p} := .ofFinite _
    rw [(Finsupp.supportedEquivFinsupp {x | ε x = p}).finrank_eq, finrank_finsupp_self,
      ← Nat.card_eq_fintype_card]
    rfl
  rw [← h 0, ← h 1]
  exact finrank_classesIn_add (isCompl_supported ε) (differential_mem_supported hw hε 0)
    (differential_mem_supported hw hε 1) hD

end OrientationData

end InstantonFloer.Admissible
