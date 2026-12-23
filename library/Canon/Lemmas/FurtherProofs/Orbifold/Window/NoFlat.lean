/-
Perturbations by twin traces whose gradient is zero at no flat connection.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.Isolated
import Canon.Lemmas.FurtherProofs.Orbifold.Ends.TermSupport
import Canon.Lemmas.FurtherProofs.Orbifold.Generic.DetectingTerms
import Canon.Lemmas.FurtherProofs.Orbifold.Slice.FlatForms
import Canon.Lemmas.FurtherProofs.Orbifold.Twin.Regular

/-!
# Perturbations which act on all flat connections

The gradient of each perturbation by twin traces vanishes over some open set.  For finitely many
bundles over a closed three-orbifold with irreducible flat connections there is a perturbation whose
gradient vanishes at no flat connection.

## Main results

* `FurtherProofs.Orbifold.TwinBundle.exists_isOpen_forall_toFun_eq_zero`: the open set.
* `FurtherProofs.Orbifold.TwinBundle.exists_forall_toFun_ne_zero`: the perturbation.
-/

open scoped Manifold Quaternion Topology
open Filter MeasureTheory Set TopologicalSpace
open InstantonFloer.Closed (CylinderData OrientedFrame)

noncomputable section

namespace FurtherProofs.Orbifold

section Limits

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {N : Type} [TopologicalSpace N] [OrbifoldSpace I N] [MeasurableSpace N]
  [BorelSpace N] {T : MetricFrame I N 3} {F : QuaternionBundle T} (S : SliceTerm F)

/-- The norm of the gradient of a slice term at a gauge transform. -/
private theorem norm_toFun_gaugeTransform {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {u : N → ℍ[ℝ]}
    (hA : F.IsConnection A) (hu : u ∈ F.gaugeGroup) (x : N) :
    ‖S.toFun (F.gaugeTransform u A) x‖ = ‖S.toFun A x‖ := by
  have hu1 : ‖u x‖ = 1 := hu.2 x
  rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  simp only [S.toFun_gaugeTransform hA hu, norm_mul, norm_inv, hu1, inv_one, one_mul, mul_one]

/-- Slice terms at the limit of connections up to gauge transformations. -/
private theorem toFun_eq_zero_of_tendsto {l : Filter ℕ} [l.NeBot]
    {B : ℕ → N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} {A : N → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
    (hB : ∀ n, F.IsConnection (B n)) (hA : F.IsConnection A) (h : ∀ ε > 0, ∀ᶠ n in l,
      ∃ g ∈ F.gaugeGroup, ∀ x, ‖F.gaugeTransform g (B n) x - A x‖ ≤ ε) {x : N}
    (hx : Tendsto (fun n => ‖S.toFun (B n) x‖) l (𝓝 0)) : S.toFun A x = 0 := by
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun ε hε => ?_)
  have hK : 0 < 1 + (S.bound : ℝ) := by positivity
  obtain ⟨n, ⟨g, hg, hgB⟩, hn⟩ := ((h _ (div_pos hε hK)).and
    (hx.eventually_le_const (div_pos hε hK))).exists
  have h1 := S.norm_toFun_sub_le ((hB n).gaugeTransform hg) hA (div_pos hε hK).le hgB x
  have h2 := norm_toFun_gaugeTransform S (hB n) hg x
  have h3 := norm_sub_norm_le (S.toFun A x) (S.toFun (F.gaugeTransform g (B n)) x)
  rw [norm_sub_rev] at h3
  have h4 : ε / (1 + S.bound) + S.bound * (ε / (1 + S.bound)) = ε := by field_simp
  linarith

variable {S} [T2Space N] [CompactSpace N] [ConnectedSpace N]

/-- **Small multiples of a second gradient.** -/
private theorem exists_forall_toFun_add_ne_zero {P : SliceTerm F} {O : Set N}
    (hO : ∀ a, F.IsConnection a → ∀ x ∈ O, S.toFun a x = 0)
    (h : ∀ a, (0 : SliceTerm F).IsCritical a → S.toFun a = 0 → ∃ x ∈ O, P.toFun a x ≠ 0) :
    ∃ r > (0 : ℝ), ∀ δ, 0 < δ → δ ≤ r → ∀ a, (0 : SliceTerm F).IsCritical a →
      S.toFun a + δ • P.toFun a ≠ 0 := by
  by_contra! hcon
  choose δ hδ hδr a ha h0 using fun n : ℕ => hcon (1 / ((n : ℝ) + 1)) Nat.one_div_pos_of_nat
  obtain ⟨b, hb, hlim⟩ := (0 : SliceTerm F).exists_isCritical (l := hyperfilter ℕ)
    (fun n => (ha n).1) fun ε hε => .of_forall fun n x => by
      rw [((0 : SliceTerm F).isCritical_iff.1 (ha n)).2, norm_zero]
      exact hε.le
  have h1 (n : ℕ) (x : N) : S.toFun (a n) x = -(δ n • P.toFun (a n) x) :=
    eq_neg_of_add_eq_zero_left (congrFun (h0 n) x)
  have h2 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1) * P.bound) (hyperfilter ℕ) (𝓝 0) := by
    simpa using ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const
      (P.bound : ℝ)).mono_left Nat.hyperfilter_le_atTop
  obtain ⟨x, hx, hPx⟩ := h b hb <| funext fun x => toFun_eq_zero_of_tendsto S (fun n => (ha n).1)
    hb.1 hlim (squeeze_zero (fun _ => norm_nonneg _) (fun n => by
      rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (hδ n).le]
      exact mul_le_mul (hδr n) (enorm_le_coe.1 (P.enorm_le x (ha n).1)) (norm_nonneg _)
        Nat.one_div_pos_of_nat.le) h2)
  refine hPx (toFun_eq_zero_of_tendsto P (fun n => (ha n).1) hb.1 hlim
    (tendsto_const_nhds.congr fun n => ?_))
  have h3 := (h1 n x).symm.trans (hO _ (ha n).1 x hx)
  rw [neg_eq_zero, smul_eq_zero, or_iff_right (hδ n).ne'] at h3
  rw [h3, norm_zero]

end Limits

namespace TwinBundle

open RegularPart

variable {X : Type} [TopologicalSpace X] [OrbifoldSpace (𝓡 3) X] [MeasurableSpace X]
  [BorelSpace X] [CompactSpace X] [T2Space X] {T : MetricFrame (𝓡 3) X 3}
  {U : Opens (RegularPart (𝓡 3) X)} {o : Manifold.Orientation (𝓡 3) U} {e : OrientedFrame o}
  {R : Set X}

omit [MeasurableSpace X] [BorelSpace X] [CompactSpace X] in
/-- The solid tori of a cylinder function are closed. -/
private theorem isClosed_tori (D : CylinderData U) :
    IsClosed {x : X | ∃ j t y, ‖y‖ ≤ 1 ∧ (D.q j t y).1.1 = x} := by
  have h1 : {x : X | ∃ j t y, ‖y‖ ≤ 1 ∧ (D.q j t y).1.1 = x} = ⋃ j, (fun p : ℝ × _ =>
      (D.q j p.1 p.2).1.1) '' Icc 0 (2 * Real.pi) ×ˢ Metric.closedBall 0 1 := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    refine exists_congr fun j => ⟨?_, ?_⟩
    · rintro ⟨t, y, hy, rfl⟩
      obtain ⟨s, hs, h⟩ := (D.periodic_q j y).exists_mem_Ico₀ Real.two_pi_pos t
      exact ⟨(s, y), ⟨Ico_subset_Icc_self hs, mem_closedBall_zero_iff.2 hy⟩,
        congrArg (fun x : U => x.1.1) h.symm⟩
    · rintro ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩
      exact ⟨t, y, mem_closedBall_zero_iff.1 hy, rfl⟩
  rw [h1]
  exact isClosed_iUnion_of_finite fun j => ((isCompact_Icc.prod (isCompact_closedBall 0 1)).image
    (isOpenEmbedding_val.continuous.comp (continuous_subtype_val.comp
      (D.contMDiff_q j).continuous))).isClosed

omit [CompactSpace X] in
/-- A slice term for a cylinder function of twin traces which only sees the solid tori. -/
private theorem exists_dependsOn (Y : TwinBundle T e R) (D : TwinData {y : U | y.1.1 ∈ R}) :
    ∃ Q : SliceTerm Y.bundle, DependsOn Q.majorant.toFun
      {x | ∃ j t y, ‖y‖ ≤ 1 ∧ (D.tori.q j t y).1.1 = x} ∧ ∀ a, Y.bundle.IsConnection a →
        Q.function a = D.eval e Y.sign (Y.trivialization.connection a) := by
  obtain ⟨Q, hQ, h⟩ := Y.trivialization.exists_sliceTerm
    (D.cylinder fun k => Y.sign fun τ => D.tori.q (D.pair (k, 1)) τ 0)
  exact ⟨Q, hQ.2, h⟩

/-- **The gradient vanishes over an open set**, the same for all bundles, if `U` is not the whole
orbifold. -/
theorem exists_isOpen_forall_toFun_eq_zero {x : X} (hx : ∀ y : U, y.1.1 ≠ x)
    (π : List (ℝ × TwinData {y : U | y.1.1 ∈ R})) : ∃ O : Set X, IsOpen O ∧ O.Nonempty ∧
      ∀ (Y : TwinBundle T e R) (S : SliceTerm Y.bundle), Y.IsTerm π S →
        ∀ a, Y.bundle.IsConnection a → ∀ y ∈ O, S.toFun a y = 0 := by
  obtain ⟨n, t, rfl⟩ : ∃ n, ∃ t : Fin n → ℝ × TwinData {y : U | y.1.1 ∈ R}, List.ofFn t = π :=
    ⟨_, _, List.ofFn_get π⟩
  refine ⟨⋂ i, {x | ∃ j s y, ‖y‖ ≤ 1 ∧ ((t i).2.tori.q j s y).1.1 = x}ᶜ,
    isOpen_iInter_of_finite fun i => (isClosed_tori _).isOpen_compl,
      ⟨x, mem_iInter.2 fun i ⟨_, _, _, _, h⟩ => hx _ h⟩, fun Y S hS a ha y hy => ?_⟩
  choose Q hQ hQ' using fun i => exists_dependsOn Y (t i).2
  rw [SliceTerm.toFun_eq_add_sum (S := 0) (R := Q) (c := fun i => (t i).1) (fun b hb => ?_) ha]
  · refine (zero_add _).trans ?_
    rw [Finset.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by
      rw [Pi.smul_apply, (Q i).toFun_eq_zero_of_notMem (isClosed_tori _) (hQ i) ha
        (mem_iInter.1 hy i), smul_zero]
  · rw [hS.function_eq hb, SliceTerm.zero_function, zero_add, eval, List.map_ofFn, List.sum_ofFn]
    exact Finset.sum_congr rfl fun i _ => congrArg ((t i).1 * ·) (hQ' i b hb).symm

/-- **Twin traces see flat connections** over each open set. -/
private theorem exists_toFun_ne_zero [ConnectedSpace X] (hU : IsFull U) (hR : IsOpen R)
    (hR' : IsPreconnected R) (hR0 : R.Nonempty) {Y : TwinBundle T e R}
    {Q : TwinData {y : U | y.1.1 ∈ R} → SliceTerm Y.bundle} (hQ : ∀ D, Y.IsTerm [(1, D)] (Q D))
    {O : Set X} (hO : IsOpen O) (hO' : O.Nonempty) (hO1 : O ≠ univ)
    {a : X → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]} (ha : (0 : SliceTerm Y.bundle).IsCritical a)
    (hi : Y.bundle.IsIrreducibleOver R a) : ∃ D, ∃ y ∈ O, (Q D).toFun a y ≠ 0 := by
  obtain ⟨b, hb, hd, hb0, hbO⟩ := QuaternionBundle.exists_covDivergence_eq_zero_of_isOpen ha.1
    (funext fun x => PiLp.ext fun i => (add_zero _).symm.trans (ha.2 i x)) hO hO' hO1
  obtain ⟨D, hD⟩ := Y.trivialization.exists_deriv_eval_ne_zero hU hR hR' hR0 Y.isSign ha.1 hi hb hd
    hb0
  refine ⟨D, ?_⟩
  by_contra! h
  have h1 := (Q D).hasDerivAt_function 0 (ha.1.line hb)
  have h2 (x : X) : _root_.deriv (fun s : ℝ => (a + s • b) x) 0 = b x :=
    (((hasDerivAt_id (0 : ℝ)).smul_const (b x)).const_add (a x)).deriv.trans (one_smul ℝ _)
  simp only [h2, zero_smul, add_zero] at h1
  refine hD (Eq.trans (congrArg (deriv · 0) (funext fun s => ?_)) (h1.deriv.trans
    (integral_eq_zero_of_ae (.of_forall fun x => ?_))))
  · rw [(hQ D).function_eq ((ha.1.line hb).isConnection s)]
    simp [eval]
  · by_cases hx : x ∈ O
    · simp [h x hx]
    · simp [hbO x hx]

/-- **Perturbations which act on all flat connections** of finitely many bundles. -/
theorem exists_forall_toFun_ne_zero [ConnectedSpace X] (hU : IsFull U) {x : X}
    (hx : ∀ y : U, y.1.1 ≠ x) (hR : IsOpen R) (hR' : IsPreconnected R) (hR0 : R.Nonempty)
    {ι : Type*} [Finite ι] {Y : ι → TwinBundle T e R}
    (hirr : ∀ i a, (0 : SliceTerm (Y i).bundle).IsCritical a →
      (Y i).bundle.IsIrreducibleOver R a) :
    ∃ π : List (ℝ × TwinData {y : U | y.1.1 ∈ R}), ∀ i (S : SliceTerm (Y i).bundle),
      (Y i).IsTerm π S → ∀ a, (0 : SliceTerm (Y i).bundle).IsCritical a → S.toFun a ≠ 0 := by
  obtain ⟨π, -, h1⟩ := exists_isRegular hU hR hR' hR0 hirr one_pos 0
  obtain ⟨O', hO', hO0', h2⟩ := exists_isOpen_forall_toFun_eq_zero (T := T) (e := e) hx π
  choose S hS using fun i => (Y i).exists_isTerm π
  choose Q hQ using fun i (D : TwinData {y : U | y.1.1 ∈ R}) => (Y i).exists_isTerm [(1, D)]
  set O := O' \ {x}
  have hO : IsOpen O := hO'.sdiff isClosed_singleton
  have hO0 : O.Nonempty := by
    obtain ⟨_, hy, y, rfl⟩ := hU.dense.inter_open_nonempty O' hO' hO0'
    exact ⟨_, hy, hx y⟩
  have hO1 : O ≠ univ := (ne_univ_iff_exists_notMem O).2 ⟨x, fun h => h.2 rfl⟩
  -- the flat connections at which the gradient is zero
  have hfin (i : ι) : Finite (S i).CriticalClass :=
    (S i).finite_criticalClass (h1 i (S i) (hS i)).1
  let κ := {q : Σ i, (S i).CriticalClass // (0 : SliceTerm (Y q.1).bundle).IsCritical q.2.out.1}
  obtain ⟨n, ⟨f⟩⟩ := Finite.exists_equiv_fin κ
  choose D y hy hD using fun q : κ =>
    exists_toFun_ne_zero hU hR hR' hR0 (hQ q.1.1) hO hO0 hO1 q.2 (hirr _ _ q.2)
  -- a combination whose gradient is not zero there
  obtain ⟨c, hc⟩ := Submodule.exists_forall_notMem_of_forall_ne_top (fun q : κ => LinearMap.ker
    (Fintype.linearCombination ℝ fun j => (Q q.1.1 (D (f.symm j))).toFun q.1.2.out.1 (y q)))
    fun q h => hD q (by simpa using h.ge (Submodule.mem_top (x := Pi.single (f q) (1 : ℝ))))
  let P (i : ι) := SliceTerm.combination (fun j => Q i (D (f.symm j))) c
  choose r hr hri using fun i => exists_forall_toFun_add_ne_zero (S := S i) (P := P i) (O := O)
    (fun a ha x hx => h2 (Y i) (S i) (hS i) a ha x hx.1) fun a ha h0 => by
      have hcr : (S i).IsCritical a := ⟨ha.1, fun j x => by rw [h0]; exact ha.2 j x⟩
      obtain ⟨u, hu, hua⟩ := (Quotient.mk_out (s := (S i).criticalSetoid) ⟨a, hcr⟩).symm
      let q : κ := ⟨⟨i, ⟦⟨a, hcr⟩⟧⟩, hua ▸ ha.gaugeTransform hu⟩
      refine ⟨y q, hy q, fun h => hc q ?_⟩
      have h3 := norm_toFun_gaugeTransform (P i) ha.1 hu (y q)
      rw [h, norm_zero, norm_eq_zero, hua, SliceTerm.combination_toFun, Finset.sum_apply] at h3
      exact h3
  have hle (i : ι) : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ≤ r i :=
    mem_of_superset (Ioc_mem_nhdsGT (hr i)) fun _ h => h.2
  obtain ⟨δ, hδr, hδ⟩ := ((eventually_all.2 hle).and self_mem_nhdsWithin).exists
  refine ⟨π ++ List.ofFn fun j => ((δ • c) j, D (f.symm j)), fun i S' hS' a ha h =>
    hri i δ hδ (hδr i) a ha ?_⟩
  have h3 := hS'.toFun_eq ((hS i).add_combination (fun j => hQ i (D (f.symm j))) (δ • c)) ha.1
  rw [h, SliceTerm.add_toFun, SliceTerm.combination_toFun] at h3
  rw [h3, SliceTerm.combination_toFun, Finset.smul_sum]
  simp only [smul_smul, Pi.smul_apply, smul_eq_mul]

end TwinBundle

end FurtherProofs.Orbifold
