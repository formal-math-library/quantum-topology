/-
Operators which commute with functions of the time.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Edge
import Canon.Lemmas.FurtherProofs.InstantonKnot.LongNeck.Exhausting
import Canon.Lemmas.FurtherProofs.Orbifold.LongNeck.Halves
import Canon.Lemmas.FurtherProofs.InstantonKnot.Signs.StrongLimit

/-!
# Operators which commute with functions of the time

On an end of an orbifold a differential operator of first order commutes with functions of the time
up to their gradients, also if it has a part of order zero which depends on the slices only.  So it
almost commutes with the cut-offs in a long neck.

## Main definition

* `FurtherProofs.Orbifold.CommutesWithTime s D C`: the operator `D` commutes with functions
  of the time `s`.

## Main results

* `FurtherProofs.Orbifold.CommutesWithTime.eventually_isCuttable`: it almost commutes with
  the cut-offs in long necks.
-/

open scoped Manifold ContDiff Topology ENNReal RealInnerProductSpace
open MeasureTheory Set Filter Manifold
open FurtherProofs.InstantonKnot (exists_eq_sum_smulRight tailLp coeFn_tailLp edge neckSlope
  tendsto_tailLp edge_eq_one)
open FurtherProofs.PropertyP (neckLeft neckLeft_eq_one)

noncomputable section

namespace FurtherProofs.Orbifold

open MetricFrame

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {L : Type*} [TopologicalSpace L] [OrbifoldSpace I' L]
  [I'.Boundaryless] [MeasurableSpace L] [BorelSpace L] {n : ℕ} {T' : MetricFrame I' L n} {s : L → ℝ}
  {C ε : ℝ} {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {F' : MetricBundle T' V} {Λ' Φ' : Type*}
  [NormedAddCommGroup Λ'] [NormedSpace ℝ Λ'] [NormedAddCommGroup Φ'] [NormedSpace ℝ Φ']

omit [I'.Boundaryless] in
/-- An operator with values in a space of finite dimension does not see sections which live far
out. -/
theorem eventually_norm_le_of_mem [FiniteDimensional ℝ Φ'] (hs : Measurable s)
    (K : F'.jets →L[ℝ] Φ') (hε : 0 < ε) :
    ∀ᶠ a in atTop, ∀ J ∈ F'.supportedJets {x | s x < a}ᶜ, ‖K J‖ ≤ ε * ‖J‖ := by
  obtain ⟨m, φ, v, hK⟩ := exists_eq_sum_smulRight
    (PropertyP.mem_finiteRank_of_finiteDimensional K (.inr inferInstance))
  let J₀ (i : Fin m) : F'.jets := (InnerProductSpace.toDual ℝ F'.jets).symm (φ i)
  have h1 : Tendsto (fun a => ∑ i, (‖tailLp hs a (F'.jetValue (J₀ i))‖ +
      ‖tailLp hs a (F'.jetGradient (J₀ i))‖) * ‖v i‖) atTop (𝓝 0) := by
    have h2 := tendsto_finsetSum (f := fun (i : Fin m) a => (‖tailLp hs a (F'.jetValue (J₀ i))‖ +
      ‖tailLp hs a (F'.jetGradient (J₀ i))‖) * ‖v i‖) Finset.univ fun i _ =>
        ((tendsto_tailLp hs (F'.jetValue (J₀ i))).add
          (tendsto_tailLp hs (F'.jetGradient (J₀ i)))).mul_const ‖v i‖
    simpa using h2
  filter_upwards [h1.eventually_le_const hε] with a ha J hJ
  have h3 : K J = ∑ i, φ i J • v i := by
    rw [hK, sum_apply]
    rfl
  rw [h3]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans
    ((Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right ha (norm_nonneg J))))
  have h4 := LongNeck.abs_inner_le hs (J₀ i) hJ
  rw [InnerProductSpace.toDual_symm_apply] at h4
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_mul_of_nonneg_right h4 (norm_nonneg _)).trans_eq (by ring)

variable [T2Space L]

/-- The operator `D` commutes with functions of the time `s` which do not change before some time,
up to their gradients. -/
def CommutesWithTime (s : L → ℝ) (D : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ') (C : ℝ) : Prop :=
  ∃ a, ∀ (δ : ℝ) (p : ℝ → ℝ) (h : T'.IsSharedCutoff T' (.refl L) δ (p ∘ s) (p ∘ s)),
    (∀ t ≤ a, p t = p a) → ∀ J : F'.jets,
      ‖(D (0, h.cutJets F'.isIdentification_refl J)).1 - h.cutLp W (D (0, J)).1‖ ≤ C * δ * ‖J‖

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {E'' : Type*} [NormedAddCommGroup E'']
  [NormedSpace ℝ E''] [FiniteDimensional ℝ E''] {H'' : Type*} [TopologicalSpace H'']
  {I'' : ModelWithCorners ℝ E'' H''} {R : Type*} [TopologicalSpace R] [OrbifoldSpace I'' R]
  [I''.Boundaryless] {T'' : MetricFrame I'' R n} {s' : R → ℝ} {ι : Type*} {l : Filter ι}
  {M : ι → Type*} [∀ i, TopologicalSpace (M i)] [∀ i, OrbifoldSpace I (M i)] [I.Boundaryless]
  {T : ∀ i, MetricFrame I (M i) n} {r : ι → ℝ} {D : Λ' × F'.jets →L[ℝ] Lp W 2 T'.volume × Φ'}

omit [T2Space L] [I''.Boundaryless] [I.Boundaryless] in
/-- Where a function lives far out it does not see the cut-off. -/
private theorem norm_cutLp_sub_le {M : Type*} [TopologicalSpace M] [OrbifoldSpace I M]
    {T : MetricFrame I M n} {r : ℝ} (X : LongNeck T' s T'' s' T r)
    (hs : Measurable s) (f : Lp W 2 T'.volume) :
    ‖X.isSharedCutoff_self.cutLp W f - f‖ ≤ 2 * ‖tailLp hs (r / 2) f‖ := by
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [Lp.coeFn_sub (X.isSharedCutoff_self.cutLp W f) f,
    X.isSharedCutoff_self.coeFn_cutLp f, coeFn_tailLp hs (r / 2) f] with x h1 h2 h3
  rw [h1, h3, Pi.sub_apply, h2]
  by_cases hx : r / 2 ≤ s x
  · rw [indicator_of_mem (by exact hx)]
    have h4 := X.isSharedCutoff_self.abs_le_left x
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs]
    have h5 := mul_le_mul_of_nonneg_right h4 (norm_nonneg (f x))
    exact (add_le_add_left h5 _).trans_eq (by ring)
  · have h4 := (X.eventuallyEq_one (not_le.1 hx)).self_of_nhds
    rw [indicator_of_notMem (by exact hx), norm_zero, mul_zero]
    dsimp only at h4
    rw [h4, one_smul]
    exact (norm_eq_zero.2 (sub_self _)).le

omit [I''.Boundaryless] [I.Boundaryless] in
/-- **An operator which commutes with functions of the time** almost commutes with the cut-offs in
long necks. -/
theorem CommutesWithTime.eventually_isCuttable [FiniteDimensional ℝ Λ'] [FiniteDimensional ℝ Φ']
    (hD : CommutesWithTime s D C) (X : ∀ i, LongNeck T' s T'' s' (T i) (r i))
    (hr : Tendsto r l atTop) (hs : Measurable s) (hε : 0 < ε) :
    ∀ᶠ i in l, (X i).IsCuttable D ε := by
  obtain ⟨a, hD⟩ := hD
  have hr2 : Tendsto (fun i => r i / 2) l atTop := hr.atTop_div_const two_pos
  have h1 := hr2.eventually (eventually_norm_le_of_mem hs
    (.snd ℝ (Lp W 2 T'.volume) Φ' ∘L D ∘L .inr ℝ Λ' F'.jets) hε)
  obtain ⟨m, φ, v, hK⟩ := exists_eq_sum_smulRight (PropertyP.mem_finiteRank_of_finiteDimensional
    (.fst ℝ (Lp W 2 T'.volume) Φ' ∘L D ∘L .inl ℝ Λ' F'.jets) (.inl inferInstance))
  have h2 : Tendsto (fun i => ∑ k, ‖φ k‖ * (2 * ‖tailLp hs (r i / 2) (v k)‖)) l (𝓝 0) := by
    have h3 := tendsto_finsetSum (f := fun k i => ‖φ k‖ * (2 * ‖tailLp hs (r i / 2) (v k)‖))
      Finset.univ fun k _ => (((tendsto_tailLp hs (v k)).comp hr2).const_mul 2).const_mul ‖φ k‖
    simpa using h3
  have h3 (c : ℝ) : Tendsto (fun i => C * (c / r i)) l (𝓝 0) := by
    simpa using (hr.const_div_atTop c).const_mul C
  filter_upwards [h1, h2.eventually_le_const hε, (h3 neckSlope).eventually_le_const hε,
    (h3 (8 * neckSlope)).eventually_le_const hε, hr.eventually_ge_atTop (4 * a)]
    with i a1 a2 a3 a4 a5
  have h5 {t : ℝ} (ht : t ≤ a) : t / r i ≤ 1 / 4 := (div_le_iff₀ (X i).pos).2 (by linarith)
  refine ⟨fun u => ?_, fun J hJ => a1 J hJ, fun J => ?_, fun J => ?_⟩
  · have h4 : (D (u, 0)).1 = ∑ k, φ k u • v k := by
      refine (DFunLike.congr_fun hK u).trans ?_
      rw [sum_apply]
      rfl
    rw [h4, map_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => ?_).trans
      ((Finset.sum_mul ..).symm.trans_le (mul_le_mul_of_nonneg_right a2 (norm_nonneg u))))
    rw [map_smul, ← smul_sub, norm_smul]
    exact (mul_le_mul ((φ k).le_opNorm u) (norm_cutLp_sub_le (X i) hs (v k)) (norm_nonneg _)
      (by positivity)).trans_eq (by ring)
  · refine (hD _ (fun t => neckLeft (t / r i - 1)) (X i).isSharedCutoff_self (fun t ht => ?_)
      J).trans (mul_le_mul_of_nonneg_right a3 (norm_nonneg J))
    rw [neckLeft_eq_one (by linarith [h5 ht]), neckLeft_eq_one (by linarith [h5 le_rfl])]
  · refine (hD _ (fun t => edge (-(11 / 16)) (t / r i - 1)) ((X i).isSharedCutoff_edge_self _)
      (fun t ht => ?_) J).trans (mul_le_mul_of_nonneg_right a4 (norm_nonneg J))
    rw [edge_eq_one (by linarith [h5 ht]), edge_eq_one (by linarith [h5 le_rfl])]

end FurtherProofs.Orbifold
