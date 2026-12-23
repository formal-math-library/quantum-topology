/-
Strong limits of sequences of self-adjoint involutions and of the conjugations by them.
-/
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Topology.Algebra.StarSubalgebra

/-!
# Strong limits of involutions

A sequence of self-adjoint involutions of a Hilbert space of square-summable functions that
becomes constant on every basis vector converges strongly to a self-adjoint involution, and the
operators on which the conjugations by any sequence of them converge strongly, with their
adjoints, to elements of a closed star subalgebra form a closed star subalgebra.

## Main results

* `HigherFusion.WalkerWang.InvolutionSeq.exists_limit`
* `HigherFusion.WalkerWang.InvolutionSeq.exists_starAlgHom`
-/

open Filter Topology
open scoped InnerProductSpace

namespace HigherFusion.WalkerWang

/-- A sequence of self-adjoint involutions of an inner product space. -/
structure InvolutionSeq (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] where
  /-- The operators. -/
  op : ℕ → (H →L[ℂ] H)
  mul_self : ∀ m, op m * op m = 1
  star_eq : ∀ m, star (op m) = op m

namespace InvolutionSeq

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (P : InvolutionSeq H)

/-- Each of them is isometric. -/
theorem norm_apply (m : ℕ) (v : H) : ‖P.op m v‖ = ‖v‖ :=
  ContinuousLinearMap.norm_map_of_mem_unitary (Unitary.mem_iff.2
    ⟨by rw [P.star_eq, P.mul_self], by rw [P.star_eq, P.mul_self]⟩) v

/-- Applied twice each gives the vector back. -/
theorem apply_apply (m : ℕ) (v : H) : P.op m (P.op m v) = v :=
  congrArg (fun T : H →L[ℂ] H => T v) (P.mul_self m)

/-- The sequence converges strongly to `L`. -/
def TendstoOp (L : H →L[ℂ] H) : Prop :=
  ∀ v, Tendsto (fun m => P.op m v) atTop (𝓝 (L v))

/-- The conjugations of `x` converge strongly to `y`. -/
def ConjTendsto (x y : H →L[ℂ] H) : Prop :=
  ∀ v, Tendsto (fun m => P.op m (x (P.op m v))) atTop (𝓝 (y v))

variable {P}

/-- The images of a convergent sequence converge to the image of its limit. -/
theorem TendstoOp.tendsto_apply {L : H →L[ℂ] H} (h : P.TendstoOp L) {w : ℕ → H} {v : H}
    (hw : Tendsto w atTop (𝓝 v)) : Tendsto (fun m => P.op m (w m)) atTop (𝓝 (L v)) := by
  have h0 : Tendsto (fun m => P.op m (w m) - P.op m v) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simp only [← map_sub, P.norm_apply]
    exact tendsto_iff_norm_sub_tendsto_zero.1 hw
  simpa using h0.add (h v)

/-- The strong limit is an involution. -/
theorem TendstoOp.mul_self {L : H →L[ℂ] H} (h : P.TendstoOp L) : L * L = 1 :=
  ContinuousLinearMap.ext fun v => tendsto_nhds_unique
    (h.tendsto_apply (h v)) (tendsto_const_nhds.congr fun m => (P.apply_apply m v).symm)

/-- The strong limit is self-adjoint. -/
theorem TendstoOp.star_eq {L : H →L[ℂ] H} (h : P.TendstoOp L) : star L = L := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  refine tendsto_nhds_unique ((h v).inner tendsto_const_nhds)
    ((tendsto_const_nhds (x := v).inner (h w)).congr fun m => ?_)
  conv_lhs => rw [← P.star_eq m, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

/-- The strong limit commutes with whatever commutes with all of them. -/
theorem TendstoOp.commute {L g : H →L[ℂ] H} (h : P.TendstoOp L)
    (hg : ∀ m, Commute g (P.op m)) : Commute g L :=
  ContinuousLinearMap.ext fun v => tendsto_nhds_unique
    (((g.continuous.tendsto _).comp (h v)).congr fun m =>
      congrArg (fun T : H →L[ℂ] H => T v) (hg m).eq) (h (g v))

/-- With the strong limit `L` of the sequence, the conjugations converge to `L x L`. -/
theorem TendstoOp.conjTendsto {L : H →L[ℂ] H} (h : P.TendstoOp L) (x : H →L[ℂ] H) :
    P.ConjTendsto x (L * x * L) :=
  fun v => h.tendsto_apply ((x.continuous.tendsto _).comp (h v))

/-- The limit of conjugations is unique. -/
theorem ConjTendsto.unique {x y y' : H →L[ℂ] H} (h : P.ConjTendsto x y)
    (h' : P.ConjTendsto x y') : y = y' :=
  ContinuousLinearMap.ext fun v => tendsto_nhds_unique (h v) (h' v)

/-- Sums. -/
theorem ConjTendsto.add {x x' y y' : H →L[ℂ] H} (h : P.ConjTendsto x y)
    (h' : P.ConjTendsto x' y') : P.ConjTendsto (x + x') (y + y') := fun v => by
  simpa using (h v).add (h' v)

/-- Products: the norms of the conjugations are bounded. -/
theorem ConjTendsto.mul {x x' y y' : H →L[ℂ] H} (h : P.ConjTendsto x y)
    (h' : P.ConjTendsto x' y') : P.ConjTendsto (x * x') (y * y') := by
  intro v
  set w := fun m => P.op m (x' (P.op m v))
  have h0 : Tendsto (fun m => P.op m (x (P.op m (w m - y' v)))) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun m => ?_) (a := fun m => ‖x‖ * ‖w m - y' v‖) ?_
    · rw [P.norm_apply]
      exact (x.le_opNorm _).trans_eq (by rw [P.norm_apply])
    · simpa using (tendsto_iff_norm_sub_tendsto_zero.1 (h' v)).const_mul ‖x‖
  have h1 := h0.add (h (y' v))
  rw [zero_add] at h1
  refine h1.congr fun m => ?_
  rw [← map_add, ← map_add, ← map_add, sub_add_cancel]
  simp only [w, P.apply_apply, mul_apply_eq_comp]

/-- Scalars. -/
theorem conjTendsto_algebraMap (r : ℂ) :
    P.ConjTendsto (algebraMap ℂ (H →L[ℂ] H) r) (algebraMap ℂ (H →L[ℂ] H) r) := fun v =>
  tendsto_const_nhds.congr fun m => by
    simp [Algebra.algebraMap_eq_smul_one, map_smul, P.apply_apply]

/-- The conjugations do not increase norms, so neither do their limits. -/
theorem ConjTendsto.norm_le {x y : H →L[ℂ] H} (h : P.ConjTendsto x y) : ‖y‖ ≤ ‖x‖ :=
  y.opNorm_le_bound (norm_nonneg _) fun v => le_of_tendsto (h v).norm
    (Eventually.of_forall fun m => by
      rw [P.norm_apply]
      exact (x.le_opNorm _).trans_eq (by rw [P.norm_apply]))

/-- Differences. -/
theorem ConjTendsto.sub {x x' y y' : H →L[ℂ] H} (h : P.ConjTendsto x y)
    (h' : P.ConjTendsto x' y') : P.ConjTendsto (x - x') (y - y') := fun v => by
  simpa using (h v).sub (h' v)

/-- Norm limits. -/
theorem ConjTendsto.of_tendsto {x y : ℕ → (H →L[ℂ] H)} {x₀ y₀ : H →L[ℂ] H}
    (h : ∀ n, P.ConjTendsto (x n) (y n)) (hx : Tendsto x atTop (𝓝 x₀))
    (hy : Tendsto y atTop (𝓝 y₀)) : P.ConjTendsto x₀ y₀ := by
  intro v
  rw [Metric.tendsto_atTop]
  intro e he
  set δ := e / (3 * (‖v‖ + 1)) with hδ
  have hδ0 : 0 < δ := by positivity
  have hδv : δ * ‖v‖ < e / 3 := by
    rw [hδ, div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith [norm_nonneg v]
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 hx δ hδ0).and (Metric.tendsto_nhds.1 hy δ hδ0)).exists
  simp only [dist_eq_norm] at hn
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 (h n v) (e / 3) (by positivity)
  refine ⟨N, fun m hm => ?_⟩
  have h1 : dist (P.op m (x₀ (P.op m v))) (P.op m (x n (P.op m v))) ≤ δ * ‖v‖ := by
    rw [dist_eq_norm, ← map_sub, P.norm_apply, ← sub_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [P.norm_apply, norm_sub_rev]
    exact mul_le_mul_of_nonneg_right hn.1.le (norm_nonneg v)
  have h2 : dist (y n v) (y₀ v) ≤ δ * ‖v‖ := by
    rw [dist_eq_norm, ← sub_apply]
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_right hn.2.le (norm_nonneg v))
  have := hN m hm
  linarith [dist_triangle4 (P.op m (x₀ (P.op m v))) (P.op m (x n (P.op m v))) (y n v) (y₀ v)]

variable (P) in
/-- The operators whose conjugations, and those of their adjoints, converge to elements of `B`. -/
def conjDomain (B : StarSubalgebra ℂ (H →L[ℂ] H)) : StarSubalgebra ℂ (H →L[ℂ] H) where
  carrier := {x | ∃ y ∈ B, P.ConjTendsto x y ∧ P.ConjTendsto (star x) (star y)}
  mul_mem' := by
    rintro x x' ⟨y, hy, h, hs⟩ ⟨y', hy', h', hs'⟩
    exact ⟨y * y', mul_mem hy hy', h.mul h', by simpa only [star_mul] using hs'.mul hs⟩
  add_mem' := by
    rintro x x' ⟨y, hy, h, hs⟩ ⟨y', hy', h', hs'⟩
    exact ⟨y + y', add_mem hy hy', h.add h', by simpa only [star_add] using hs.add hs'⟩
  algebraMap_mem' r :=
    ⟨_, algebraMap_mem B r, conjTendsto_algebraMap r, by
      rw [← algebraMap_star_comm]
      exact conjTendsto_algebraMap _⟩
  star_mem' := by
    rintro x ⟨y, hy, h, hs⟩
    exact ⟨star y, star_mem hy, hs, by simpa only [star_star] using h⟩
  one_mem' := ⟨1, one_mem B, by simpa using conjTendsto_algebraMap (P := P) 1,
    by simpa using conjTendsto_algebraMap (P := P) 1⟩
  zero_mem' := ⟨0, zero_mem B, by simpa using conjTendsto_algebraMap (P := P) 0,
    by simpa using conjTendsto_algebraMap (P := P) 0⟩

/-- This set is closed when `B` is. -/
theorem isClosed_conjDomain {B : StarSubalgebra ℂ (H →L[ℂ] H)}
    (hB : IsClosed (B : Set (H →L[ℂ] H))) :
    IsClosed (P.conjDomain B : Set (H →L[ℂ] H)) := by
  refine IsSeqClosed.isClosed fun x x₀ hx hx₀ => ?_
  choose y hy h hs using hx
  have hcau : CauchySeq y := by
    refine Metric.cauchySeq_iff.2 fun e he => ?_
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hx₀.cauchySeq e he
    refine ⟨N, fun a ha b hb => lt_of_le_of_lt ?_ (hN a ha b hb)⟩
    rw [dist_eq_norm, dist_eq_norm]
    exact ((h a).sub (h b)).norm_le
  obtain ⟨y₀, hy₀⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨y₀, hB.mem_of_tendsto hy₀ (Eventually.of_forall hy), .of_tendsto h hx₀ hy₀,
    .of_tendsto hs hx₀.star hy₀.star⟩

/-- If the conjugations converge into the closed algebra `B` on all of it, they define an
endomorphism of `B`. -/
theorem exists_starAlgHom {B : StarSubalgebra ℂ (H →L[ℂ] H)} (h : B ≤ P.conjDomain B) :
    ∃ ρ : B →⋆ₐ[ℂ] B, ∀ x : B, P.ConjTendsto x (ρ x) := by
  choose f hf hlim hlim' using fun x : B => h x.2
  exact ⟨{ toFun := fun x => ⟨f x, hf x⟩
           map_one' := Subtype.ext ((hlim 1).unique
            (by simpa using conjTendsto_algebraMap (P := P) 1))
           map_mul' := fun x x' => Subtype.ext ((hlim (x * x')).unique ((hlim x).mul (hlim x')))
           map_zero' := Subtype.ext ((hlim 0).unique
            (by simpa using conjTendsto_algebraMap (P := P) 0))
           map_add' := fun x x' => Subtype.ext ((hlim (x + x')).unique ((hlim x).add (hlim x')))
           commutes' := fun r => Subtype.ext ((hlim _).unique (conjTendsto_algebraMap r))
           map_star' := fun x => Subtype.ext ((hlim (star x)).unique (hlim' x)) }, hlim⟩

open scoped Classical in
/-- A sequence of involutions that becomes constant on each basis vector converges strongly. -/
theorem exists_limit {α : Type*} (P : InvolutionSeq (lp (fun _ : α => ℂ) 2))
    (h : ∀ i : α, ∃ N, ∀ m ≥ N, P.op m (lp.single 2 i 1) = P.op N (lp.single 2 i 1)) :
    ∃ L, P.TendstoOp L := by
  set G : Submodule ℂ (lp (fun _ : α => ℂ) 2) :=
    { carrier := {v | ∃ w, Tendsto (fun m => P.op m v) atTop (𝓝 w)}
      add_mem' := by
        rintro v v' ⟨w, hw⟩ ⟨w', hw'⟩
        exact ⟨w + w', by simpa using hw.add hw'⟩
      zero_mem' := ⟨0, by simp⟩
      smul_mem' := by
        rintro c v ⟨w, hw⟩
        exact ⟨c • w, by simpa using hw.const_smul c⟩ }
  have hG : IsClosed (G : Set (lp (fun _ : α => ℂ) 2)) := by
    refine IsSeqClosed.isClosed fun v v₀ hv hv₀ => cauchySeq_tendsto_of_complete ?_
    refine Metric.cauchySeq_iff.2 fun e he => ?_
    obtain ⟨n, hn⟩ := (Metric.tendsto_nhds.1 hv₀ (e / 3) (by positivity)).exists
    obtain ⟨w, hw⟩ := hv n
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.1 hw.cauchySeq (e / 3) (by positivity)
    refine ⟨N, fun a ha b hb => ?_⟩
    have hd : ∀ m, dist (P.op m v₀) (P.op m (v n)) < e / 3 := fun m => by
      rw [dist_eq_norm, ← map_sub, P.norm_apply, ← dist_eq_norm, dist_comm]
      exact hn
    have h3 := hd b
    rw [dist_comm] at h3
    linarith [dist_triangle4 (P.op a v₀) (P.op a (v n)) (P.op b (v n)) (P.op b v₀), hd a,
      hN a ha b hb]
  have hall : ∀ v, v ∈ G := fun v => by
    refine hG.mem_of_tendsto (lp.hasSum_single (p := 2) (by simp) v)
      (Eventually.of_forall fun s => Submodule.sum_mem G fun i _ => ?_)
    rw [show lp.single 2 i (v i) = v i • lp.single (E := fun _ : α => ℂ) 2 i (1 : ℂ) by
      rw [← lp.single_smul]; simp]
    refine G.smul_mem _ ?_
    obtain ⟨N, hN⟩ := h i
    exact ⟨_, tendsto_atTop_of_eventually_const (i₀ := N) hN⟩
  choose f hf using hall
  refine ⟨LinearMap.mkContinuous
    { toFun := f
      map_add' := fun v v' => tendsto_nhds_unique (hf (v + v'))
        (by simpa using (hf v).add (hf v'))
      map_smul' := fun c v => tendsto_nhds_unique (hf (c • v))
        (by simpa using (hf v).const_smul c) }
    1 fun v => ?_, fun v => hf v⟩
  rw [one_mul]
  exact le_of_tendsto (hf v).norm (Eventually.of_forall fun m => (P.norm_apply m v).le)

end InvolutionSeq

end HigherFusion.WalkerWang
