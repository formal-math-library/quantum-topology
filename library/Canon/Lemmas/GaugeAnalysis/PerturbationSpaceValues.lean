/-
The cylinder functions of a space of perturbations approximate those of any cylinder data.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyLoop
import Canon.Lemmas.Manifold.SmoothRetraction
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Values of a space of perturbations

A space of perturbations is dense among the cylinder data, jointly in loops, functions and
densities.  Hence for any cylinder data some sequence of its cylinder functions converges to that
of the data at every connection, so that it separates two connections as soon as any cylinder
data do.

## Main results

* `LinearTransport.norm_transport_sub_le`: transports of nearby coefficients are near.
* `GaugeAnalysis.exists_seq_tendsto_eval`: a sequence of cylinder functions of a space converges to a
  given one at every connection.
* `GaugeAnalysis.exists_data_eval_ne`: a space separates what any cylinder data separate.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter MeasureTheory

noncomputable section

namespace LinearTransport

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y] (L : ℝ)
  {a a' : ℝ × Y → ℍ[ℝ]}

/-- Imaginary coefficients within `η` of each other up to the time `T` have transports to `T`
within `η T`. -/
theorem norm_transport_sub_le (ha : ContDiff ℝ ∞ a) (ha' : ContDiff ℝ ∞ a')
    (hre : ∀ x, (a x).re = 0) (hre' : ∀ x, (a' x).re = 0) (y : Y) {T η : ℝ} (hT : 0 ≤ T)
    (h : ∀ τ ∈ Icc 0 T, ‖a' (τ, y) - a (τ, y)‖ ≤ η) :
    ‖transport L a' (T, y) - transport L a (T, y)‖ ≤ η * T := by
  set f : ℝ → ℍ[ℝ] := fun r => star (transport L a (r, y)) * transport L a' (r, y) with hf
  have hd : ∀ r ∈ Icc 0 T, HasDerivWithinAt f
      (star (transport L a (r, y)) * (a (r, y) - a' (r, y)) * transport L a' (r, y))
      (Icc 0 T) r := fun r _ => by
    set S : ℍ[ℝ] →L[ℝ] ℍ[ℝ] := LinearMap.toContinuousLinearMap
      ({ toFun := star, map_add' := star_add, map_smul' := fun c q => by simp } :
        ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ])
    have h1 : HasDerivAt (fun s => star (transport L a (s, y)))
        (star (-a (r, y) * transport L a (r, y))) r :=
      (S.hasFDerivAt.comp_hasDerivAt r (hasDerivAt_transport L ha r y) : _)
    refine (h1.mul (hasDerivAt_transport L ha' r y)).hasDerivWithinAt.congr_deriv ?_
    rw [StarMul.star_mul, star_neg, Quaternion.star_eq_neg.2 (hre _)]
    noncomm_ring
  have hb : ∀ r ∈ Icc 0 T,
      ‖star (transport L a (r, y)) * (a (r, y) - a' (r, y)) * transport L a' (r, y)‖ ≤ η :=
    fun r hr => by
      rw [norm_mul, norm_mul, norm_star, norm_transport L ha hre, norm_transport L ha' hre',
        one_mul, mul_one, norm_sub_rev]
      exact h r hr
  have h1 := (convex_Icc 0 T).norm_image_sub_le_of_norm_hasDerivWithin_le hd hb
    (left_mem_Icc.2 hT) (right_mem_Icc.2 hT)
  rw [hf, sub_zero, Real.norm_of_nonneg hT] at h1
  simp only [transport_zero L ha hre, transport_zero L ha' hre', star_one, mul_one] at h1
  calc ‖transport L a' (T, y) - transport L a (T, y)‖
      = ‖transport L a (T, y) * (star (transport L a (T, y)) * transport L a' (T, y) - 1)‖ := by
        rw [mul_sub, ← mul_assoc, (star_mul_self_of_norm_eq_one (norm_transport L ha hre _)).2,
          one_mul, mul_one]
    _ ≤ η * T := by rwa [norm_mul, norm_transport L ha hre, one_mul]

end LinearTransport

namespace InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **The pull-back of a connection is read off in Euclidean coordinates**: on a closed manifold
there are coordinates in which it is one fixed continuous function of the point and the
velocity. -/
theorem exists_loopPullback_eq_comp [CompactSpace M] [T2Space M] [Nonempty M] :
    ∃ (N : ℕ) (ι : M → Fin N → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, Fin N → ℝ) ∞ ι ∧
      ∀ A : Form M, (∀ a, Continuous (A a)) →
        ∃ (G : (Fin N → ℝ) × (Fin N → ℝ) → ℍ[ℝ]) (V : Set ((Fin N → ℝ) × (Fin N → ℝ))),
          IsOpen V ∧ ContinuousOn G V ∧
          ∀ q : ℝ × EuclideanSpace ℝ (Fin 2) → M,
            ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q → ∀ t,
              (ι (q t), fderiv ℝ (ι ∘ q) t (1, 0)) ∈ V ∧
                loopPullback e q A t = G (ι (q t), fderiv ℝ (ι ∘ q) t (1, 0)) := by
  obtain ⟨N, ι₀, U, r, hι, hU, hr, hmem, hinv⟩ :=
    Manifold.exists_smooth_retraction (n := 3) (M := M)
  set E : EuclideanSpace ℝ (Fin N) ≃L[ℝ] (Fin N → ℝ) := EuclideanSpace.equiv (Fin N) ℝ with hE
  refine ⟨N, E ∘ ι₀, E.contDiff.comp_contMDiff hι, fun A hA => ?_⟩
  let x : (Fin N → ℝ) × (Fin N → ℝ) → EuclideanSpace ℝ (Fin N) := fun p => E.symm p.1
  refine ⟨fun p => ∑ a, e.isFrame.coeff a (r (x p))
    (mfderiv (𝓡 N) (𝓡 3) r (x p) (E.symm p.2)) • A a (r (x p)), x ⁻¹' U,
    hU.preimage (by fun_prop), ?_, fun q hq t => ?_⟩
  · rw [continuousOn_iff_continuous_domRestrict]
    have hx : Continuous fun p : x ⁻¹' U => x p.1 := by fun_prop
    have hrx : Continuous fun p : x ⁻¹' U => r (x p.1) :=
      hr.continuousOn.comp_continuous hx fun p => p.2
    refine continuous_finsetSum _ fun a _ => (?_ : Continuous fun p : x ⁻¹' U =>
      e.isFrame.coeff a (r (x p.1))
        (mfderiv (𝓡 N) (𝓡 3) r (x p.1) (E.symm p.1.2))).smul ((hA a).comp hrx)
    have hv : Continuous fun p : x ⁻¹' U => ((tangentBundleModelSpaceHomeomorph (𝓡 N)).symm
        ((x p.1, E.symm p.1.2) : ModelProd _ (EuclideanSpace ℝ (Fin N)))) :=
      (tangentBundleModelSpaceHomeomorph (𝓡 N)).symm.continuous.comp (by fun_prop)
    have hs := (hr.continuousOn_tangentMapWithin (by simp) hU.uniqueMDiffOn).comp_continuous hv
      fun p => p.2
    refine (Manifold.continuous_frame_coeff_comp e.isFrame a hs).congr fun p => ?_
    change e.isFrame.coeff a (r (x p.1))
      (mfderivWithin (𝓡 N) (𝓡 3) r U (x p.1) (E.symm p.1.2)) = _
    rw [mfderivWithin_of_isOpen hU p.2]
  · set g : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin N) := ι₀ ∘ q with hg
    have hgs : ContDiff ℝ ∞ g := contMDiff_iff_contDiff.1 (hι.comp hq)
    have hx : x ((E ∘ ι₀) (q t), fderiv ℝ ((E ∘ ι₀) ∘ q) t (1, 0)) = g t := E.symm_apply_apply _
    have hgU : g t ∈ U := hmem _
    refine ⟨show _ ∈ U by rw [hx]; exact hgU, ?_⟩
    have hv : E.symm (fderiv ℝ ((E ∘ ι₀) ∘ q) t (1, 0)) = fderiv ℝ g t (1, 0) := by
      rw [Function.comp_assoc, ← hg, E.comp_fderiv]
      exact E.symm_apply_apply _
    have hd : mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) q t (1, 0) =
        mfderiv (𝓡 N) (𝓡 3) r (g t) (fderiv ℝ g t (1, 0)) := by
      have hq' : q = r ∘ g := funext fun p => (hinv (q p)).symm
      conv_lhs => rw [hq']
      have h1 := mfderiv_comp t (g := r) (f := g)
        ((hr.contMDiffAt (hU.mem_nhds hgU)).mdifferentiableAt (by simp))
        (hgs.differentiable (by simp) t).mdifferentiableAt
      rw [mfderiv_eq_fderiv] at h1
      exact congrFun (congrArg DFunLike.coe h1) (1, 0)
    have hcongr : ∀ (a : Fin 3) {u v : M} (_ : u = v) (w : EuclideanSpace ℝ (Fin 3)),
        e.isFrame.coeff a u w • A a u = e.isFrame.coeff a v w • A a v := by
      intro a u v huv w
      subst huv
      rfl
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [loopSpeed, hd]
    refine (hcongr a (show q t = r (g t) from (hinv (q t)).symm) _).trans ?_
    have hcongr' : ∀ {u v : EuclideanSpace ℝ (Fin N)} (_ : u = v) (w : EuclideanSpace ℝ (Fin N)),
        e.isFrame.coeff a (r u) (mfderiv (𝓡 N) (𝓡 3) r u w) • A a (r u) =
          e.isFrame.coeff a (r v) (mfderiv (𝓡 N) (𝓡 3) r v w) • A a (r v) := by
      intro u v huv w
      subst huv
      rfl
    simp only [hv]
    exact hcongr' hx.symm _

/-- The holonomy is a continuous function of the point of the disc. -/
theorem CylinderData.continuous_holonomy (D : CylinderData M) {A : Form M} (hA : IsConnection A)
    (j : Fin D.l) : Continuous fun y => holonomy e A fun τ => D.q j τ y := by
  simp only [holonomy_eq_transport e (D.contMDiff_q j) hA 0]
  exact (LinearTransport.contDiff_transport 0
    (contDiff_loopPullback e (D.contMDiff_q j) hA)).continuous.comp (by fun_prop)

/-- The holonomies are unit quaternions. -/
theorem CylinderData.norm_holonomy (D : CylinderData M) {A : Form M} (hA : IsConnection A)
    (j : Fin D.l) (y : EuclideanSpace ℝ (Fin 2)) :
    ‖holonomy e A fun τ => D.q j τ y‖ = 1 := by
  rw [holonomy_eq_transport e (D.contMDiff_q j) hA 0]
  exact LinearTransport.norm_transport 0 (contDiff_loopPullback e (D.contMDiff_q j) hA)
    (re_loopPullback e hA) _

/-- Cylinder functions converge with the holonomies, the functions of them and the densities. -/
theorem CylinderData.tendsto_eval (D : CylinderData M) (D' : ℕ → CylinderData M)
    (hl : ∀ k, (D' k).l = D.l) {A : Form M} (hA : IsConnection A) {ε : ℕ → ℝ}
    (hε : Tendsto ε atTop (𝓝 0)) (hε1 : ∀ k, ε k ≤ 1)
    (hh : ∀ k (w : Fin D.l → ℍ[ℝ]), ‖w‖ ≤ 2 →
      |D.h w - (D' k).h fun j => w (Fin.cast (hl k) j)| ≤ ε k)
    (hμ : ∀ k y, |D.μ y - (D' k).μ y| ≤ ε k)
    (hq : ∀ j y, ‖y‖ ≤ 1 → Tendsto
      (fun k => holonomy e A fun τ => (D' k).q (Fin.cast (hl k).symm j) τ y) atTop
      (𝓝 (holonomy e A fun τ => D.q j τ y))) :
    Tendsto (fun k => (D' k).eval e A) atTop (𝓝 (D.eval e A)) := by
  set K := Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 with hK
  have hout : ∀ (F : CylinderData M) y, y ∉ K → F.μ y = 0 := fun F y hy => by
    obtain ⟨r, hr, h⟩ := F.support_μ
    rw [hK, mem_closedBall_zero_iff, not_le] at hy
    exact h y (by linarith)
  obtain ⟨Ch, hCh⟩ := (isCompact_closedBall (0 : Fin D.l → ℍ[ℝ]) 2).exists_bound_of_continuousOn
    D.contDiff_h.continuous.continuousOn
  obtain ⟨Cμ, hCμ⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    1).exists_bound_of_continuousOn D.contDiff_μ.continuous.continuousOn
  let w : ℕ → EuclideanSpace ℝ (Fin 2) → Fin D.l → ℍ[ℝ] := fun k y j =>
    holonomy e A fun τ => (D' k).q (Fin.cast (hl k).symm j) τ y
  have hw : ∀ k y, ‖w k y‖ ≤ 2 := fun k y =>
    ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j =>
      ((D' k).norm_holonomy e hA _ y).le).trans one_le_two
  refine tendsto_integral_of_dominated_convergence (K.indicator fun _ => (Ch + 1) * (Cμ + 1))
    (fun k => (((D' k).contDiff_h.continuous.comp
      (continuous_pi fun j => (D' k).continuous_holonomy e hA j)).mul
        (D' k).contDiff_μ.continuous).aestronglyMeasurable)
    ((integrableOn_const (isCompact_closedBall _ _).measure_lt_top.ne).integrable_indicator
      Metric.isClosed_closedBall.measurableSet) (fun k => ae_of_all _ fun y => ?_)
    (ae_of_all _ fun y => ?_)
  · by_cases hy : y ∈ K
    · rw [indicator_of_mem hy, norm_mul]
      have h1 : |(D' k).μ y| ≤ Cμ + 1 := by
        have h2 := abs_sub_abs_le_abs_sub ((D' k).μ y) (D.μ y)
        rw [abs_sub_comm] at h2
        linarith [hμ k y, hε1 k, (Real.norm_eq_abs _).symm.trans_le (hCμ y hy)]
      have h3 : |(D' k).h fun j => holonomy e A fun τ => (D' k).q j τ y| ≤ Ch + 1 := by
        have h4 := hh k (w k y) (hw k y)
        have h5 := abs_sub_abs_le_abs_sub ((D' k).h fun j => w k y (Fin.cast (hl k) j))
          (D.h (w k y))
        rw [abs_sub_comm] at h5
        have h6 := (Real.norm_eq_abs _).symm.trans_le
          (hCh (w k y) (mem_closedBall_zero_iff.2 (hw k y)))
        change |(D' k).h fun j => w k y (Fin.cast (hl k) j)| ≤ _
        linarith [hε1 k]
      exact mul_le_mul h3 h1 (abs_nonneg _) ((abs_nonneg _).trans h3)
    · simp [indicator_of_notMem hy, hout _ y hy]
  · by_cases hy : y ∈ K
    · have hμ' : Tendsto (fun k => (D' k).μ y) atTop (𝓝 (D.μ y)) :=
        tendsto_iff_norm_sub_tendsto_zero.2 <| squeeze_zero (fun _ => norm_nonneg _)
          (fun k => by rw [Real.norm_eq_abs, abs_sub_comm]; exact hμ k y) hε
      have hh1 : Tendsto (fun k => D.h (w k y)) atTop
          (𝓝 (D.h fun j => holonomy e A fun τ => D.q j τ y)) :=
        (D.contDiff_h.continuous.tendsto _).comp
          (tendsto_pi_nhds.2 fun j => hq j y (mem_closedBall_zero_iff.1 hy))
      have hh2 : Tendsto (fun k => ((D' k).h fun j => w k y (Fin.cast (hl k) j)) - D.h (w k y))
          atTop (𝓝 0) :=
        squeeze_zero_norm (fun k => by
          rw [Real.norm_eq_abs, abs_sub_comm]
          exact hh k _ (hw k y)) hε
      have h := (hh2.add hh1).mul hμ'
      simp only [sub_add_cancel, zero_add] at h
      exact h
    · simp [hout _ y hy]

end InstantonFloer.Closed

namespace GaugeAnalysis

open InstantonFloer.Closed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- **The cylinder functions of a space approximate those of any data**: for cylinder data a
sequence of cylinder functions of the space converges to theirs at every connection. -/
theorem exists_seq_tendsto_eval (P : PerturbationSpace e) (D : CylinderData M) :
    ∃ i : ℕ → ℕ, ∀ A, IsConnection A →
      Tendsto (fun k => (P.data (i k)).eval e A) atTop (𝓝 (D.eval e A)) := by
  set ε : ℕ → ℝ := fun k => 1 / (((k + 1 : ℕ) : ℝ) + 1) with hεdef
  have hε : Tendsto ε atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)
  have hε1 : ∀ k, ε k ≤ 1 := fun k => by
    rw [hεdef, div_le_one (by positivity)]
    exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hzero : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (f g : X → ℝ) (x : X),
      ‖iteratedFDeriv ℝ 0 f x - iteratedFDeriv ℝ 0 g x‖ = |f x - g x| := fun f g x => by
    rw [iteratedFDeriv_zero_eq_comp, iteratedFDeriv_zero_eq_comp, Function.comp_apply,
      Function.comp_apply, ← map_sub, LinearIsometryEquiv.norm_map, Real.norm_eq_abs]
  rcases isEmpty_or_nonempty M with hM | hM
  · choose i hl hi using fun k => P.dense D 0 (fun n => n.elim0) (fun n => n.elim0) (k + 1)
    exact ⟨i, fun A hA => D.tendsto_eval e _ hl hA hε hε1
      (fun k v hv => (hzero _ _ v).symm.trans_le ((hi k 0 (Nat.zero_le _)).2.1 v hv).le)
      (fun k y => (hzero _ _ y).symm.trans_le ((hi k 0 (Nat.zero_le _)).2.2 y).le)
      fun j y _ => hM.elim (D.q j 0 y)⟩
  obtain ⟨N, ι, hι, hG⟩ := exists_loopPullback_eq_comp e (M := M)
  have hιn : ∀ n, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun p => ι p n := fun n =>
    (contDiff_apply ℝ ℝ n).comp_contMDiff hι
  choose i hl hi using fun k => P.dense D N (fun n p => ι p n) hιn (k + 1)
  refine ⟨i, fun A hA => D.tendsto_eval e _ hl hA hε hε1
    (fun k v hv => (hzero _ _ v).symm.trans_le ((hi k 0 (Nat.zero_le _)).2.1 v hv).le)
    (fun k y => (hzero _ _ y).symm.trans_le ((hi k 0 (Nat.zero_le _)).2.2 y).le)
    fun j y hy => ?_⟩
  obtain ⟨G, V, hV, hGc, hGq⟩ := hG A fun a => (hA a).1.continuous
  set q : ℝ × EuclideanSpace ℝ (Fin 2) → M := fun p => D.q j p.1 p.2
  set q' : ℕ → ℝ × EuclideanSpace ℝ (Fin 2) → M := fun k p =>
    (P.data (i k)).q (Fin.cast (hl k).symm j) p.1 p.2
  have hqs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ q := D.contMDiff_q j
  have hqs' : ∀ k, ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ (q' k) := fun k =>
    (P.data (i k)).contMDiff_q _
  set F : (ℝ × EuclideanSpace ℝ (Fin 2) → M) → ℝ → (Fin N → ℝ) × (Fin N → ℝ) := fun p τ =>
    (ι (p (τ, y)), fderiv ℝ (ι ∘ p) (τ, y) (1, 0)) with hF
  have hnear : ∀ k τ, dist (F (q' k) τ) (F q τ) ≤ ε k := fun k τ => by
    have hε0 : 0 ≤ ε k := by rw [hεdef]; positivity
    rw [dist_comm, dist_eq_norm, hF]
    refine max_le ?_ ?_ <;> refine (pi_norm_le_iff_of_nonneg hε0).2 fun n => ?_
    · have h := ((hi k 0 (Nat.zero_le _)).1 j n τ y hy).le
      rwa [hzero] at h
    · have hd : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2) → M,
          ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ p →
          fderiv ℝ (ι ∘ p) (τ, y) (1, 0) n =
            iteratedFDeriv ℝ 1 (fun t => ι (p t) n) (τ, y) fun _ => (1, 0) := fun p hp => by
        have h := hasFDerivAt_pi'.1 (((contMDiff_iff_contDiff.1 (hι.comp hp)).differentiable
          (by simp) (τ, y)).hasFDerivAt) n
        rw [iteratedFDeriv_one_apply,
          show (fun t => ι (p t) n) = fun t => (ι ∘ p) t n from rfl, h.fderiv]
        rfl
      change ‖fderiv ℝ (ι ∘ q) (τ, y) (1, 0) n - fderiv ℝ (ι ∘ q' k) (τ, y) (1, 0) n‖ ≤ _
      rw [hd q hqs, hd (q' k) (hqs' k), ← sub_apply]
      refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
      have h10 : ‖((1, 0) : ℝ × EuclideanSpace ℝ (Fin 2))‖ = 1 := by simp [Prod.norm_def]
      rw [Finset.prod_const, h10, one_pow, mul_one]
      exact ((hi k 1 (by omega)).1 j n τ y hy).le
  have hFc : Continuous (F q) := by
    have hg : ContDiff ℝ ∞ (ι ∘ q) := contMDiff_iff_contDiff.1 (hι.comp hqs)
    exact (hg.continuous.comp (by fun_prop)).prodMk
      (((hg.continuous_fderiv (by simp)).comp (by fun_prop)).clm_apply continuous_const)
  rw [Metric.tendsto_atTop]
  intro η hη
  set η' := η / (2 * Real.pi + 1) with hη'
  have hη'0 : 0 < η' := by positivity
  obtain ⟨δ, hδ, hδG⟩ := Metric.mem_uniformity_dist.1
    ((isCompact_Icc.image hFc :
        IsCompact (F q '' Icc 0 (2 * Real.pi))).uniformContinuousAt_of_continuousAt
      G (by
        rintro _ ⟨τ, _, rfl⟩
        exact hGc.continuousAt (hV.mem_nhds (hGq q hqs (τ, y)).1))
      (Metric.dist_mem_uniformity hη'0))
  obtain ⟨k₀, hk₀⟩ := (Metric.tendsto_atTop.1 hε) δ hδ
  refine ⟨k₀, fun k hk => ?_⟩
  have hkε : ε k < δ := lt_of_le_of_lt (le_abs_self _) (by simpa using hk₀ k hk)
  rw [dist_eq_norm]
  change ‖holonomy e A (fun τ => q' k (τ, y)) - holonomy e A (fun τ => q (τ, y))‖ < η
  rw [holonomy_eq_transport e (hqs' k) hA 0, holonomy_eq_transport e hqs hA 0]
  refine lt_of_le_of_lt (LinearTransport.norm_transport_sub_le 0
    (contDiff_loopPullback e hqs hA) (contDiff_loopPullback e (hqs' k) hA) (re_loopPullback e hA)
    (re_loopPullback e hA) y (by positivity) (η := η') fun τ hτ => ?_) ?_
  · rw [(hGq q hqs (τ, y)).2, (hGq (q' k) (hqs' k) (τ, y)).2, ← dist_eq_norm, dist_comm]
    refine (hδG ((dist_comm _ _).trans_lt ((hnear k τ).trans_lt hkε)) ?_).le
    exact ⟨τ, hτ, rfl⟩
  · rw [hη', div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith

/-- **A space separates connections as far as any cylinder data do**: when some cylinder function
has different values at two connections, so has one of the space. -/
theorem exists_data_eval_ne (P : PerturbationSpace e) (D : CylinderData M) {A B : Form M}
    (hA : IsConnection A) (hB : IsConnection B) (h : D.eval e A ≠ D.eval e B) :
    ∃ i, (P.data i).eval e A ≠ (P.data i).eval e B := by
  obtain ⟨i, hi⟩ := exists_seq_tendsto_eval P D
  by_contra hne
  push Not at hne
  refine h (tendsto_nhds_unique (hi A hA) ?_)
  simpa only [hne] using hi B hB

end GaugeAnalysis
