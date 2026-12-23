/-
Good sides of tubes after surgery on their cores.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.TubeDomain
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.Double
import Mathlib.Geometry.Manifold.VectorField.Pullback
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LocalDiffeomorphHessian

/-!
# Good sides after surgery

Two three-manifolds with tubes are related by surgery on the cores when a diffeomorphism of the
complements of the cores carries the point with the angle `t` on the circle of radius `r` about the
core of a tube to the point with the angle `s` on the circle of radius `r` of the other, where `s`
and `t` change places.  The functions of the two systems of tubes then agree along the boundaries of
the closed tubes, so a good side of the tubes, carried over and filled in by the new cores, is a
good side of the new tubes.

## Main results

* `HandleCalculus.IsGoodSide.exists_surgery`: good sides after surgery on the cores.
-/

noncomputable section

open Set Filter Function Metric Real
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open Canon Cerf Bridge

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M M' : Type*} [TopologicalSpace M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace M'] [ChartedSpace E3 M'] [IsManifold (𝓡 3) ∞ M'] {m : ℕ}

/-- A point of the plane off the origin in polar coordinates. -/
theorem exists_eq_smul_circleExp {w : ℂ} (hw : w ≠ 0) :
    ∃ s r : ℝ, 0 < r ∧ ‖w‖ = r ∧ w = r • (Circle.exp s : ℂ) := by
  refine ⟨Complex.arg w, ‖w‖, norm_pos_iff.2 hw, rfl, ?_⟩
  rw [Complex.real_smul, Circle.coe_exp]
  exact (Complex.norm_mul_exp_arg_mul_I w).symm

/-- A tube carries neighbourhoods to neighbourhoods. -/
theorem map_nhds_tube {T : Fin m → ℝ × ℂ → M} (hT : IsTubes T) (l : Fin m) (p : ℝ × ℂ) :
    map (T l) (𝓝 p) = 𝓝 (T l p) := by
  set y := tubeCoords.symm p
  obtain ⟨Φ, hΦ, he⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := (∞ : ℕ∞ω))
    (by simp) BoundarylessManifold.isInteriorPoint
    (Eventually.of_forall fun z => contMDiff_windowMap hT l z) (bijective_mfderiv_windowMap hT l y)
  have h1 : map (windowMap T l) (𝓝 y) = 𝓝 (windowMap T l y) := by
    rw [map_congr (he.eventuallyEq_of_mem (Φ.open_source.mem_nhds hΦ)), he hΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hΦ
  have hy : tubeCoords y = p := tubeCoords.apply_symm_apply p
  have h2 : map tubeCoords (𝓝 y) = 𝓝 p := hy ▸ tubeCoords.toHomeomorph.map_nhds_eq y
  rw [show T l p = windowMap T l y from (congrArg (T l) hy).symm, ← h1, ← h2, map_map]
  rfl

omit [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) ∞ M'] in
/-- A local diffeomorphism keeps and reflects the low critical points. -/
theorem isLowCritical_comp_iff {Ψ : M' → M} {y : M'}
    (hΨ : IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y) {f : M → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) :
    IsLowCritical (f ∘ Ψ) y ↔ IsLowCritical f (Ψ y) := by
  have hiff := isCriticalPoint_comp_isLocalDiffeomorphAt_iff hΨ
    (hf.mdifferentiableAt (by simp) (x := Ψ y))
  have hH := fun hc => chartHessian_comp_isLocalDiffeomorphAt hΨ
    BoundarylessManifold.isInteriorPoint
    ((hf (Ψ y)).of_le (WithTop.coe_le_coe.2 le_top)) hc
  let e := hΨ.mfderivToContinuousLinearEquiv (by simp)
  have he : ∀ v, e v = mfderiv (𝓡 3) (𝓡 3) Ψ y v := fun v =>
    DFunLike.congr_fun (IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hΨ (by simp)) v
  constructor
  · rintro ⟨hc, L, hL⟩
    refine ⟨hiff.1 hc, e.toContinuousLinearMap.comp L, fun v hv => ?_⟩
    have h := hL v hv
    rw [hH (hiff.1 hc)] at h
    exact (congrArg₂ (fun a b : E3 => chartHessian (𝓡 3) f (Ψ y) a b) (he (L v)) (he (L v))) ▸ h
  · rintro ⟨hc, L, hL⟩
    refine ⟨hiff.2 hc, e.symm.toContinuousLinearMap.comp L, fun v hv => ?_⟩
    rw [hH hc]
    refine (hL v hv).trans_eq ?_
    have h := (he (e.symm (L v))).symm.trans (e.apply_symm_apply (L v))
    exact (congrArg₂ (fun a b : E3 => chartHessian (𝓡 3) f (Ψ y) a b) h h).symm

variable [T2Space M'] [CompactSpace M']
  {T : Fin m → ℝ × ℂ → M} {T' : Fin m → ℝ × ℂ → M'} {Ψ : M' → M} {ρ : ℝ} {g : M → ℝ} {U : Set M}

/-- **Good sides after surgery**: a good side of the closed tubes, carried over the complements
of the cores and filled in by the new cores, is a good side of the new closed tubes. -/
theorem IsGoodSide.exists_surgery (hT' : IsTubes T')
    (hΨ : ∀ y ∉ tubeDomain T' 0, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ Ψ y ∧ Ψ y ∉ tubeDomain T 0)
    (hinj : InjOn Ψ (tubeDomain T' 0)ᶜ)
    (hcompat : ∀ l (s t r : ℝ), 0 < r →
      Ψ (T' l (t, r • (Circle.exp s : ℂ))) = T l (s, r • (Circle.exp t : ℂ)))
    (hρ : ρ ∈ Ioo (1 / 2 : ℝ) 1) (hg : IsTubeFun T ρ g) (hU : IsGoodSide g (tubeDomain T ρ) U) :
    ∃ g' : M' → ℝ, IsTubeFun T' ρ g' ∧
      IsGoodSide g' (tubeDomain T' ρ) {y | y ∈ tubeDomain T' 0 ∨ Ψ y ∈ U} := by
  classical
  obtain ⟨f, hfm, hf, ⟨X, k, hs, rfl⟩, hDU⟩ := hU
  obtain ⟨g', hg'⟩ := exists_isTubeFun hT' hρ
  have hgd' := hg'.isGoodDomain hT' hρ
  set C := tubeDomain T' 0
  set D := tubeDomain T' ρ
  have hclosed : ∀ r, IsClosed (tubeDomain T' r) := fun r => isClosed_iUnion_of_finite fun l =>
    (isCompact_tube_image (hT'.contMDiff l).continuous (hT'.periodic l) r).isClosed
  -- a point of a tube off the core
  have hoff : ∀ l t w, w ≠ 0 → T' l (t, w) ∉ C := by
    intro l t w hw hC
    obtain ⟨j, ⟨t', w'⟩, ⟨-, hw'⟩, e⟩ := mem_iUnion.1 hC
    obtain ⟨-, rfl, -⟩ := hT'.injective _ _ _ _ _ _ e
    exact hw (norm_le_zero_iff.1 (mem_closedBall_zero_iff.1 hw'))
  have hcore : C ⊆ interior D := by
    refine Subset.trans (fun y hy => ?_) ((isOpen_lt hg'.contMDiff.continuous
      continuous_const).subset_interior_iff.2 fun y (hy : g' y < 0) =>
        ((hg'.eq_sublevel hρ).symm.subset hy.le : y ∈ D))
    obtain ⟨l, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
    have hw0 : ‖w‖ ≤ 0 := mem_closedBall_zero_iff.1 hw
    show g' (T' l (t, w)) < 0
    rw [hg'.eq_germ l t w (hw0.trans_lt one_pos)]
    refine (tubeGerm_le ρ _).trans_lt ?_
    nlinarith [hρ.1, norm_nonneg w]
  -- the closed tubes correspond
  have hD : ∀ y ∉ C, (y ∈ D ↔ Ψ y ∈ tubeDomain T ρ) := by
    intro y hy
    constructor
    · intro h
      obtain ⟨l, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 h
      obtain ⟨s, r, hr, hn, rfl⟩ := exists_eq_smul_circleExp (w := w) fun e => hy <| by
        subst e
        exact mem_iUnion.2 ⟨l, (t, 0), ⟨trivial, mem_closedBall_self le_rfl⟩, rfl⟩
      refine mem_iUnion.2 ⟨l, (s, r • (Circle.exp t : ℂ)), ⟨trivial, ?_⟩, (hcompat l s t r hr).symm⟩
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
      exact hn.symm.trans_le (mem_closedBall_zero_iff.1 hw)
    · intro h
      obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, e⟩ := mem_iUnion.1 h
      obtain ⟨t, r, hr, hn, rfl⟩ := exists_eq_smul_circleExp (w := w) fun e0 => (hΨ y hy).2 <| by
        subst e0
        rw [← e]
        exact mem_iUnion.2 ⟨l, (s, 0), ⟨trivial, mem_closedBall_self le_rfl⟩, rfl⟩
      have hne : r • (Circle.exp s : ℂ) ≠ 0 := smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
      rw [← hinj (hoff l t _ hne) hy ((hcompat l s t r hr).trans e)]
      refine mem_iUnion.2 ⟨l, (t, r • (Circle.exp s : ℂ)), ⟨trivial, ?_⟩, rfl⟩
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
      exact hn.symm.trans_le (mem_closedBall_zero_iff.1 hw)
  have hcont : ∀ y ∉ C, ContinuousAt Ψ y := fun y hy => (hΨ y hy).1.contMDiffAt.continuousAt
  -- near the boundary of the new tubes the two models agree
  have hgerm : ∀ y ∈ D, y ∉ interior D → g' =ᶠ[𝓝 y] f ∘ Ψ := by
    intro y hy hyi
    have hyC : y ∉ C := fun h => hyi (hcore h)
    have hev : g' =ᶠ[𝓝 y] g ∘ Ψ := by
      obtain ⟨l, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hy
      have hw1 := mem_closedBall_zero_iff.1 hw
      have hw2 : 1 / 2 < ‖w‖ := by
        by_contra! hle
        refine hyi (interior_maximal (fun x (hx : g' x < 0) =>
          ((hg'.eq_sublevel hρ).symm.subset hx.le : x ∈ D))
          (isOpen_lt hg'.contMDiff.continuous continuous_const) ?_)
        show g' (T' l (t, w)) < 0
        rw [hg'.eq_germ l t w (hw1.trans_lt hρ.2)]
        exact (tubeGerm_le ρ _).trans_lt (by nlinarith [hρ.1, norm_nonneg w])
      show ∀ᶠ x in 𝓝 (T' l (t, w)), g' x = g (Ψ x)
      rw [← map_nhds_tube hT' l (t, w), eventually_map]
      filter_upwards [(continuous_snd.norm.tendsto (t, w)).eventually
        (Ioo_mem_nhds hw2 (hw1.trans_lt hρ.2))] with p ⟨hp2, hp1⟩
      obtain ⟨t', v⟩ := p
      obtain ⟨s, r, hr, hn, rfl⟩ := exists_eq_smul_circleExp (w := v) fun e => by
        simp [e] at hp2
        linarith
      have hn' : ‖r • (Circle.exp t' : ℂ)‖ = r := by
        rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr.le]
      have hr2 : 1 / 4 ≤ r ^ 2 := by
        have : 1 / 2 < r := hn ▸ hp2
        nlinarith
      rw [hcompat l s t' r hr, hg'.eq_germ l _ _ hp1, 
        hg.eq_germ l s _ (by rw [hn']; exact hn ▸ hp1),
        tubeGerm_eq (by show 1 / 4 ≤ ‖r • (Circle.exp s : ℂ)‖ ^ 2; rw [hn]; exact hr2),
        tubeGerm_eq (by show 1 / 4 ≤ ‖r • (Circle.exp t' : ℂ)‖ ^ 2; rw [hn']; exact hr2)]
      simp only [hn, hn']
    exact hev.trans (((hcont y hyC).eventually (hf _ ((hD y hyC).1 hy))).mono fun x hx => hx.symm)
  set f' : M' → ℝ := fun y => if y ∈ D then g' y else f (Ψ y)
  have hin : ∀ y ∈ D, f' =ᶠ[𝓝 y] g' := fun y hy => by
    by_cases hyi : y ∈ interior D
    · filter_upwards [isOpen_interior.mem_nhds hyi] with x hx using if_pos (interior_subset hx)
    · filter_upwards [hgerm y hy hyi] with x hx
      by_cases h : x ∈ D
      · exact if_pos h
      · exact (if_neg h).trans hx.symm
  have hout : ∀ y ∉ D, f' =ᶠ[𝓝 y] f ∘ Ψ := fun y hy => by
    filter_upwards [(hclosed ρ).isOpen_compl.mem_nhds hy] with x hx using if_neg hx
  have hnC : ∀ y ∉ D, y ∉ C := fun y hy h => hy (interior_subset (hcore h))
  have hcrit : ∀ y ∉ D, (IsCriticalPoint (𝓡 3) f' y ↔ IsCriticalPoint (𝓡 3) f (Ψ y)) :=
    fun y hy => (isCriticalPoint_iff_of_eventuallyEq (hout y hy)).trans
      (isCriticalPoint_comp_isLocalDiffeomorphAt_iff (hΨ y (hnC y hy)).1
        (hfm.1.mdifferentiableAt (by simp)))
  have hfm' : IsMorseFunction (𝓡 3) f' := by
    refine ⟨fun y => ?_, fun y hy => ?_⟩
    · by_cases hyD : y ∈ D
      · exact (hgd'.contMDiff y).congr_of_eventuallyEq (hin y hyD)
      · exact ((hfm.1 _).comp y (hΨ y (hnC y hyD)).1.contMDiffAt).congr_of_eventuallyEq
          (hout y hyD)
    · by_cases hyD : y ∈ D
      · exact (hgd'.nondegenerate y hyD ((isCriticalPoint_iff_of_eventuallyEq (hin y hyD)).1
          hy)).congr_of_eventuallyEq (hin y hyD)
      · exact ((hfm.2 _ ((hcrit y hyD).1 hy)).comp_isLocalDiffeomorphAt
          (hΨ y (hnC y hyD)).1).congr_of_eventuallyEq (hout y hyD)
  -- the cut, made negative on the new tubes
  set O : Set M' := interior D ∪ Cᶜ ∩ Ψ ⁻¹' {x | k x < 0}
  have hO : IsOpen O := isOpen_interior.union (ContinuousOn.isOpen_inter_preimage
    (fun y hy => (hcont y hy).continuousWithinAt) (hclosed 0).isOpen_compl
    (isOpen_lt hs.cut.contMDiff.continuous continuous_const))
  have hneg : ∀ y ∈ D, y ∉ C → k (Ψ y) < 0 := fun y hy hyC => hDU ((hD y hyC).1 hy)
  have hDO : D ⊆ O := fun y hy => by
    by_cases hyC : y ∈ C
    exacts [.inl (hcore hyC), .inr ⟨hyC, hneg y hy hyC⟩]
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hO.isClosed_compl (hclosed ρ) (disjoint_left.2 fun y hy hyD => hy (hDO hyD))
  set k' : M' → ℝ := fun y => if y ∈ C then -1 else -χ y + (1 - χ y) * k (Ψ y)
  have hχD : ∀ y ∈ D, χ y = 1 := fun y hy => (hχ1.filter_mono (nhds_le_nhdsSet hy)).self_of_nhds
  have hkD : ∀ y ∈ D, k' y = -1 := fun y hy => by
    by_cases hyC : y ∈ C
    · exact if_pos hyC
    · simp [k', hyC, hχD y hy]
  have hk' : ∀ y ∉ C, k' =ᶠ[𝓝 y] fun x => -χ x + (1 - χ x) * k (Ψ x) := fun y hy => by
    filter_upwards [(hclosed 0).isOpen_compl.mem_nhds hy] with x hx using if_neg hx
  have hksm : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' := fun y => by
    by_cases hyC : y ∈ C
    · refine contMDiffAt_const.congr_of_eventuallyEq (f := fun _ => (-1 : ℝ)) ?_
      filter_upwards [isOpen_interior.mem_nhds (hcore hyC)] with x hx
      exact hkD x (interior_subset hx)
    · exact ((χ.contMDiff y).neg.add ((contMDiffAt_const.sub (χ.contMDiff y)).mul
        ((hs.cut.contMDiff _).comp y (hΨ y hyC).1.contMDiffAt))).congr_of_eventuallyEq (hk' y hyC)
  have hsame : ∀ y ∉ C, (k' y < 0 ↔ k (Ψ y) < 0) ∧ (k' y = 0 ↔ k (Ψ y) = 0) := fun y hy => by
    have e : k' y = -χ y + (1 - χ y) * k (Ψ y) := if_neg hy
    rcases (hχI y).1.eq_or_lt with h0 | h0
    · simp [e, ← h0]
    have hyO : k (Ψ y) < 0 := by
      by_contra hc
      have hyO : y ∉ O := fun h => h.elim
        (fun hi => hc (hneg y (interior_subset hi) hy)) fun h => hc h.2
      exact h0.ne' ((hχ0.filter_mono (nhds_le_nhdsSet hyO)).self_of_nhds)
    have h1 : (1 - χ y) * k (Ψ y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 (hχI y).2) hyO.le
    refine ⟨iff_of_true (by linarith) hyO, iff_of_false (by linarith) hyO.ne⟩
  set L : Set M' := {y | k' y = 0}
  have hLD : ∀ y ∈ L, y ∉ D := fun y (hy : k' y = 0) h => by linarith [hkD y h]
  have hLk : ∀ y ∈ L, k (Ψ y) = 0 := fun y hy => (hsame y (hnC y (hLD y hy))).2.1 hy
  have hLcrit : ∀ p, IsCriticalPoint (𝓡 3) f' p → p ∉ L := fun p hp hpL =>
    hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero _ ((hcrit p (hLD p hpL)).1 hp))
      (hLk p hpL)
  have hLnhds : ∀ y ∈ L, k' =ᶠ[𝓝 y] k ∘ Ψ := fun y hy => by
    have hyC := hnC y (hLD y hy)
    have hyO : y ∉ O := fun h => h.elim (fun hi => hLD y hy (interior_subset hi))
      fun h => (hLk y hy ▸ h.2 : (0 : ℝ) < 0).false
    filter_upwards [hk' y hyC, hχ0.filter_mono (nhds_le_nhdsSet hyO)] with x hx hx0
    simp [hx, hx0]
  obtain ⟨i, e, he, hdis, hdisL⟩ := hfm'.exists_normalCharts
    (isClosed_eq hksm.continuous continuous_const) hLcrit
  have : Finite {p // IsCriticalPoint (𝓡 3) f' p} := hfm'.finite_setOf_isCriticalPoint.to_subtype
  set X' : M' → E3 := VectorField.mpullback (𝓡 3) (𝓡 3) Ψ X
  have hinv : ∀ y ∉ C, (mfderiv (𝓡 3) (𝓡 3) Ψ y).IsInvertible ∧
      ∀ (u : M → ℝ), ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u →
        differential (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ Ψ) y (X' y) =
          differential (𝓡 3) 𝓘(ℝ, ℝ) u (Ψ y) (X (Ψ y)) := fun y hy => by
    have hd := (hΨ y hy).1
    have hi : (mfderiv (𝓡 3) (𝓡 3) Ψ y).IsInvertible :=
      ⟨hd.mfderivToContinuousLinearEquiv (by simp),
        IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe hd (by simp)⟩
    refine ⟨hi, fun u hu => ?_⟩
    show mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (u ∘ Ψ) y _ = _
    rw [mfderiv_comp y (hu.mdifferentiableAt (by simp)) (hd.mdifferentiableAt (by simp))]
    exact congrArg _ (hi.self_apply_inverse _)
  obtain ⟨Z, hZ, hZX, -⟩ := exists_linearField hfm'.1 (fun q => (he q).2.1) (fun q => q.2)
    (fun p hp => ⟨⟨p, hp⟩, rfl⟩) hdis (K := fun q => {q.1}) (fun q => isClosed_singleton)
    (fun q => singleton_subset_iff.2 (he q).2.1.mem_source) (fun q => rfl) hdisL X' fun x₀ hx₀ => by
      by_cases hxL : x₀ ∈ L
      · refine ⟨Dᶜ, (hclosed ρ).isOpen_compl.mem_nhds (hLD x₀ hxL), fun y => X' y, fun y hy => ?_,
          fun y hy => ⟨fun hyc => ?_, fun _ => rfl⟩⟩
        · exact (ContMDiffAt.mpullback_vectorField_preimage
            (hs.pseudoGradient.contMDiff_field (Ψ y))
            (hΨ y (hnC y hy)).1.contMDiffAt (hinv y (hnC y hy)).1 (by simp)).contMDiffWithinAt
        · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) f' y = differential (𝓡 3) 𝓘(ℝ, ℝ) (f ∘ Ψ) y from
            (hout y hy).mfderiv_eq, (hinv y (hnC y hy)).2 f hfm.1]
          exact hs.pseudoGradient.pos _ fun hc => hyc ((hcrit y hy).2 hc)
      · obtain ⟨W, hW, V, hV, hVp⟩ := exists_local_field_pos hfm'.1 hx₀
        exact ⟨_, inter_mem hW ((isClosed_eq hksm.continuous continuous_const).isOpen_compl.mem_nhds
          hxL), V, hV.mono inter_subset_left,
          fun y hy => ⟨fun _ => hVp y hy.1, fun hyL => absurd hyL hy.2⟩⟩
  have hset : {x | k' x < 0} = {y | y ∈ C ∨ Ψ y ∈ {x | k x < 0}} := by
    ext y
    by_cases hyC : y ∈ C
    · exact iff_of_true ((hkD y (interior_subset (hcore hyC))).trans_lt (by norm_num))
        (Or.inl hyC)
    · exact (hsame y hyC).1.trans ⟨Or.inr, fun h => h.resolve_left hyC⟩
  refine ⟨g', hg', f', hfm', hin, ⟨Z, k', ⟨hZ, ⟨hksm, fun y hy => ?_⟩, fun p hp => ?_⟩, hset⟩,
    hset ▸ fun y hy => (hkD y hy).trans_lt (by norm_num)⟩
  · rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) k' y = differential (𝓡 3) 𝓘(ℝ, ℝ) (k ∘ Ψ) y from
      (hLnhds y hy).mfderiv_eq, hZX hy, (hinv y (hnC y (hLD y hy))).2 k hs.cut.contMDiff]
    exact hs.cut.pos _ (hLk y hy)
  · by_cases hpD : p ∈ D
    · exact iff_of_true ((hkD p hpD).trans_lt (by norm_num))
        (hgd'.isLowCritical_of_mem hin hpD hp)
    · rw [(hsame p (hnC p hpD)).1, hs.neg_iff _ ((hcrit p hpD).1 hp),
        ← isLowCritical_comp_iff (hΨ p (hnC p hpD)).1 hfm.1]
      constructor <;> rintro ⟨-, P, hP⟩
      · exact ⟨hp, P, fun v hv => by
          rw [chartHessian_congr_of_eventuallyEq (hout p hpD)]; exact hP v hv⟩
      · exact ⟨(isCriticalPoint_iff_of_eventuallyEq (hout p hpD)).1 hp, P, fun v hv => by
          rw [← chartHessian_congr_of_eventuallyEq (hout p hpD)]; exact hP v hv⟩

end HandleCalculus

end
