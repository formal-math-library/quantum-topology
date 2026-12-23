/-
Cobordisms near the trivial one exist.
-/
import Canon.Lemmas.KnotContact.StandardRegular
import Canon.Lemmas.FurtherProofs.KnotContact.Cobordism.Interpolation
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.PulledBackCurves
import Canon.Lemmas.FurtherProofs.KnotContact.Compactness.TwoEndedFamily
import Canon.Lemmas.FurtherProofs.KnotContact.Generic.ConvergentStructures
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.CutoffLimits
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.NearTrivial
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.SmallDiffeomorphisms

/-!
# Cobordisms near the trivial one exist

Between two sequences of data with one limit there are cobordisms that tend to the trivial cobordism
of the limit.  Their maps are small diffeomorphisms, and their structures interpolate between those
of the ends where the covectors have length between `2` and `3`.

## Main results

* `KnotContact.tendstoSmoothlyOn_interpolate`: limits of interpolated structures.
* `KnotContact.exists_isNearTrivial_of_map`: those with given diffeomorphisms.
* `KnotContact.exists_isNearTrivial`: cobordisms near the trivial one.
-/

open Set Filter Topology
open scoped ContDiff Manifold

noncomputable section

namespace KnotContact

open Compactness (TendstoSmoothlyOn punctured isOpen_punctured fibreScaling)

/-- **Interpolated structures** between two sequences with one limit have the same limit. -/
theorem tendstoSmoothlyOn_interpolate {J J' : ℕ → Phase → Phase →L[ℝ] Phase}
    {J₀ : Phase → Phase →L[ℝ] Phase} {c : ℕ → Phase → ℝ}
    (hJ : ∀ n, ContDiffOn ℝ ∞ (J n) punctured) (hJ' : ∀ n, ContDiffOn ℝ ∞ (J' n) punctured)
    (hJ₀ : ContDiffOn ℝ ∞ J₀ punctured) (hcJ : ∀ n, ∀ x ∈ punctured, IsCompatible (J n x))
    (htJ : ∀ n, ∀ x ∈ punctured, IsTamed (J' n x)) (hcJ₀ : ∀ x ∈ punctured, IsCompatible (J₀ x))
    (hc : ∀ n, ContDiffOn ℝ ∞ (c n) punctured) (hcI : ∀ n x, c n x ∈ Icc (0 : ℝ) 1)
    (hb : ∀ k, ∀ x ∈ punctured, ∃ M, ∀ᶠ y in 𝓝 x, ∀ n, ‖iteratedFDeriv ℝ k (c n) y‖ ≤ M)
    (h : TendstoSmoothlyOn univ punctured J J₀) (h' : TendstoSmoothlyOn univ punctured J' J₀) :
    TendstoSmoothlyOn univ punctured (fun n x => interpolate (J n x) (c n x) (J n x) (J' n x))
      J₀ := by
  have hB : IsOpen {q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) |
      (q.2 + q.1).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (continuous_snd.add continuous_fst)
  have hB' : IsOpen {q : (Phase →L[ℝ] Phase) × (Phase →L[ℝ] Phase) |
      (ContinuousLinearMap.id ℝ Phase - q.2).IsInvertible} :=
    ContinuousLinearEquiv.isOpen.preimage (continuous_const.sub continuous_snd)
  have hm : ∀ n, MapsTo (fun x => (J n x, J' n x)) punctured {q | (q.2 + q.1).IsInvertible} :=
    fun n x hx => (hcJ n x hx).isInvertible_add (htJ n x hx)
  have h1 : IsSmoothLimit punctured (fun n x => cayley (J n x) (J' n x)) fun _ => 0 := by
    have h2 := (IsSmoothLimit.const hB contDiffOn_cayley).comp
      (.prodMk ⟨isOpen_punctured, hJ, hJ₀, h⟩ ⟨isOpen_punctured, hJ', hJ₀, h'⟩) hm
      fun x hx => (hcJ₀ x hx).isInvertible_add (hcJ₀ x hx).toIsTamed
    simpa only [cayley_self] using h2
  have h2 := tendstoSmoothlyOn_smul isOpen_punctured hc h1.contDiffOn hb h1.tendsto
  have h3 := ((IsSmoothLimit.const hB' contDiffOn_uncayley).comp
    (.prodMk ⟨isOpen_punctured, hJ, hJ₀, h⟩
      ⟨isOpen_punctured, fun n => (hc n).smul (h1.contDiffOn n), contDiffOn_const, h2⟩)
    (fun n x hx => (hcJ n x hx).isInvertible_sub_smul_cayley (htJ n x hx) (hcI n x))
    fun x _ => ⟨.refl ℝ Phase, (sub_zero _).symm⟩).tendsto
  simp only [uncayley_zero] at h3
  refine h3.congr isOpen_punctured fun n x _ => ?_
  rw [interpolate, combination_cayley_self]
  rfl

variable {J : Phase → Phase →L[ℝ] Phase}

theorem IsCylindrical.comp_fibreScaling (hJ : IsCylindrical J) {s : ℝ} (hs : 0 < s) {x : Phase}
    (hx : x ∈ punctured) : (J (scaleFibre s x)).comp (fibreScaling s) =
      (fibreScaling s).comp (J x) :=
  ContinuousLinearMap.ext fun v => hJ.apply_scale x s hx hs v

theorem IsCylindrical.pullBack_comp_fibreScaling (hJ : IsCylindrical J)
    (φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space) {s : ℝ} (hs : 0 < s) {x : Phase}
    (hx : x ∈ punctured) : (pullBack (cotangentLift φ) J (scaleFibre s x)).comp (fibreScaling s) =
      (fibreScaling s).comp (pullBack (cotangentLift φ) J x) := by
  refine ContinuousLinearMap.ext fun v =>
    Compactness.fderiv_cotangentLift_injective φ (scaleFibre s x) ?_
  change fderiv ℝ (cotangentLift φ) (scaleFibre s x)
      (pullBack (cotangentLift φ) J (scaleFibre s x) (scaleFibre s v)) =
    fderiv ℝ (cotangentLift φ) (scaleFibre s x) (scaleFibre s (pullBack (cotangentLift φ) J x v))
  rw [fderiv_pullBack_apply, Compactness.fderiv_cotangentLift_scaleFibre,
    Compactness.fderiv_cotangentLift_scaleFibre, fderiv_pullBack_apply,
    cotangentLift_scaleFibre]
  exact hJ.apply_scale _ s (cotangentLift_snd_ne_zero φ hx) hs _

/-- The cotangent lift of a diffeomorphism near the identity changes lengths by small factors. -/
theorem norm_cotangentLift_le {φ : Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space}
    (h : ∀ q, ‖fderiv ℝ φ q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) (x : Phase) :
    3 * ‖(cotangentLift φ x).2‖ ≤ 4 * ‖x.2‖ ∧ 4 * ‖x.2‖ ≤ 5 * ‖(cotangentLift φ x).2‖ := by
  set y := (cotangentLift φ x).2
  have h1 : ContinuousLinearMap.adjoint (fderiv ℝ φ x.1) y = x.2 :=
    (isInvertible_adjoint_fderiv φ x.1).self_apply_inverse x.2
  have h2 : ‖x.2 - y‖ ≤ 1 / 4 * ‖y‖ := by
    have h3 : x.2 - y =
        ContinuousLinearMap.adjoint (fderiv ℝ φ x.1 - ContinuousLinearMap.id ℝ Space) y := by
      rw [map_sub, ContinuousLinearMap.adjoint_id, sub_apply, h1]
      rfl
    rw [h3]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    gcongr
    exact h x.1
  have h4 := norm_sub_norm_le x.2 y
  have h5 := norm_sub_norm_le y x.2
  rw [norm_sub_rev] at h5
  constructor <;> linarith

/-- Maps that tend to the identity, and are the identity far away, are uniformly near it. -/
theorem eventually_norm_fderiv_sub_le {φ : ℕ → Space → Space} {R : ℝ}
    (hR : ∀ n q, R ≤ ‖q‖ → φ n q = q) (h : TendstoSmoothlyOn univ univ φ id) :
    ∀ᶠ n in atTop, ∀ q, ‖fderiv ℝ (φ n) q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4 := by
  have h1 := h.tendstoLocallyUniformlyOn_fderivWithin uniqueDiffOn_univ
  rw [univ_inter, tendstoLocallyUniformlyOn_iff_forall_isCompact isOpen_univ] at h1
  have h2 := Metric.tendstoUniformlyOn_iff.1 (h1 _ (subset_univ _)
    (isCompact_closedBall (0 : Space) R)) (1 / 4) (by norm_num)
  filter_upwards [h2] with n hn q
  by_cases hq : ‖q‖ ≤ R
  · have h3 := hn q (by simpa using hq)
    rw [fderivWithin_univ, fderivWithin_univ, fderiv_id, dist_comm, dist_eq_norm] at h3
    exact h3.le
  · have h3 : φ n =ᶠ[𝓝 q] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds (not_le.1 hq))] with
        q' hq'
      exact hR n q' hq'.le
    rw [h3.fderiv_eq, fderiv_id, sub_self, norm_zero]
    norm_num

variable {K K' : ℕ → SpaceKnot} {K₀ : SpaceKnot} {p p' : ℕ → Space} {p₀ : Space}
  {J J' : ℕ → Phase → Phase →L[ℝ] Phase} {J₀ : Phase → Phase →L[ℝ] Phase}

/-- **Small diffeomorphisms give cobordisms near the trivial one.** -/
theorem exists_isNearTrivial_of_map {φ : ℕ → Space ≃ₘ⟮𝓘(ℝ, Space), 𝓘(ℝ, Space)⟯ Space} {R₁ : ℝ}
    (hR₁ : ∀ n q, R₁ ≤ ‖q‖ → φ n q = q) (hφ : TendstoSmoothlyOn univ univ (fun n => ⇑(φ n)) id)
    (hφK : ∀ n s, φ n (K n 0 s) = K' n 0 s) (hφp : ∀ n, φ n (p n) = p' n)
    (hφd : ∀ n q, ‖fderiv ℝ (φ n) q - ContinuousLinearMap.id ℝ Space‖ ≤ 1 / 4) {R : ℝ}
    (hJ : ∀ n, IsAdmissible (J n)) (hJ' : ∀ n, IsAdmissible (J' n)) (hJ₀ : IsAdmissible J₀)
    (h : StructureTendsto R J J₀) (h' : StructureTendsto R J' J₀) :
    ∃ (R' : ℝ) (C : ∀ n, Cobordism (K n) (p n) (J n) (K' n) (p' n) (J' n)),
      IsNearTrivial C R' J₀ ∧ ∀ n, (C n).map = φ n := by
  have hlift : ∀ n, ∀ x : Phase, 3 * ‖(cotangentLift (φ n) x).2‖ ≤ 4 * ‖x.2‖ ∧
      4 * ‖x.2‖ ≤ 5 * ‖(cotangentLift (φ n) x).2‖ := fun n => norm_cotangentLift_le (hφd n)
  choose C hCφ hCr hCJ using fun n => exists_cobordism_interpolate (hJ n).1 (hJ' n).1
    (hJ n).2 (hJ' n).2 (φ n) (hφK n) (hφp n) ⟨R₁, hR₁ n⟩ (r := 4)
    (fun x hx => by linarith [(hlift n x).1]) (χ := fun x => lengthCutoff x.2)
    (contDiff_lengthCutoff.comp contDiff_snd) (fun x => lengthCutoff_mem x.2)
    (fun x hx => lengthCutoff_of_le (by linarith)) fun x hx =>
      lengthCutoff_of_ge (by linarith [(hlift n x).1])
  obtain ⟨R₀, hR₀⟩ := hJ₀.2
  have hcJ : ∀ n, ∀ x ∈ punctured, IsCompatible (J n x) := fun n x hx => (hJ n).1.isCompatible hx
  have htJ : ∀ n, ∀ x ∈ punctured, IsTamed (pullBack (cotangentLift (φ n)) (J' n) x) :=
    fun n x hx => isTamed_pullBack _ ((hJ' n).1.isTamed (cotangentLift_snd_ne_zero _ hx))
  refine ⟨max (max R₀ R) (R₁ + 1), C, ⟨?_, fun s hs => ?_, fun n x hx hx2 => ?_,
    fun n x hx3 => ?_, hCr, fun n x hx hxR => ?_⟩, hCφ⟩
  · simpa only [hCφ] using hφ
  · have h1 := tendstoSmoothlyOn_interpolate
      (J' := fun n => pullBack (cotangentLift (φ n)) (J' n))
      (c := fun n x => lengthCutoff (s n • x.2)) (fun n => (hJ n).1.contDiffOn)
      (fun n => contDiffOn_pullBack _ (hJ' n).1.contDiffOn) hJ₀.1.contDiffOn hcJ htJ
      (fun x hx => hJ₀.1.isCompatible hx)
      (fun n => (contDiff_lengthCutoff_smul (s n)).contDiffOn)
      (fun n x => lengthCutoff_mem _)
      (fun k x hx => (exists_norm_iteratedFDeriv_lengthCutoff_smul_le k hx).imp fun M hM =>
        hM.mono fun y hy n => hy (s n) (hs n))
      h.tendstoSmoothlyOn
      (tendstoSmoothlyOn_pullBack hφ (fun n => (hJ' n).1.contDiffOn) hJ₀.1.contDiffOn
        h'.tendstoSmoothlyOn)
    refine h1.congr isOpen_punctured fun n x hx => ?_
    have hsx : scaleFibre (s n) x ∈ punctured := smul_ne_zero (hs n).ne' hx
    have h2 := interpolate_comp (hcJ n x hx) (hcJ n _ hsx) (htJ n x hx) (htJ n _ hsx)
      (lengthCutoff_mem (s n • x.2)) ((hJ n).1.comp_fibreScaling (hs n) hx)
      ((hJ' n).1.pullBack_comp_fibreScaling (φ n) (hs n) hx)
    beta_reduce
    rw [hCJ]
    refine ContinuousLinearMap.ext fun v => ?_
    refine (?_ : _ = fibreScaling (s n)⁻¹ (fibreScaling (s n) _)).trans
      (congrArg (fibreScaling (s n)⁻¹) (DFunLike.congr_fun h2 v).symm)
    simp [Compactness.fibreScaling_apply, scaleFibre, smul_smul, (hs n).ne']
  · rw [hCJ, lengthCutoff_of_le hx2, (hcJ n x hx).interpolate_zero (hcJ n x hx).toIsTamed]
  · have hx : x ∈ punctured := fun h0 => by
      rw [h0, norm_zero] at hx3
      linarith
    rw [hCJ, lengthCutoff_of_ge hx3, (hcJ n x hx).interpolate_one (htJ n x hx), hCφ]
  · have hx1 : R₁ < ‖x.1‖ := by linarith [le_max_right (max R₀ R) (R₁ + 1)]
    have h1 : φ n =ᶠ[𝓝 x.1] id := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx1)] with q hq
      exact hR₁ _ q hq.le
    have h2 : R ≤ ‖x.1‖ := ((le_max_right _ _).trans (le_max_left _ _)).trans hxR
    refine ⟨by rw [hCφ, hR₁ _ _ hx1.le], fun v => ?_⟩
    rw [hCJ, pullBack_cotangentLift_of_eventuallyEq h1, h'.far _ x hx h2, ← h.far n x hx h2,
      (hcJ n x hx).interpolate_self (hcJ n x hx).toIsTamed, h.far _ x hx h2]
    exact hR₀ x hx (((le_max_left _ _).trans (le_max_left _ _)).trans hxR) v

/-- **Between two sequences of data with one limit there are cobordisms near the trivial one.** -/
theorem exists_isNearTrivial (hK : KnotTendsto K K₀) (hK' : KnotTendsto K' K₀)
    (hp : Tendsto p atTop (𝓝 p₀)) (hp' : Tendsto p' atTop (𝓝 p₀)) (h₀ : ∀ s, K₀ 0 s ≠ p₀) {R : ℝ}
    (hJ : ∀ n, IsAdmissible (J n)) (hJ' : ∀ n, IsAdmissible (J' n)) (hJ₀ : IsAdmissible J₀)
    (h : StructureTendsto R J J₀) (h' : StructureTendsto R J' J₀) :
    ∃ (R' : ℝ) (N : ℕ) (C : ∀ n, Cobordism (K (n + N)) (p (n + N)) (J (n + N)) (K' (n + N))
      (p' (n + N)) (J' (n + N))), IsNearTrivial C R' J₀ := by
  obtain ⟨R₁, φ, hR₁, hφ, hmap⟩ := exists_diffeomorph_tendsto hK hK' hp hp' h₀
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hmap.and (eventually_norm_fderiv_sub_le hR₁ hφ))
  have hN' n := hN (n + N) (Nat.le_add_left _ _)
  have hadd := tendsto_add_atTop_nat N
  obtain ⟨R', C, hC, -⟩ := exists_isNearTrivial_of_map (fun n => hR₁ (n + N)) (hφ.comp hadd)
    (fun n => (hN' n).1.1) (fun n => (hN' n).1.2) (fun n => (hN' n).2) (fun n => hJ (n + N))
    (fun n => hJ' (n + N)) hJ₀ (h.comp hadd) (h'.comp hadd)
  exact ⟨R', N, C, hC⟩

end KnotContact
