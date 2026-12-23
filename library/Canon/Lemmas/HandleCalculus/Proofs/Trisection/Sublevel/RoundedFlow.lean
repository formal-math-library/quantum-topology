/-
Rounded hollow balls and the flows of planar systems.
-/
import Canon.Bridge.Proofs.Kirby.Dotted.Exists.Region
import Canon.Lemmas.HandleCalculus.Flow.Domain
import Canon.Lemmas.HandleCalculus.Model.Rounded
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits

/-!
# Rounded hollow balls and flows

A flow on space that leaves all the stretched spheres outwards and runs into the holes crosses
the boundary of a rounded hollow ball outwards, if the rounding is narrow enough.

## Main results

* `HandleCalculus.Trisect.isOutwardDomain_sublevel`: the sublevel of a function increasing along
  the flow at its zeros.
* `HandleCalculus.Trisect.exists_rounded_outward`: the narrow rounded hollow ball.
-/

noncomputable section

open Set Filter Function Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus.Trisect

/-- Four-dimensional Euclidean space. -/
private abbrev E4 := EuclideanSpace ℝ (Fin 4)

/-- The sublevel of a smooth function that increases along the orbits at its zeros is crossed
outwards. -/
theorem isOutwardDomain_sublevel {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ F H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {φ : ℝ → M → M} {g : M → ℝ} (hg : ContMDiff I 𝓘(ℝ) ∞ g)
    (hpos : ∀ x, g x = 0 → ∃ d > 0, HasDerivAt (fun t => g (φ t x)) d 0) :
    IsOutwardDomain I φ {x | g x ≤ 0} where
  isClosed := isClosed_le hg.continuous continuous_const
  exists_defining x hx := by
    have h0 : g x = 0 := frontier_le_subset_eq hg.continuous continuous_const hx
    exact ⟨g, hg x, h0, Eventually.of_forall fun y => ⟨hg.continuous.continuousAt, Iff.rfl⟩,
      hpos x h0⟩

variable {k : ℕ} {c : Fin k → ℂ} {ε : ℝ} {Y : E4 → E4} {ψ : ℝ → E4 → E4}

/-- For narrow roundings of a hollow ball the rounded height increases along the flow where it
vanishes, and it is negative inside all the open squeezed hollow balls. -/
theorem exists_rounded_outward (hconf : Kirby.IsDotConfiguration (range c) ε) (hc : Injective c)
    (hY : Continuous Y) (hψ : IsFlowOf ψ Y)
    (hout : ∀ η p, Kirby.stretchSq η p = 1 → ∃ d > 0,
      HasDerivAt (fun t => Kirby.stretchSq η (ψ t p)) d 0)
    (hin : ∀ p i, ‖Kirby.secondCoord p - c i‖ = ε → ∃ d < 0,
      HasDerivAt (fun t => ‖Kirby.secondCoord (ψ t p) - c i‖ ^ 2) d 0) :
    ∃ ℓ, Rounded.IsWidth c ε ℓ ∧
      (∀ p, Rounded.height c ε ℓ p = 0 →
        ∃ d > 0, HasDerivAt (fun t => Rounded.height c ε ℓ (ψ t p)) d 0) ∧
      (∀ p, Rounded.height c ε ℓ p ≤ 0 → p ∈ Kirby.squeezedHollow c ε 1) ∧
      ∀ p, (∀ η, p ∈ Kirby.openSqueezedHollow c ε η) → Rounded.height c ε ℓ p < 0 := by
  obtain ⟨-, hε, hlt', hsep'⟩ := hconf
  have hlt : ∀ i, ‖c i‖ + ε < 1 := fun i => hlt' _ (mem_range_self i)
  have hsep : ∀ i j, i ≠ j → 2 * ε < ‖c i - c j‖ := fun i j hij =>
    hsep' _ (mem_range_self i) _ (mem_range_self j) fun e => hij (hc e)
  have hw := Rounded.contDiff_secondCoord
  have hdiff : ∀ {u : E4 → ℝ}, ContDiff ℝ ∞ u → ∀ p,
      HasDerivAt (fun t => u (ψ t p)) (fderiv ℝ u p (Y p)) 0 := fun {u} hu p => by
    have h := hψ.hasDerivAt_comp (hu.contMDiff.mdifferentiable (by simp)) p 0
    rw [hψ.map_zero, differential, mfderiv_eq_fderiv] at h
    exact h
  set S : Fin k → E4 → ℝ := fun i p => ‖Kirby.secondCoord p - c i‖ ^ 2 - ε ^ 2
  have hS : ∀ i, ContDiff ℝ ∞ (S i) := fun i =>
    ((hw.sub contDiff_const).norm_sq ℝ).sub contDiff_const
  -- the orbits run into the holes on a shell about each of them
  have hshell : ∀ i, ∀ᶠ ℓ in 𝓝[>] (0 : ℝ), ∀ p ∈ Kirby.squeezedHollow c ε 1, S i p ≤ ℓ →
      fderiv ℝ (S i) p (Y p) < 0 := fun i => by
    set K := Kirby.squeezedHollow c ε 1 ∩ {p | 0 ≤ fderiv ℝ (S i) p (Y p)}
    have hK : IsCompact K := (Kirby.isCompact_squeezedHollow one_pos le_rfl).inter_right
      (isClosed_le continuous_const (((hS i).continuous_fderiv (by simp)).clm_apply hY))
    have hpos : ∀ p ∈ K, 0 < S i p := fun p hp => by
      have h1 : 0 ≤ S i p := sub_nonneg.2 (pow_le_pow_left₀ hε.le (hp.1.2 i) 2)
      refine h1.lt_of_ne fun he => ?_
      have hi : ‖Kirby.secondCoord p - c i‖ = ε :=
        (pow_left_inj₀ (norm_nonneg _) hε.le two_ne_zero).1 (sub_eq_zero.1 he.symm)
      obtain ⟨d, hd, hder⟩ := hin p i hi
      have e := (hdiff (hS i) p).unique (hder.sub_const (ε ^ 2))
      exact hd.not_ge (e ▸ hp.2)
    rcases K.eq_empty_or_nonempty with hKe | hKn
    · exact Eventually.of_forall fun ℓ p hp _ => not_le.1 fun h =>
        (eq_empty_iff_forall_notMem.1 hKe) p ⟨hp, h⟩
    obtain ⟨m, hm, hmin⟩ := hK.exists_isMinOn hKn (hS i).continuous.continuousOn
    filter_upwards [(eventually_lt_nhds (hpos m hm)).filter_mono nhdsWithin_le_nhds]
      with ℓ hℓ p hp hpℓ
    exact not_le.1 fun h => ((show S i m ≤ S i p from hmin ⟨hp, h⟩).trans hpℓ).not_gt hℓ
  obtain ⟨ℓ, hℓ, hℓin⟩ :=
    ((Rounded.eventually_isWidth hε hlt hsep).and (eventually_all.2 hshell)).exists
  have hball : ∀ p, Rounded.height c ε ℓ p ≤ 0 → p ∈ Kirby.squeezedHollow c ε 1 := by
    intro p hp
    obtain ⟨hW, hhole, hθ, hP⟩ := Rounded.bounds hℓ hp
    refine ⟨?_, hhole⟩
    have hA : p 0 ^ 2 + p 1 ^ 2 ≤
        (1 - ‖Kirby.secondCoord p‖ ^ 2) * ∏ i, Rounded.ramp ℓ (S i p) := sub_nonpos.1 hp
    have h1 : 0 ≤ 1 - ‖Kirby.secondCoord p‖ ^ 2 :=
      sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hW)
    have h2 := mul_le_of_le_one_right h1 hP
    rw [Kirby.stretchSq, one_pow, div_one]
    linarith
  refine ⟨ℓ, hℓ, fun p hp => ?_, hball, fun p hp => ?_⟩
  · obtain ⟨hW, hhole, hθ, hP⟩ := Rounded.bounds hℓ hp.le
    have hpb := hball p hp.le
    have hA0 : ContDiff ℝ ∞ fun q : E4 => q 0 ^ 2 + q 1 ^ 2 :=
      (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).pow 2).add
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff).pow 2)
    set a := fderiv ℝ (fun q : E4 => q 0 ^ 2 + q 1 ^ 2) p (Y p)
    set b := fderiv ℝ (fun q : E4 => ‖Kirby.secondCoord q‖ ^ 2) p (Y p)
    set L : Fin k → ℝ := fun i => fderiv ℝ (S i) p (Y p)
    set θ : Fin k → ℝ := fun i => Rounded.ramp ℓ (S i p)
    set θ' : Fin k → ℝ := fun i => deriv (Rounded.ramp ℓ) (S i p) * L i
    have ha : HasDerivAt (fun t => ψ t p 0 ^ 2 + ψ t p 1 ^ 2) a 0 := hdiff hA0 p
    have hb : HasDerivAt (fun t => ‖Kirby.secondCoord (ψ t p)‖ ^ 2) b 0 :=
      hdiff (hw.norm_sq ℝ) p
    have hprod : HasDerivAt (fun t => ∏ i, Rounded.ramp ℓ (S i (ψ t p)))
        (∑ i, (∏ j ∈ Finset.univ.erase i, θ j) * θ' i) 0 := by
      have h := HasDerivAt.fun_finsetProd (u := Finset.univ)
        fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) =>
          (((Rounded.contDiff_ramp ℓ).differentiable (by simp)
            (S i p)).hasDerivAt.comp_of_eq (0 : ℝ) (hdiff (hS i) p) (by rw [hψ.map_zero]))
      simpa [θ, θ', L, hψ.map_zero] using h
    have hd := ha.sub (((hasDerivAt_const (0 : ℝ) (1 : ℝ)).sub hb).mul hprod)
    simp only [Pi.sub_apply, hψ.map_zero, zero_sub] at hd
    refine ⟨_, ?_, hd⟩
    have hsum : ∑ i, (∏ j ∈ Finset.univ.erase i, θ j) * θ' i ≤ 0 := by
      refine Finset.sum_nonpos fun i _ =>
        mul_nonpos_of_nonneg_of_nonpos (Finset.prod_nonneg fun j _ => hθ j) ?_
      have hs : 0 ≤ S i p := sub_nonneg.2 (pow_le_pow_left₀ hε.le (hhole i) 2)
      rcases le_or_gt (S i p) ℓ with h | h
      · exact mul_nonpos_of_nonneg_of_nonpos
          ((Rounded.deriv_ramp hℓ.1 _).1 hs) (hℓin i p hpb h).le
      · simp [θ', (Rounded.deriv_ramp hℓ.1 _).2.1 h]
    set W := ‖Kirby.secondCoord p‖ ^ 2 with hWdef
    have hW1 : 0 ≤ 1 - W := sub_nonneg.2 (pow_le_one₀ (norm_nonneg _) hW)
    have hA : p 0 ^ 2 + p 1 ^ 2 = (1 - W) * ∏ i, θ i := sub_eq_zero.1 hp
    rcases (Finset.prod_nonneg fun i (_ : i ∈ (Finset.univ : Finset (Fin k))) => hθ i).eq_or_lt
      with hP0 | hP0
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 hP0.symm
      have hsi : S i p = 0 := (Rounded.ramp_bounds hℓ.1 _).2.2.2 hi
      have hrest : ∏ j ∈ Finset.univ.erase i, θ j = 1 := Finset.prod_eq_one fun j hj =>
        Rounded.ramp_one hℓ.1
          (hℓ.2.1 i j (Finset.ne_of_mem_erase hj).symm _ (hsi.trans_lt hℓ.1)).le
      have hWlt : W < 1 := pow_lt_one₀ (norm_nonneg _) (hℓ.2.2 i _ (hsi.trans_lt hℓ.1)) two_ne_zero
      have hi' : θ' i < 0 := by
        simp only [θ', (Rounded.deriv_ramp hℓ.1 _).2.2 (hsi ▸ half_pos hℓ.1)]
        exact mul_neg_of_pos_of_neg (one_div_pos.2 hℓ.1) (hℓin i p hpb (hsi ▸ hℓ.1.le))
      have hsum' : ∑ j, (∏ l ∈ Finset.univ.erase j, θ l) * θ' j = θ' i := by
        rw [Finset.sum_eq_single i (fun j _ hji => ?_) (by simp), hrest, one_mul]
        rw [Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hji.symm, Finset.mem_univ i⟩) hi, zero_mul]
      rw [← hP0, mul_zero] at hA
      have hp0 : p 0 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have hp1 : p 1 = 0 := by nlinarith [sq_nonneg (p 0), sq_nonneg (p 1)]
      have ha0 : a = 0 := by
        have h := ((hdiff (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff p).fun_pow 2).add
          ((hdiff (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff p).fun_pow 2)
        have := ha.unique h
        simpa [hψ.map_zero, hp0, hp1] using this
      rw [hsum', show (∏ i, θ i) = 0 from hP0.symm, ha0]
      nlinarith
    · set η := Real.sqrt (∏ i, θ i)
      have hη : η ^ 2 = ∏ i, θ i := Real.sq_sqrt hP0.le
      have hst : Kirby.stretchSq η p = 1 := by
        rw [Kirby.stretchSq, hη, hA, mul_div_cancel_right₀ _ hP0.ne']
        ring
      obtain ⟨d, hd0, hder⟩ := hout η p hst
      have e := hder.unique ((ha.div_const (η ^ 2)).add hb)
      rw [e, hη] at hd0
      have key : 0 < a + (∏ i, θ i) * b := by
        have := mul_pos hP0 hd0
        rwa [mul_add, mul_div_cancel₀ _ hP0.ne'] at this
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hW1 hsum]
  · have hs : ∀ i, 0 < S i p := fun i =>
      sub_pos.2 (pow_lt_pow_left₀ ((hp 1).2 i) hε.le two_ne_zero)
    have hP0 : 0 < ∏ i, Rounded.ramp ℓ (S i p) :=
      Finset.prod_pos fun i _ => (Rounded.ramp_bounds hℓ.1 _).2.1 (hs i)
    have h := (hp (Real.sqrt (∏ i, Rounded.ramp ℓ (S i p)))).1
    rw [Kirby.stretchSq, Real.sq_sqrt hP0.le, ← lt_sub_iff_add_lt, div_lt_iff₀ hP0] at h
    exact sub_neg.2 h

end HandleCalculus.Trisect

end
