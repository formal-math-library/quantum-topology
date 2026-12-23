import Canon.Lemmas.Legendrian.Desingularise
import Canon.Lemmas.Manifold.CurveCrossings
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv

/-!
# The double points of a desingularised front

For small `ε ≥ 0` the double points of the pushed front `t ↦ (x, z + ε x' y')` correspond one to
one to the double points of the front, with the same horizontal directions of the two branches
and the same order of their `y`-coordinates.

## Main definitions and results

* `Knot.Link.frontPoint`, `Knot.Link.frontDoublePoints`: the pushed front and its double points.
* `Knot.Link.finite_frontDoublePoints`: a generic front has finitely many double points.
* `Knot.Link.eventually_exists_bijOn_frontDoublePoints`: the correspondence.
-/

open scoped Manifold ContDiff Topology
open Diagram (SameParam)
open Filter Set

noncomputable section

namespace Knot.Link

variable {n : ℕ} (L : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n)

/-- The point `(x, z + ε x' y')` of the pushed front. -/
def frontPoint (ε : ℝ) (i : Fin n) (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[L i t 0, L.frontHeight ε i t]

/-- The double points of the pushed front. -/
def frontDoublePoints (ε : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {p | ∃ i j s t, L.frontPoint ε i s = p ∧ L.frontPoint ε j t = p ∧ ¬ SameParam i j s t}

/-- Two branches of the pushed front meet when their coordinates agree. -/
theorem frontPoint_eq_iff {ε : ℝ} {i j : Fin n} {s t : ℝ} :
    L.frontPoint ε i s = L.frontPoint ε j t ↔
      L i s 0 = L j t 0 ∧ L.frontHeight ε i s = L.frontHeight ε j t := by
  constructor
  · intro h
    exact ⟨by simpa [frontPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h,
      by simpa [frontPoint] using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h⟩
  · rintro ⟨h0, h1⟩
    rw [frontPoint, frontPoint, h0, h1]

/-- The point `(x, z)` of the front. -/
theorem frontPoint_zero_eq_iff {i j : Fin n} {s t : ℝ} :
    L.frontPoint 0 i s = L.frontPoint 0 j t ↔ L i s 0 = L j t 0 ∧ L i s 2 = L j t 2 := by
  simp [frontPoint_eq_iff]

/-- The pushed front is periodic. -/
theorem periodic_frontPoint (ε : ℝ) (i : Fin n) :
    Function.Periodic (L.frontPoint ε i) (2 * Real.pi) := fun t => by
  simp [frontPoint, L.periodic i t, L.periodic_frontHeight ε i t]

/-- The pushed front depends continuously on `ε` and the parameter. -/
theorem continuous_frontPoint (i : Fin n) :
    Continuous fun q : ℝ × ℝ => L.frontPoint q.1 i q.2 := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun c => ?_)
  fin_cases c
  · exact (L.contDiff_apply i 0).continuous.comp continuous_snd
  · exact L.continuous_frontHeight i

variable {L}
variable (hleg : ∀ i t, deriv (L i) t 2 = L i t 1 * deriv (L i) t 0)
variable (hcusp : ∀ i t, deriv (L i) t 0 = 0 → deriv (fun u => deriv (L i) u 0) t ≠ 0)
variable (hdouble : ∀ i j s t, L i s 0 = L j t 0 → L i s 2 = L j t 2 → ¬ SameParam i j s t →
  deriv (L i) s 0 ≠ 0)

include hleg hdouble

/-- At a double point of the front the pushed front has, for small `ε`, exactly one double point
nearby. -/
theorem exists_nhds_branch {i j : Fin n} {s₀ t₀ : ℝ}
    (h : L.frontPoint 0 i s₀ = L.frontPoint 0 j t₀) (hne : ¬ SameParam i j s₀ t₀) :
    ∃ W ∈ 𝓝 (s₀, t₀),
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ W, ∀ q' ∈ W,
        L.frontPoint ε i q.1 = L.frontPoint ε j q.2 →
        L.frontPoint ε i q'.1 = L.frontPoint ε j q'.2 → q = q') ∧
      ∀ V ∈ 𝓝 (s₀, t₀), ∀ᶠ ε in 𝓝 (0 : ℝ),
        ∃ q ∈ V, L.frontPoint ε i q.1 = L.frontPoint ε j q.2 := by
  obtain ⟨hx, hz⟩ := L.frontPoint_zero_eq_iff.1 h
  have ha := hdouble i j s₀ t₀ hx hz hne
  have hb := hdouble j i t₀ s₀ hx.symm hz.symm fun h' => hne h'.symm
  have hy := apply_one_ne_of_frontDouble hx hz hne
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, Φ = fun q => (q.1, L i q.2.1 0 - L j q.2.2 0,
      L.frontHeight q.1 i q.2.1 - L.frontHeight q.1 j q.2.2) := ⟨_, rfl⟩
  have hp1 : HasStrictFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.1) _ ((0 : ℝ), s₀, t₀) :=
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).fst
  have hp2 : HasStrictFDerivAt (fun q : ℝ × ℝ × ℝ => q.2.2) _ ((0 : ℝ), s₀, t₀) :=
    (hasStrictFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ × ℝ)).snd
  have hpi : ∀ c, HasStrictFDerivAt (fun q : ℝ × ℝ × ℝ => L i q.2.1 c) _ ((0 : ℝ), s₀, t₀) :=
    fun c =>
    ((L.contDiff_apply i c).contDiffAt.hasStrictDerivAt' (L.hasDerivAt_apply i c s₀)
      (by simp)).hasStrictFDerivAt.comp ((0 : ℝ), s₀, t₀)
      hp1
  have hpj : ∀ c, HasStrictFDerivAt (fun q : ℝ × ℝ × ℝ => L j q.2.2 c) _ ((0 : ℝ), s₀, t₀) :=
    fun c =>
    ((L.contDiff_apply j c).contDiffAt.hasStrictDerivAt' (L.hasDerivAt_apply j c t₀)
      (by simp)).hasStrictFDerivAt.comp ((0 : ℝ), s₀, t₀)
      hp2
  have hfst : HasStrictFDerivAt (fun q : ℝ × ℝ × ℝ => q.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)) ((0 : ℝ), s₀, t₀) := hasStrictFDerivAt_fst
  have hρi : HasStrictFDerivAt
      (fun q : ℝ × ℝ × ℝ => deriv (L i) q.2.1 0 * deriv (L i) q.2.1 1) _ ((0 : ℝ), s₀, t₀) :=
    (((L.contDiff_deriv_apply i 0).mul (L.contDiff_deriv_apply i 1)).contDiffAt.hasStrictDerivAt'
      ((L.hasDerivAt_deriv_apply i 0 s₀).mul (L.hasDerivAt_deriv_apply i 1 s₀))
      (by simp)).hasStrictFDerivAt.comp ((0 : ℝ), s₀, t₀)
      hp1
  have hρj : HasStrictFDerivAt
      (fun q : ℝ × ℝ × ℝ => deriv (L j) q.2.2 0 * deriv (L j) q.2.2 1) _ ((0 : ℝ), s₀, t₀) :=
    (((L.contDiff_deriv_apply j 0).mul (L.contDiff_deriv_apply j 1)).contDiffAt.hasStrictDerivAt'
      ((L.hasDerivAt_deriv_apply j 0 t₀).mul (L.hasDerivAt_deriv_apply j 1 t₀))
      (by simp)).hasStrictFDerivAt.comp ((0 : ℝ), s₀, t₀)
      hp2
  have hd : HasStrictFDerivAt Φ _ ((0 : ℝ), s₀, t₀) :=
    hΦ ▸ hfst.prodMk (((hpi 0).sub (hpj 0)).prodMk
    (((hpi 2).add (hfst.mul hρi)).sub ((hpj 2).add (hfst.mul hρj))))
  obtain ⟨A, hd, hA⟩ : ∃ A : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ,
      HasStrictFDerivAt Φ A ((0 : ℝ), s₀, t₀) ∧ Function.Injective A := by
    refine ⟨_, hd, (injective_iff_map_eq_zero _).2 ?_⟩
    rintro ⟨de, ds, dt⟩ hv
    simp [hleg, Prod.ext_iff] at hv
    obtain ⟨h1, h2, h3⟩ := hv
    rw [h1] at h3
    have hdt : (L i s₀ 1 - L j t₀ 1) * (dt * deriv (L j) t₀ 0) = 0 := by
      linear_combination h3 - L i s₀ 1 * h2
    have hdt0 : dt = 0 := by
      rcases mul_eq_zero.1 hdt with h' | h'
      · exact absurd (sub_eq_zero.1 h') hy
      · exact (mul_eq_zero.1 h').resolve_right hb
    refine Prod.ext h1 (Prod.ext ?_ hdt0)
    rw [hdt0] at h2
    simpa [ha] using h2
  obtain ⟨U, hU, hinj⟩ := hd.exists_nhds_injOn hA
  obtain ⟨U₁, hU₁, W, hW, hUW⟩ := mem_nhds_prod_iff.1 hU
  refine ⟨W, hW, ?_, fun V hV => ?_⟩
  · filter_upwards [hU₁] with ε hε q hq q' hq' he he'
    obtain ⟨e1, e2⟩ := L.frontPoint_eq_iff.1 he
    obtain ⟨e1', e2'⟩ := L.frontPoint_eq_iff.1 he'
    have := hinj (hUW (Set.mk_mem_prod hε hq)) (hUW (Set.mk_mem_prod hε hq'))
      (by simp [hΦ, e1, e2, e1', e2'])
    exact congrArg Prod.snd this
  · have hm := hd.map_nhds_eq_of_surj (LinearMap.range_eq_top.2
      ((LinearMap.injective_iff_surjective (f := (A : ℝ × ℝ × ℝ →ₗ[ℝ] ℝ × ℝ × ℝ))).1 hA))
    have h0 : Φ ((0 : ℝ), s₀, t₀) = (0, 0, 0) := by simp [hΦ, hx, hz]
    rw [h0] at hm
    have himg : Φ '' ((Set.univ : Set ℝ) ×ˢ V) ∈ 𝓝 ((0 : ℝ), (0 : ℝ), (0 : ℝ)) :=
      hm ▸ image_mem_map (prod_mem_nhds univ_mem hV)
    have hc : Continuous fun ε : ℝ => (ε, (0 : ℝ), (0 : ℝ)) := by fun_prop
    filter_upwards [hc.tendsto 0 himg] with ε hε
    obtain ⟨⟨e, q⟩, ⟨-, hq⟩, hqe⟩ := hε
    simp only [hΦ, Prod.mk.injEq, sub_eq_zero] at hqe
    obtain ⟨rfl, e1, e2⟩ := hqe
    exact ⟨q, hq, L.frontPoint_eq_iff.2 ⟨e1, e2⟩⟩

include hcusp

/-- A generic front has finitely many double points. -/
theorem finite_frontDoublePoints : (L.frontDoublePoints 0).Finite := by
  have hK : ∀ i j, {p : ℝ × ℝ | p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) ∧
      ¬ SameParam i j p.1 p.2 ∧ L.frontPoint 0 i p.1 = L.frontPoint 0 j p.2}.Finite := by
    intro i j
    have hloc : ∀ p : ℝ × ℝ, {q : ℝ × ℝ | ¬ SameParam i j q.1 q.2 →
        L.frontPoint 0 i q.1 = L.frontPoint 0 j q.2 → q = p} ∈ 𝓝 p := by
      intro p
      by_cases hsp : SameParam i j p.1 p.2
      · have ht : Tendsto (fun q : ℝ × ℝ => ((0 : ℝ), q)) (𝓝 p) (𝓝 (0, p)) :=
          Continuous.tendsto (by fun_prop) p
        filter_upwards [ht.eventually (eventually_sameParam_of_meet hleg hcusp hsp)]
          with q hq hne he
        obtain ⟨e1, e2⟩ := L.frontPoint_eq_iff.1 he
        exact absurd (hq le_rfl e1 e2) hne
      by_cases he0 : L.frontPoint 0 i p.1 = L.frontPoint 0 j p.2
      · obtain ⟨W, hW, hu, -⟩ := exists_nhds_branch hleg hdouble he0 hsp
        filter_upwards [hW] with q hq _ he
        exact hu.self_of_nhds q hq p (mem_of_mem_nhds hW) he he0
      · have hc1 : Continuous fun q : ℝ × ℝ => L.frontPoint 0 i q.1 :=
          (L.continuous_frontPoint i).comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.1)) (by fun_prop)
        have hc2 : Continuous fun q : ℝ × ℝ => L.frontPoint 0 j q.2 :=
          (L.continuous_frontPoint j).comp (f := fun q : ℝ × ℝ => ((0 : ℝ), q.2)) (by fun_prop)
        filter_upwards [(isOpen_ne_fun hc1 hc2).mem_nhds he0] with q hq _ he
        exact absurd he hq
    obtain ⟨F, -, hF⟩ := (isCompact_Icc.prod isCompact_Icc).elim_nhds_subcover
      (fun p : ℝ × ℝ => {q : ℝ × ℝ | ¬ SameParam i j q.1 q.2 →
        L.frontPoint 0 i q.1 = L.frontPoint 0 j q.2 → q = p}) fun p _ => hloc p
    refine F.finite_toSet.subset fun q hq => ?_
    obtain ⟨p, hp, hqp⟩ := Set.mem_iUnion₂.1 (hF hq.1)
    rw [hqp hq.2.1 hq.2.2]
    exact hp
  refine (Set.finite_iUnion fun i => Set.finite_iUnion fun j =>
    (hK i j).image fun q => L.frontPoint 0 i q.1).subset ?_
  rintro p ⟨i, j, s, t, hs, ht, hne⟩
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  refine Set.mem_iUnion.2 ⟨i, Set.mem_iUnion.2 ⟨j, (toIcoMod hp 0 s, toIcoMod hp 0 t),
    ⟨⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 s),
      Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 t)⟩, ?_, ?_⟩, ?_⟩⟩
  · rintro ⟨rfl, k, hk⟩
    refine hne ⟨rfl, k + toIcoDiv hp 0 s - toIcoDiv hp 0 t, ?_⟩
    simp only [toIcoMod, zsmul_eq_mul] at hk
    push_cast
    linarith
  · simp only [toIcoMod, (L.periodic_frontPoint 0 _).sub_zsmul_eq, hs, ht]
  · simp only [toIcoMod, (L.periodic_frontPoint 0 _).sub_zsmul_eq, hs]

/-- For small `ε ≥ 0` the double points of the pushed front correspond to those of the front,
branch by branch, with the same signs of `x'` and the same order of `y`. -/
theorem eventually_exists_bijOn_frontDoublePoints
    (htriple : ∀ i j k s t u, L i s 0 = L j t 0 → L i s 2 = L j t 2 → L j t 0 = L k u 0 →
      L j t 2 = L k u 2 → SameParam i j s t ∨ SameParam j k t u ∨ SameParam i k s u) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), 0 ≤ ε → ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      BijOn f (L.frontDoublePoints 0) (L.frontDoublePoints ε) ∧
      ∀ p ∈ L.frontDoublePoints 0, ∃ i j s t s' t',
        L.frontPoint 0 i s = p ∧ L.frontPoint 0 j t = p ∧ ¬ SameParam i j s t ∧
        L.frontPoint ε i s' = f p ∧ L.frontPoint ε j t' = f p ∧ ¬ SameParam i j s' t' ∧
        0 < (deriv (L i) s 0 * deriv (L j) t 0) * (deriv (L i) s' 0 * deriv (L j) t' 0) ∧
        0 < (L j t 1 - L i s 1) * (L j t' 1 - L i s' 1) := by
  have hfin := finite_frontDoublePoints hleg hcusp hdouble
  obtain ⟨U, hU, hdisj⟩ := hfin.t2_separation
  have hrep : ∀ p : L.frontDoublePoints 0, ∃ (i j : Fin n) (s t : ℝ), L.frontPoint 0 i s = p.1 ∧
      L.frontPoint 0 j t = p.1 ∧ ¬ SameParam i j s t := fun p => p.2
  choose I J S T hS hT hST using hrep
  have hbox : ∀ p, ∃ V ∈ 𝓝 (S p, T p),
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ V, ∀ q' ∈ V,
        L.frontPoint ε (I p) q.1 = L.frontPoint ε (J p) q.2 →
        L.frontPoint ε (I p) q'.1 = L.frontPoint ε (J p) q'.2 → q = q') ∧
      (∀ᶠ ε in 𝓝 (0 : ℝ), ∃ q ∈ V, L.frontPoint ε (I p) q.1 = L.frontPoint ε (J p) q.2) ∧
      ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ q ∈ V, L.frontPoint ε (I p) q.1 ∈ U p ∧
        0 < (deriv (L (I p)) (S p) 0 * deriv (L (J p)) (T p) 0) *
          (deriv (L (I p)) q.1 0 * deriv (L (J p)) q.2 0) ∧
        0 < (L (J p) (T p) 1 - L (I p) (S p) 1) * (L (J p) q.2 1 - L (I p) q.1 1) := by
    intro p
    have he := (hS p).trans (hT p).symm
    obtain ⟨W, hW, hu, hex⟩ := exists_nhds_branch hleg hdouble he (hST p)
    obtain ⟨hx, hz⟩ := L.frontPoint_zero_eq_iff.1 he
    have ha := hdouble _ _ _ _ hx hz (hST p)
    have hb := hdouble _ _ _ _ hx.symm hz.symm fun h' => hST p h'.symm
    have hy := apply_one_ne_of_frontDouble hx hz (hST p)
    have hc1 : Continuous fun q : ℝ × ℝ × ℝ => L.frontPoint q.1 (I p) q.2.1 :=
      (L.continuous_frontPoint (I p)).comp (f := fun q : ℝ × ℝ × ℝ => (q.1, q.2.1)) (by fun_prop)
    have hc2 : Continuous fun q : ℝ × ℝ × ℝ =>
        (deriv (L (I p)) (S p) 0 * deriv (L (J p)) (T p) 0) *
          (deriv (L (I p)) q.2.1 0 * deriv (L (J p)) q.2.2 0) :=
      continuous_const.mul (((L.contDiff_deriv_apply _ 0).continuous.comp
        (continuous_fst.comp continuous_snd)).mul ((L.contDiff_deriv_apply _ 0).continuous.comp
        (continuous_snd.comp continuous_snd)))
    have hc3 : Continuous fun q : ℝ × ℝ × ℝ =>
        (L (J p) (T p) 1 - L (I p) (S p) 1) * (L (J p) q.2.2 1 - L (I p) q.2.1 1) :=
      continuous_const.mul (((L.contDiff_apply _ 1).continuous.comp
        (continuous_snd.comp continuous_snd)).sub ((L.contDiff_apply _ 1).continuous.comp
        (continuous_fst.comp continuous_snd)))
    have h1 : {q : ℝ × ℝ × ℝ | L.frontPoint q.1 (I p) q.2.1 ∈ U p} ∈ 𝓝 (0, S p, T p) :=
      ((hU p).2.preimage hc1).mem_nhds (by
        show L.frontPoint 0 (I p) (S p) ∈ U p
        rw [hS p]
        exact (hU p).1)
    have h2 := (isOpen_lt continuous_const hc2).mem_nhds (x := (0, S p, T p))
      (mul_self_pos.2 (mul_ne_zero ha hb))
    have h3 := (isOpen_lt continuous_const hc3).mem_nhds (x := (0, S p, T p))
      (mul_self_pos.2 (sub_ne_zero.2 hy.symm))
    obtain ⟨A, hA, V, hV, hAV⟩ := mem_nhds_prod_iff.1 (inter_mem h1 (inter_mem h2 h3))
    refine ⟨W ∩ V, inter_mem hW hV, ?_, hex _ (inter_mem hW hV), ?_⟩
    · filter_upwards [hu] with ε hε q hq q' hq'
      exact hε q hq.1 q' hq'.1
    · filter_upwards [hA] with ε hε q hq
      exact hAV (Set.mk_mem_prod hε hq.2)
  choose V hV hu hex hgood using hbox
  have hsur : ∀ i j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ r ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi),
      0 ≤ ε → ¬ SameParam i j r.1 r.2 → L.frontPoint ε i r.1 = L.frontPoint ε j r.2 →
      ∃ p, ∃ q ∈ V p, L.frontPoint ε (I p) q.1 = L.frontPoint ε (J p) q.2 ∧
        L.frontPoint ε (I p) q.1 = L.frontPoint ε i r.1 := by
    intro i j
    refine (isCompact_Icc.prod isCompact_Icc).eventually_forall_of_forall_eventually
      fun r _ => ?_
    by_cases hsp : SameParam i j r.1 r.2
    · filter_upwards [eventually_sameParam_of_meet hleg hcusp hsp] with z hz hε hne he
      obtain ⟨e1, e2⟩ := L.frontPoint_eq_iff.1 he
      exact absurd (hz hε e1 e2) hne
    by_cases he0 : L.frontPoint 0 i r.1 = L.frontPoint 0 j r.2
    swap
    · have hc1 : Continuous fun z : ℝ × ℝ × ℝ => L.frontPoint z.1 i z.2.1 :=
        (L.continuous_frontPoint i).comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.1)) (by fun_prop)
      have hc2 : Continuous fun z : ℝ × ℝ × ℝ => L.frontPoint z.1 j z.2.2 :=
        (L.continuous_frontPoint j).comp (f := fun z : ℝ × ℝ × ℝ => (z.1, z.2.2)) (by fun_prop)
      filter_upwards [(isOpen_ne_fun hc1 hc2).mem_nhds (x := (0, r)) he0] with z hz _ _ he
      exact absurd he hz
    obtain ⟨p, hp⟩ : ∃ p : L.frontDoublePoints 0, p.1 = L.frontPoint 0 i r.1 :=
      ⟨⟨_, i, j, r.1, r.2, rfl, he0.symm, hsp⟩, rfl⟩
    -- the branch `(l, v)` through the point is one of the two chosen branches
    have hone : ∀ (l : Fin n) (v : ℝ), L.frontPoint 0 l v = p.1 →
        SameParam l (I p) v (S p) ∨ SameParam l (J p) v (T p) := by
      intro l v hv
      obtain ⟨a1, a2⟩ := L.frontPoint_zero_eq_iff.1 (hv.trans (hS p).symm)
      obtain ⟨b1, b2⟩ := L.frontPoint_zero_eq_iff.1 ((hS p).trans (hT p).symm)
      rcases htriple _ _ _ _ _ _ a1 a2 b1 b2 with h | h | h
      · exact Or.inl h
      · exact absurd h (hST p)
      · exact Or.inr h
    rcases hone i r.1 hp.symm with h | h <;>
      rcases hone j r.2 (he0.symm.trans hp.symm) with h' | h'
    · exact absurd (h.trans h'.symm) hsp
    · obtain ⟨rfl, k, hk⟩ := h
      obtain ⟨rfl, l, hl⟩ := h'
      have hc : Continuous fun z : ℝ × ℝ × ℝ =>
          (z.2.1 - k * (2 * Real.pi), z.2.2 - l * (2 * Real.pi)) := by fun_prop
      have hr : (r.1 - k * (2 * Real.pi), r.2 - l * (2 * Real.pi)) = (S p, T p) :=
        Prod.ext (by simp only; linarith) (by simp only; linarith)
      have ht := hc.tendsto (0, r)
      rw [hr] at ht
      filter_upwards [ht (hV p)] with z hz hε hne he
      refine ⟨p, _, hz, ?_, ?_⟩
      · simp only [(L.periodic_frontPoint _ _).sub_int_mul_eq, he]
      · simp only [(L.periodic_frontPoint _ _).sub_int_mul_eq]
    · obtain ⟨rfl, k, hk⟩ := h
      obtain ⟨rfl, l, hl⟩ := h'
      have hc : Continuous fun z : ℝ × ℝ × ℝ =>
          (z.2.2 - l * (2 * Real.pi), z.2.1 - k * (2 * Real.pi)) := by fun_prop
      have hr : (r.2 - l * (2 * Real.pi), r.1 - k * (2 * Real.pi)) = (S p, T p) :=
        Prod.ext (by simp only; linarith) (by simp only; linarith)
      have ht := hc.tendsto (0, r)
      rw [hr] at ht
      filter_upwards [ht (hV p)] with z hz hε hne he
      refine ⟨p, _, hz, ?_, ?_⟩
      · simp only [(L.periodic_frontPoint _ _).sub_int_mul_eq, he]
      · simp only [(L.periodic_frontPoint _ _).sub_int_mul_eq, he]
    · exact absurd (h.trans h'.symm) hsp
  have := hfin.to_subtype
  filter_upwards [eventually_all.2 hu, eventually_all.2 hex, eventually_all.2 hgood,
    eventually_all.2 fun i => eventually_all.2 (hsur i)] with ε hu hex hgood hsur hε
  choose Q hQ hQe using hex
  classical
  refine ⟨fun p => if h : p ∈ L.frontDoublePoints 0 then
    L.frontPoint ε (I ⟨p, h⟩) (Q ⟨p, h⟩).1 else p, ⟨fun p hp => ?_, fun p hp p' hp' he => ?_,
    ?_⟩, fun p hp => ?_⟩
  · simp only [dif_pos hp]
    refine ⟨_, _, _, _, rfl, (hQe ⟨p, hp⟩).symm, fun hsame => ?_⟩
    have h3 := (hgood _ _ (hQ ⟨p, hp⟩)).2.2
    obtain ⟨hij, k, hk⟩ := hsame
    rw [hij, show (Q ⟨p, hp⟩).1 = (Q ⟨p, hp⟩).2 + k * (2 * Real.pi) by linarith,
      show L (J ⟨p, hp⟩) ((Q ⟨p, hp⟩).2 + k * (2 * Real.pi)) = L (J ⟨p, hp⟩) (Q ⟨p, hp⟩).2 from
        (L.periodic _).int_mul k _, sub_self, mul_zero] at h3
    exact lt_irrefl _ h3
  · simp only [dif_pos hp, dif_pos hp'] at he
    have h1 := (hgood _ _ (hQ ⟨p, hp⟩)).1
    have h2 := (hgood _ _ (hQ ⟨p', hp'⟩)).1
    rw [← he] at h2
    exact hdisj.elim_set hp hp' _ h1 h2
  · rintro c ⟨i, j, s, t, hs, ht, hne⟩
    have hp : (0 : ℝ) < 2 * Real.pi := by positivity
    obtain ⟨p, q, hq, hqe, hqc⟩ := hsur i j (toIcoMod hp 0 s, toIcoMod hp 0 t)
      ⟨Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 s),
        Ico_subset_Icc_self (by simpa using toIcoMod_mem_Ico hp 0 t)⟩ hε (by
      rintro ⟨rfl, k, hk⟩
      refine hne ⟨rfl, k + toIcoDiv hp 0 s - toIcoDiv hp 0 t, ?_⟩
      simp only [toIcoMod, zsmul_eq_mul] at hk
      push_cast
      linarith) (by simp only [toIcoMod, (L.periodic_frontPoint ε _).sub_zsmul_eq, hs, ht])
    refine ⟨p.1, p.2, ?_⟩
    rw [hu p q hq _ (hQ p) hqe (hQe p)] at hqc
    simp only [dif_pos p.2, hqc, toIcoMod, (L.periodic_frontPoint ε _).sub_zsmul_eq, hs]
  · have h := hgood _ _ (hQ ⟨p, hp⟩)
    simp only [dif_pos hp]
    refine ⟨_, _, _, _, _, _, hS ⟨p, hp⟩, hT ⟨p, hp⟩, hST _, rfl, (hQe ⟨p, hp⟩).symm,
      fun hsame => ?_, h.2.1, h.2.2⟩
    obtain ⟨hij, k, hk⟩ := hsame
    have h3 := h.2.2
    rw [hij, show (Q ⟨p, hp⟩).1 = (Q ⟨p, hp⟩).2 + k * (2 * Real.pi) by linarith,
      show L (J ⟨p, hp⟩) ((Q ⟨p, hp⟩).2 + k * (2 * Real.pi)) = L (J ⟨p, hp⟩) (Q ⟨p, hp⟩).2 from
        (L.periodic _).int_mul k _, sub_self, mul_zero] at h3
    exact lt_irrefl _ h3

end Knot.Link
