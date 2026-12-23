/-
Ratios of meromorphic spinors.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.Szego.Column

/-!
# Ratios of meromorphic spinors

Two meromorphic spinors that span the same line differ by a meromorphic function on the surface.
Its product with a differential does not have exactly one simple pole.  So two columns of the Szegő
kernel of an irreducible bundle on a surface of genus two, with poles at points in general position,
do not span the same line everywhere.

## Main results

* `FurtherTheory.Faithful.false_of_simple_pole`
* `FurtherTheory.Faithful.IsSzegoKernel.ae_wedge_ne_zero`
-/

open Complex MeasureTheory Set Filter Topology
open UpperHalfPlane (upperHalfPlaneSet isOpen_upperHalfPlaneSet)
open LowDimensionalTopology.TwistedHodge QuantumRep.SUn
open scoped ComplexConjugate MatrixGroups

noncomputable section

namespace FurtherTheory.Faithful

variable {Γ : Type*} [Group Γ] {ι : Γ →* SL(2, ℝ)} {ρ : Γ →* Matrix.specialUnitaryGroup (Fin 2) ℂ}
  {x z : ℂ}

/-- **A meromorphic form does not have exactly one simple pole.** -/
theorem false_of_simple_pole (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) {q : ℂ → ℂ}
    (hm : MeromorphicOn q upperHalfPlaneSet)
    (hinv : ∀ γ, ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x,
      q (moebius (ι γ) z) * deriv (moebius (ι γ)) z = q z)
    (hx : x ∈ upperHalfPlaneSet) (h1 : meromorphicOrderAt q x = (-1 : ℤ))
    (h0 : ∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) x ≠ z) → 0 ≤ meromorphicOrderAt q z) :
    False := by
  have hloc : ∀ z ∈ upperHalfPlaneSet, ∃ r : ℂ, (∃ s, AnalyticAt ℂ s z ∧
      ∀ᶠ w in 𝓝[≠] z, q w = r / (w - z) + s w) ∧ (r ≠ 0 ↔ ∃ γ, moebius (ι γ) x = z) := by
    intro z hz
    by_cases hn : ∀ γ, moebius (ι γ) x ≠ z
    · obtain ⟨g, hg, hgq⟩ := (hm z hz).meromorphicOrderAt_nonneg_iff.1 (h0 z hz hn)
      exact ⟨0, ⟨g, hg, hgq.mono fun w hw => by rw [hw, zero_div, zero_add]⟩, by simpa using hn⟩
    · push Not at hn
      have h2 : meromorphicOrderAt q z = (-1 : ℤ) := by
        obtain ⟨γ, rfl⟩ := hn
        obtain ⟨h3, h4⟩ := analyticAt_moebius (ι γ) hx
        rw [← meromorphicOrderAt_comp_of_deriv_ne_zero h3 h4, ← h1,
          ← meromorphicOrderAt_mul_of_ne_zero h3.deriv h4]
        refine meromorphicOrderAt_congr ((hinv γ x hx).mono fun w hw => ?_)
        rw [← hw]
        exact mul_comm _ _
      obtain ⟨g, hg, hg0, hgq⟩ := (meromorphicOrderAt_eq_int_iff (hm z hz)).1 h2
      exact ⟨g z, exists_simplePole hg (analyticAt_const (v := 0)) (hgq.mono fun w hw => by
        rw [hw, zpow_neg_one, smul_eq_mul, add_zero]), by simpa [hg0] using hn⟩
  choose! r hr hr' using hloc
  have := sum_residue_eq_zero_of_eventually (F := {x}) h
    (fun y hy => Finset.mem_singleton.1 hy ▸ hx)
    (fun y hy w hw γ he => hfree γ x hx ((Finset.mem_singleton.1 hy ▸ he).trans
      (Finset.mem_singleton.1 hw))) hr (fun y hy h => ⟨x, Finset.mem_singleton_self x,
      (hr' y hy).1 h⟩) hinv
  rw [Finset.sum_singleton] at this
  exact (hr' x hx).2 ⟨1, by rw [map_one, moebius_one hx]⟩ this

/-- The ratio of two parallel meromorphic vectors is meromorphic. -/
theorem meromorphicAt_logVelocity {u v : ℂ → Fin 2 → ℂ} (hu : MeromorphicAt u x)
    (hv : MeromorphicAt v x) (hu0 : ∀ᶠ z in 𝓝[≠] x, u z ≠ 0)
    (hw : ∀ᶠ z in 𝓝[≠] x, wedge (u z) (v z) = 0) :
    MeromorphicAt (fun z => logVelocity (u z) (v z)) x ∧
      ∀ᶠ z in 𝓝[≠] x, v z = logVelocity (u z) (v z) • u z := by
  have h1 : ∀ᶠ z in 𝓝[≠] x, v z = logVelocity (u z) (v z) • u z := by
    filter_upwards [hu0, hw] with z h0 h1
    obtain ⟨c, hc⟩ := exists_eq_smul_of_wedge h0 h1
    have h2 := sum_mul_conj_ne_zero h0
    have h3 : logVelocity (u z) (v z) = c := by
      rw [logVelocity, hc, div_eq_iff h2]
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    rw [h3, ← hc]
  refine ⟨?_, h1⟩
  obtain ⟨i, hi⟩ : ∃ i, ∀ᶠ z in 𝓝[≠] x, u z i ≠ 0 := by
    by_contra! hn
    have h2 := fun i => (meromorphicAt_apply hu i).eventually_eq_zero_or_eventually_ne_zero
    obtain ⟨z, ⟨h3, h4⟩, h5⟩ := ((((h2 0).resolve_right (hn 0)).and
      ((h2 1).resolve_right (hn 1))).and hu0).exists
    exact h5 (funext fun i => by fin_cases i <;> assumption)
  refine ((meromorphicAt_apply hv i).div (meromorphicAt_apply hu i)).congr ?_
  filter_upwards [h1, hi] with z h1 h2
  have h3 := congrFun h1 i
  rw [Pi.smul_apply, smul_eq_mul] at h3
  exact (div_eq_iff h2).2 h3

/-- The ratio of two meromorphic spinors is invariant. -/
theorem logVelocity_moebius {γ : Γ} {u v u' v' : Fin 2 → ℂ} (hz : z ∈ upperHalfPlaneSet)
    (hu0 : u ≠ 0) (hu : u' = automorphyFactor (ι γ) z • (ρ γ).1.mulVec u)
    (hv : v' = automorphyFactor (ι γ) z • (ρ γ).1.mulVec v) :
    logVelocity u' v' = logVelocity u v := by
  have h0 : (ρ γ).1.mulVec u ≠ 0 := fun h => hu0 (Matrix.eq_zero_of_mulVec_eq_zero (by
    rw [(Matrix.mem_specialUnitaryGroup_iff.1 (ρ γ).2).2]
    exact one_ne_zero) h)
  have h1 := logVelocity_smul (v' := (ρ γ).1.mulVec v) h0 (b := 0)
    (automorphyFactor_ne_zero (ι γ) hz)
  rw [zero_smul, zero_add, zero_div, zero_add, logVelocity_mulVec] at h1
  rw [hu, hv, h1]

/-- The translates of a point are isolated. -/
theorem eventually_nhdsNE_forall_moebius_ne (h : IsProperCocompact ι) (hz : z ∈ upperHalfPlaneSet)
    (hx : x ∈ upperHalfPlaneSet) : ∀ᶠ w in 𝓝[≠] x, ∀ γ, moebius (ι γ) z ≠ w := by
  obtain ⟨K, hK, hxK, hKU⟩ := exists_compact_between (isCompact_singleton (x := x))
    isOpen_upperHalfPlaneSet (singleton_subset_iff.2 hx)
  obtain ⟨T, hT⟩ := h.exists_finset (isCompact_singleton (x := z)) (singleton_subset_iff.2 hz)
    hK hKU
  have h1 : ∀ᶠ w in 𝓝[≠] x, ∀ γ ∈ T, moebius (ι γ) z ≠ w :=
    (eventually_all_finset T).2 fun γ _ => by
      by_cases he : moebius (ι γ) z = x
      · filter_upwards [self_mem_nhdsWithin] with w hw
        exact fun h => hw (h.symm.trans he)
      · exact nhdsWithin_le_nhds ((isOpen_ne.eventually_mem (Ne.symm he)).mono
          fun w hw => Ne.symm hw)
  filter_upwards [h1, nhdsWithin_le_nhds (mem_interior_iff_mem_nhds.1 (hxK rfl))] with w h2 h3 γ h4
  exact h2 γ (hT z rfl γ (h4 ▸ h3)) h4

/-- A differential other than zero has isolated zeros. -/
theorem eventually_differential_ne_zero {ω : ℂ → ℂ} (hω : ω ∈ differentials ι) (h0 : ω ≠ 0)
    (hx : x ∈ upperHalfPlaneSet) : ∀ᶠ z in 𝓝[≠] x, ω z ≠ 0 := by
  have ha := hω.1.analyticOnNhd isOpen_upperHalfPlaneSet
  refine (eventually_eq_zero_or fun z hz => (ha z hz).meromorphicAt).resolve_left
    (fun h => h0 ?_) x hx
  funext z
  by_cases hz : z ∈ upperHalfPlaneSet
  · exact ((((ha z hz).continuousAt.eventuallyEq_nhds_iff_eventuallyEq_nhdsNE
      continuousAt_const).1 (h z hz))).eq_of_nhds
  · exact hω.2.2 z hz

/-- On a surface of genus at least two some differential vanishes at a given point. -/
theorem exists_differential_eq_zero (hd : 1 < Module.finrank ℂ (differentials ι)) (x : ℂ) :
    ∃ ω ∈ differentials ι, ω ≠ 0 ∧ ω x = 0 := by
  have : Module.Finite ℂ (differentials ι) := Module.finite_of_finrank_pos (by omega)
  let e : differentials ι →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (differentials ι).subtype
  obtain ⟨ω, hω, h0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (LinearMap.ker_ne_bot_of_finrank_lt (f := e) (by simpa using hd))
  exact ⟨ω.1, ω.2, fun h => h0 (Subtype.ext h), hω⟩

variable {S : ℂ → ℂ → Matrix (Fin 2) (Fin 2) ℂ} {χ : ℂ → ℝ} {r : ℂ}

/-- The determinant of the Szegő kernel has isolated zeros. -/
theorem IsSzegoKernel.det_ne_zero (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hr : r ∈ upperHalfPlaneSet) :
    ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, (S z r).det ≠ 0 := by
  have e : ∀ z, wedge ((S z r).mulVec ![1, 0]) ((S z r).mulVec ![0, 1]) = (S z r).det := fun z => by
    rw [wedge_mulVec]
    simp [wedge]
  have hm : MeromorphicOn (fun z => (S z r).det) upperHalfPlaneSet := fun x hx => by
    simp only [← e]
    exact meromorphicAt_wedge ((hS.isMeromorphicSpinor h hr (by simp)).meromorphicOn x hx)
      ((hS.isMeromorphicSpinor h hr (by simp)).meromorphicOn x hx)
  refine (eventually_eq_zero_or hm).resolve_left fun h0 => ?_
  obtain ⟨l, hl, hl1, hlS⟩ := hS.exists_pole_mulVec hr ![1, 0]
  obtain ⟨l', hl', hl1', hlS'⟩ := hS.exists_pole_mulVec hr ![0, 1]
  have h1 : ∀ᶠ z in 𝓝 r, wedge (l z) (l' z) ≠ 0 :=
    (analyticAt_wedge (fun i => (analyticAt_pi_iff.1 hl) i)
      fun i => (analyticAt_pi_iff.1 hl') i).continuousAt.eventually_ne (by
        rw [hl1, hl1']
        simp [wedge])
  have h2 : ∀ᶠ z in 𝓝[≠] r, z ≠ r := self_mem_nhdsWithin
  obtain ⟨z, ⟨h3, h4⟩, ⟨h5, h6⟩, h7⟩ := (((h0 r hr).and h2).and ((hlS.and hlS').and
    (nhdsWithin_le_nhds h1))).exists
  rw [← e, h5, h6, wedge_smul_smul] at h3
  have h8 := zpow_ne_zero (-1) (sub_ne_zero.2 h4)
  exact mul_ne_zero (mul_ne_zero h8 h8) h7 h3

/-- A differential that vanishes at the zero of a column of the Szegő kernel. -/
theorem IsSzegoKernel.ae_exists_differential (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    (hA : ∫ z, χ z * (4 * z.im ^ 2)⁻¹ = Real.pi) (hd : 1 < Module.finrank ℂ (differentials ι))
    (hρ : ∀ v, (∀ γ, wedge v ((ρ γ).1.mulVec v) = 0) → v = 0) (hr : r ∈ upperHalfPlaneSet) :
    ∀ᵐ q, q ∈ upperHalfPlaneSet → ∀ k : Fin 2 → ℂ, k ≠ 0 → ∃ ω ∈ differentials ι, ω q ≠ 0 ∧
      ∀ x ∈ upperHalfPlaneSet, 0 < zeroOrder (fun z => (S z r).mulVec k) x →
        zeroOrder (fun z => (S z r).mulVec k) x = 1 ∧ ω x = 0 := by
  choose ω hω hω0 hωx using exists_differential_eq_zero hd
  have hZ : {x | x ∈ upperHalfPlaneSet ∧ (S x r).det = 0}.Countable :=
    countable_of_eventually_notMem fun x hx =>
      (hS.det_ne_zero h hr x hx.1).mono fun z hz hz' => hz hz'.2
  filter_upwards [ae_of_eventually_nhdsNE fun x hx =>
    eventually_differential_ne_zero (hω I) (hω0 I) hx, (ae_ball_iff hZ).2 fun x _ =>
    ae_of_eventually_nhdsNE fun y hy => eventually_differential_ne_zero (hω x) (hω0 x) hy]
    with q h1 h2 hq k hk
  by_cases hx : ∃ x ∈ upperHalfPlaneSet, 0 < zeroOrder (fun z => (S z r).mulVec k) x
  swap
  · exact ⟨ω I, hω I, h1 hq, fun x hxU hx0 => absurd ⟨x, hxU, hx0⟩ hx⟩
  obtain ⟨x, hxU, hx0⟩ := hx
  have hu := hS.isMeromorphicSpinor h hr hk
  have hn : ∀ γ, moebius (ι γ) r ≠ x := fun γ he => by
    rw [← he, hu.zeroOrder_moebius γ hr, hS.zeroOrder_mulVec h hr hk] at hx0
    omega
  have hdet : (S x r).det = 0 := by
    by_contra h3
    rw [zeroOrder_eq_zero (analyticAt_pi_iff.2 (analyticAt_mulVec (M := fun z => S z r)
      (hS.analyticAt_left h hxU hr hn) k))
      fun h4 => hk (Matrix.eq_zero_of_mulVec_eq_zero h3 h4)] at hx0
    omega
  refine ⟨ω x, hω x, h2 x ⟨hxU, hdet⟩ hq, fun y hy hy0 => ?_⟩
  obtain ⟨h3, γ, rfl⟩ := hS.zero_unique h hfree hχ hA hρ hr hk hxU hy hx0 hy0
  rw [hu.zeroOrder_moebius γ hxU, (hω x).2.1 γ x hxU, hωx, mul_zero]
  exact ⟨h3, rfl⟩

/-- **Two columns of the Szegő kernel** of an irreducible bundle on a surface of genus two, with
poles at two points in general position, do not span the same line everywhere. -/
theorem IsSzegoKernel.ae_wedge_ne_zero (hS : IsSzegoKernel ι ρ S) (h : IsProperCocompact ι)
    (hfree : ∀ γ, ∀ z ∈ upperHalfPlaneSet, moebius (ι γ) z = z → γ = 1) (hχ : IsCutoff ι χ)
    (hA : ∫ z, χ z * (4 * z.im ^ 2)⁻¹ = Real.pi) (hd : 1 < Module.finrank ℂ (differentials ι))
    (hρ : ∀ v, (∀ γ, wedge v ((ρ γ).1.mulVec v) = 0) → v = 0) (hr : r ∈ upperHalfPlaneSet) :
    ∀ᵐ q, q ∈ upperHalfPlaneSet → ∀ k k' : Fin 2 → ℂ, k ≠ 0 → k' ≠ 0 →
      ¬∀ z ∈ upperHalfPlaneSet, (∀ γ, moebius (ι γ) q ≠ z) → (∀ γ, moebius (ι γ) r ≠ z) →
        wedge ((S z r).mulVec k') ((S z q).mulVec k) = 0 := by
  filter_upwards [ae_of_eventually_nhdsNE (hS.det_ne_zero h hr), ae_of_eventually_nhdsNE fun x hx =>
    eventually_nhdsNE_forall_moebius_ne h hr hx, hS.ae_exists_differential h hfree hχ hA hd hρ hr]
    with q h1 h2 h3 hq k k' hk hk' hw
  obtain ⟨ω, hω, hωq, hωx⟩ := h3 hq k' hk'
  have hu := hS.isMeromorphicSpinor h hr hk'
  have hv := hS.isMeromorphicSpinor h hq hk
  set u := fun z => (S z r).mulVec k'
  set v := fun z => (S z q).mulVec k
  have hw' : ∀ x ∈ upperHalfPlaneSet, ∀ᶠ z in 𝓝[≠] x, wedge (u z) (v z) = 0 := fun x hx => by
    filter_upwards [eventually_nhdsNE_forall_moebius_ne h hr hx,
      eventually_nhdsNE_forall_moebius_ne h hq hx,
      nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)] with z h1 h2 h3
    exact hw z h3 h2 h1
  have hφ := fun x hx => meromorphicAt_logVelocity (hu.meromorphicOn x hx) (hv.meromorphicOn x hx)
    (hu.ne_zero x hx) (hw' x hx)
  have hωa := hω.1.analyticOnNhd isOpen_upperHalfPlaneSet
  -- the order of the ratio times the differential
  have hord : ∀ x ∈ upperHalfPlaneSet, ∃ m : ℤ, 0 ≤ m ∧ (ω x = 0 → 1 ≤ m) ∧ (ω x ≠ 0 → m = 0) ∧
      meromorphicOrderAt (fun z => logVelocity (u z) (v z) * ω z) x =
        ((zeroOrder v x - zeroOrder u x + m : ℤ) : WithTop ℤ) := fun x hx => by
    have h4 := meromorphicOrderAt_congr (hφ x hx).2
    rw [fun_meromorphicOrderAt_smul (hφ x hx).1 (hu.meromorphicOn x hx),
      hv.meromorphicOrderAt_eq hx, hu.meromorphicOrderAt_eq hx] at h4
    have h5 : meromorphicOrderAt ω x ≠ ⊤ := (meromorphicOrderAt_ne_top_iff_eventually_ne_zero
      (hωa x hx).meromorphicAt).2 (eventually_differential_ne_zero hω
        (fun h => hωq (by rw [h]; rfl)) hx)
    have h6 := (hωa x hx).meromorphicOrderAt_eq
    obtain ⟨m, hm⟩ : ∃ m : ℕ, analyticOrderAt ω x = m :=
      ENat.ne_top_iff_exists.1 (fun h => h5 (by rw [h6, h]; rfl)) |>.imp fun _ h => h.symm
    have h7 : ω x ≠ 0 ↔ m = 0 := by
      rw [← (hωa x hx).analyticOrderAt_eq_zero, hm]
      exact Nat.cast_eq_zero
    refine ⟨m, Nat.cast_nonneg m, fun h => ?_, fun h => by rw [h7.1 h, Nat.cast_zero], ?_⟩
    · have : m ≠ 0 := fun h8 => h7.2 h8 h
      omega
    · rw [fun_meromorphicOrderAt_mul (hφ x hx).1 (hωa x hx).meromorphicAt, h6, hm]
      cases h8 : meromorphicOrderAt (fun z => logVelocity (u z) (v z)) x with
      | top => simp [h8] at h4
      | coe a =>
        rw [h8] at h4
        have h9 : zeroOrder v x = a + zeroOrder u x := by exact_mod_cast h4
        rw [h9, add_sub_cancel_right]
        rfl
  refine false_of_simple_pole h hfree (q := fun z => logVelocity (u z) (v z) * ω z)
    (fun x hx => (hφ x hx).1.mul (hωa x hx).meromorphicAt) (fun γ x hx => ?_) hq ?_
    fun z hz hn => ?_
  · filter_upwards [hu.ne_zero x hx, nhdsWithin_le_nhds (isOpen_upperHalfPlaneSet.mem_nhds hx)]
      with z h4 h5
    rw [logVelocity_moebius h5 h4 (hS.mulVec_left γ h5 hr k') (hS.mulVec_left γ h5 hq k),
      hω.2.1 γ z h5, deriv_moebius_eq _ h5, mul_assoc, mul_right_comm (_ ^ 2),
      mul_inv_cancel₀ (pow_ne_zero 2 (automorphyFactor_ne_zero _ h5)), one_mul]
  · obtain ⟨m, -, -, h4, h5⟩ := hord q hq
    have h6 : zeroOrder u q = 0 := zeroOrder_eq_zero (analyticAt_pi_iff.2 (analyticAt_mulVec
      (M := fun z => S z r) (hS.analyticAt_left h hq hr (h2 hq)) k')) fun h6 =>
        hk' (Matrix.eq_zero_of_mulVec_eq_zero (h1 hq) h6)
    rw [h5, h4 hωq, h6, hS.zeroOrder_mulVec h hq hk]
    rfl
  · obtain ⟨m, h4, h5, -, h6⟩ := hord z hz
    have h7 : 0 ≤ zeroOrder v z := hS.zeroOrder_mulVec_nonneg h hz hq hn k
    rw [h6]
    have h8 : 0 ≤ zeroOrder v z - zeroOrder u z + m := by
      rcases le_or_gt (zeroOrder u z) 0 with h9 | h9
      · omega
      · obtain ⟨h10, h11⟩ := hωx z hz h9
        have := h5 h11
        omega
    exact_mod_cast h8

end FurtherTheory.Faithful
