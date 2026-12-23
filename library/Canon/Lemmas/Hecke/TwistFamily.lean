/-
Local families of ribbon graphs with the pictures of twists of one band in a box.
-/
import Canon.Skein.Hecke.Basic
import Mathlib.Analysis.Complex.ReImTopology

/-!
# A twisted band in a box as a local family of ribbon graphs

One band climbs at unit speed over a point; between the heights `1/6` and `5/6` it makes `ε` full
turns, and it is straight outside.

## Main results

* `Homfly.SpecialRibbonGraph.isLocalFamily_twistBand`: the twisted band and the straight one form
  a local family with the pictures of the twist and of the straight band.
-/

open Set unitInterval

namespace Homfly

namespace SpecialRibbonGraph

/-- The share of the turns made at the height `t`. -/
noncomputable def twistShare (t : ℝ) : I :=
  projIcc 0 1 zero_le_one ((t - 1 / 6) * (3 / 2))

/-- The share of the turns is continuous. -/
theorem continuous_twistShare : Continuous twistShare :=
  continuous_projIcc.comp (by fun_prop)

/-- The share of the turns grows with the height. -/
theorem monotone_twistShare : Monotone twistShare := fun s t h =>
  monotone_projIcc zero_le_one (by nlinarith)

/-- The thickened band with `ε` turns. -/
noncomputable def twistChart (ε : ℤ) : C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun z => (((-1 / 24 : ℝ) : ℂ) + ((((z.2.1 - 1 / 2) / 12 : ℝ) : ℂ) +
      ((z.2.2 / 24 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (2 * Real.pi * ε * ((twistShare z.1 : ℝ) : ℂ) * Complex.I), z.1), by
    have h : Continuous fun z : ℝ × ℝ × ℝ => ((twistShare z.1 : I) : ℝ) :=
      continuous_subtype_val.comp (continuous_twistShare.comp continuous_fst)
    fun_prop⟩

/-- The thickened band is embedded. -/
theorem twistChart_injective (ε : ℤ) : Function.Injective (twistChart ε) := by
  rintro ⟨t, s, r⟩ ⟨t', s', r'⟩ h
  simp only [twistChart, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have h2 := mul_right_cancel₀ (Complex.exp_ne_zero _) (add_left_cancel h1)
  have hre := congrArg Complex.re h2
  have him := congrArg Complex.im h2
  simp at hre him
  simp only [Prod.mk.injEq, true_and]
  exact ⟨by linarith, by linarith⟩

/-- The point over which the band climbs, of sign `+`, framed along the real axis. -/
noncomputable def twistPoint : FramedPoints where
  points := {((-1 / 24 : ℝ) : ℂ)}
  norm_lt_one p hp := by
    rw [Finset.mem_singleton.1 hp, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> norm_num
  direction _ := 1
  sign _ := 1

/-- The parameter space of one band and nothing else. -/
abbrev TwistBand : Type := (Fin 1 × I × I) ⊕ (Fin 0 × Circle × I) ⊕ (Fin 0 × I × I)

/-- The parameters of a point of one band. -/
def twistCoord : C(TwistBand, I × I) :=
  ⟨Sum.elim (fun b => b.2) (Sum.elim (fun a => a.1.elim0) fun c => c.1.elim0), by fun_prop⟩

/-- The factor of a number of whole turns is `1`. -/
theorem exp_twist_eq_one (ε : ℤ) {u : I} (h : u = 0 ∨ u = 1) :
    Complex.exp (2 * Real.pi * ε * ((u : ℝ) : ℂ) * Complex.I) = 1 := by
  rcases h with rfl | rfl
  · simp
  · have := Complex.exp_int_mul_two_pi_mul_I ε
    rw [← this]
    congr 1
    simp
    ring

/-- Up to the height `1/6` and from the height `5/6` the share is `0` or `1`. -/
theorem twistShare_eq {t : ℝ} (h : t ≤ 1 / 6 ∨ 5 / 6 ≤ t) :
    twistShare t = 0 ∨ twistShare t = 1 :=
  h.imp (fun h => projIcc_of_le_left _ (by linarith)) fun h =>
    projIcc_of_right_le _ (by linarith)

/-- The graph of one band with `ε` turns. -/
noncomputable def twistBand (N : ℕ) (ε : ℤ) : SpecialRibbonGraph N twistPoint twistPoint where
  bands := 1
  annuli := 0
  coupons := 0
  toFun := ⟨fun z => twistChart ε ((twistCoord z).1, (twistCoord z).2, 0), by fun_prop⟩
  attach :=
    { toFun := fun q => .inl (if q.2 then .inr ⟨_, Finset.mem_singleton_self _⟩
        else .inl ⟨_, Finset.mem_singleton_self _⟩)
      invFun := fun
        | .inl (.inl _) => (0, false)
        | .inl (.inr _) => (0, true)
        | .inr q => q.1.elim0
      left_inv := fun ⟨b, e⟩ => by cases e <;> simp [Subsingleton.elim b 0]
      right_inv := fun
        | .inl (.inl p) => by
          simp only [Bool.false_eq_true, if_false]
          exact congrArg (Sum.inl ∘ Sum.inl) (Subtype.ext (Finset.mem_singleton.1 p.2).symm)
        | .inl (.inr p) => by
          simp only [if_true]
          exact congrArg (Sum.inl ∘ Sum.inr) (Subtype.ext (Finset.mem_singleton.1 p.2).symm)
        | .inr q => q.1.elim0 }
  attach_spec := by
    intro b e
    have hend : ∀ t : ℝ, t ≤ 1 / 6 ∨ 5 / 6 ≤ t → ∀ s : ℝ, twistChart ε (t, s, 0) =
        (((-1 / 24 : ℝ) : ℂ) + ((((s - 1 / 2) * (1 / 12)) : ℝ) : ℂ) * ((1 : Circle) : ℂ), t) :=
      fun t ht s => by
        refine Prod.ext ?_ rfl
        simp only [twistChart, ContinuousMap.coe_mk, exp_twist_eq_one ε (twistShare_eq ht)]
        simp
        ring
    cases e
    · refine ⟨iff_of_true rfl rfl, 1 / 12, by norm_num, fun s => ?_⟩
      exact hend 0 (Or.inl (by norm_num)) s
    · refine ⟨iff_of_false (by decide) (show ¬ ((1 : ℤˣ) = -1) by decide), 1 / 12, by norm_num,
        fun s => ?_⟩
      exact hend 1 (Or.inr (by norm_num)) s
  coupon_uniform := fun b b' e e' c => c.elim0
  injOn := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩) - (⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩) - he
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have h1 := twistChart_injective ε he
    simp only [twistCoord, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq, and_true] at h1
    rw [Subsingleton.elim b b', Subtype.ext h1.1, Subtype.ext h1.2]
  mem := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩)
    · refine ⟨?_, ?_⟩
      · show ‖((-1 / 24 : ℝ) : ℂ) + (((((s : ℝ) - 1 / 2) / 12 : ℝ) : ℂ) +
            ((0 / 24 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (2 * Real.pi * ε * ((twistShare t : ℝ) : ℂ) * Complex.I)‖ < 1
        refine (norm_add_le _ _).trans_lt ?_
        have h1 : ‖Complex.exp (2 * Real.pi * ε * ((twistShare t : ℝ) : ℂ) * Complex.I)‖ = 1 := by
          rw [Complex.norm_exp]; simp
        rw [zero_div, Complex.ofReal_zero, zero_mul, add_zero, norm_mul, h1, mul_one,
          Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        have h2 : |((s : ℝ) - 1 / 2) / 12| ≤ 1 / 24 :=
          abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
        rw [abs_of_nonpos (by norm_num : (-1 / 24 : ℝ) ≤ 0)]
        linarith
      · rcases eq_or_lt_of_le t.2.1 with h0 | h0
        · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl, rfl⟩
        rcases eq_or_lt_of_le t.2.2 with h1 | h1
        · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h1]; rfl, rfl⟩
        · exact Or.inl ⟨h0, h1⟩
    · exact a.elim0
    · exact c.elim0
  tame := by
    refine ⟨⟨⟨fun y => twistChart ε ((twistCoord y.1).1, (twistCoord y.1).2, y.2), by fun_prop⟩,
      fun _ => rfl, ?_⟩, fun b => ⟨twistChart ε, fun _ _ => rfl, (twistChart_injective ε).injOn⟩,
      fun a => a.elim0, fun c => c.elim0⟩
    rintro ⟨⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩, r⟩ - ⟨⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩, r'⟩ - he
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    have h1 := twistChart_injective ε he
    simp only [twistCoord, ContinuousMap.coe_mk, Sum.elim_inl, Prod.mk.injEq] at h1
    rw [Subsingleton.elim b b', Subtype.ext h1.1, Subtype.ext h1.2.1, Subtype.ext h1.2.2]

/-- The flags of the twisted band are those of its one band. -/
theorem flags_twistBand (N : ℕ) (ε : ℤ) :
    (twistBand N ε).flags =
      pieceFlags (fun p => twistChart ε ((p.1 : ℝ), (p.2 : ℝ), 0)) false := by
  ext q
  simp only [flags, mem_union, mem_iUnion]
  constructor
  · rintro ((⟨b, hb⟩ | ⟨a, -⟩) | ⟨c, -⟩)
    · exact hb
    · exact a.elim0
    · exact c.elim0
  · exact fun hq => Or.inl (Or.inl ⟨(0 : Fin 1), hq⟩)

/-- Outside the open box the twisted band does not depend on the number of turns. -/
theorem twistChart_outside (ε ε' : ℤ) (t s : I)
    (h : twistChart ε ((t : ℝ), (s : ℝ), 0) ∉ boxChart 0 (1 / 2) (1 / 3) '' interior stdBox) :
    twistChart ε ((t : ℝ), (s : ℝ), 0) = twistChart ε' ((t : ℝ), (s : ℝ), 0) := by
  have hside : (t : ℝ) ≤ 1 / 6 ∨ 5 / 6 ≤ (t : ℝ) := by
    by_contra hm
    push Not at hm
    refine h ⟨(3 * (twistChart ε ((t : ℝ), (s : ℝ), 0)).1, 3 * ((t : ℝ) - 1 / 2)), ?_, ?_⟩
    · have hn : ‖(3 : ℂ) * (twistChart ε ((t : ℝ), (s : ℝ), 0)).1‖ < 1 := by
        rw [norm_mul]
        have h3 : ‖(3 : ℂ)‖ = 3 := by simp
        have hle : ‖(twistChart ε ((t : ℝ), (s : ℝ), 0)).1‖ ≤ 1 / 12 := by
          refine (norm_add_le _ _).trans ?_
          have h1 : ‖Complex.exp (2 * Real.pi * ε *
              ((twistShare (t : ℝ) : ℝ) : ℂ) * Complex.I)‖ = 1 := by
            rw [Complex.norm_exp]; simp
          rw [zero_div, Complex.ofReal_zero, zero_mul, add_zero, norm_mul, h1, mul_one,
            Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
            abs_of_nonpos (by norm_num : (-1 / 24 : ℝ) ≤ 0)]
          have h2 : |((s : ℝ) - 1 / 2) / 12| ≤ 1 / 24 :=
            abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
          linarith
        rw [h3]
        linarith
      have hI : stdBox = (Icc (-1 : ℝ) 1 ×ℂ Icc (-1 : ℝ) 1) ×ˢ Icc (-1 : ℝ) 1 := by
        ext p
        simp [stdBox, Complex.mem_reProdIm, abs_le, and_assoc]
      rw [hI, interior_prod_eq, Complex.interior_reProdIm, interior_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · exact abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt hn)
      · exact abs_lt.1 ((Complex.abs_im_le_norm _).trans_lt hn)
      · constructor <;> linarith [hm.1, hm.2]
    · refine Prod.ext ?_ ?_
      · simp [boxChart]
      · show 1 / 2 + 1 / 3 * (3 * ((t : ℝ) - 1 / 2)) = (t : ℝ)
        ring
  simp only [twistChart, ContinuousMap.coe_mk, exp_twist_eq_one _ (twistShare_eq hside)]

/-- The twisted band and the straight one form a local family with the pictures of the twist and
of the straight band. -/
theorem isLocalFamily_twistBand (N : ℕ) {ι : Type} (e : ι → ℤ) :
    IsLocalFamily (fun i => twistBand N (e i)) fun i => twistPicture (e i) := by
  refine ⟨0, 1 / 2, 1 / 3, by norm_num, fun p hp => ?_, fun i j => ?_, fun i => ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, ?_, ?_⟩
    · show ‖(0 : ℂ) + ((1 / 3 : ℝ) : ℂ) * p.1‖ < 1
      rw [zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
      linarith [Complex.norm_le_abs_re_add_abs_im p.1]
    · show (0 : ℝ) < 1 / 2 + 1 / 3 * p.2
      linarith [(abs_le.1 h3).1]
    · show (1 / 2 + 1 / 3 * p.2 : ℝ) < 1
      linarith [(abs_le.1 h3).2]
  · have key : ∀ a b : ℤ, {q ∈ (twistBand N a).flags |
        ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 3) '' interior stdBox} ⊆
        {q ∈ (twistBand N b).flags |
          ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 3) '' interior stdBox} := by
      rintro a b q ⟨hq, hout⟩
      refine ⟨?_, hout⟩
      rw [flags_twistBand] at hq ⊢
      obtain ⟨t, s, ht, hs, rfl⟩ := hq
      exact ⟨t, s, ht, hs, Prod.ext (funext fun u =>
        twistChart_outside a b (t u) (s u) (hout u)) rfl⟩
    exact (key _ _).antisymm (key _ _)
  · have hshare : ∀ τ : I, twistShare (1 / 6 + 2 / 3 * (τ : ℝ)) = τ := fun τ => by
      rw [twistShare, show (1 / 6 + 2 / 3 * (τ : ℝ) - 1 / 6) * (3 / 2) = (τ : ℝ) by ring]
      exact projIcc_val zero_le_one τ
    have hchart : ∀ τ s : I, twistChart (e i) (1 / 6 + 2 / 3 * (τ : ℝ), (s : ℝ), 0) =
        boxChart 0 (1 / 2) (1 / 3) (-1 / 8 + (((((s : ℝ) - 1 / 2) / 4) : ℝ) : ℂ) *
          Complex.exp (2 * Real.pi * (e i) * (τ : ℝ) * Complex.I), 2 * τ - 1) := by
      intro τ s
      simp only [twistChart, ContinuousMap.coe_mk, boxChart, hshare]
      refine Prod.ext ?_ ?_
      · push_cast
        ring
      · show 1 / 6 + 2 / 3 * (τ : ℝ) = 1 / 2 + 1 / 3 * (2 * τ - 1)
        ring
    rw [flags_twistBand]
    ext q
    constructor
    · rintro ⟨⟨t, s, ht, hs, rfl⟩, hin⟩
      have hmem : ∀ u, (t u : ℝ) ∈ Icc (1 / 6 : ℝ) (5 / 6) := fun u => by
        obtain ⟨p, hp, he⟩ := hin u
        have h2 : 1 / 2 + 1 / 3 * p.2 = (t u : ℝ) := congrArg Prod.snd he
        obtain ⟨-, -, h3⟩ := hp
        constructor <;> linarith [(abs_le.1 h3).1, (abs_le.1 h3).2]
      let τ : C(I, I) :=
        ⟨fun u => twistShare (t u), continuous_twistShare.comp
          (continuous_subtype_val.comp t.continuous)⟩
      have hτ : ∀ u, 1 / 6 + 2 / 3 * (τ u : ℝ) = (t u : ℝ) := fun u => by
        show 1 / 6 + 2 / 3 * (twistShare (t u) : ℝ) = (t u : ℝ)
        rw [twistShare, projIcc_of_mem zero_le_one
          ⟨by linarith [(hmem u).1], by linarith [(hmem u).2]⟩]
        ring
      refine ⟨_, ⟨τ, s, monotone_twistShare.comp (fun u v h => ht h), hs, rfl⟩,
        Prod.ext (funext fun u => ?_) rfl⟩
      show boxChart 0 (1 / 2) (1 / 3) _ = twistChart (e i) ((t u : ℝ), (s u : ℝ), 0)
      rw [← hτ u, hchart]
    · rintro ⟨_, ⟨τ, s, hτ, hs, rfl⟩, rfl⟩
      let t : C(I, I) := ⟨fun u => ⟨1 / 6 + 2 / 3 * (τ u : ℝ),
        by linarith [(τ u).2.1], by linarith [(τ u).2.2]⟩, by fun_prop⟩
      refine ⟨⟨t, s, fun u v h => ?_, hs, Prod.ext (funext fun u => (hchart (τ u) (s u)).symm) rfl⟩,
        fun u => ⟨_, ?_, rfl⟩⟩
      · show (1 / 6 + 2 / 3 * (τ u : ℝ)) ≤ 1 / 6 + 2 / 3 * (τ v : ℝ)
        have : (τ u : ℝ) ≤ τ v := hτ h
        linarith
      · have hn : ‖(((((s u : ℝ) - 1 / 2) / 4) : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * (e i) * (τ u : ℝ) * Complex.I)‖ ≤ 1 / 8 := by
          rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs]
          simp only [Complex.mul_re, Complex.I_re, Complex.I_im]
          simp [abs_le]
          constructor <;> linarith [(s u).2.1, (s u).2.2]
        refine ⟨(Complex.abs_re_le_norm _).trans ?_, (Complex.abs_im_le_norm _).trans ?_, ?_⟩
        iterate 2
          · refine (norm_add_le _ _).trans ?_
            have h8 : ‖(-1 / 8 : ℂ)‖ = 1 / 8 := by simp
            linarith
        exact abs_le.2 ⟨by linarith [(τ u).2.1], by linarith [(τ u).2.2]⟩

end SpecialRibbonGraph

end Homfly
