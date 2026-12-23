/-
The winding of opposite strands and the maps of loops.
-/
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.Lasagna.CableBraid.Reduction.ComponentLoops

/-!
# Loops when full turns act by signs

The product over the pairs of opposite strands of a component of the directions from the one to
the other is a map of the configurations to the circle, unchanged by exchanges of copies.  The full
turn of the two innermost strands winds it once and those of the other neighbours not at all.  So
if the latter turns act trivially and the first by a sign, a loop of that component acts by that
sign to the power of its winding.

## Main definitions and results

* `Lasagna.oppositePhase`, `Lasagna.oppositeWinding`: the map and its degree on loops.
* `Lasagna.oppositeWinding_eq_of_lifts`: the degree from lifts of the single directions.
* `Lasagna.Theory.classMap_eq_zpow_oppositeWinding`: the maps of loops.
-/

open Metric Set Function Real
open scoped unitInterval

noncomputable section

namespace Lasagna

universe v w

variable {R : Type w} [CommRing R] {N : ℕ} {m : ℕ}
  {L : Knot.Link (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 3)))
    (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {k : (Fin m → ℕ) × (Fin m → ℕ)}

/-- The directions from the strands directed against a component to those directed like it,
multiplied together. -/
def oppositePhase (l : Fin m) : C(strandConfigurations k, Circle) where
  toFun Q := ∏ p : Fin (k.1 l) × Fin (k.2 l),
    Circle.exp (Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩).arg
  continuous_toFun := continuous_finsetProd _ fun p _ => by
    have hne : ∀ Q : strandConfigurations k, Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩ ≠ 0 :=
      fun Q h => by simpa using Q.2.2 ⟨l, Sum.inl p.1⟩ ⟨l, Sum.inr p.2⟩ rfl (sub_eq_zero.1 h)
    have hcont : Continuous fun Q : strandConfigurations k =>
        Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩ :=
      ((continuous_apply _).comp continuous_subtype_val).sub
        ((continuous_apply _).comp continuous_subtype_val)
    have e : (fun Q : strandConfigurations k =>
        ((Circle.exp (Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩).arg : Circle) : ℂ)) =
        fun Q => (Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩) /
          (‖Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩‖ : ℂ) := funext fun Q => by
      rw [Circle.coe_exp, eq_div_iff (by simpa using hne Q), mul_comm]
      exact Complex.norm_mul_exp_arg_mul_I _
    refine Continuous.subtype_mk (p := fun z => z ∈ Submonoid.unitSphere ℂ)
      (f := fun Q : strandConfigurations k =>
        ((Circle.exp (Q.1 ⟨l, Sum.inl p.1⟩ - Q.1 ⟨l, Sum.inr p.2⟩).arg : Circle) : ℂ)) ?_ _
    rw [e]
    exact hcont.div (Complex.continuous_ofReal.comp hcont.norm) fun Q => by simpa using hne Q

/-- The winding of opposite strands along a loop. -/
def oppositeWinding (l : Fin m) :
    FundamentalGroup (strandConfigurations k) (1 : CablePerm k).conf →* Multiplicative ℤ :=
  (Circle.fundamentalGroupEquiv _).toMonoidHom.comp (FundamentalGroup.map (oppositePhase l) _)

/-- The winding is the sum of those of the single pairs, read from lifts of their directions. -/
theorem oppositeWinding_eq_of_lifts (l : Fin m)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (Γ : Fin (k.1 l) × Fin (k.2 l) → C(I, ℝ)) (n : Fin (k.1 l) × Fin (k.2 l) → ℤ)
    (hΓ : ∀ c u, Circle.exp (Γ c u) =
      Circle.exp ((p u).1 ⟨l, Sum.inl c.1⟩ - (p u).1 ⟨l, Sum.inr c.2⟩).arg)
    (hn : ∀ c, Γ c 1 = Γ c 0 + n c * (2 * π)) :
    oppositeWinding l (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk p)) =
      Multiplicative.ofAdd (∑ c, n c) := by
  refine (Circle.fundamentalGroupEquiv_apply_eq_iff (p.map (oppositePhase l).continuous)
    ⟨fun u => ∑ c, Γ c u, continuous_finsetSum _ fun c _ => (Γ c).continuous⟩ (fun u => ?_) _).2 ?_
  · show Circle.exp (∑ c, Γ c u) = oppositePhase l (p u)
    simp only [oppositePhase, ContinuousMap.coe_mk, ← hΓ]
    induction (Finset.univ : Finset (Fin (k.1 l) × Fin (k.2 l))) using Finset.induction_on with
    | empty => simp
    | @insert c s hc ih => rw [Finset.sum_insert hc, Finset.prod_insert hc, Circle.exp_add, ih]
  · simp only [ContinuousMap.coe_mk, hn, Finset.sum_add_distrib, ← Finset.sum_mul, Int.cast_sum]

/-- A difference that stays on one side of the imaginary axis has a lift of its direction. -/
theorem exists_lift_of_re_pos (v : C(I, ℂ)) (h : (∀ u, 0 < (v u).re) ∨ ∀ u, (v u).re < 0)
    (hv : v 1 = v 0) :
    ∃ Γ : C(I, ℝ), (∀ u, Circle.exp (Γ u) = Circle.exp (v u).arg) ∧ Γ 1 = Γ 0 := by
  rcases h with h | h
  · exact ⟨⟨fun u => (v u).arg, continuous_iff_continuousAt.2 fun u =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (h u)))).comp
        v.continuous.continuousAt⟩, fun u => rfl, congrArg Complex.arg hv⟩
  · refine ⟨⟨fun u => (-v u).arg + π, (continuous_iff_continuousAt.2 fun u =>
      (Complex.continuousAt_arg (Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h u)))).comp
        v.continuous.neg.continuousAt).add continuous_const⟩, fun u => ?_,
      congrArg (fun z => (-z).arg + π) hv⟩
    have hne : v u ≠ 0 := fun e => by simpa [e] using h u
    refine Subtype.ext ?_
    show ((Circle.exp ((-v u).arg + π) : Circle) : ℂ) = _
    rw [Circle.coe_exp, Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I]
    have h1 := Complex.norm_mul_exp_arg_mul_I (-v u)
    have h2 := Complex.norm_mul_exp_arg_mul_I (v u)
    rw [norm_neg] at h1
    refine mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hne)) ?_
    rw [← mul_assoc, h1, h2, mul_neg_one, neg_neg]

/-- The phase does not change under exchanges of copies. -/
theorem oppositePhase_confRelabel (l : Fin m) (τ : CablePerm k) (Q : strandConfigurations k) :
    oppositePhase l (confRelabel τ Q) = oppositePhase l Q :=
  Fintype.prod_equiv (Equiv.prodCongr (τ l).1 (τ l).2) _ _ fun _ => rfl

/-- The winding does not see conjugation along paths to exchanged places. -/
theorem oppositeWinding_conj (l : Fin m) {τ : CablePerm k}
    (α : Path.Homotopic.Quotient (1 : CablePerm k).conf τ.conf)
    (c : Path.Homotopic.Quotient (1 : CablePerm k).conf (1 : CablePerm k).conf) :
    oppositeWinding l (FundamentalGroup.fromPath
      ((α.trans ((c.map (confRelabel τ)).cast (confRelabel_one_conf τ)
        (confRelabel_one_conf τ))).trans α.symm)) =
      oppositeWinding l (FundamentalGroup.fromPath c) := by
  induction α using Path.Homotopic.Quotient.ind with
  | mk a =>
  induction c using Path.Homotopic.Quotient.ind with
  | mk g =>
  have e : oppositePhase l (1 : CablePerm k).conf = oppositePhase l τ.conf := by
    rw [confRelabel_one_conf τ, oppositePhase_confRelabel]
  let a' : Path (oppositePhase l (1 : CablePerm k).conf) (oppositePhase l (1 : CablePerm k).conf) :=
    (a.map (oppositePhase l).continuous).cast rfl e
  let g' := g.map (oppositePhase (k := k) l).continuous
  show Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (((a.trans ((g.map (confRelabel τ).continuous).cast (confRelabel_one_conf τ)
        (confRelabel_one_conf τ))).trans a.symm).map (oppositePhase l).continuous))) =
    Circle.fundamentalGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk g'))
  have hp : ((a.trans ((g.map (confRelabel τ).continuous).cast (confRelabel_one_conf τ)
      (confRelabel_one_conf τ))).trans a.symm).map (oppositePhase l).continuous =
      (a'.trans g').trans a'.symm := Path.ext (funext fun u => by
    simp only [a', g', Path.map_coe, comp_apply, Path.trans_apply, Path.cast_coe, Path.symm_apply]
    split_ifs <;> first | rfl | exact oppositePhase_confRelabel l τ _)
  rw [hp]
  let A : FundamentalGroup Circle (oppositePhase l (1 : CablePerm k).conf) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk a')
  let G : FundamentalGroup Circle (oppositePhase l (1 : CablePerm k).conf) :=
    FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk g')
  show Circle.fundamentalGroupEquiv _ (A⁻¹ * (G * A)) = Circle.fundamentalGroupEquiv _ G
  rw [map_mul, map_mul, map_inv, mul_comm (Circle.fundamentalGroupEquiv _ G),
    inv_mul_cancel_left]

/-- The winding of the full turn of two neighbours: once for the innermost two. -/
theorem oppositeWinding_neighbourTwist (l : Fin m) (i : Fin (k.2 l + k.1 l - 1)) :
    oppositeWinding l (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (neighbourTwist l i))) =
      Multiplicative.ofAdd (if (i : ℕ) + 1 = k.2 l then 1 else 0) := by
  set x := componentPlaces (k := k) l
  set h : ℝ := (x (lineSnd i) - x (lineFst i)) / 2 with hh
  have hlt := componentPlaces_lt (k := k) l i
  have hpos : 0 < h := by rw [hh]; linarith
  have hc : Continuous fun u : I => circlePlace (2 * (u : ℝ)) :=
    Complex.continuous_exp.comp (((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const).comp (continuous_const.mul continuous_subtype_val))
  let pos : Fin (k.1 l) → Fin (k.2 l + k.1 l) := fun j => ⟨k.2 l + j, by omega⟩
  let neg : Fin (k.2 l) → Fin (k.2 l + k.1 l) := fun j => ⟨k.2 l - 1 - j, by omega⟩
  have hval : ∀ (u : I) (c : Fin (k.1 l) × Fin (k.2 l)),
      (neighbourTwist l i u).1 ⟨l, Sum.inl c.1⟩ - (neighbourTwist l i u).1 ⟨l, Sum.inr c.2⟩ =
        exchangePoint x (lineFst i) (lineSnd i) (circlePlace (2 * u)) (pos c.1) -
          exchangePoint x (lineFst i) (lineSnd i) (circlePlace (2 * u)) (neg c.2) := fun u c => by
    show componentTuple l _ _ - componentTuple l _ _ = _
    simp only [componentTuple, dif_pos]
    rfl
  have hre : ∀ (z : ℂ), ‖z‖ = 1 → ∀ c : Fin (k.2 l + k.1 l),
      (c = lineFst i ∨ c = lineSnd i → (exchangePoint x (lineFst i) (lineSnd i) z c).re ∈
          Icc (x (lineFst i)) (x (lineSnd i))) ∧
        (c ≠ lineFst i → c ≠ lineSnd i → (exchangePoint x (lineFst i) (lineSnd i) z c).re = x c ∧
          (x c < x (lineFst i) ∨ x (lineSnd i) < x c)) := fun z hz c => by
    have hz' := abs_le.1 ((Complex.abs_re_le_norm z).trans hz.le)
    refine ⟨?_, fun ha hb => ⟨by rw [exchangePoint_of_ne x ha hb]; simp, ?_⟩⟩
    · rintro (rfl | rfl)
      · rw [exchangePoint_left]
        simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
          sub_zero, mem_Icc]
        constructor <;> nlinarith
      · rw [exchangePoint_right x (lineFst_ne_lineSnd i)]
        simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, mul_zero,
          sub_zero, mem_Icc]
        constructor <;> nlinarith
    · have ha' : (c : ℕ) ≠ i := fun e => ha (Fin.ext e)
      have hb' : (c : ℕ) ≠ i + 1 := fun e => hb (Fin.ext e)
      rcases lt_or_gt_of_ne ha' with hlt' | hgt
      · exact Or.inl (strictMono_componentPlaces l hlt')
      · exact Or.inr (strictMono_componentPlaces l
          (show (i : ℕ) + 1 < c by omega))
  have key : ∀ c : Fin (k.1 l) × Fin (k.2 l), ∃ Γ : C(I, ℝ),
      (∀ u, Circle.exp (Γ u) = Circle.exp ((neighbourTwist l i u).1 ⟨l, Sum.inl c.1⟩ -
        (neighbourTwist l i u).1 ⟨l, Sum.inr c.2⟩).arg) ∧
      Γ 1 = Γ 0 + ((if (i : ℕ) + 1 = k.2 l ∧ (c.1 : ℕ) = 0 ∧ (c.2 : ℕ) = 0 then 1 else 0 : ℤ) : ℝ)
        * (2 * π) := by
    intro c
    have hne : pos c.1 ≠ neg c.2 := fun e => by
      have := congrArg Fin.val e
      simp only [pos, neg] at this
      omega
    by_cases hi : (i : ℕ) + 1 = k.2 l ∧ (c.1 : ℕ) = 0 ∧ (c.2 : ℕ) = 0
    · rw [if_pos hi]
      refine ⟨⟨fun u => 2 * π * u, continuous_const.mul continuous_subtype_val⟩, fun u => ?_,
        by simp⟩
      have hp : pos c.1 = lineSnd i := Fin.ext (show k.2 l + (c.1 : ℕ) = (i : ℕ) + 1 by omega)
      have hn : neg c.2 = lineFst i := Fin.ext (show k.2 l - 1 - (c.2 : ℕ) = (i : ℕ) by omega)
      rw [hval, hp, hn, exchangePoint_left, exchangePoint_right x (lineFst_ne_lineSnd i)]
      rw [show ((((x (lineFst i) + x (lineSnd i)) / 2 : ℝ) : ℂ) +
          circlePlace (2 * u) * ((h : ℝ) : ℂ)) - ((((x (lineFst i) + x (lineSnd i)) / 2 : ℝ) : ℂ) -
          circlePlace (2 * u) * ((h : ℝ) : ℂ)) = ((2 * h : ℝ) : ℂ) * circlePlace (2 * u) by
        push_cast; ring]
      rw [Complex.arg_real_mul _ (by linarith)]
      refine Subtype.ext ?_
      show ((Circle.exp (2 * π * u) : Circle) : ℂ) = _
      rw [Circle.coe_exp, Circle.coe_exp]
      have hn' := Complex.norm_mul_exp_arg_mul_I (circlePlace (2 * (u : ℝ)))
      rw [norm_circlePlace, Complex.ofReal_one, one_mul] at hn'
      rw [hn', circlePlace]
      push_cast
      ring_nf
    · rw [if_neg hi, Int.cast_zero, zero_mul]
      simp only [add_zero]
      refine (exists_lift_of_re_pos ⟨fun u => (neighbourTwist l i u).1 ⟨l, Sum.inl c.1⟩ -
          (neighbourTwist l i u).1 ⟨l, Sum.inr c.2⟩, ?_⟩ ?_ ?_)
      · exact ((continuous_apply _).comp (continuous_subtype_val.comp
          (neighbourTwist l i).continuous)).sub ((continuous_apply _).comp
            (continuous_subtype_val.comp (neighbourTwist l i).continuous))
      · have hmono : x (neg c.2) < x (pos c.1) := strictMono_componentPlaces l
          (show k.2 l - 1 - (c.2 : ℕ) < k.2 l + (c.1 : ℕ) by omega)
        refine Or.inl fun u => ?_
        show 0 < ((neighbourTwist l i u).1 ⟨l, Sum.inl c.1⟩ -
          (neighbourTwist l i u).1 ⟨l, Sum.inr c.2⟩).re
        rw [hval, Complex.sub_re, sub_pos]
        obtain ⟨hp1, hp2⟩ := hre _ (norm_circlePlace (2 * (u : ℝ))) (pos c.1)
        obtain ⟨hn1, hn2⟩ := hre _ (norm_circlePlace (2 * (u : ℝ))) (neg c.2)
        have hpv : ((pos c.1 : Fin _) : ℕ) = k.2 l + c.1 := rfl
        have hnv : ((neg c.2 : Fin _) : ℕ) = k.2 l - 1 - c.2 := rfl
        by_cases hp : pos c.1 = lineFst i ∨ pos c.1 = lineSnd i
        · by_cases hn : neg c.2 = lineFst i ∨ neg c.2 = lineSnd i
          · exfalso
            refine hi ?_
            have hf : ((lineFst i : Fin (k.2 l + k.1 l)) : ℕ) = i := rfl
            have hs : ((lineSnd i : Fin (k.2 l + k.1 l)) : ℕ) = i + 1 := rfl
            rcases hp with hp | hp <;> rcases hn with hn | hn <;>
              (have := congrArg Fin.val hp; have := congrArg Fin.val hn; omega)
          · push Not at hn
            obtain ⟨e, ho⟩ := hn2 hn.1 hn.2
            have := hp1 hp
            rcases ho with ho | ho
            · linarith [this.1]
            · exfalso
              rcases hp with hp | hp <;> rw [hp] at hmono <;> linarith
        · push Not at hp
          obtain ⟨e, ho⟩ := hp2 hp.1 hp.2
          by_cases hn : neg c.2 = lineFst i ∨ neg c.2 = lineSnd i
          · have := hn1 hn
            rcases ho with ho | ho
            · exfalso
              rcases hn with hn | hn <;> rw [hn] at hmono <;> linarith
            · linarith [this.2]
          · push Not at hn
            rw [e, (hn2 hn.1 hn.2).1]
            exact hmono
      · show (neighbourTwist l i 1).1 _ - _ = (neighbourTwist l i 0).1 _ - _
        rw [Path.source, Path.target]
  choose Γ hΓ hn using key
  rw [oppositeWinding_eq_of_lifts l _ Γ _ hΓ hn]
  congr 1
  by_cases hi : (i : ℕ) + 1 = k.2 l
  · have h1 : 0 < k.1 l := by omega
    have h2 : 0 < k.2 l := by omega
    rw [if_pos hi, Finset.sum_eq_single ((⟨0, h1⟩ : Fin (k.1 l)), (⟨0, h2⟩ : Fin (k.2 l)))]
    · simp [hi]
    · intro c _ hc
      refine if_neg fun hc' => hc (Prod.ext (Fin.ext hc'.2.1) (Fin.ext hc'.2.2))
    · simp
  · simp [hi]

namespace Theory

variable {A : Theory.{v} R N} {T : Knot.Tube L}

/-- The loops that act by the power of a sign given by their winding. -/
def windingLoops (A : Theory.{v} R N) (T : Knot.Tube L) (k : (Fin m → ℕ) × (Fin m → ℕ))
    (l : Fin m) (s : Rˣ) :
    Subgroup (FundamentalGroup (strandConfigurations k) (1 : CablePerm k).conf) where
  carrier := {g | ∀ d, A.classMap T (FundamentalGroup.toPath g) d =
    ((s ^ (oppositeWinding l g).toAdd : Rˣ) : R) • LinearMap.id}
  mul_mem' {p q} hp hq d := by
    show A.classMap T ((FundamentalGroup.toPath q).trans (FundamentalGroup.toPath p)) d = _
    rw [classMap_loop_trans, hp d, hq d, map_mul, toAdd_mul, zpow_add, Units.val_mul, mul_smul,
      LinearMap.smul_comp, LinearMap.id_comp]
  one_mem' d := by
    rw [map_one, toAdd_one, zpow_zero, Units.val_one, one_smul]
    exact classMap_refl d
  inv_mem' {p} hp d := by
    have h := classMap_loop_trans (A := A) (T := T) (FundamentalGroup.toPath p)
      (FundamentalGroup.toPath p).symm d
    rw [Path.Homotopic.Quotient.trans_symm, classMap_refl, hp d, LinearMap.comp_smul,
      LinearMap.comp_id] at h
    rw [map_inv, toAdd_inv, zpow_neg]
    show A.classMap T (FundamentalGroup.toPath p).symm d = _
    conv_rhs => rw [h, smul_smul, Units.inv_mul, one_smul]

/-- **If the full turns of neighbours of one direction act trivially and that of the innermost two
by a sign, a loop of the component acts by the power of the sign given by its winding.** -/
theorem classMap_eq_zpow_oppositeWinding {l : Fin m} {s : Rˣ}
    (hsame : ∀ i : Fin (k.2 l + k.1 l - 1), (i : ℕ) + 1 ≠ k.2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = LinearMap.id)
    (hopp : ∀ i : Fin (k.2 l + k.1 l - 1), (i : ℕ) + 1 = k.2 l → ∀ d,
      A.classMap T (Path.Homotopic.Quotient.mk (neighbourTwist l i)) d = (s : R) • LinearMap.id)
    (p : Path (1 : CablePerm k).conf (1 : CablePerm k).conf)
    (hp : ∀ u a, a.1 ≠ l → (p u).1 a = (1 : CablePerm k).conf.1 a) (d : ℤ × ℤ) :
    A.classMap T (Path.Homotopic.Quotient.mk p) d =
      ((s ^ (oppositeWinding l (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk p))).toAdd : Rˣ) : R) • LinearMap.id := by
  refine mem_of_neighbourTwist (H := windingLoops A T k l s) (fun i d => ?_)
    (fun τ hτ α c hc d => ?_) p hp d
  · rw [oppositeWinding_neighbourTwist, toAdd_ofAdd]
    by_cases hi : (i : ℕ) + 1 = k.2 l
    · rw [if_pos hi, zpow_one]
      exact hopp i hi d
    · rw [if_neg hi, zpow_zero, Units.val_one, one_smul]
      exact hsame i hi d
  · rw [oppositeWinding_conj]
    exact classMap_conj_smul hτ d α c (hc d)

end Theory

end Lasagna

end
