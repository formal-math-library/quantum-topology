/-
Parallels of every framing, and words for zero-framed longitudes.
-/
import Canon.Lemmas.GroupTheory.LowerCentralGeneration
import Canon.Lemmas.Tangle.LongitudeLoop
import Canon.Lemmas.Tangle.Tube.MeridianLasso
import Mathlib.Topology.Order.ProjIcc

/-!
# Parallels of every framing

A loop in the top face around the initial point of a string, at the initial point of a parallel,
can be inserted at the start of the parallel: shrunk towards the initial point of the string with
the parameter `s` of the homotopy, and run in the first half of the time `s`, it does not disturb
the homotopy from the string.  With a lasso for the loop, the longitude loop of the new parallel
is that of the old one times a meridian or its inverse.  Hence, once a string has a parallel and
the meridians generate the group of the string link modulo commutators, the string has words for
its zero-framed longitude modulo every term of the lower central series.

## Main results

* `TangleB.IsStringLink.exists_isParallel_trans`: a loop of the top face inserted at the start
  of a parallel.
* `TangleB.IsStringLink.exists_isParallel_zpow`: parallels of every framing.
* `TangleB.IsStringLink.exists_isZeroFramedLongitudeWord_of_generates`: the words.
-/

open Set unitInterval Filter Topology

noncomputable section

/-- A bounded continuous curve, shrunk with the parameter `s` and run at the speed `1 / s`,
depends continuously on `s` and the time, also at `s = 0`. -/
theorem continuous_smul_comp_div {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {q : ℝ → E}
    (hq : Continuous q) {M : ℝ} (hM : ∀ u, ‖q u‖ ≤ M) :
    Continuous fun z : ℝ × ℝ => z.1 • q (z.2 / z.1) := by
  refine continuous_iff_continuousAt.2 fun z => ?_
  rcases eq_or_ne z.1 0 with h | h
  · rw [ContinuousAt, h, zero_smul]
    refine squeeze_zero_norm (a := fun y : ℝ × ℝ => |y.1| * M) (fun y => ?_) ?_
    · rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hM _) (abs_nonneg _)
    · have hb : Continuous fun y : ℝ × ℝ => |y.1| * M := by fun_prop
      simpa [h] using hb.tendsto z
  · exact continuousAt_fst.smul (hq.continuousAt.comp (continuousAt_snd.div continuousAt_fst h))

namespace Path.Homotopic

variable {X : Type*} [TopologicalSpace X] {x y z w : X}

/-- A loop `ℓ` inserted after the path `a` is, up to homotopy, its conjugate by `a` put in
front. -/
theorem Quotient.mk_insert_loop (a : Path x y) (ℓ : Path y y) (γ : Path y z) (δ : Path z w) :
    Quotient.mk (a.trans ((ℓ.trans γ).trans δ)) =
      Quotient.mk (((a.trans ℓ).trans a.symm).trans (a.trans (γ.trans δ))) := by
  simp only [Quotient.mk_trans, Quotient.mk_symm, Quotient.trans_assoc,
    Quotient.symm_trans_cancel_left]

/-- The conjugates of a loop and of its inverse by a path cancel. -/
theorem Quotient.mk_conj_trans_conj_symm (a : Path x y) (ℓ : Path y y) :
    (Quotient.mk ((a.trans ℓ).trans a.symm)).trans
      (Quotient.mk ((a.trans ℓ.symm).trans a.symm)) = Quotient.refl x := by
  simp only [Quotient.mk_trans, Quotient.mk_symm, Quotient.trans_assoc,
    Quotient.symm_trans_cancel_left]
  rw [← Quotient.trans_assoc (Quotient.mk ℓ), Quotient.trans_symm, Quotient.refl_trans,
    Quotient.trans_symm]

end Path.Homotopic

namespace TangleB

variable {n : ℕ} {p : Fin n → ℝ} {L : TangleB n 0} {j : Fin n} {d : ℝ} {c : C(I, ℝ × ℝ × ℝ)}

namespace IsStringLink

/-- **A loop inserted at the start of a parallel.**  A loop of the top face at the initial point of
a parallel of the `j`-th string that stays within `gap p j` of the end point in the first
coordinate, followed by the parallel, is a parallel of the string. -/
theorem exists_isParallel_trans (hL : L.IsStringLink p) (hc : L.IsParallel p j d c)
    (ℓ : Path (⟨(p j, -d, L.height), hL.frontPoint_mem_complement j hc.1 hc.2.1 (Or.inr rfl)⟩ :
        L.complement) ⟨(p j, -d, L.height), hL.frontPoint_mem_complement j hc.1 hc.2.1 (Or.inr rfl)⟩)
    (hℓ : ∀ t, (ℓ t).1.2.2 = L.height ∧ |(ℓ t).1.1 - p j| ≤ gap p j) :
    ∃ (c' : C(I, ℝ × ℝ × ℝ)) (hc' : L.IsParallel p j d c'), hc'.path = ℓ.trans hc.path := by
  obtain ⟨hd, hd1, K, hK0, hK1, hKe, hKmem⟩ := id hc
  have hw : L.width = 1 := hL.1
  have hgl := hL.gap_lt_left j
  have hgr := hL.gap_lt_right j
  -- the displacement of the loop from the end point
  set q : ℝ → ℝ × ℝ := fun u => ((ℓ.extend u).1.1 - p j, (ℓ.extend u).1.2.1) with hq
  have hqc : Continuous q := by
    have h : Continuous fun u => (ℓ.extend u).1 :=
      continuous_subtype_val.comp ℓ.continuous_extend
    exact (h.fst.sub continuous_const).prodMk h.snd.fst
  have hmem : ∀ u, ∃ t, ℓ.extend u = ℓ t := fun u => by
    have h : ℓ.extend u ∈ range ℓ.extend := mem_range_self u
    rw [Path.extend_range] at h
    obtain ⟨t, ht⟩ := h
    exact ⟨t, ht.symm⟩
  have hqbd : ∀ u, |(q u).1| ≤ gap p j ∧ |(q u).2| ≤ 1 := fun u => by
    obtain ⟨t, ht⟩ := hmem u
    simp only [hq, ht]
    exact ⟨(hℓ t).2, abs_le.2 (ℓ t).2.1.2.1⟩
  have hqne : ∀ u, q u ≠ 0 := fun u h => by
    obtain ⟨t, ht⟩ := hmem u
    simp only [hq, ht, Prod.mk_eq_zero, sub_eq_zero] at h
    refine (ℓ t).2.2 (Or.inl (mem_iUnion.2 ⟨j, 0, left_mem_Icc.2 zero_le_one, ?_⟩))
    rw [(hL.2 j).1]
    exact Prod.ext h.1.symm (Prod.ext h.2.symm (hℓ t).1.symm)
  have hbound : ∀ u, ‖q u‖ ≤ max (gap p j) 1 := fun u =>
    max_le_max ((hqbd u).1) ((hqbd u).2)
  set v : I × I → ℝ × ℝ := fun z => (z.1 : ℝ) • q (2 * (z.2 : ℝ) / z.1) with hv
  set A : I × I → ℝ × ℝ × ℝ := fun z => (p j + (v z).1, (v z).2, L.height) with hA
  set B : I × I → ℝ × ℝ × ℝ := fun z =>
    K (z.1, projIcc 0 1 zero_le_one (((z.2 : ℝ) - z.1 / 2) / (1 - z.1 / 2))) with hB
  have hvc : Continuous v :=
    (continuous_smul_comp_div hqc hbound).comp
      (((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_const.mul (continuous_subtype_val.comp continuous_snd))) :
        Continuous fun z : I × I => ((z.1 : ℝ), 2 * (z.2 : ℝ)))
  have hAc : Continuous A :=
    (continuous_const.add hvc.fst).prodMk (hvc.snd.prodMk continuous_const)
  have hden : ∀ s : I, (1 - (s : ℝ) / 2) ≠ 0 := fun s => by linarith [s.2.2]
  have hBc : Continuous B :=
    K.continuous.comp (continuous_fst.prodMk (continuous_projIcc.comp
      (Continuous.div (by fun_prop) (by fun_prop) fun z => hden z.1)))
  have hq1 : q 1 = (0, -d) := by simp [hq]
  have hq0 : q 0 = (0, -d) := by simp [hq]
  have hagree : ∀ z : I × I, (z.2 : ℝ) = (z.1 : ℝ) / 2 → A z = B z := by
    intro z hz
    have hB0 : B z = (p j, -((z.1 : ℝ) * d), L.height) := by
      rw [hB]
      simp only [hz, sub_self, zero_div, projIcc_left]
      exact (hKe z.1).1
    rw [hB0, hA]
    rcases eq_or_ne (z.1 : ℝ) 0 with h | h
    · simp [hv, h]
    · have e : 2 * (z.2 : ℝ) / z.1 = 1 := by rw [hz]; field_simp
      simp [hv, e, hq1]
  set K' : C(I × I, ℝ × ℝ × ℝ) :=
    ⟨fun z => if (z.2 : ℝ) ≤ (z.1 : ℝ) / 2 then A z else B z,
      hAc.if_le hBc (continuous_subtype_val.comp continuous_snd)
        ((continuous_subtype_val.comp continuous_fst).div_const 2) hagree⟩ with hK'
  have hK'apply : ∀ z, K' z = if (z.2 : ℝ) ≤ (z.1 : ℝ) / 2 then A z else B z := fun _ => rfl
  clear_value K'
  have hK'0 : ∀ t : I, K' (0, t) = L.arc j t := by
    intro t
    have hBt : B (0, t) = L.arc j t := by
      simp only [hB, Icc.coe_zero, zero_div, sub_zero, div_one, projIcc_val]
      exact hK0 t
    by_cases h : (t : ℝ) ≤ ((0 : I) : ℝ) / 2
    · rw [hK'apply, if_pos h, hagree (0, t) (le_antisymm h (by simpa using t.2.1)), hBt]
    · rw [hK'apply, if_neg h, hBt]
  have hends : ∀ s : I, K' (s, 0) = (p j, -((s : ℝ) * d), L.height) ∧
      K' (s, 1) = (p j, -((s : ℝ) * d), 0) := by
    intro s
    refine ⟨?_, ?_⟩
    · rw [hK'apply, if_pos (by simpa using div_nonneg s.2.1 (zero_le_two (α := ℝ)))]
      simp [hA, hv, hq0]
    · rw [hK'apply, if_neg (by simp only [Icc.coe_one, not_le]; linarith [s.2.2])]
      simp only [hB, Icc.coe_one, div_self (hden s), projIcc_right]
      exact (hKe s).2
  refine ⟨K'.comp ((ContinuousMap.const I (1 : I)).prodMk (ContinuousMap.id I)),
    ⟨hd, hd1, K', hK'0, fun t => rfl, hends, fun s t hs => ?_⟩, ?_⟩
  · rw [hK'apply]
    split_ifs with h
    · -- a shrunk point of the loop is in the top face, off the end points
      set u := 2 * ((s, t).2 : ℝ) / (s, t).1
      obtain ⟨h1, h2⟩ := hqbd u
      have hs0 : (0 : ℝ) < s := hs
      have h1' : |(s : ℝ) * (q u).1| ≤ gap p j := by
        rw [abs_mul, abs_of_pos hs0]
        exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans h1
      have h2' : |(s : ℝ) * (q u).2| ≤ 1 := by
        rw [abs_mul, abs_of_pos hs0]
        exact (mul_le_of_le_one_left (abs_nonneg _) s.2.2).trans h2
      obtain ⟨h1l, h1r⟩ := abs_le.1 h1'
      obtain ⟨h2l, h2r⟩ := abs_le.1 h2'
      refine hL.mem_complement_face ⟨⟨?_, ?_⟩, ⟨h2l, h2r⟩, L.height_pos.le, le_refl _⟩
        (Or.inr rfl) ?_
      · change 0 ≤ p j + (s : ℝ) * (q u).1
        linarith
      · change p j + (s : ℝ) * (q u).1 ≤ L.width
        rw [hw]; linarith
      · by_cases hy : (q u).2 = 0
        · right
          intro l hl
          change p j + (s : ℝ) * (q u).1 = p l at hl
          rcases eq_or_ne l j with rfl | hlj
          · have hx : (q u).1 = 0 := by
              rcases mul_eq_zero.1 (by linarith : (s : ℝ) * (q u).1 = 0) with h0 | h0
              · exact absurd h0 hs0.ne'
              · exact h0
            exact hqne u (Prod.ext hx hy)
          · have h' := gap_le p j (x := p l) (Or.inr (Or.inr ⟨l, hlj, rfl⟩))
            rw [← hl, add_sub_cancel_left] at h'
            linarith [gap_pos hL.point_injective hL.point_mem j, abs_nonneg ((s : ℝ) * (q u).1)]
        · exact Or.inl (mul_ne_zero hs0.ne' hy)
    · have hs' : (0 : I) < s := hs
      exact hKmem s _ hs'
  · refine Path.ext (funext fun t => Subtype.ext ?_)
    refine Eq.trans ?_ (congrArg Subtype.val (Path.trans_apply ℓ hc.path t)).symm
    change K' (1, t) = _
    rw [hK'apply]
    by_cases h : (t : ℝ) ≤ 1 / 2
    · rw [if_pos (by simpa using h), dif_pos h]
      simp only [hA, hv, hq, Icc.coe_one, div_one, one_smul,
        Path.extend_apply ℓ (⟨by linarith [t.2.1], by linarith⟩ : 2 * (t : ℝ) ∈ Icc (0 : ℝ) 1)]
      exact Prod.ext (add_sub_cancel _ _) (Prod.ext rfl (hℓ _).1.symm)
    · rw [if_neg (by simpa using h), dif_neg h]
      push Not at h
      have e : ((t : ℝ) - 1 / 2) / (1 - 1 / 2) = 2 * (t : ℝ) - 1 := by ring
      simp only [hB, Icc.coe_one, e]
      rw [projIcc_of_mem zero_le_one ((unitInterval.two_mul_sub_one_mem_iff).2 ⟨h.le, t.2.2⟩)]
      exact hK1 _

/-- The class, in the group of the string link, of a loop followed by another is the product of
the classes. -/
theorem op_fromPath_trans (γ δ : Path L.basePoint L.basePoint) :
    MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (γ.trans δ))) =
      MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) *
        MulOpposite.op (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk δ)) := by
  rw [← MulOpposite.op_mul, FundamentalGroup.mul_def]
  rfl

/-- **Changing the framing by one.**  For every parallel of the `j`-th string and either sign
there is a parallel at the same distance whose longitude is the old one times the meridian of the
string or its inverse. -/
theorem exists_isParallel_mul (hL : L.IsStringLink p) (hc : L.IsParallel p j d c) (b : Bool) :
    ∃ (c' : C(I, ℝ × ℝ × ℝ)) (hc' : L.IsParallel p j d c'),
      MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc'))) =
        (if b then hL.meridianHom (FreeGroup.of j) else (hL.meridianHom (FreeGroup.of j))⁻¹) *
          MulOpposite.op (FundamentalGroup.fromPath
            (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) := by
  have hd := hc.1
  have hd1 := hc.2.1
  have hw : L.width = 1 := hL.1
  have hg := gap_pos hL.point_injective hL.point_mem j
  have hz₁ : L.height ∈ Icc (0 : ℝ) L.height := ⟨L.height_pos.le, le_refl _⟩
  -- the segments of the longitude loop
  have hO := L.frontPoint_mem_frontHalf hz₁
  have hP := hL.frontPoint_mem_frontHalf j hd hd1 (z := L.height) (Or.inr rfl)
  have hO₀ := L.frontPoint_mem_frontHalf (z := (0 : ℝ)) ⟨le_refl _, L.height_pos.le⟩
  have hP₀ := hL.frontPoint_mem_frontHalf j hd hd1 (z := (0 : ℝ)) (Or.inl rfl)
  have hsegA : ∀ t : I, segPoint (L.width / 2, -1, L.height) (p j, -d, L.height) t ∈
      L.frontHalf L.height := fun t => by
    have := (L.convex_frontHalf L.height) hO hP (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
    simpa [segPoint, smul_eq_mul] using this
  have ha : ∀ t : I, segPoint (L.width / 2, -1, L.height) (p j, -d, L.height) t ∈ L.complement :=
    fun t => L.frontHalf_subset_complement (Or.inr rfl) (hsegA t)
  have hb : ∀ t : I, segPoint (L.width / 2, -1, 0) (p j, -d, 0) t ∈ L.complement := fun t => by
    refine L.frontHalf_subset_complement (Or.inl rfl) ?_
    have := (L.convex_frontHalf 0) hO₀ hP₀ (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel 1 _)
    simpa [segPoint, smul_eq_mul] using this
  set a : Path L.basePoint
      ⟨(p j, -d, L.height), hL.frontPoint_mem_complement j hd hd1 (Or.inr rfl)⟩ :=
    segPath _ _ ha with hadef
  set l := hL.lasso j hd hd1 (half_pos hg) (half_lt_self hg) (Or.inr rfl) with hl
  have hlmem : ∀ t, (l t).1.2.2 = L.height ∧ |(l t).1.1 - p j| ≤ gap p j := fun t => by
    have hm : 0 < min (gap p j / 2) d := lt_min (half_pos hg) hd
    obtain ⟨h1, -, -, h4⟩ := hL.lasso_mem_rectAnnulus j hd hd1 (half_pos hg) (half_lt_self hg)
      (Or.inr rfl) (ρ := min (gap p j / 2) d / 2)
      ((half_lt_self hm).trans_le (min_le_right _ _))
      (by linarith [min_le_left (gap p j / 2) d]) t
    exact ⟨h4, h1⟩
  obtain ⟨c', hc', hpath⟩ := hL.exists_isParallel_trans hc (if b then l else l.symm) (fun t => by
    cases b
    · exact hlmem (σ t)
    · exact hlmem t)
  refine ⟨c', hc', ?_⟩
  have hmer : hL.meridianHom (FreeGroup.of j) = MulOpposite.op (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk ((a.trans l).trans a.symm))) := by
    rw [meridianHom_of]
    congr 2
    exact Path.Homotopic.Quotient.eq.2 (hL.meridianLoop_homotopic_lasso j hd hd1 (half_pos hg)
      (half_lt_self hg) a hsegA)
  have key : Path.Homotopic.Quotient.mk (hL.longitudeLoop hc') = Path.Homotopic.Quotient.mk
      (((a.trans (if b then l else l.symm)).trans a.symm).trans (hL.longitudeLoop hc)) := by
    rw [hL.longitudeLoop_eq hc' ha hb, hL.longitudeLoop_eq hc ha hb, hpath]
    exact Path.Homotopic.Quotient.mk_insert_loop a _ _ _
  rw [key, op_fromPath_trans]
  congr 1
  cases b
  · rw [hmer, ← MulOpposite.op_inv]
    congr 1
    refine eq_inv_of_mul_eq_one_left ?_
    rw [FundamentalGroup.mul_def]
    simp only [Bool.false_eq_true, if_false]
    exact Path.Homotopic.Quotient.mk_conj_trans_conj_symm a l
  · simpa using hmer.symm

/-- **Parallels of every framing.**  From one parallel of the `j`-th string, parallels at the same
distance whose longitudes are its longitude times any power of the meridian of the string. -/
theorem exists_isParallel_zpow (hL : L.IsStringLink p) (hc : L.IsParallel p j d c) (e : ℤ) :
    ∃ (c' : C(I, ℝ × ℝ × ℝ)) (hc' : L.IsParallel p j d c'),
      MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc'))) =
        hL.meridianHom (FreeGroup.of j) ^ e * MulOpposite.op (FundamentalGroup.fromPath
          (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) := by
  induction e with
  | zero => exact ⟨c, hc, by rw [zpow_zero, one_mul]⟩
  | succ e ih =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih
    obtain ⟨c₂, hc₂, h₂⟩ := hL.exists_isParallel_mul hc₁ true
    refine ⟨c₂, hc₂, ?_⟩
    rw [h₂, h₁, if_pos rfl, ← mul_assoc, add_comm, zpow_one_add]
  | pred e ih =>
    obtain ⟨c₁, hc₁, h₁⟩ := ih
    obtain ⟨c₂, hc₂, h₂⟩ := hL.exists_isParallel_mul hc₁ false
    refine ⟨c₂, hc₂, ?_⟩
    rw [h₂, h₁, if_neg Bool.false_ne_true, ← mul_assoc, sub_eq_add_neg, add_comm, zpow_add,
      zpow_neg_one]

/-- **Words for zero-framed longitudes.**  If the `j`-th string has a parallel and the meridians
generate the group of the string link together with its commutators, the string has a word for
its zero-framed longitude modulo every term of the lower central series. -/
theorem exists_isZeroFramedLongitudeWord_of_generates (hL : L.IsStringLink p)
    (hc : L.IsParallel p j d c)
    (hgen : hL.meridianHom.range ⊔ commutator (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ = ⊤)
    (k : ℕ) : ∃ w, hL.IsZeroFramedLongitudeWord k j w := by
  set lam := MulOpposite.op (FundamentalGroup.fromPath
    (Path.Homotopic.Quotient.mk (hL.longitudeLoop hc))) with hlam
  have h1 : lam ∈ hL.meridianHom.range ⊔
      (⊤ : Subgroup (FundamentalGroup ↥L.complement L.basePoint)ᵐᵒᵖ).lowerCentralSeries k := by
    rw [Subgroup.sup_lowerCentralSeries_eq_top _ hgen k]
    exact Subgroup.mem_top _
  obtain ⟨g, ⟨w, rfl⟩, z, hz, hwz⟩ := Subgroup.mem_sup_of_normal_right.1 h1
  set e := Multiplicative.toAdd
    (FreeGroup.lift (fun i => Multiplicative.ofAdd (if i = j then (1 : ℤ) else 0)) w) with he
  obtain ⟨c', hc', hc'e⟩ := hL.exists_isParallel_zpow hc (-e)
  refine ⟨FreeGroup.of j ^ (-e) * w, ?_, d, c', hc', ?_⟩
  · apply Multiplicative.toAdd.injective
    rw [_root_.map_mul, map_zpow, FreeGroup.lift_apply_of, if_pos rfl, toAdd_mul, toAdd_zpow,
      toAdd_ofAdd, ← he, toAdd_one, smul_eq_mul, mul_one, neg_add_cancel]
  · rw [hc'e, ← hlam, ← hwz, _root_.map_mul, map_zpow]
    simpa [mul_assoc] using hz

end IsStringLink

end TangleB

end
