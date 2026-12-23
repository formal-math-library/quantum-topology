/-
Local families of ribbon graphs with the pictures of braids in a box.
-/
import Canon.Skein.Hecke.Basic
import Canon.Lemmas.Hecke.VerticalGraph

/-!
# Braids in a box as local families of ribbon graphs

A geometric braid on `n` strands whose strands keep to the slots of the box and keep apart gives
a ribbon graph between two copies of one framed set of `n` points: the bands follow the scaled
braid inside a box round the middle and run straight outside it.  The graphs of several such
braids form a local family with the pictures of the braids.

## Main results

* `Homfly.SpecialRibbonGraph.exists_braidFamily`: the family of separated braids, and of words.
* `Homfly.SpecialRibbonGraph.exists_crossingFamily`: the two crossings and the trivial braid.
-/

open Set unitInterval

namespace GeometricBraid

variable {n : ℕ}

/-- The strands stay over the slots `0, …, n - 1` within distance `1 / 2`, and two of them are
either `1 / 2` apart along the slots or `1 / 4` apart across them. -/
def IsSeparated (β : GeometricBraid n) : Prop :=
  ∀ t : I, (∀ j, (β.strand j t).1 ∈ Icc (0 : ℝ) (n - 1) ∧ |(β.strand j t).2| ≤ 1 / 2) ∧
    ∀ j k, j ≠ k → 1 / 2 ≤ |(β.strand j t).1 - (β.strand k t).1| ∨
      1 / 4 ≤ |(β.strand j t).2 - (β.strand k t).2|

/-- A natural number below `n` is a slot. -/
theorem natCast_mem_slots (j : Fin n) : ((j : ℕ) : ℝ) ∈ Icc (0 : ℝ) (n - 1) :=
  ⟨Nat.cast_nonneg _, le_sub_iff_add_le.2 (by exact_mod_cast j.2)⟩

/-- The trivial braid is separated. -/
theorem isSeparated_refl : (refl n).IsSeparated := fun t => by
  refine ⟨fun j => ⟨natCast_mem_slots j, ?_⟩, fun j k hjk => Or.inl ?_⟩
  · show |(0 : ℝ)| ≤ 1 / 2
    norm_num
  · show 1 / 2 ≤ |((j : ℕ) : ℝ) - (k : ℕ)|
    have h : (1 : ℤ) ≤ |((j : ℕ) : ℤ) - (k : ℕ)| :=
      Int.one_le_abs (sub_ne_zero.2 fun e => hjk (Fin.ext (by exact_mod_cast e)))
    have h' : (1 : ℝ) ≤ |((j : ℕ) : ℝ) - (k : ℕ)| := by exact_mod_cast h
    linarith

/-- Stacking keeps braids separated. -/
theorem IsSeparated.trans {β γ : GeometricBraid n} (hβ : β.IsSeparated) (hγ : γ.IsSeparated) :
    (β.trans γ).IsSeparated := fun t => by
  have e : ∀ j, (β.trans γ).strand j t = _ := fun j =>
    Path.trans_apply (β.strand j) (γ.strand (β.perm j)) t
  by_cases h : (t : ℝ) ≤ 1 / 2
  · refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · simp only [e, dif_pos h]
      exact (hβ _).1 j
    · simp only [e, dif_pos h]
      exact (hβ _).2 j k hjk
  · refine ⟨fun j => ?_, fun j k hjk => ?_⟩
    · simp only [e, dif_neg h]
      exact (hγ _).1 _
    · simp only [e, dif_neg h]
      exact (hγ _).2 _ _ (β.perm.injective.ne hjk)

/-- The elementary braids are separated. -/
theorem isSeparated_generator (i : Fin (n - 1)) (p : Bool) : (generator i p).IsSeparated := by
  intro t
  have hi : ((i : ℕ) : ℝ) + 2 ≤ n := by exact_mod_cast (show (i : ℕ) + 2 ≤ n by omega)
  have hi0 : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg _
  have ht0 := t.2.1
  have ht1 := t.2.2
  have ha : 0 ≤ (t : ℝ) * (1 - t) := mul_nonneg ht0 (by linarith)
  have ha' : (t : ℝ) * (1 - t) ≤ 1 / 4 := by nlinarith [sq_nonneg ((t : ℝ) - 1 / 2)]
  have hs : |(if p then (-1 : ℝ) else 1)| = 1 := by cases p <;> simp
  have hx : ∀ j : Fin n, (j : ℕ) ≠ i → (j : ℕ) ≠ (i : ℕ) + 1 →
      generatorStrand i p j t = (((j : ℕ) : ℝ), 0) := fun j h h' => by
    simp [generatorShift, h, h']
  have hl : ∀ j : Fin n, (j : ℕ) = i → generatorStrand i p j t =
      (((i : ℕ) : ℝ) + t, (if p then -1 else 1) * ((t : ℝ) * (1 - t))) := fun j h => by
    simp [generatorShift, h]
  have hr : ∀ j : Fin n, (j : ℕ) = (i : ℕ) + 1 → generatorStrand i p j t =
      (((i : ℕ) : ℝ) + 1 - t, -((if p then -1 else 1) * ((t : ℝ) * (1 - t)))) := fun j h => by
    simp [generatorShift, h, sub_eq_add_neg]
  refine ⟨fun j => ?_, fun j k hjk => ?_⟩
  · show (generatorStrand i p j t).1 ∈ _ ∧ |(generatorStrand i p j t).2| ≤ _
    by_cases h : (j : ℕ) = i
    · rw [hl j h]
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      show |_ * _| ≤ _
      rw [abs_mul, hs, abs_of_nonneg ha]
      linarith
    by_cases h' : (j : ℕ) = (i : ℕ) + 1
    · rw [hr j h']
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      show |-(_ * _)| ≤ _
      rw [abs_neg, abs_mul, hs, abs_of_nonneg ha]
      linarith
    rw [hx j h h']
    exact ⟨natCast_mem_slots j, by norm_num⟩
  · show 1 / 2 ≤ |(generatorStrand i p j t).1 - (generatorStrand i p k t).1| ∨
      1 / 4 ≤ |(generatorStrand i p j t).2 - (generatorStrand i p k t).2|
    have hn : (j : ℕ) ≠ k := fun e => hjk (Fin.ext e)
    have hpair : 1 / 2 ≤ |(((i : ℕ) : ℝ) + t) - ((i : ℕ) + 1 - t)| ∨
        1 / 4 ≤ |(if p then (-1 : ℝ) else 1) * ((t : ℝ) * (1 - t)) -
          -((if p then (-1 : ℝ) else 1) * ((t : ℝ) * (1 - t)))| := by
      by_cases hm : (t : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t : ℝ)
      · refine Or.inl ?_
        rcases hm with hm | hm
        · rw [abs_of_nonpos (by linarith)]
          linarith
        · rw [abs_of_nonneg (by linarith)]
          linarith
      · push Not at hm
        refine Or.inr ?_
        rw [sub_neg_eq_add, ← two_mul, abs_mul, abs_mul, hs, abs_of_nonneg ha, abs_two]
        nlinarith
    have hfar : ∀ a b : ℕ, a < b → ((a : ℕ) : ℝ) + 1 ≤ (b : ℕ) := fun a b h => by exact_mod_cast h
    have hout : ∀ j k : Fin n, (j : ℕ) ≠ k → (k : ℕ) ≠ i → (k : ℕ) ≠ (i : ℕ) + 1 →
        1 / 2 ≤ |(generatorStrand i p j t).1 - (generatorStrand i p k t).1| := by
      intro j k hn h h'
      rw [hx k h h']
      by_cases g : (j : ℕ) = i
      · rw [hl j g]
        rcases Nat.lt_or_gt_of_ne h with q | q
        · rw [le_abs]
          left
          dsimp only
          linarith [hfar _ _ q]
        · rw [le_abs]
          right
          have := hfar _ _ (show (i : ℕ) + 1 < k by omega)
          push_cast at this
          dsimp only
          linarith
      by_cases g' : (j : ℕ) = (i : ℕ) + 1
      · rw [hr j g']
        rcases Nat.lt_or_gt_of_ne h with q | q
        · rw [le_abs]
          left
          dsimp only
          linarith [hfar _ _ q]
        · rw [le_abs]
          right
          have := hfar _ _ (show (i : ℕ) + 1 < k by omega)
          push_cast at this
          dsimp only
          linarith
      rw [hx j g g', le_abs]
      rcases Nat.lt_or_gt_of_ne hn with q | q
      · right
        dsimp only
        linarith [hfar _ _ q]
      · left
        dsimp only
        linarith [hfar _ _ q]
    by_cases h : (k : ℕ) = i
    · by_cases h' : (j : ℕ) = (i : ℕ) + 1
      · rw [hr j h', hl k h, abs_sub_comm, abs_sub_comm (-_ : ℝ)]
        exact hpair
      · rw [abs_sub_comm]
        exact Or.inl (hout k j hn.symm (fun e => hn (e.trans h.symm)) h')
    by_cases h' : (k : ℕ) = (i : ℕ) + 1
    · by_cases g : (j : ℕ) = i
      · rw [hl j g, hr k h']
        exact hpair
      · rw [abs_sub_comm]
        exact Or.inl (hout k j hn.symm g (fun e => hn (e.trans h'.symm)))
    exact Or.inl (hout j k hn h h')

/-- The braid of a word is separated. -/
theorem isSeparated_ofWord : ∀ w : List (Fin (n - 1) × Bool), (ofWord w).IsSeparated
  | [] => isSeparated_refl
  | l :: w => (isSeparated_generator l.1 l.2).trans (isSeparated_ofWord w)

end GeometricBraid

namespace Homfly

namespace SpecialRibbonGraph

variable {n : ℕ}

/-- The position of a thickened band in the picture of a braid. -/
noncomputable def braidPoint (β : GeometricBraid n) (j : Fin n) (u : I) (s r : ℝ) : ℂ :=
  ⟨(4 * (β.strand j u).1 + 1 + s) / (4 * n) - 1 / 2, (β.strand j u).2 / n + r / (16 * n)⟩

/-- The parameter of the braid at a height: the box reaches from `1 / 4` to `3 / 4`. -/
noncomputable def boxTime (t : ℝ) : I :=
  projIcc 0 1 zero_le_one (2 * t - 1 / 2)

/-- The thickened band over a strand: the scaled picture in the box, straight outside. -/
noncomputable def braidChart (β : GeometricBraid n) (j : Fin n) : C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  ⟨fun z => (((1 / 4 : ℝ) : ℂ) * braidPoint β j (boxTime z.1) z.2.1 z.2.2, z.1), by
    have h : Continuous fun z : ℝ × ℝ × ℝ => β.strand j (boxTime z.1) :=
      (β.strand j).continuous.comp (continuous_projIcc.comp (by fun_prop))
    unfold braidPoint
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop⟩

/-- The middle of the slot `j` of the scaled box. -/
noncomputable def slotPoint (n : ℕ) (j : Fin n) : ℂ :=
  (((1 / 4) * ((4 * (j : ℕ) + 3 / 2) / (4 * n) - 1 / 2) : ℝ) : ℂ)

/-- Different slots have different middles. -/
theorem slotPoint_injective : Function.Injective (slotPoint n) := fun j k h => by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have h' := Complex.ofReal_inj.1 h
  field_simp at h'
  exact Fin.ext (by exact_mod_cast (show ((j : ℕ) : ℝ) = (k : ℕ) by linarith))

/-- The middles of the slots lie in the open disc. -/
theorem norm_slotPoint_lt_one (j : Fin n) : ‖slotPoint n j‖ < 1 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have hj : ((j : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast j.2
  have h0 : (0 : ℝ) ≤ (4 * ((j : ℕ) : ℝ) + 3 / 2) / (4 * n) := by positivity
  have h1 : (4 * ((j : ℕ) : ℝ) + 3 / 2) / (4 * n) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  rw [slotPoint, Complex.norm_real, Real.norm_eq_abs, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- The slots of the scaled box as a framed set of points of sign `+`. -/
noncomputable def slots (n : ℕ) : FramedPoints where
  points := Finset.univ.image (slotPoint n)
  norm_lt_one p hp := by
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hp
    exact norm_slotPoint_lt_one j
  direction _ := 1
  sign _ := 1

/-- The numbering of the slots. -/
noncomputable def slotEquiv (n : ℕ) : Fin n ≃ (slots n).points :=
  Equiv.ofBijective (fun j => ⟨slotPoint n j, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    ⟨fun _ _ h => slotPoint_injective (Subtype.ext_iff.1 h), fun p => by
      obtain ⟨j, -, hj⟩ := Finset.mem_image.1 p.2
      exact ⟨j, Subtype.ext hj⟩⟩

/-- There are `n` slots. -/
theorem card_slots (n : ℕ) : (slots n).points.card = n := by
  simp [slots, Finset.card_image_of_injective _ slotPoint_injective]

/-- Below the box the parameter is `0`. -/
theorem boxTime_zero : boxTime 0 = 0 := projIcc_of_le_left _ (by norm_num)

/-- Above the box the parameter is `1`. -/
theorem boxTime_one : boxTime 1 = 1 := projIcc_of_right_le _ (by norm_num)

/-- At the two ends a band covers a segment round a slot. -/
theorem braidChart_end (β : GeometricBraid n) (j k : Fin n) {t : ℝ}
    (h : β.strand j (boxTime t) = GeometricBraid.basePoint k) (s : ℝ) :
    braidChart β j (t, s, 0) =
      (slotPoint n k + ((((s - 1 / 2) * (1 / (16 * n))) : ℝ) : ℂ), t) := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  refine Prod.ext ?_ rfl
  simp only [braidChart, ContinuousMap.coe_mk, braidPoint, slotPoint]
  rw [h]
  simp only [GeometricBraid.basePoint]
  refine Complex.ext ?_ ?_ <;>
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_div, mul_zero, zero_mul, add_zero, sub_zero]
  field_simp
  ring

/-- In the box the position of a band stays inside the open square. -/
theorem abs_braidPoint_lt {β : GeometricBraid n} (hβ : β.IsSeparated) (j : Fin n) (u : I) {s r : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (-1 : ℝ) 1) :
    |(braidPoint β j u s r).re| < 1 ∧ |(braidPoint β j u s r).im| < 1 := by
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast j.pos
  obtain ⟨⟨h1, h2⟩, h3⟩ := (hβ u).1 j
  have ha : 0 ≤ (4 * (β.strand j u).1 + 1 + s) / (4 * n) :=
    div_nonneg (by linarith [hs.1]) (by linarith)
  have hb : (4 * (β.strand j u).1 + 1 + s) / (4 * n) ≤ 1 :=
    (div_le_one (by linarith)).2 (by linarith [hs.2])
  refine ⟨abs_lt.2 ⟨by simp only [braidPoint]; linarith, by simp only [braidPoint]; linarith⟩, ?_⟩
  simp only [braidPoint]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_div, abs_div, abs_of_pos (show (0 : ℝ) < n by linarith),
    abs_of_pos (show (0 : ℝ) < 16 * n by linarith)]
  have h5 : |(β.strand j u).2| / n ≤ 1 / 2 :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith)
  have h6 : |r| / (16 * n) ≤ 1 / 16 :=
    (div_le_iff₀ (by linarith)).2 (by nlinarith [abs_le.2 hr])
  linarith

/-- A band is embedded with its thickening. -/
theorem braidChart_injective (β : GeometricBraid n) (j : Fin n) :
    Function.Injective (braidChart β j) := by
  rintro ⟨t, s, r⟩ ⟨t', s', r'⟩ h
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  simp only [braidChart, ContinuousMap.coe_mk, Prod.mk.injEq] at h
  obtain ⟨h1, rfl⟩ := h
  have h1' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h1
  have hre := congrArg Complex.re h1'
  have him := congrArg Complex.im h1'
  simp only [braidPoint] at hre him
  field_simp at hre him
  simp only [Prod.mk.injEq, true_and]
  exact ⟨by linarith, by linarith⟩

/-- Thickened bands of a separated braid do not meet. -/
theorem braidChart_separated {β : GeometricBraid n} (hβ : β.IsSeparated) {j k : Fin n}
    {t t' : ℝ} {s s' : I} {r r' : Icc (-1 : ℝ) 1}
    (h : braidChart β j (t, s, r) = braidChart β k (t', s', r')) :
    j = k ∧ t = t' ∧ s = s' ∧ r = r' := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  by_cases hjk : j = k
  · subst hjk
    have h' := braidChart_injective β j h
    simp only [Prod.mk.injEq] at h'
    exact ⟨rfl, h'.1, Subtype.ext h'.2.1, Subtype.ext h'.2.2⟩
  · exfalso
    simp only [braidChart, ContinuousMap.coe_mk, Prod.mk.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    have h1' := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h1
    have hre := congrArg Complex.re h1'
    have him := congrArg Complex.im h1'
    simp only [braidPoint] at hre him
    field_simp at hre him
    rcases (hβ (boxTime t)).2 j k hjk with q | q <;> rcases le_abs.1 q with q | q <;>
      linarith [s.2.1, s.2.2, s'.2.1, s'.2.2, r.2.1, r.2.2, r'.2.1, r'.2.2]

variable (N : ℕ)

/-- The ribbon graph of a separated braid between two copies of the slots. -/
noncomputable def braidGraph (β : GeometricBraid n) (hβ : β.IsSeparated) :
    SpecialRibbonGraph N (slots n) (slots n) :=
  let F : C(BandsOnly n × Icc (-1 : ℝ) 1, ℂ × ℝ) :=
    ((⟨fun z : Fin n × ℝ × ℝ × ℝ => braidChart β z.1 z.2,
      continuous_prod_of_discrete_left.2 fun b => (braidChart β b).continuous⟩ :
        C(Fin n × ℝ × ℝ × ℝ, ℂ × ℝ))).comp
      ⟨fun y => ((bandsCoord _ y.1).1, ((bandsCoord _ y.1).2.1 : ℝ),
        ((bandsCoord _ y.1).2.2 : ℝ), (y.2 : ℝ)), by fun_prop⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩, r⟩ ⟨⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', -⟩, r'⟩ h
    all_goals first | exact a.elim0 | exact a'.elim0 | exact c.elim0 | exact c'.elim0 | skip
    obtain ⟨rfl, ht, rfl, rfl⟩ := braidChart_separated (j := b) (k := b') (t := (t : ℝ))
      (t' := (t' : ℝ)) (s := s) (s' := s') (r := r) (r' := r') hβ h
    rw [Subtype.ext ht]
  { bands := n
    annuli := 0
    coupons := 0
    toFun := F.comp ⟨fun z => (z, ⟨0, by norm_num⟩), by fun_prop⟩
    attach :=
      { toFun := fun q => .inl (if q.2 then .inr (slotEquiv n (β.perm q.1))
          else .inl (slotEquiv n q.1))
        invFun := fun
          | .inl (.inl p) => ((slotEquiv n).symm p, false)
          | .inl (.inr p) => (β.perm.symm ((slotEquiv n).symm p), true)
          | .inr q => q.1.elim0
        left_inv := fun ⟨b, u⟩ => by cases u <;> simp
        right_inv := fun
          | .inl (.inl p) => by simp
          | .inl (.inr p) => by simp
          | .inr q => q.1.elim0 }
    attach_spec := by
      intro b u
      have hn : (0 : ℝ) < n := Nat.cast_pos.2 b.pos
      cases u
      · refine ⟨iff_of_true rfl rfl, 1 / (16 * n), by positivity, fun s => ?_⟩
        show braidChart β b ((0 : ℝ), (s : ℝ), 0) =
          (slotPoint n b + _ * ((1 : Circle) : ℂ), 0)
        rw [Circle.coe_one, mul_one]
        exact braidChart_end β b b (by rw [boxTime_zero]; exact (β.strand b).source) s
      · refine ⟨iff_of_false (by decide) (show ¬ ((1 : ℤˣ) = -1) by decide), 1 / (16 * n),
          by positivity, fun s => ?_⟩
        show braidChart β b ((1 : ℝ), (s : ℝ), 0) =
          (slotPoint n (β.perm b) + _ * ((1 : Circle) : ℂ), 1)
        rw [Circle.coe_one, mul_one]
        exact braidChart_end β b (β.perm b) (by rw [boxTime_one]; exact (β.strand b).target) s
    coupon_uniform := fun b b' e e' c => c.elim0
    injOn := fun z _ z' _ h => (Prod.ext_iff.1 (hF h)).1
    mem := by
      rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, -⟩)
      · obtain ⟨h1, h2⟩ := abs_braidPoint_lt hβ b (boxTime t) s.2 (r := 0) (by norm_num)
        refine ⟨?_, ?_⟩
        · show ‖((1 / 4 : ℝ) : ℂ) * braidPoint β b (boxTime t) s 0‖ < 1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < _)]
          have := Complex.norm_le_abs_re_add_abs_im (braidPoint β b (boxTime t) s 0)
          linarith
        · rcases eq_or_lt_of_le t.2.1 with h0 | h0
          · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl, rfl⟩
          rcases eq_or_lt_of_le t.2.2 with h1 | h1
          · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h1]; rfl, rfl⟩
          · exact Or.inl ⟨h0, h1⟩
      · exact a.elim0
      · exact c.elim0
    tame := ⟨⟨F, fun _ => rfl, hF.injOn⟩, fun b => ⟨braidChart β b, fun _ _ => rfl,
      (braidChart_injective β b).injOn⟩, fun a => a.elim0, fun c => c.elim0⟩ }

/-- The flags of the graph of a braid are those of its bands. -/
theorem flags_braidGraph (β : GeometricBraid n) (hβ : β.IsSeparated) :
    (braidGraph N β hβ).flags =
      ⋃ j, pieceFlags (fun p => braidChart β j ((p.1 : ℝ), (p.2 : ℝ), 0)) false := by
  ext q
  simp only [flags, mem_union, mem_iUnion]
  constructor
  · rintro ((⟨b, hb⟩ | ⟨a, -⟩) | ⟨c, -⟩)
    · exact ⟨b, hb⟩
    · exact a.elim0
    · exact c.elim0
  · rintro ⟨b, hb⟩
    exact Or.inl (Or.inl ⟨b, hb⟩)

/-- A flag of a graph of a braid that avoids the open box is a flag of that of every other. -/
theorem outside_flags_subset {β γ : GeometricBraid n} (hβ : β.IsSeparated) (hγ : γ.IsSeparated) :
    {q ∈ (braidGraph N β hβ).flags | ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 4) '' interior stdBox} ⊆
      (braidGraph N γ hγ).flags := by
  rintro q ⟨hq, hout⟩
  rw [flags_braidGraph] at hq ⊢
  obtain ⟨j, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
  have hside : ∀ u, (t u : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t u : ℝ) := fun u => by
    by_contra hm
    push Not at hm
    have c1 : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
    have c2 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
    have c3 : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
    have hopen : {p : ℂ × ℝ | |p.1.re| < 1 ∧ |p.1.im| < 1 ∧ |p.2| < 1} ⊆ interior stdBox :=
      interior_maximal (fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩)
        ((isOpen_lt c1 continuous_const).inter
          ((isOpen_lt c2 continuous_const).inter (isOpen_lt c3 continuous_const)))
    refine hout u ⟨(braidPoint β j (boxTime (t u)) (s u) 0, 4 * (t u : ℝ) - 2), ?_, ?_⟩
    · refine hopen ?_
      obtain ⟨h1, h2⟩ := abs_braidPoint_lt hβ j (boxTime (t u)) (s u).2 (r := 0) (by norm_num)
      exact ⟨h1, h2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · simp only [boxChart, braidChart, ContinuousMap.coe_mk, zero_add, Prod.mk.injEq, true_and]
      ring
  have hcase : (∀ u, (t u : ℝ) ≤ 1 / 4) ∨ ∀ u, 3 / 4 ≤ (t u : ℝ) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
    have ha' := (hside a).resolve_left (not_le.2 ha)
    have hb' := (hside b).resolve_right (not_le.2 hb)
    obtain ⟨u, hu⟩ := intermediate_value_univ b a
      (show Continuous fun u => (t u : ℝ) by fun_prop)
      ⟨hb'.trans (by norm_num : (1 : ℝ) / 4 ≤ 1 / 2),
        (by norm_num : (1 : ℝ) / 2 ≤ 3 / 4).trans ha'⟩
    rcases hside u with q | q <;> simp only at hu <;> linarith
  rw [mem_iUnion]
  rcases hcase with hl | hl
  · refine ⟨j, t, s, ht, hs, ?_⟩
    refine Prod.ext (funext fun u => ?_) rfl
    have e : boxTime (t u) = 0 := projIcc_of_le_left _ (by linarith [hl u])
    simp [braidChart, braidPoint, e]
  · refine ⟨γ.perm.symm (β.perm j), t, s, ht, hs, ?_⟩
    refine Prod.ext (funext fun u => ?_) rfl
    have e : boxTime (t u) = 1 := projIcc_of_right_le _ (by linarith [hl u])
    simp [braidChart, braidPoint, e]

/-- In the box the graph of a braid shows the picture of the braid. -/
theorem inside_flags {β : GeometricBraid n} (hβ : β.IsSeparated) :
    {q ∈ (braidGraph N β hβ).flags | ∀ u, q.1 u ∈ boxChart 0 (1 / 2) (1 / 4) '' stdBox} =
      (fun q => (boxChart 0 (1 / 2) (1 / 4) ∘ q.1, q.2)) '' braidPicture β (-1) 1 := by
  have hpoint : ∀ (j : Fin n) (u s : I),
      boxChart 0 (1 / 2) (1 / 4) ((⟨(4 * (β.strand j u).1 + 1 + s) / (4 * n) - 1 / 2,
        (β.strand j u).2 / n⟩ : ℂ), -1 + (1 - -1) * (u : ℝ)) =
      (((1 / 4 : ℝ) : ℂ) * braidPoint β j u s 0, 1 / 4 + (u : ℝ) / 2) := fun j u s => by
    simp only [boxChart, zero_add, braidPoint, zero_div, add_zero, Prod.mk.injEq, true_and]
    ring
  rw [flags_braidGraph]
  ext q
  constructor
  · rintro ⟨hq, hin⟩
    obtain ⟨j, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
    have hmem : ∀ u, 2 * (t u : ℝ) - 1 / 2 ∈ Icc (0 : ℝ) 1 := fun u => by
      obtain ⟨p, ⟨-, -, hp⟩, hpq⟩ := hin u
      have h2 := congrArg Prod.snd hpq
      simp only [boxChart, braidChart, ContinuousMap.coe_mk] at h2
      exact ⟨by linarith [(abs_le.1 hp).1], by linarith [(abs_le.1 hp).2]⟩
    have he : ∀ u, ((boxTime (t u) : I) : ℝ) = 2 * (t u : ℝ) - 1 / 2 := fun u => by
      rw [boxTime, projIcc_of_mem _ (hmem u)]
    let τ : C(I, I) := ⟨fun u => boxTime (t u), continuous_projIcc.comp (by fun_prop)⟩
    have hτ : Monotone τ := fun a b hab => monotone_projIcc zero_le_one (by
      have : (t a : ℝ) ≤ t b := ht hab
      linarith)
    refine ⟨_, mem_iUnion.2 ⟨j, τ, s, hτ, hs, rfl⟩, Prod.ext (funext fun u => ?_) rfl⟩
    refine (hpoint j (τ u) (s u)).trans (Prod.ext rfl ?_)
    show 1 / 4 + ((boxTime (t u) : I) : ℝ) / 2 = (t u : ℝ)
    rw [he]
    ring
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨j, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
    let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (1 / 4 + (t u : ℝ) / 2),
      continuous_projIcc.comp (by fun_prop)⟩
    have hτ : Monotone τ := fun a b hab => monotone_projIcc zero_le_one (by
      have : (t a : ℝ) ≤ t b := ht hab
      linarith)
    have he : ∀ u, ((τ u : I) : ℝ) = 1 / 4 + (t u : ℝ) / 2 := fun u =>
      congrArg Subtype.val (projIcc_of_mem (zero_le_one (α := ℝ))
        ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩)
    have hb : ∀ u, boxTime (τ u) = t u := fun u => by
      rw [boxTime, he, projIcc_of_mem _ ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩]
      exact Subtype.ext (by ring)
    refine ⟨mem_iUnion.2 ⟨j, τ, s, hτ, hs, Prod.ext (funext fun u => ?_) rfl⟩, fun u => ?_⟩
    · refine (hpoint j (t u) (s u)).trans ?_
      simp only [braidChart, ContinuousMap.coe_mk, hb]
      rw [he]
    · refine mem_image_of_mem _ ?_
      obtain ⟨h1, h2⟩ := abs_braidPoint_lt hβ j (t u) (s u).2 (r := 0) (by norm_num)
      simp only [braidPoint, zero_div, add_zero] at h1 h2
      exact ⟨h1.le, h2.le, abs_le.2
        ⟨by dsimp only; linarith [(t u).2.1], by dsimp only; linarith [(t u).2.2]⟩⟩

/-- The graphs of separated braids form a local family with the pictures of the braids. -/
theorem isLocalFamily_braidGraph {ι : Type} (B : ι → GeometricBraid n)
    (hB : ∀ i, (B i).IsSeparated) :
    IsLocalFamily (fun i => braidGraph N (B i) (hB i)) fun i => braidPicture (B i) (-1) 1 := by
  refine ⟨0, 1 / 2, 1 / 4, by norm_num, fun p hp => ?_, fun i j => ?_, fun i => inside_flags N _⟩
  · obtain ⟨h1, h2, h3⟩ := hp
    refine ⟨?_, ⟨?_, ?_⟩⟩
    · simp only [boxChart, zero_add, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < _)]
      have := Complex.norm_le_abs_re_add_abs_im p.1
      linarith
    · simp only [boxChart]
      linarith [(abs_le.1 h3).1]
    · simp only [boxChart]
      linarith [(abs_le.1 h3).2]
  · ext q
    exact ⟨fun h => ⟨outside_flags_subset N _ _ h, h.2⟩,
      fun h => ⟨outside_flags_subset N _ _ h, h.2⟩⟩

/-- **Braids in a box.**  A family of separated braids on `n` strands, for instance of words in
the elementary braids, is shown by a local family of graphs between `n` points. -/
theorem exists_braidFamily {ι : Type} (B : ι → GeometricBraid n) (hB : ∀ i, (B i).IsSeparated) :
    ∃ (ℓ : FramedPoints) (R : ι → SpecialRibbonGraph N ℓ ℓ), ℓ.points.card = n ∧
      (∀ i, (R i).coupons = 0 ∧ (R i).annuli = 0) ∧
      IsLocalFamily R fun i => braidPicture (B i) (-1) 1 :=
  ⟨slots n, _, card_slots n, fun _ => ⟨rfl, rfl⟩, isLocalFamily_braidGraph N B hB⟩

/-- The point of a band at parameter `u` of the box. -/
theorem exists_strand_eq_of_graph_eq {β γ : GeometricBraid n} {hβ : β.IsSeparated}
    {hγ : γ.IsSeparated} (h : braidGraph N β hβ = braidGraph N γ hγ) (j : Fin n) (u : I) :
    ∃ k s, 4 * (β.strand j u).1 + s = 4 * (γ.strand k u).1 ∧ |s| ≤ 1 ∧
      (β.strand j u).2 = (γ.strand k u).2 := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 j.pos
  have hf := congrArg SpecialRibbonGraph.flags h
  rw [flags_braidGraph, flags_braidGraph] at hf
  set t₀ : I := projIcc 0 1 zero_le_one (1 / 4 + (u : ℝ) / 2)
  have he : (t₀ : ℝ) = 1 / 4 + (u : ℝ) / 2 := congrArg Subtype.val
    (projIcc_of_mem (zero_le_one (α := ℝ)) ⟨by linarith [u.2.1], by linarith [u.2.2]⟩)
  have hu : boxTime t₀ = u := by
    rw [boxTime, he, projIcc_of_mem _ ⟨by linarith [u.2.1], by linarith [u.2.2]⟩]
    exact Subtype.ext (by ring)
  have hmem : ((fun _ : I => braidChart β j ((t₀ : ℝ), ((0 : I) : ℝ), 0)), false) ∈
      ⋃ j, pieceFlags (fun p => braidChart β j ((p.1 : ℝ), (p.2 : ℝ), 0)) false :=
    mem_iUnion.2 ⟨j, .const I t₀, .const I 0, monotone_const, monotone_const, rfl⟩
  rw [hf] at hmem
  obtain ⟨k, t, s, -, -, hq⟩ := mem_iUnion.1 hmem
  have h1 := congrFun (congrArg Prod.fst hq) 0
  simp only [braidChart, ContinuousMap.coe_mk, Prod.mk.injEq] at h1
  obtain ⟨h2, h3⟩ := h1
  rw [← Subtype.ext h3, hu] at h2
  have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (by norm_num)) h2
  have hre := congrArg Complex.re h4
  have him := congrArg Complex.im h4
  simp only [braidPoint, zero_div, add_zero] at hre him
  field_simp at hre him
  refine ⟨k, -(s 0 : ℝ), ?_, abs_le.2 ⟨by linarith [(s 0).2.2], by linarith [(s 0).2.1]⟩,
    by linarith⟩
  simp only [Icc.coe_zero] at hre
  linarith

/-- **A crossing family.**  Two points and three different graphs that agree outside a box and
show there a positive crossing, a negative crossing and the trivial braid. -/
theorem exists_crossingFamily :
    ∃ (ℓ : FramedPoints) (R : Fin 3 → SpecialRibbonGraph N ℓ ℓ), ℓ.points.card = 2 ∧
      (∀ i, (R i).coupons = 0 ∧ (R i).annuli = 0) ∧ Function.Injective R ∧
      IsLocalFamily R ![braidPicture (.generator (n := 2) ⟨0, by decide⟩ true) (-1) 1,
        braidPicture (.generator (n := 2) ⟨0, by decide⟩ false) (-1) 1,
        braidPicture (.refl 2) (-1) 1] := by
  let B : Fin 3 → GeometricBraid 2 :=
    ![.generator ⟨0, by decide⟩ true, .generator ⟨0, by decide⟩ false, .refl 2]
  have hB : ∀ i, (B i).IsSeparated := fun i => by
    fin_cases i
    · exact GeometricBraid.isSeparated_generator _ _
    · exact GeometricBraid.isSeparated_generator _ _
    · exact GeometricBraid.isSeparated_refl
  refine ⟨slots 2, fun i => braidGraph N (B i) (hB i), card_slots 2, fun _ => ⟨rfl, rfl⟩,
    fun i k h => ?_, ?_⟩
  · -- the heights of the left band a quarter of the way up tell the three apart
    obtain ⟨m, s, h1, hs, h2⟩ :=
      exists_strand_eq_of_graph_eq N h 0 ⟨1 / 4, by norm_num, by norm_num⟩
    rw [abs_le] at hs
    have e : ∀ (i : Fin 3) (m : Fin 2), (B i).strand m ⟨1 / 4, by norm_num, by norm_num⟩ =
        ((m : ℝ) + ![(1 / 4 : ℝ), 1 / 4, 0] i * GeometricBraid.generatorShift 0 m,
          ![(-3 / 16 : ℝ), 3 / 16, 0] i * GeometricBraid.generatorShift 0 m) := by
      intro i m
      fin_cases i
      · refine (GeometricBraid.generatorStrand_apply (n := 2) _ _ m _).trans ?_
        norm_num
      · refine (GeometricBraid.generatorStrand_apply (n := 2) _ _ m _).trans ?_
        norm_num
      · show GeometricBraid.basePoint m = _
        simp [GeometricBraid.basePoint]
    rw [e, e] at h1 h2
    fin_cases i <;> fin_cases k <;> fin_cases m <;> first
      | rfl
      | (simp [GeometricBraid.generatorShift] at h1 h2 <;> linarith [hs.1, hs.2])
  · convert isLocalFamily_braidGraph N B hB using 1
    funext i
    fin_cases i <;> rfl

end SpecialRibbonGraph

end Homfly
