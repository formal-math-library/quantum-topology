import Canon.Lemmas.HigherFusion.Ribbon.SeparatedIntervals

/-!
# Separated intervals around separated intervals, and their cones

Given separated intervals and a monotone map of their indices, there are separated intervals with
the new indices such that every old interval lies in that of its image: the cuts between them are
placed in the gaps.  Such families are joined by convex combinations, and a separated family is
joined with the standard intervals by a cone over one more vertex, compatibly with the operators
on the parameters.

## Main definitions

* `HigherFusion.consHom α`: the operator that keeps a new first vertex.
* `HigherFusion.coneFamily I`: the cone on a family with the standard intervals at the new vertex.

## Main results

* `HigherFusion.exists_isSeparatedFamily_around`
* `HigherFusion.coneFamily_spatial_succ`, `HigherFusion.coneFamily_spatial_zero`,
  `HigherFusion.coneFamily_spatial_consHom`
-/

open scoped ContDiff

open HigherBord

noncomputable section

namespace HigherFusion

variable {k l m n : ℕ}

/-- Restriction keeps families inside. -/
theorem IntervalsWithin.spatial {I J : IntSimplex k l} (h : IntervalsWithin I J)
    (f : Fin (m + 1) → Fin (l + 1)) : IntervalsWithin (I.spatial f) (J.spatial f) :=
  fun j _ => h j _

/-- A family inside two families is inside their combinations. -/
theorem IntervalsWithin.conv_outer {I I' J : IntSimplex k l} (h : IntervalsWithin I J)
    (h' : IntervalsWithin I' J) (c : Fin (l + 1) → ℝ) :
    IntervalsWithin (IntSimplex.conv c I I') J := by
  intro j s
  have ht := Real.smoothTransition.nonneg (ExtSimplex.affine c s)
  have ht' := sub_nonneg.2 (Real.smoothTransition.le_one (ExtSimplex.affine c s))
  refine ⟨?_, ?_⟩
  · change (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.a j s +
      Real.smoothTransition (ExtSimplex.affine c s) * I'.a j s ≤ _
    linarith [mul_le_mul_of_nonneg_left (h j s).1 ht', mul_le_mul_of_nonneg_left (h' j s).1 ht]
  · change _ ≤ (1 - Real.smoothTransition (ExtSimplex.affine c s)) * I.b j s +
      Real.smoothTransition (ExtSimplex.affine c s) * I'.b j s
    linarith [mul_le_mul_of_nonneg_left (h j s).2 ht', mul_le_mul_of_nonneg_left (h' j s).2 ht]

/-- The left end of the gap after the first `p` intervals. -/
def gapLeft (I : IntSimplex l n) (p : Fin (l + 2)) : ExtSimplex n → ℝ :=
  Fin.cases (fun s => I.a 0 s - 1) (fun i => I.b i) p

/-- The right end of the gap after the first `p` intervals. -/
def gapRight (I : IntSimplex l n) (p : Fin (l + 2)) : ExtSimplex n → ℝ :=
  Fin.lastCases (fun s => I.b (Fin.last l) s + 1) (fun i => I.a i) p

/-- An interval among the first `p` ends before the gap. -/
theorem b_le_gapLeft (I : IntSimplex l n) {p : Fin (l + 2)} {i : Fin (l + 1)}
    (h : (i : ℕ) < p) (s : ExtSimplex n) : I.b i s ≤ gapLeft I p s := by
  induction p using Fin.cases with
  | zero => simp at h
  | succ q => exact (I.b_mono i q (Fin.le_iff_val_le_val.2 (by simpa using h)) s).trans_eq rfl

/-- An interval after the first `p` begins after the gap. -/
theorem gapRight_le_a (I : IntSimplex l n) {p : Fin (l + 2)} {i : Fin (l + 1)}
    (h : (p : ℕ) ≤ i) (s : ExtSimplex n) : gapRight I p s ≤ I.a i s := by
  induction p using Fin.lastCases with
  | last =>
    simp only [Fin.val_last] at h
    omega
  | cast q =>
    rw [gapRight, Fin.lastCases_castSucc]
    exact I.a_mono q i (Fin.le_iff_val_le_val.2 (by simpa using h)) s

/-- The gaps of a separated family are nonempty. -/
theorem gapLeft_lt_gapRight {I : IntSimplex l n} (hI : IsSeparatedFamily I) (p : Fin (l + 2))
    (s : ExtSimplex n) : gapLeft I p s < gapRight I p s := by
  induction p using Fin.cases with
  | zero =>
    have h0 : (0 : Fin (l + 2)) = Fin.castSucc 0 := rfl
    rw [h0, gapRight, Fin.lastCases_castSucc]
    change I.a 0 s - 1 < I.a 0 s
    linarith
  | succ i =>
    change I.b i s < gapRight I i.succ s
    rcases (Fin.le_last i).lt_or_eq with h | rfl
    · have e : i.succ = Fin.castSucc (⟨i + 1, Nat.succ_lt_succ h⟩ : Fin (l + 1)) := Fin.ext rfl
      rw [e, gapRight, Fin.lastCases_castSucc]
      exact hI i _ (Fin.lt_def.2 (Nat.lt_succ_self _)) s
    · rw [Fin.succ_last, gapRight, Fin.lastCases_last]
      linarith

/-- A later gap is to the right of an earlier one. -/
theorem gapRight_le_gapLeft (I : IntSimplex l n) {p q : Fin (l + 2)} (h : p < q)
    (s : ExtSimplex n) : gapRight I p s ≤ gapLeft I q s := by
  have hp : (p : ℕ) < l + 1 := lt_of_lt_of_le (Fin.lt_def.1 h) (Nat.le_of_lt_succ q.isLt)
  exact ((gapRight_le_a I (i := ⟨p, hp⟩) le_rfl s).trans (I.lt _ s).le).trans
    (b_le_gapLeft I (i := ⟨p, hp⟩) h s)

/-- **Separated intervals lie in separated intervals with any coarser indices.** -/
theorem exists_isSeparatedFamily_around {I : IntSimplex l n} (hI : IsSeparatedFamily I)
    (g : Fin (l + 1) →o Fin (k + 1)) :
    ∃ K : IntSimplex k n, IsSeparatedFamily K ∧ IntervalsWithin (K.reindex g) I := by
  let below : ℕ → Finset (Fin (l + 1)) := fun p =>
    Finset.univ.filter fun i => 2 * (g i : ℕ) + 1 ≤ p
  let num : ℕ → Fin (l + 2) := fun p =>
    ⟨(below p).card, Nat.lt_succ_of_le ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))⟩
  have hnum : ∀ p i, 2 * (g i : ℕ) + 1 ≤ p → (i : ℕ) < num p := fun p i h => by
    change (i : ℕ) < (below p).card
    refine lt_of_lt_of_le (Nat.lt_succ_self _) ((Fin.card_Iic i).symm.trans_le
      (Finset.card_le_card fun j hj => ?_))
    have := Fin.le_def.1 (g.monotone (Finset.mem_Iic.1 hj))
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, by omega⟩
  have hnum' : ∀ p i, p < 2 * (g i : ℕ) + 1 → (num p : ℕ) ≤ i := fun p i h => by
    change (below p).card ≤ (i : ℕ)
    refine (Finset.card_le_card (fun j hj => Finset.mem_Iio.2 ?_)).trans_eq (Fin.card_Iio i)
    by_contra hij
    have := Fin.le_def.1 (g.monotone (le_of_not_gt hij))
    have := (Finset.mem_filter.1 hj).2
    omega
  let t : ℕ → ℝ := fun p => ((p : ℝ) + 1) / (2 * (k : ℝ) + 3)
  have ht : ∀ p, p ≤ 2 * k + 1 → 0 < t p ∧ t p < 1 := fun p hp => by
    have hp' : (p : ℝ) ≤ 2 * (k : ℝ) + 1 := by exact_mod_cast hp
    refine ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
  let cut : ℕ → ExtSimplex n → ℝ := fun p s =>
    gapLeft I (num p) s + (gapRight I (num p) s - gapLeft I (num p) s) * t p
  have hsmoothL : ∀ q, ExtSimplex.IsSmooth (gapLeft I q) := fun q => by
    induction q using Fin.cases with
    | zero => exact (I.smooth_a 0).sub (ExtSimplex.isSmooth_const _)
    | succ i => exact I.smooth_b i
  have hsmoothR : ∀ q, ExtSimplex.IsSmooth (gapRight I q) := fun q => by
    induction q using Fin.lastCases with
    | last =>
      rw [gapRight, Fin.lastCases_last]
      exact (I.smooth_b _).add (ExtSimplex.isSmooth_const _)
    | cast i =>
      rw [gapRight, Fin.lastCases_castSucc]
      exact I.smooth_a i
  have hsmooth : ∀ p, ExtSimplex.IsSmooth (cut p) := fun p =>
    (hsmoothL _).add (((hsmoothR _).sub (hsmoothL _)).mul (ExtSimplex.isSmooth_const _))
  have hin : ∀ p, p ≤ 2 * k + 1 → ∀ s,
      gapLeft I (num p) s < cut p s ∧ cut p s < gapRight I (num p) s := fun p hp s => by
    have hd := sub_pos.2 (gapLeft_lt_gapRight hI (num p) s)
    have h1 := mul_pos hd (ht p hp).1
    have h2 := mul_lt_mul_of_pos_left (ht p hp).2 hd
    constructor <;> simp only [cut] <;> linarith
  have hlt : ∀ p q, p < q → q ≤ 2 * k + 1 → ∀ s, cut p s < cut q s := fun p q hpq hq s => by
    have hle : num p ≤ num q := Fin.le_def.2 (show (below p).card ≤ (below q).card from
      Finset.card_le_card fun i hi =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, ((Finset.mem_filter.1 hi).2).trans hpq.le⟩)
    rcases hle.lt_or_eq with h | h
    · exact ((hin p (hpq.le.trans hq) s).2.trans_le (gapRight_le_gapLeft I h s)).trans
        (hin q hq s).1
    · simp only [cut, h]
      have htq : t p < t q := div_lt_div_of_pos_right
        (by linarith [(Nat.cast_lt (α := ℝ)).2 hpq]) (by positivity)
      linarith [mul_lt_mul_of_pos_left htq (sub_pos.2 (gapLeft_lt_gapRight hI (num q) s))]
  have hle : ∀ p q, p ≤ q → q ≤ 2 * k + 1 → ∀ s, cut p s ≤ cut q s := fun p q hpq hq s => by
    rcases hpq.lt_or_eq with h | rfl
    exacts [(hlt p q h hq s).le, le_rfl]
  refine ⟨{ a := fun j => cut (2 * (j : ℕ))
            b := fun j => cut (2 * (j : ℕ) + 1)
            smooth_a := fun j => hsmooth _
            smooth_b := fun j => hsmooth _
            lt := fun j s => hlt _ _ (Nat.lt_succ_self _) (by omega) s
            a_mono := fun i j h s => hle _ _ (by omega) (by omega) s
            b_mono := fun i j h s => hle _ _ (by omega) (by omega) s },
    fun i j h s => hlt _ _ (by omega) (by omega) s, fun i s => ⟨?_, ?_⟩⟩
  · exact ((hin _ (by omega) s).2.trans_le
      (gapRight_le_a I (hnum' _ i (Nat.lt_succ_self _)) s)).le
  · exact ((b_le_gapLeft I (hnum _ i le_rfl) s).trans_lt (hin _ (by omega) s).1).le

/-- The operator on parameters that keeps a new first vertex. -/
def consHom (α : Fin (m + 1) →o Fin (n + 1)) : Fin (m + 2) →o Fin (n + 2) :=
  ⟨Fin.cases 0 fun i => (α i).succ, fun i j h => by
    induction i using Fin.cases with
    | zero => exact Fin.zero_le _
    | succ i =>
      induction j using Fin.cases with
      | zero => exact absurd h (not_le.2 (Fin.succ_pos _))
      | succ j => exact Fin.succ_le_succ_iff.2 (α.monotone (Fin.succ_le_succ_iff.1 h))⟩

/-- A smooth positive function that is `1 - x` for `x ≤ 1 / 2`. -/
def coneScale (x : ℝ) : ℝ :=
  (1 - Real.smoothTransition (2 * x - 1)) * (1 - x) + Real.smoothTransition (2 * x - 1)

/-- The scale is positive. -/
theorem coneScale_pos (x : ℝ) : 0 < coneScale x := by
  have h0 := Real.smoothTransition.nonneg (2 * x - 1)
  have h1 := Real.smoothTransition.le_one (2 * x - 1)
  unfold coneScale
  rcases lt_or_ge x 1 with hx | hx
  · rcases h0.eq_or_lt with e | e
    · rw [← e]
      linarith
    · linarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 hx).le]
  · rw [Real.smoothTransition.one_of_one_le (by linarith)]
    norm_num

/-- The scale is smooth. -/
theorem contDiff_coneScale : ContDiff ℝ ∞ coneScale := by
  have h : ContDiff ℝ ∞ fun x : ℝ => Real.smoothTransition (2 * x - 1) :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
  exact ((contDiff_const.sub h).mul (contDiff_const.sub contDiff_id)).add h

/-- The vector of the last coordinates, scaled. -/
def coneVector (v : Fin (n + 2) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => v i.succ * (coneScale (v 0))⁻¹

/-- The projection of an extended simplex away from its first vertex, smooth everywhere. -/
def coneProj (s : ExtSimplex (n + 1)) : ExtSimplex n :=
  retractToSimplex (coneVector s.1)

/-- Near the opposite face the projection is the linear one. -/
theorem coneProj_val {s : ExtSimplex (n + 1)} (h : 2 * s.1 0 ≤ 1) :
    (coneProj s).1 = coneVector s.1 := by
  have hs : s.1 0 + ∑ i : Fin (n + 1), s.1 i.succ = 1 := (Fin.sum_univ_succ _).symm.trans s.2
  have e : coneScale (s.1 0) = 1 - s.1 0 := by
    rw [coneScale, Real.smoothTransition.zero_of_nonpos (by linarith)]
    ring
  have hv : ∑ i, coneVector s.1 i = 1 := by
    simp only [coneVector, ← Finset.sum_mul, e]
    rw [show ∑ i : Fin (n + 1), s.1 i.succ = 1 - s.1 0 by linarith]
    exact mul_inv_cancel₀ (by linarith)
  exact congrArg Subtype.val (retractToSimplex_val ⟨coneVector s.1, hv⟩)

/-- A family pulled back along the projection away from a new first vertex. -/
def conePull (I : IntSimplex k n) : IntSimplex k (n + 1) :=
  have hv : ContDiff ℝ ∞ (coneVector (n := n)) := contDiff_pi.2 fun i =>
    (contDiff_apply ℝ ℝ i.succ).mul ((contDiff_coneScale.comp (contDiff_apply ℝ ℝ 0)).inv
      fun _ => (coneScale_pos _).ne')
  have hs : ∀ g : ExtSimplex n → ℝ, ExtSimplex.IsSmooth g →
      ExtSimplex.IsSmooth fun s => g (coneProj s) := fun g hg =>
    ⟨fun v => g (retractToSimplex (coneVector v)),
      hg.comp_curve ((contDiff_retractToSimplex n).comp hv), fun _ => rfl⟩
  { a := fun j s => I.a j (coneProj s)
    b := fun j s => I.b j (coneProj s)
    smooth_a := fun j => hs _ (I.smooth_a j)
    smooth_b := fun j => hs _ (I.smooth_b j)
    lt := fun j _ => I.lt j _
    a_mono := fun i j h _ => I.a_mono i j h _
    b_mono := fun i j h _ => I.b_mono i j h _ }

/-- The values at the vertices of the weight of a cone. -/
def coneWeight (n : ℕ) : Fin (n + 2) → ℝ :=
  Fin.cases 2 fun _ => 0

/-- The weight of a cone is twice the first coordinate. -/
theorem affine_coneWeight (s : ExtSimplex (n + 1)) :
    ExtSimplex.affine (coneWeight n) s = 2 * s.1 0 := by
  simp [ExtSimplex.affine, coneWeight, Fin.sum_univ_succ, mul_comm]

/-- The standard intervals do not meet. -/
theorem isSeparatedFamily_standardIntervals :
    IsSeparatedFamily (HigherTangle.standardIntervals k n) := by
  intro i j h s
  have h' : ((i : ℕ) : ℝ) + 1 ≤ ((j : ℕ) : ℝ) := by exact_mod_cast Fin.lt_def.1 h
  simp only [HigherTangle.standardIntervals]
  linarith

/-- The cone on a family, with the standard intervals at the new vertex. -/
def coneFamily (I : IntSimplex k n) : IntSimplex k (n + 1) :=
  IntSimplex.conv (coneWeight n) (conePull I) (HigherTangle.standardIntervals k (n + 1))

/-- The cone on a separated family is separated. -/
theorem isSeparatedFamily_coneFamily {I : IntSimplex k n} (hI : IsSeparatedFamily I) :
    IsSeparatedFamily (coneFamily I) :=
  IsSeparatedFamily.conv (J := conePull I) (fun i j h _ => hI i j h _)
    isSeparatedFamily_standardIntervals _

/-- The face opposite the new vertex is the family. -/
theorem coneFamily_spatial_succ (I : IntSimplex k n) :
    (coneFamily I).spatial Fin.succ = I := by
  rw [coneFamily, IntSimplex.conv_spatial,
    IntSimplex.conv_eq_left (c := coneWeight n ∘ Fin.succ) (fun j => rfl)]
  have h : ∀ s : ExtSimplex n, coneProj (ExtSimplex.map Fin.succ s) = s := fun s => by
    have h0 : (ExtSimplex.map Fin.succ s).1 0 = 0 := by
      rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
      exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (Fin.succ_ne_zero i)
    refine ExtSimplex.ext ((coneProj_val (by linarith)).trans (funext fun i => ?_))
    have hi : (ExtSimplex.map Fin.succ s).1 i.succ = s.1 i := by
      rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply]
      simp [Finset.filter_eq']
    simp [coneVector, h0, hi, coneScale, Real.smoothTransition.zero_of_nonpos]
  exact IntSimplex.ext (funext fun j => funext fun s => congrArg (I.a j) (h s))
    (funext fun j => funext fun s => congrArg (I.b j) (h s))

/-- At the new vertex the cone is standard. -/
theorem coneFamily_spatial_zero (I : IntSimplex k n) (f : Fin (m + 1) → Fin (n + 2))
    (hf : ∀ i, f i = 0) : (coneFamily I).spatial f = HigherTangle.standardIntervals k m := by
  have h : ∀ s, Real.smoothTransition (ExtSimplex.affine (coneWeight n ∘ f) s) = 1 := fun s => by
    refine Real.smoothTransition.one_of_one_le ?_
    simp [ExtSimplex.affine, Function.comp_apply, hf, coneWeight, ← Finset.sum_mul, s.2]
  rw [coneFamily, IntSimplex.conv_spatial]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · change (1 - Real.smoothTransition (ExtSimplex.affine (coneWeight n ∘ f) s)) * _ +
      Real.smoothTransition (ExtSimplex.affine (coneWeight n ∘ f) s) * _ = _
    rw [h, sub_self, zero_mul, zero_add, one_mul]
    rfl
  · change (1 - Real.smoothTransition (ExtSimplex.affine (coneWeight n ∘ f) s)) * _ +
      Real.smoothTransition (ExtSimplex.affine (coneWeight n ∘ f) s) * _ = _
    rw [h, sub_self, zero_mul, zero_add, one_mul]
    rfl

/-- Near the opposite face the projection commutes with operators that keep the first vertex. -/
theorem coneProj_map_consHom (α : Fin (m + 1) →o Fin (n + 1)) {s : ExtSimplex (m + 1)}
    (h : 2 * s.1 0 ≤ 1) :
    coneProj (ExtSimplex.map (consHom α) s) = ExtSimplex.map α (coneProj s) := by
  have h0 : (ExtSimplex.map (consHom α) s).1 0 = s.1 0 := by
    rw [ExtSimplex.map_val, ExtSimplex.pushforward_apply, Finset.sum_filter, Fin.sum_univ_succ]
    have e : ∀ i : Fin (m + 1), consHom α i.succ ≠ 0 := fun i => Fin.succ_ne_zero _
    simp only [if_neg (e _), Finset.sum_const_zero, add_zero]
    exact if_pos rfl
  refine ExtSimplex.ext ((coneProj_val (h0.symm ▸ h)).trans ?_)
  rw [ExtSimplex.map_val α, coneProj_val h]
  funext j
  have e0 : consHom α 0 ≠ j.succ := (Fin.succ_ne_zero j).symm
  have e : ∀ i : Fin (m + 1), (consHom α i.succ = j.succ) = (α i = j) := fun i =>
    propext (Fin.succ_inj (a := α i) (b := j))
  rw [coneVector, h0, ExtSimplex.map_val, ExtSimplex.pushforward_apply,
    ExtSimplex.pushforward_apply, Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_succ,
    if_neg e0, zero_add, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [e, coneVector, ite_mul, zero_mul]

/-- The cone is natural in the operators on parameters. -/
theorem coneFamily_spatial_consHom (α : Fin (m + 1) →o Fin (n + 1)) (I : IntSimplex k n) :
    (coneFamily I).spatial (consHom α) = coneFamily (I.spatial α) := by
  have hc : coneWeight n ∘ consHom α = coneWeight m := funext fun i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ i => rfl
  have key : ∀ (f : ExtSimplex n → ℝ) (s : ExtSimplex (m + 1)),
      (1 - Real.smoothTransition (ExtSimplex.affine (coneWeight m) s)) *
          f (coneProj (ExtSimplex.map (consHom α) s)) =
        (1 - Real.smoothTransition (ExtSimplex.affine (coneWeight m) s)) *
          f (ExtSimplex.map α (coneProj s)) := fun f s => by
    rcases le_total (2 * s.1 0) 1 with h | h
    · rw [coneProj_map_consHom α h]
    · rw [affine_coneWeight, Real.smoothTransition.one_of_one_le h]
      ring
  rw [coneFamily, IntSimplex.conv_spatial, hc]
  refine IntSimplex.ext (funext fun j => funext fun s => ?_) (funext fun j => funext fun s => ?_)
  · exact congrArg₂ (· + ·) (key (I.a j) s) rfl
  · exact congrArg₂ (· + ·) (key (I.b j) s) rfl

end HigherFusion

end
