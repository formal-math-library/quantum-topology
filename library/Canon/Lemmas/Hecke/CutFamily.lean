/-
Local families of ribbon graphs with two facing coupons and the pictures of braids in a box.
-/
import Canon.Lemmas.Hecke.CrossingFamily

/-!
# Two facing coupons in a box

The cut picture of `n` strands — bands from below ending on one coupon, bands upwards starting on
a second coupon that faces the first — sits in the same box as the braids on `n` strands, between
the same framed set of `n` points.

## Main results

* `Homfly.SpecialRibbonGraph.cutGraph`: the ribbon graph of the cut picture.
* `Homfly.SpecialRibbonGraph.isLocalFamily_cutGraph`: with braids it forms a local family.
-/

open Set unitInterval

namespace Homfly

namespace SpecialRibbonGraph

variable {n : ℕ}

/-- The height of a band of the cut graph: the lower bands climb from `0` to `7 / 16`, the upper
ones from `9 / 16` to `1`. -/
noncomputable def cutHeight : Fin n ⊕ Fin n → ℝ → ℝ :=
  Sum.elim (fun _ t => 7 / 16 * t) fun _ t => 9 / 16 + 7 / 16 * t

/-- The slot of a band of the cut graph. -/
def cutSlot : Fin n ⊕ Fin n → Fin n :=
  Sum.elim id id

/-- The thickened pieces of the cut graph: the bands are parts of the straight bands, the coupons
are flat pieces of the plane of the picture. -/
noncomputable def cutPiece : Fin (n + n) ⊕ Fin 2 → C(ℝ × ℝ × ℝ, ℂ × ℝ) :=
  Sum.elim
    (fun b => (braidChart (.refl n) (cutSlot (finSumFinEquiv.symm b))).comp
      ⟨fun z => (cutHeight (finSumFinEquiv.symm b) z.1, z.2), by
        cases finSumFinEquiv.symm b <;> simp only [cutHeight, Sum.elim_inl, Sum.elim_inr] <;>
          fun_prop⟩)
    fun c => ⟨fun z => ((((z.1 - 1 / 2) / 4 : ℝ) : ℂ) + ((z.2.2 / 64 : ℝ) : ℂ) * Complex.I,
      ![7 / 16 + z.2.1 / 32, 9 / 16 - z.2.1 / 32] c), by
        refine Continuous.prodMk (by fun_prop) ?_
        fin_cases c <;> simp <;> fun_prop⟩

/-- A point of a straight band. -/
theorem braidChart_refl (j : Fin n) (h s r : ℝ) :
    braidChart (.refl n) j (h, s, r) =
      ((⟨1 / 4 * ((4 * (j : ℝ) + 1 + s) / (4 * n) - 1 / 2), 1 / 4 * (r / (16 * n))⟩ : ℂ), h) := by
  refine Prod.ext ?_ rfl
  show ((1 / 4 : ℝ) : ℂ) *
      (⟨(4 * (j : ℝ) + 1 + s) / (4 * n) - 1 / 2, 0 / n + r / (16 * n)⟩ : ℂ) = _
  refine Complex.ext ?_ ?_ <;> simp

/-- The height of a point of a band of the cut graph. -/
theorem cutPiece_inl_snd (b : Fin (n + n)) (z : ℝ × ℝ × ℝ) :
    (cutPiece (.inl b) z).2 = cutHeight (finSumFinEquiv.symm b) z.1 :=
  rfl

/-- The height of a point of a coupon of the cut graph. -/
theorem cutPiece_inr_snd (c : Fin 2) (z : ℝ × ℝ × ℝ) :
    (cutPiece (n := n) (.inr c) z).2 = ![7 / 16 + z.2.1 / 32, 9 / 16 - z.2.1 / 32] c :=
  rfl

/-- A thickened band of the cut graph is embedded. -/
theorem cutPiece_inl_injective (b : Fin (n + n)) : Function.Injective (cutPiece (.inl b)) := by
  intro z z' h
  have h' := braidChart_injective (.refl n) _ h
  simp only [ContinuousMap.coe_mk, Prod.mk.injEq] at h'
  refine Prod.ext ?_ h'.2
  have h1 := h'.1
  cases hb : finSumFinEquiv.symm b <;> simp [hb, cutHeight] at h1 <;> linarith

/-- A thickened coupon of the cut graph is embedded. -/
theorem cutPiece_inr_injective (c : Fin 2) :
    Function.Injective (cutPiece (n := n) (.inr c)) := by
  intro z z' h
  have h1 := congrArg (fun p : ℂ × ℝ => p.1.re) h
  have h2 := congrArg (fun p : ℂ × ℝ => p.1.im) h
  have h3 := congrArg Prod.snd h
  simp [cutPiece] at h1 h2
  rw [cutPiece_inr_snd, cutPiece_inr_snd] at h3
  refine Prod.ext (by linarith) (Prod.ext ?_ (by linarith))
  fin_cases c <;> simp at h3 <;> linarith

/-- Different pieces meet only where a band ends on its coupon. -/
theorem cutPiece_separated {k k' : Fin (n + n) ⊕ Fin 2} {t t' s s' : I}
    {r r' : Icc (-1 : ℝ) 1}
    (hk : ∀ b, k = .inl b → (finSumFinEquiv.symm b).elim (fun _ => t ≠ 1) fun _ => t ≠ 0)
    (hk' : ∀ b, k' = .inl b → (finSumFinEquiv.symm b).elim (fun _ => t' ≠ 1) fun _ => t' ≠ 0)
    (h : cutPiece k ((t : ℝ), (s : ℝ), (r : ℝ)) = cutPiece k' ((t' : ℝ), (s' : ℝ), (r' : ℝ))) :
    k = k' ∧ t = t' ∧ s = s' ∧ r = r' := by
  have hlt : ∀ u : I, u ≠ 1 → (u : ℝ) < 1 := fun u hu =>
    lt_of_le_of_ne u.2.2 fun e => hu (Subtype.ext e)
  have hgt : ∀ u : I, u ≠ 0 → (0 : ℝ) < u := fun u hu =>
    lt_of_le_of_ne u.2.1 fun e => hu (Subtype.ext e.symm)
  have same : k = k' → k = k' ∧ t = t' ∧ s = s' ∧ r = r' := by
    rintro rfl
    have h' : ((t : ℝ), (s : ℝ), (r : ℝ)) = ((t' : ℝ), (s' : ℝ), (r' : ℝ)) := by
      rcases k with b | c
      exacts [cutPiece_inl_injective b h, cutPiece_inr_injective c h]
    simp only [Prod.mk.injEq] at h'
    exact ⟨rfl, Subtype.ext h'.1, Subtype.ext h'.2.1, Subtype.ext h'.2.2⟩
  have h3 := congrArg Prod.snd h
  rcases k with b | c <;> rcases k' with b' | c'
  · refine same (congrArg Sum.inl (finSumFinEquiv.symm.injective ?_))
    obtain ⟨hj, -, -, -⟩ := braidChart_separated (β := .refl n)
      GeometricBraid.isSeparated_refl (s := s) (s' := s') (r := r) (r' := r') h
    have hb := hk b rfl
    have hb' := hk' b' rfl
    rw [cutPiece_inl_snd, cutPiece_inl_snd] at h3
    revert hj hb hb' h3
    generalize finSumFinEquiv.symm b = a
    generalize finSumFinEquiv.symm b' = a'
    intro h3 hj hb hb'
    rcases a with j | j <;> rcases a' with j' | j' <;>
      simp only [cutSlot, cutHeight, Sum.elim_inl, Sum.elim_inr, id] at hj hb hb' h3
    · rw [hj]
    · linarith [hlt t hb, t'.2.1]
    · linarith [hlt t' hb', t.2.1]
    · rw [hj]
  · exfalso
    have hb := hk b rfl
    rw [cutPiece_inl_snd, cutPiece_inr_snd] at h3
    revert hb h3
    generalize finSumFinEquiv.symm b = a
    intro h3 hb
    rcases a with j | j <;> fin_cases c' <;>
      simp [cutHeight] at hb h3 <;>
      first
        | linarith [hlt t hb, s'.2.1, s'.2.2]
        | linarith [hgt t hb, s'.2.1, s'.2.2]
  · exfalso
    have hb := hk' b' rfl
    rw [cutPiece_inl_snd, cutPiece_inr_snd] at h3
    revert hb h3
    generalize finSumFinEquiv.symm b' = a
    intro h3 hb
    rcases a with j | j <;> fin_cases c <;>
      simp [cutHeight] at hb h3 <;>
      first
        | linarith [hlt t' hb, s.2.1, s.2.2]
        | linarith [hgt t' hb, s.2.1, s.2.2]
  · refine same (congrArg Sum.inr ?_)
    rw [cutPiece_inr_snd, cutPiece_inr_snd] at h3
    fin_cases c <;> fin_cases c' <;> simp at h3 <;>
      first
        | rfl
        | linarith [s.2.1, s.2.2, s'.2.1, s'.2.2]

/-- The slot `j` of a coupon is the part from `(4j + 1) / 4N` to `(4j + 2) / 4N` of its side. -/
theorem couponSlot_val {N : ℕ} (j : Fin N) (u : I) :
    (couponSlot N j u : ℝ) = (4 * (j : ℝ) + 1 + u) / (4 * N) := by
  have hN : (0 : ℝ) < 4 * N := by
    have : 0 < N := j.pos
    positivity
  have hj : (j : ℝ) + 1 ≤ N := by exact_mod_cast j.isLt
  have hmem : (4 * (j : ℝ) + 1 + u) / (4 * N) ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (by linarith [u.2.1, (Nat.cast_nonneg (j : ℕ) : (0 : ℝ) ≤ _)]) hN.le,
      by rw [div_le_one hN]; linarith [u.2.2]⟩
  rw [couponSlot, projIcc_of_mem zero_le_one hmem]

/-- The parameter space of the cut graph. -/
abbrev CutDomain (n : ℕ) : Type :=
  (Fin (n + n) × I × I) ⊕ (Fin 0 × Circle × I) ⊕ (Fin 2 × I × I)

/-- The piece and the parameters of a point of the cut graph. -/
def cutCoord (n : ℕ) : C(CutDomain n, (Fin (n + n) ⊕ Fin 2) × I × I) :=
  ⟨Sum.elim (fun z => (.inl z.1, z.2)) (Sum.elim (fun a => a.1.elim0) fun z => (.inr z.1, z.2)),
    by fun_prop⟩

/-- The thickened cut graph. -/
noncomputable def cutMap (n : ℕ) : C(CutDomain n × Icc (-1 : ℝ) 1, ℂ × ℝ) :=
  ((⟨fun z : (Fin (n + n) ⊕ Fin 2) × ℝ × ℝ × ℝ => cutPiece z.1 z.2,
    continuous_prod_of_discrete_left.2 fun k => (cutPiece k).continuous⟩ :
      C((Fin (n + n) ⊕ Fin 2) × ℝ × ℝ × ℝ, ℂ × ℝ))).comp
    ⟨fun y => ((cutCoord n y.1).1, ((cutCoord n y.1).2.1 : ℝ),
      ((cutCoord n y.1).2.2 : ℝ), (y.2 : ℝ)), by fun_prop⟩

/-- Where the bands of the cut graph end: the lower ones on the points below and on the first
coupon, the upper ones on the second coupon and on the points above. -/
noncomputable def cutAttach (n : ℕ) :
    Fin (n + n) × Bool ≃ ((slots n).points ⊕ (slots n).points) ⊕ Fin 2 × Fin n where
  toFun q := (finSumFinEquiv.symm q.1).elim
    (fun j => if q.2 then .inr (0, j) else .inl (.inl (slotEquiv n j)))
    fun j => if q.2 then .inl (.inr (slotEquiv n j)) else .inr (1, j)
  invFun
    | .inl (.inl p) => (finSumFinEquiv (.inl ((slotEquiv n).symm p)), false)
    | .inl (.inr p) => (finSumFinEquiv (.inr ((slotEquiv n).symm p)), true)
    | .inr (c, j) =>
      if c = 0 then (finSumFinEquiv (.inl j), true) else (finSumFinEquiv (.inr j), false)
  left_inv := by
    rintro ⟨b, e⟩
    obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective b
    rcases a with j | j <;> cases e <;>
      simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
  right_inv := by
    rintro ((p | p) | ⟨c, j⟩)
    · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]
    · fin_cases c <;> simp [-finSumFinEquiv_apply_left, -finSumFinEquiv_apply_right]

/-- The ribbon graph of the cut picture between two copies of the slots. -/
noncomputable def cutGraph (n : ℕ) : SpecialRibbonGraph n (slots n) (slots n) :=
  have hgood : ∀ {z : CutDomain n},
      (∀ b e s, z = .inl (b, if e then 1 else 0, s) → (cutAttach n (b, e)).isLeft) →
      ∀ b, (cutCoord n z).1 = .inl b → (finSumFinEquiv.symm b).elim
        (fun _ => (cutCoord n z).2.1 ≠ 1) fun _ => (cutCoord n z).2.1 ≠ 0 := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, u, v⟩) hz b' hb'
    · obtain rfl : b = b' := by simpa [cutCoord] using hb'
      rcases h : finSumFinEquiv.symm b with j | j
      · intro (ht : t = 1)
        simpa [cutAttach, h] using hz b true s (by rw [ht]; rfl)
      · intro (ht : t = 0)
        simpa [cutAttach, h] using hz b false s (by rw [ht]; rfl)
    · exact a.elim0
    · simp [cutCoord] at hb'
  have hinj : ∀ {z z' : CutDomain n}, (cutCoord n z) = (cutCoord n z') → z = z' := by
    rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, u, v⟩) (⟨b', t', s'⟩ | ⟨a', -⟩ | ⟨c', u', v'⟩) h
    all_goals first | exact a.elim0 | exact a'.elim0 | skip
    all_goals simp [cutCoord] at h
    all_goals simp [h]
  have hF : InjOn (cutMap n)
      {y | ∀ b e s, y.1 = .inl (b, if e then 1 else 0, s) → (cutAttach n (b, e)).isLeft} := by
    intro y hy y' hy' h
    obtain ⟨h1, h2, h3, h4⟩ := cutPiece_separated (hgood hy) (hgood hy') h
    exact Prod.ext (hinj (Prod.ext h1 (Prod.ext h2 h3))) h4
  have hr₀ : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  { bands := n + n
    annuli := 0
    coupons := 2
    toFun := (cutMap n).comp ⟨fun z => (z, ⟨0, hr₀⟩), by fun_prop⟩
    attach := cutAttach n
    attach_spec := by
      intro b e
      have hnat : (0 : ℝ) < n := by
        rcases Nat.eq_zero_or_pos n with rfl | h
        · exact b.elim0
        · exact_mod_cast h
      rcases h : finSumFinEquiv.symm b with j | j <;> cases e <;>
        simp only [cutAttach, Equiv.coe_fn_mk, h, Sum.elim_inl, Sum.elim_inr, if_true,
          Bool.false_eq_true, if_false]
      · refine ⟨iff_of_true trivial rfl, 1 / (16 * n), by positivity, fun s => ?_⟩
        show cutPiece (.inl b) ((0 : ℝ), (s : ℝ), 0) =
          (slotPoint n j + _ * ((1 : Circle) : ℂ), 0)
        simp only [cutPiece, Sum.elim_inl, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h,
          cutHeight, cutSlot, id, Circle.coe_one, mul_one, mul_zero]
        exact braidChart_end (.refl n) j j rfl s
      · intro s
        show cutPiece (.inl b) ((1 : ℝ), (s : ℝ), 0) =
          cutPiece (n := n) (.inr 0) ((couponSlot n j s : ℝ), ((0 : I) : ℝ), 0)
        simp only [cutPiece, Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, h, cutHeight, cutSlot, id, braidChart_refl, couponSlot_val j s]
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Icc.coe_zero,
            Matrix.cons_val_zero] <;>
          ring
      · intro s
        show cutPiece (.inl b) ((0 : ℝ), (s : ℝ), 0) =
          cutPiece (n := n) (.inr 1) ((couponSlot n j s : ℝ), ((0 : I) : ℝ), 0)
        simp only [cutPiece, Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply,
          ContinuousMap.coe_mk, h, cutHeight, cutSlot, id, braidChart_refl, couponSlot_val j s]
        refine Prod.ext (Complex.ext ?_ ?_) ?_ <;>
          simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Icc.coe_zero,
            Matrix.cons_val_zero, Matrix.cons_val_one] <;>
          ring
      · refine ⟨iff_of_false (by decide) (show ¬ ((1 : ℤˣ) = -1) by decide), 1 / (16 * n),
          by positivity, fun s => ?_⟩
        show cutPiece (.inl b) ((1 : ℝ), (s : ℝ), 0) =
          (slotPoint n j + _ * ((1 : Circle) : ℂ), 1)
        simp only [cutPiece, Sum.elim_inl, ContinuousMap.comp_apply, ContinuousMap.coe_mk, h,
          cutHeight, cutSlot, Sum.elim_inr, id, Circle.coe_one, mul_one]
        rw [show (9 / 16 + 7 / 16 : ℝ) = 1 by norm_num]
        exact braidChart_end (.refl n) j j rfl s
    coupon_uniform := by
      intro b b' e e' c j j' h h'
      have key : ∀ b e j, cutAttach n (b, e) = .inr (c, j) → (e = true ↔ c = 0) := by
        intro b e j H
        rcases hb : finSumFinEquiv.symm b with i | i <;> cases e <;>
          simp only [cutAttach, Equiv.coe_fn_mk, hb, Sum.elim_inl, Sum.elim_inr, if_true,
            Bool.false_eq_true, if_false, reduceCtorEq, Sum.inr.injEq, Prod.mk.injEq] at H <;>
          simp [← H.1]
      have h1 := key b e j h
      have h2 := key b' e' j' h'
      exact Bool.eq_iff_iff.2 (h1.trans h2.symm)
    injOn := by
      intro z hz z' hz' h
      have hz₀ : (z, (⟨0, hr₀⟩ : Icc (-1 : ℝ) 1)) ∈ {y : CutDomain n × Icc (-1 : ℝ) 1 |
          ∀ b e s, y.1 = .inl (b, if e then 1 else 0, s) → (cutAttach n (b, e)).isLeft} := hz
      have hz₀' : (z', (⟨0, hr₀⟩ : Icc (-1 : ℝ) 1)) ∈ {y : CutDomain n × Icc (-1 : ℝ) 1 |
          ∀ b e s, y.1 = .inl (b, if e then 1 else 0, s) → (cutAttach n (b, e)).isLeft} := hz'
      have h₀ : cutMap n (z, ⟨0, hr₀⟩) = cutMap n (z', ⟨0, hr₀⟩) := h
      exact congrArg Prod.fst (hF hz₀ hz₀' h₀)
    mem := by
      rintro (⟨b, t, s⟩ | ⟨a, -⟩ | ⟨c, u, v⟩)
      · obtain ⟨h1, h2⟩ := abs_braidPoint_lt GeometricBraid.isSeparated_refl
          (cutSlot (finSumFinEquiv.symm b))
          (boxTime (cutHeight (finSumFinEquiv.symm b) t)) s.2 (r := 0) (by norm_num)
        refine ⟨?_, ?_⟩
        · show ‖((1 / 4 : ℝ) : ℂ) * braidPoint (.refl n) (cutSlot (finSumFinEquiv.symm b))
              (boxTime (cutHeight (finSumFinEquiv.symm b) t)) (s : ℝ) 0‖ < 1
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < _)]
          have := Complex.norm_le_abs_re_add_abs_im (braidPoint (.refl n)
            (cutSlot (finSumFinEquiv.symm b))
            (boxTime (cutHeight (finSumFinEquiv.symm b) t)) s 0)
          linarith
        · show cutHeight (finSumFinEquiv.symm b) t ∈ Ioo (0 : ℝ) 1 ∨ _
          rcases h : finSumFinEquiv.symm b with j | j
          · rcases eq_or_lt_of_le t.2.1 with h0 | h0
            · exact Or.inr ⟨b, false, s, by rw [show t = 0 from Subtype.ext h0.symm]; rfl,
                by simp [cutAttach, h]⟩
            · exact Or.inl ⟨by simp only [cutHeight, Sum.elim_inl]; linarith,
                by simp only [cutHeight, Sum.elim_inl]; linarith [t.2.2]⟩
          · rcases eq_or_lt_of_le t.2.2 with h1 | h1
            · exact Or.inr ⟨b, true, s, by rw [show t = 1 from Subtype.ext h1]; rfl,
                by simp [cutAttach, h]⟩
            · exact Or.inl ⟨by simp only [cutHeight, Sum.elim_inr]; linarith [t.2.1],
                by simp only [cutHeight, Sum.elim_inr]; linarith⟩
      · exact a.elim0
      · refine ⟨?_, Or.inl ?_⟩
        · show ‖((((u : ℝ) - 1 / 2) / 4 : ℝ) : ℂ) + (((0 : ℝ) / 64 : ℝ) : ℂ) * Complex.I‖ < 1
          rw [zero_div, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
            Real.norm_eq_abs, abs_lt]
          constructor <;> linarith [u.2.1, u.2.2]
        · show ![7 / 16 + (v : ℝ) / 32, 9 / 16 - (v : ℝ) / 32] c ∈ Ioo (0 : ℝ) 1
          fin_cases c <;> simp <;> constructor <;> linarith [v.2.1, v.2.2]
    tame := ⟨⟨cutMap n, fun _ => rfl, hF⟩, fun b => ⟨cutPiece (n := n) (.inl b),
      fun _ _ => rfl, (cutPiece_inl_injective b).injOn⟩, fun a => a.elim0,
      fun c => ⟨cutPiece (n := n) (.inr c),
      fun _ _ => rfl, (cutPiece_inr_injective c).injOn⟩⟩ }

/-- The flags of the cut graph are those of its pieces. -/
theorem flags_cutGraph : (cutGraph n).flags =
    (⋃ b : Fin (n + n), pieceFlags (fun p => cutPiece (n := n) (.inl b) ((p.1 : ℝ), (p.2 : ℝ), 0)) false) ∪
      ⋃ c, pieceFlags (fun p => cutPiece (n := n) (.inr c) ((p.1 : ℝ), (p.2 : ℝ), 0)) true := by
  show ((⋃ b : Fin (n + n), pieceFlags
      (fun p => cutPiece (n := n) (.inl b) ((p.1 : ℝ), (p.2 : ℝ), 0)) false) ∪ ⋃ _ : Fin 0, _) ∪
    (⋃ c : Fin 2, pieceFlags (fun p => cutPiece (n := n) (.inr c)
      ((p.1 : ℝ), (p.2 : ℝ), 0)) true) = _
  ext q
  simp only [mem_union, mem_iUnion]
  exact ⟨fun h => h.imp_left fun h => h.resolve_right fun ⟨a, _⟩ => a.elim0,
    fun h => h.imp_left Or.inl⟩

/-- A band of the cut graph is a part of a straight band. -/
theorem cutPiece_inl_apply (b : Fin (n + n)) (t s r : ℝ) :
    cutPiece (.inl b) (t, s, r) = braidChart (.refl n) (cutSlot (finSumFinEquiv.symm b))
      (cutHeight (finSumFinEquiv.symm b) t, s, r) :=
  rfl

/-- A reparametrised flag of one piece is a flag of another that has the same points. -/
theorem mem_pieceFlags_of_eq {f g : I × I → ℂ × ℝ} {c : Bool} (t τ : C(I, I)) (s : C(I, I))
    (hτ : Monotone τ) (hs : Monotone s) (h : ∀ u, f (t u, s u) = g (τ u, s u)) :
    ((fun u => f (t u, s u)), c) ∈ pieceFlags g c :=
  ⟨τ, s, hτ, hs, Prod.ext (funext h) rfl⟩

/-- The points of a coupon lie inside the box. -/
theorem cutPiece_inr_mem_box (c : Fin 2) (u v : I) :
    cutPiece (n := n) (.inr c) ((u : ℝ), (v : ℝ), 0) ∈
      boxChart 0 (1 / 2) (1 / 4) '' interior stdBox := by
  have c1 : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
  have c2 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
  have c3 : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
  have hopen : {p : ℂ × ℝ | |p.1.re| < 1 ∧ |p.1.im| < 1 ∧ |p.2| < 1} ⊆ interior stdBox :=
    interior_maximal (fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩)
      ((isOpen_lt c1 continuous_const).inter
        ((isOpen_lt c2 continuous_const).inter (isOpen_lt c3 continuous_const)))
  refine ⟨((((u : ℝ) - 1 / 2 : ℝ) : ℂ), ![-1 / 4 + (v : ℝ) / 8, 1 / 4 - (v : ℝ) / 8] c),
    hopen ?_, Prod.ext ?_ ?_⟩
  · refine ⟨?_, by simp, ?_⟩
    · rw [Complex.ofReal_re, abs_lt]
      constructor <;> linarith [u.2.1, u.2.2]
    · fin_cases c <;> simp [abs_lt] <;> constructor <;> linarith [v.2.1, v.2.2]
  · show (0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * _ = (((_ : ℝ) / 4 : ℝ) : ℂ) + _
    push_cast
    ring
  · rw [cutPiece_inr_snd]
    fin_cases c <;> simp [boxChart] <;> ring

/-- A flag of the cut graph that avoids the open box is one of the straight bands. -/
theorem outside_cutGraph_subset :
    {q ∈ (cutGraph n).flags | ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 4) '' interior stdBox} ⊆
      (braidGraph n (.refl n) GeometricBraid.isSeparated_refl).flags := by
  rintro q ⟨hq, hout⟩
  rw [flags_cutGraph] at hq
  rw [flags_braidGraph]
  rcases hq with hq | hq <;> obtain ⟨b, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
  · let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (cutHeight (finSumFinEquiv.symm b) (t u)),
      continuous_projIcc.comp (by
        cases finSumFinEquiv.symm b <;> simp only [cutHeight, Sum.elim_inl, Sum.elim_inr] <;>
          fun_prop)⟩
    have hτ : Monotone τ := fun x y hxy => monotone_projIcc zero_le_one (by
      have : (t x : ℝ) ≤ t y := ht hxy
      cases finSumFinEquiv.symm b <;> simp only [cutHeight, Sum.elim_inl, Sum.elim_inr] <;>
        linarith)
    refine mem_iUnion.2 ⟨cutSlot (finSumFinEquiv.symm b),
      mem_pieceFlags_of_eq (f := fun p => cutPiece (.inl b) ((p.1 : ℝ), (p.2 : ℝ), 0)) t τ s hτ hs
        fun u => ?_⟩
    simp only [cutPiece_inl_apply]
    rw [show (τ u : ℝ) = cutHeight (finSumFinEquiv.symm b) (t u) from congrArg Subtype.val
      (projIcc_of_mem (zero_le_one (α := ℝ)) (by
        cases finSumFinEquiv.symm b <;> simp only [cutHeight, Sum.elim_inl, Sum.elim_inr] <;>
          constructor <;> linarith [(t u).2.1, (t u).2.2]))]
  · exact absurd (cutPiece_inr_mem_box b (t 0) (s 0)) (hout 0)

/-- A flag of the straight bands that avoids the open box is one of the cut graph. -/
theorem outside_refl_subset :
    {q ∈ (braidGraph n (.refl n) GeometricBraid.isSeparated_refl).flags |
      ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 4) '' interior stdBox} ⊆ (cutGraph n).flags := by
  rintro q ⟨hq, hout⟩
  rw [flags_braidGraph] at hq
  rw [flags_cutGraph]
  obtain ⟨j, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
  have c1 : Continuous fun p : ℂ × ℝ => |p.1.re| := by fun_prop
  have c2 : Continuous fun p : ℂ × ℝ => |p.1.im| := by fun_prop
  have c3 : Continuous fun p : ℂ × ℝ => |p.2| := by fun_prop
  have hopen : {p : ℂ × ℝ | |p.1.re| < 1 ∧ |p.1.im| < 1 ∧ |p.2| < 1} ⊆ interior stdBox :=
    interior_maximal (fun p hp => ⟨le_of_lt hp.1, le_of_lt hp.2.1, le_of_lt hp.2.2⟩)
      ((isOpen_lt c1 continuous_const).inter
        ((isOpen_lt c2 continuous_const).inter (isOpen_lt c3 continuous_const)))
  have hside : ∀ u, (t u : ℝ) ≤ 1 / 4 ∨ 3 / 4 ≤ (t u : ℝ) := fun u => by
    by_contra hm
    push Not at hm
    refine hout u ⟨(braidPoint (.refl n) j (boxTime (t u)) (s u) 0, 4 * (t u : ℝ) - 2),
      hopen ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := abs_braidPoint_lt GeometricBraid.isSeparated_refl j (boxTime (t u))
        (s u).2 (r := 0) (by norm_num)
      exact ⟨h1, h2, abs_lt.2 ⟨by linarith, by linarith⟩⟩
    · simp only [boxChart, braidChart, ContinuousMap.coe_mk, zero_add, Prod.mk.injEq, true_and]
      ring
  have hcase : (∀ u, (t u : ℝ) ≤ 1 / 4) ∨ ∀ u, 3 / 4 ≤ (t u : ℝ) := by
    by_contra hc
    push Not at hc
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hc
    obtain ⟨u, hu⟩ := intermediate_value_univ b a
      (show Continuous fun u => (t u : ℝ) by fun_prop)
      (show (1 / 2 : ℝ) ∈ Icc (t b : ℝ) (t a) from
        ⟨((hside b).resolve_right (not_le.2 hb)).trans (by norm_num),
          le_trans (by norm_num) ((hside a).resolve_left (not_le.2 ha))⟩)
    rcases hside u with q | q <;> simp only at hu <;> linarith
  refine Or.inl (mem_iUnion.2 ?_)
  rcases hcase with hl | hl
  · let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (16 / 7 * (t u : ℝ)),
      continuous_projIcc.comp (by fun_prop)⟩
    refine ⟨finSumFinEquiv (.inl j), τ, s, fun x y hxy => monotone_projIcc zero_le_one (by
      have : (t x : ℝ) ≤ t y := ht hxy
      linarith), hs, Prod.ext (funext fun u => ?_) rfl⟩
    show braidChart _ _ _ = cutPiece _ ((τ u : ℝ), _, _)
    rw [show (τ u : ℝ) = 16 / 7 * (t u : ℝ) from congrArg Subtype.val
      (projIcc_of_mem (zero_le_one (α := ℝ))
        ⟨by linarith [(t u).2.1], by linarith [hl u]⟩)]
    simp only [cutPiece_inl_apply, cutHeight, cutSlot, Sum.elim_inl, Equiv.symm_apply_apply, id]
    ring_nf
  · let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (16 / 7 * (t u : ℝ) - 9 / 7),
      continuous_projIcc.comp (by fun_prop)⟩
    refine ⟨finSumFinEquiv (.inr j), τ, s, fun x y hxy => monotone_projIcc zero_le_one (by
      have : (t x : ℝ) ≤ t y := ht hxy
      linarith), hs, Prod.ext (funext fun u => ?_) rfl⟩
    show braidChart _ _ _ = cutPiece _ ((τ u : ℝ), _, _)
    rw [show (τ u : ℝ) = 16 / 7 * (t u : ℝ) - 9 / 7 from congrArg Subtype.val
      (projIcc_of_mem (zero_le_one (α := ℝ))
        ⟨by linarith [hl u], by linarith [(t u).2.2]⟩)]
    simp only [cutPiece, cutHeight, cutSlot, Sum.elim_inl, Sum.elim_inr, ContinuousMap.comp_apply,
      ContinuousMap.coe_mk, Equiv.symm_apply_apply, id]
    ring_nf

/-- In the box the cut graph shows the cut picture. -/
theorem inside_cutGraph :
    {q ∈ (cutGraph n).flags | ∀ u, q.1 u ∈ boxChart 0 (1 / 2) (1 / 4) '' stdBox} =
      (fun q => (boxChart 0 (1 / 2) (1 / 4) ∘ q.1, q.2)) '' couponCutPicture n := by
  have hcoupon : ∀ (c : Fin 2) (p : I × I),
      boxChart 0 (1 / 2) (1 / 4) ((((p.1 : ℝ) - 1 / 2 : ℝ) : ℂ),
        ![-1 / 4 + (p.2 : ℝ) / 8, 1 / 4 - (p.2 : ℝ) / 8] c) =
      cutPiece (n := n) (.inr c) ((p.1 : ℝ), (p.2 : ℝ), 0) := fun c p => by
    refine Prod.ext ?_ ?_
    · show (0 : ℂ) + ((1 / 4 : ℝ) : ℂ) * _ = (((_ : ℝ) / 4 : ℝ) : ℂ) + _
      push_cast
      ring
    · rw [cutPiece_inr_snd]
      fin_cases c <;> simp [boxChart] <;> ring
  have hband : ∀ (j : Fin n) (lo hi : ℝ) (u v : I),
      boxChart 0 (1 / 2) (1 / 4) ((⟨(4 * ((GeometricBraid.refl n).strand j u).1 + 1 + v) / (4 * n)
        - 1 / 2, ((GeometricBraid.refl n).strand j u).2 / n⟩ : ℂ), lo + (hi - lo) * (u : ℝ)) =
      braidChart (.refl n) j (1 / 2 + (lo + (hi - lo) * (u : ℝ)) / 4, (v : ℝ), 0) :=
    fun j lo hi u v => by
      simp only [boxChart, braidChart, braidPoint, ContinuousMap.coe_mk, zero_add, zero_div,
        add_zero, Prod.mk.injEq]
      exact ⟨rfl, by ring⟩
  rw [flags_cutGraph]
  ext q
  constructor
  · rintro ⟨hq | hq, hin⟩ <;> obtain ⟨b, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
    · obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective b
      have hmem : ∀ u, cutHeight a (t u) ∈ Icc (1 / 4 : ℝ) (3 / 4) := fun u => by
        obtain ⟨p, ⟨-, -, hp⟩, hpq⟩ := hin u
        have h2 := congrArg Prod.snd hpq
        simp only [boxChart, cutPiece_inl_snd, Equiv.symm_apply_apply] at h2
        exact ⟨by linarith [(abs_le.1 hp).1], by linarith [(abs_le.1 hp).2]⟩
      rcases a with j | j
      · let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (7 / 3 * (t u : ℝ) - 4 / 3),
          continuous_projIcc.comp (by fun_prop)⟩
        have he : ∀ u, (τ u : ℝ) = 7 / 3 * (t u : ℝ) - 4 / 3 := fun u => congrArg Subtype.val
          (projIcc_of_mem (zero_le_one (α := ℝ)) ⟨by
            have := (hmem u).1
            simp [cutHeight] at this
            linarith, by linarith [(t u).2.2]⟩)
        refine ⟨_, Or.inl (Or.inr (mem_iUnion.2 ⟨j, τ, s, fun x y hxy => monotone_projIcc
          zero_le_one (by
            have : (t x : ℝ) ≤ t y := ht hxy
            linarith), hs, rfl⟩)), Prod.ext (funext fun u => ?_) rfl⟩
        refine (hband j (-1) (-1 / 4) (τ u) (s u)).trans ?_
        simp only [cutPiece, cutHeight, cutSlot, Sum.elim_inl,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.symm_apply_apply, id, he]
        ring_nf
      · let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (7 / 3 * (t u : ℝ)),
          continuous_projIcc.comp (by fun_prop)⟩
        have he : ∀ u, (τ u : ℝ) = 7 / 3 * (t u : ℝ) := fun u => congrArg Subtype.val
          (projIcc_of_mem (zero_le_one (α := ℝ)) ⟨by linarith [(t u).2.1], by
            have := (hmem u).2
            simp [cutHeight] at this
            linarith⟩)
        refine ⟨_, Or.inr (mem_iUnion.2 ⟨j, τ, s, fun x y hxy => monotone_projIcc
          zero_le_one (by
            have : (t x : ℝ) ≤ t y := ht hxy
            linarith), hs, rfl⟩), Prod.ext (funext fun u => ?_) rfl⟩
        refine (hband j (1 / 4) 1 (τ u) (s u)).trans ?_
        simp only [cutPiece, cutHeight, cutSlot, Sum.elim_inl, Sum.elim_inr,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.symm_apply_apply, id, he]
        ring_nf
    · fin_cases b
      · exact ⟨_, Or.inl (Or.inl (Or.inl ⟨t, s, ht, hs, rfl⟩)),
          Prod.ext (funext fun u => hcoupon 0 (t u, s u)) rfl⟩
      · exact ⟨_, Or.inl (Or.inl (Or.inr ⟨t, s, ht, hs, rfl⟩)),
          Prod.ext (funext fun u => hcoupon 1 (t u, s u)) rfl⟩
  · rintro ⟨q, hq, rfl⟩
    have hbox : ∀ (j : Fin n) (h : ℝ) (v : I), h ∈ Icc (1 / 4 : ℝ) (3 / 4) →
        braidChart (.refl n) j (h, (v : ℝ), 0) ∈ boxChart 0 (1 / 2) (1 / 4) '' stdBox :=
      fun j h v hh => by
        obtain ⟨h1, h2⟩ := abs_braidPoint_lt GeometricBraid.isSeparated_refl j (boxTime h)
          v.2 (r := 0) (by norm_num)
        refine ⟨(braidPoint (.refl n) j (boxTime h) v 0, 4 * h - 2), ⟨h1.le, h2.le,
          abs_le.2 ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩, ?_⟩
        simp only [boxChart, braidChart, ContinuousMap.coe_mk, zero_add, Prod.mk.injEq, true_and]
        ring
    rcases hq with ((⟨t, s, ht, hs, rfl⟩ | ⟨t, s, ht, hs, rfl⟩) | hq) | hq
    · refine ⟨Or.inr (mem_iUnion.2 ⟨0, t, s, ht, hs,
        Prod.ext (funext fun u => hcoupon 0 (t u, s u)) rfl⟩), fun u => ?_⟩
      exact mem_of_eq_of_mem (hcoupon 0 (t u, s u))
        (image_mono interior_subset (cutPiece_inr_mem_box 0 (t u) (s u)))
    · refine ⟨Or.inr (mem_iUnion.2 ⟨1, t, s, ht, hs,
        Prod.ext (funext fun u => hcoupon 1 (t u, s u)) rfl⟩), fun u => ?_⟩
      exact mem_of_eq_of_mem (hcoupon 1 (t u, s u))
        (image_mono interior_subset (cutPiece_inr_mem_box 1 (t u) (s u)))
    · obtain ⟨j, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
      let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (3 / 7 * (t u : ℝ) + 4 / 7),
        continuous_projIcc.comp (by fun_prop)⟩
      have he : ∀ u, (τ u : ℝ) = 3 / 7 * (t u : ℝ) + 4 / 7 := fun u => congrArg Subtype.val
        (projIcc_of_mem (zero_le_one (α := ℝ))
          ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩)
      refine ⟨Or.inl (mem_iUnion.2 ⟨finSumFinEquiv (.inl j), τ, s, fun x y hxy =>
        monotone_projIcc zero_le_one (by
          have : (t x : ℝ) ≤ t y := ht hxy
          linarith), hs, Prod.ext (funext fun u => (hband j (-1) (-1 / 4) (t u) (s u)).trans ?_)
            rfl⟩), fun u => ?_⟩
      · simp only [cutPiece, cutHeight, cutSlot, Sum.elim_inl,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.symm_apply_apply, id, he]
        ring_nf
      · show boxChart 0 (1 / 2) (1 / 4) _ ∈ _
        rw [hband j (-1) (-1 / 4)]
        exact hbox j _ (s u) ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩
    · obtain ⟨j, t, s, ht, hs, rfl⟩ := mem_iUnion.1 hq
      let τ : C(I, I) := ⟨fun u => projIcc 0 1 zero_le_one (3 / 7 * (t u : ℝ)),
        continuous_projIcc.comp (by fun_prop)⟩
      have he : ∀ u, (τ u : ℝ) = 3 / 7 * (t u : ℝ) := fun u => congrArg Subtype.val
        (projIcc_of_mem (zero_le_one (α := ℝ))
          ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩)
      refine ⟨Or.inl (mem_iUnion.2 ⟨finSumFinEquiv (.inr j), τ, s, fun x y hxy =>
        monotone_projIcc zero_le_one (by
          have : (t x : ℝ) ≤ t y := ht hxy
          linarith), hs, Prod.ext (funext fun u => (hband j (1 / 4) 1 (t u) (s u)).trans ?_)
            rfl⟩), fun u => ?_⟩
      · simp only [cutPiece, cutHeight, cutSlot, Sum.elim_inl, Sum.elim_inr,
          ContinuousMap.comp_apply, ContinuousMap.coe_mk, Equiv.symm_apply_apply, id, he]
        ring_nf
      · show boxChart 0 (1 / 2) (1 / 4) _ ∈ _
        rw [hband j (1 / 4) 1]
        exact hbox j _ (s u) ⟨by linarith [(t u).2.1], by linarith [(t u).2.2]⟩

/-- **Two facing coupons in a box.**  The cut graph and the graphs of separated braids on as many
strands form a local family with the cut picture and the pictures of the braids. -/
theorem isLocalFamily_cutGraph {ι : Type} (B : ι → GeometricBraid n)
    (hB : ∀ i, (B i).IsSeparated) :
    IsLocalFamily (fun o : Option ι => o.elim (cutGraph n) fun i => braidGraph n (B i) (hB i))
      fun o => o.elim (couponCutPicture n) fun i => braidPicture (B i) (-1) 1 := by
  refine ⟨0, 1 / 2, 1 / 4, by norm_num, fun p hp => ?_, ?_, ?_⟩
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
  · have hout : ∀ o : Option ι,
        {q ∈ (o.elim (cutGraph n) fun i => braidGraph n (B i) (hB i)).flags |
          ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 4) '' interior stdBox} =
        {q ∈ (braidGraph n (.refl n) GeometricBraid.isSeparated_refl).flags |
          ∀ u, q.1 u ∉ boxChart 0 (1 / 2) (1 / 4) '' interior stdBox} := by
      rintro (_ | i) <;> ext q
      · exact ⟨fun h => ⟨outside_cutGraph_subset h, h.2⟩,
          fun h => ⟨outside_refl_subset h, h.2⟩⟩
      · exact ⟨fun h => ⟨outside_flags_subset n (hB i) GeometricBraid.isSeparated_refl h, h.2⟩,
          fun h => ⟨outside_flags_subset n GeometricBraid.isSeparated_refl (hB i) h, h.2⟩⟩
    intro i j
    rw [hout i, hout j]
  · rintro (_ | i)
    · exact inside_cutGraph
    · exact inside_flags n (hB i)

end SpecialRibbonGraph

end Homfly
