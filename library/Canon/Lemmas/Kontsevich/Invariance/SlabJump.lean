/-
The integral over a slab of the jump of a pair of edges of a frame of slabs.
-/
import Canon.Lemmas.Kontsevich.Invariance.SlabFrame
import Canon.Lemmas.Analysis.LogRatioIntegral

/-!
# The jump of a pair of edges over a slab

In a frame of slabs the two corners all true and all false differ, near a slab `l`, only by the
push of the edge `fst l`: by the bump of the slab in the direction `dir`, to one side or to the
other.  So on the slab the jump of a pair of edges that does not contain the pushed edge
vanishes, and the jump of a pair made of the pushed edge and another edge `g` is, up to the sign
of the slab, the difference of the logarithmic derivatives of `u + ζ` and `u - ζ`, where `u` is
the gap between the two edges divided by `dir` and `ζ` is the bump
(`IsAdmissible.jump_fst`).  The integral of this difference over the slab is zero unless `g` is
the second edge of the crossing of the slab, and `±2πi` for that edge.

## Main results

* `SlabFrame.IsAdmissible.intervalIntegrable_jump`: the jump of a pair of edges is integrable
  over every slab.
* `SlabFrame.IsAdmissible.integral_jump`: its integral over a slab is `2πi` times the signs of
  the two edges for the pair of the crossing of the slab, and zero for every other pair.
-/

open scoped ContDiff
open MeasureTheory ChordDiagram Set

noncomputable section

namespace Kontsevich

namespace Invariance

namespace SlabFrame

variable {k : ℕ} {F : SlabFrame k}

/-- The heights of the edge `g` that lie in no closed slab other than `l`. -/
def away (F : SlabFrame k) (l : Fin k) (g : Fin F.c) : Set ℝ :=
  {t | F.lo g < t ∧ t < F.hi g ∧ ∀ l', l' ≠ l → t ∉ Icc (F.bot l') (F.top l')}

/-- The gap between the pushed edge of the slab `l` and the edge `g`, divided by the direction
of the push. -/
def gap (F : SlabFrame k) (l : Fin k) (g : Fin F.c) (t : ℝ) : ℂ :=
  (F.base (F.fst l) t - F.base g t) / F.dir

/-- The difference of the logarithmic derivatives of the gap plus the bump of the slab and of
the gap minus the bump. -/
def logJump (F : SlabFrame k) (l : Fin k) (g : Fin F.c) (t : ℝ) : ℂ :=
  (deriv (F.gap l g) t + deriv (F.bump l (F.fst l)) t) /
      (F.gap l g t + F.bump l (F.fst l) t) -
    (deriv (F.gap l g) t - deriv (F.bump l (F.fst l)) t) /
      (F.gap l g t - F.bump l (F.fst l) t)

/-- The set of the heights of an edge that lie in no other closed slab is open. -/
theorem isOpen_away (F : SlabFrame k) (l : Fin k) (g : Fin F.c) : IsOpen (F.away l g) := by
  have h : F.away l g = Ioo (F.lo g) (F.hi g) ∩
      ⋂ l', {t | l' ≠ l → t ∉ Icc (F.bot l') (F.top l')} := by
    ext t
    simp [away, and_assoc]
  rw [h]
  refine isOpen_Ioo.inter (isOpen_iInter_of_finite fun l' => ?_)
  by_cases hl : l' = l
  · simp [hl]
  · have h' : {t | l' ≠ l → t ∉ Icc (F.bot l') (F.top l')} = (Icc (F.bot l') (F.top l'))ᶜ := by
      ext t
      exact ⟨fun h => h hl, fun h _ => h⟩
    rw [h']
    exact isClosed_Icc.isOpen_compl

/-- A slab is not empty. -/
theorem IsAdmissible.bot_lt_top (hF : F.IsAdmissible) (l : Fin k) : F.bot l < F.top l :=
  (hF.level_mem l).1.trans (hF.level_mem l).2

/-- An edge that lives at one height of a slab lives on the whole slab. -/
theorem IsAdmissible.alive_slab (hF : F.IsAdmissible) (l : Fin k) (g : Fin F.c) {t : ℝ}
    (ht : t ∈ Icc (F.bot l) (F.top l)) (h1 : F.lo g < t) (h2 : t < F.hi g) :
    F.lo g < F.bot l ∧ F.top l < F.hi g := by
  constructor
  · by_contra h
    exact hF.lo_notMem l g ⟨not_lt.1 h, h1.le.trans ht.2⟩
  · by_contra h
    exact hF.hi_notMem l g ⟨ht.1.trans h2.le, not_lt.1 h⟩

/-- Of two different slabs one lies above the other. -/
theorem IsAdmissible.slab_disjoint (hF : F.IsAdmissible) {l l' : Fin k} (h : l' ≠ l) :
    F.top l' < F.bot l ∨ F.top l < F.bot l' := by
  obtain ⟨i, rfl⟩ := hF.ord_bijective.2 l
  obtain ⟨j, rfl⟩ := hF.ord_bijective.2 l'
  have hij : j ≠ i := fun e => h (by rw [e])
  rcases lt_or_gt_of_ne hij with h' | h'
  · exact Or.inr (hF.ord_anti j i h')
  · exact Or.inl (hF.ord_anti i j h')

/-- A slab on which an edge lives consists of heights of the edge that lie in no other closed
slab. -/
theorem IsAdmissible.slab_subset_away (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : F.lo g < F.bot l ∧ F.top l < F.hi g) : Icc (F.bot l) (F.top l) ⊆ F.away l g := by
  intro t ht
  refine ⟨hg.1.trans_le ht.1, ht.2.trans_lt hg.2, fun l' hl' ht' => ?_⟩
  rcases hF.slab_disjoint hl' with h | h
  · exact lt_irrefl t (ht'.2.trans_lt (h.trans_le ht.1))
  · exact lt_irrefl t (ht.2.trans_lt (h.trans_le ht'.1))

/-- At a height of an edge that lies in no closed slab other than `l`, the position of the edge
at a corner is its base position pushed by the bump of the slab `l` alone. -/
theorem IsAdmissible.pos_eq (hF : F.IsAdmissible) (l : Fin k) (ε : Fin k → Bool) (g : Fin F.c)
    {t : ℝ} (ht : t ∈ F.away l g) :
    (F.pic ε).pos g t = F.base g t +
      (((if ε l = F.sg l then (1 : ℝ) else -1) * F.bump l g t : ℝ) : ℂ) * F.dir := by
  have h0 : ∀ l' ∈ Finset.univ, l' ≠ l →
      (if ε l' = F.sg l' then (1 : ℝ) else -1) * F.bump l' g t = 0 := by
    intro l' _ hl'
    have hb : F.bump l' g t = 0 := by
      by_contra hne
      exact ht.2.2 l' hl' (Ioo_subset_Icc_self (hF.bump_supp l' g t ht.1 ht.2.1 hne).2)
    rw [hb, mul_zero]
  show F.base g t + ((∑ l', (if ε l' = F.sg l' then (1 : ℝ) else -1) * F.bump l' g t : ℝ) : ℂ) *
    F.dir = _
  rw [Finset.sum_eq_single l h0 (fun h => absurd (Finset.mem_univ l) h)]

/-- At a height that lies in no closed slab other than `l`, an edge other than the pushed edge
of `l` is at its base position at every corner. -/
theorem IsAdmissible.pos_eq_base (hF : F.IsAdmissible) (l : Fin k) (ε : Fin k → Bool)
    {g : Fin F.c} (hg : g ≠ F.fst l) {t : ℝ} (ht : t ∈ F.away l g) :
    (F.pic ε).pos g t = F.base g t := by
  have hb : F.bump l g t = 0 := by
    by_contra hne
    exact hg (hF.bump_supp l g t ht.1 ht.2.1 hne).1
  rw [hF.pos_eq l ε g ht, hb]
  simp

/-- The derivative of the position at a corner of an edge other than the pushed edge of `l`, at
a height that lies in no closed slab other than `l`. -/
theorem IsAdmissible.deriv_pos_eq_base (hF : F.IsAdmissible) (l : Fin k) (ε : Fin k → Bool)
    {g : Fin F.c} (hg : g ≠ F.fst l) {t : ℝ} (ht : t ∈ F.away l g) :
    deriv ((F.pic ε).pos g) t = deriv (F.base g) t := by
  refine Filter.EventuallyEq.deriv_eq ?_
  filter_upwards [(F.isOpen_away l g).mem_nhds ht] with x hx
  exact hF.pos_eq_base l ε hg hx

/-- The derivative of the position at a corner of the pushed edge of `l`, at a height that lies
in no closed slab other than `l`. -/
theorem IsAdmissible.deriv_pos_fst (hF : F.IsAdmissible) (l : Fin k) (ε : Fin k → Bool)
    {t : ℝ} (ht : t ∈ F.away l (F.fst l)) :
    deriv ((F.pic ε).pos (F.fst l)) t = deriv (F.base (F.fst l)) t +
      (((if ε l = F.sg l then (1 : ℝ) else -1) * deriv (F.bump l (F.fst l)) t : ℝ) : ℂ) *
        F.dir := by
  have hmem : Ioo (F.lo (F.fst l)) (F.hi (F.fst l)) ∈ nhds t := Ioo_mem_nhds ht.1 ht.2.1
  have hb : HasDerivAt (F.base (F.fst l)) (deriv (F.base (F.fst l)) t) t :=
    ((hF.base_smooth (F.fst l)).differentiableOn_one.differentiableAt hmem).hasDerivAt
  have hz : HasDerivAt (F.bump l (F.fst l)) (deriv (F.bump l (F.fst l)) t) t :=
    ((hF.bump_smooth l (F.fst l)).differentiableOn_one.differentiableAt hmem).hasDerivAt
  have he : (F.pic ε).pos (F.fst l) =ᶠ[nhds t] fun x => F.base (F.fst l) x +
      (((if ε l = F.sg l then (1 : ℝ) else -1) * F.bump l (F.fst l) x : ℝ) : ℂ) * F.dir := by
    filter_upwards [(F.isOpen_away l (F.fst l)).mem_nhds ht] with x hx
    exact hF.pos_eq l ε (F.fst l) hx
  rw [he.deriv_eq]
  exact (hb.add (((hz.const_mul _).ofReal_comp).mul_const F.dir)).deriv

/-- The gap between the pushed edge of a slab and another edge is continuously differentiable
on the common heights of the two edges. -/
theorem IsAdmissible.contDiffOn_gap (hF : F.IsAdmissible) (l : Fin k) (g : Fin F.c) :
    ContDiffOn ℝ 1 (F.gap l g)
      (Ioo (F.lo (F.fst l)) (F.hi (F.fst l)) ∩ Ioo (F.lo g) (F.hi g)) :=
  (((hF.base_smooth (F.fst l)).mono inter_subset_left).sub
    ((hF.base_smooth g).mono inter_subset_right)).div_const F.dir

/-- The derivative of the gap between the pushed edge of a slab and another edge. -/
theorem IsAdmissible.deriv_gap (hF : F.IsAdmissible) (l : Fin k) (g : Fin F.c) {t : ℝ}
    (h1 : t ∈ Ioo (F.lo (F.fst l)) (F.hi (F.fst l))) (h2 : t ∈ Ioo (F.lo g) (F.hi g)) :
    deriv (F.gap l g) t = (deriv (F.base (F.fst l)) t - deriv (F.base g) t) / F.dir := by
  have hb : HasDerivAt (F.base (F.fst l)) (deriv (F.base (F.fst l)) t) t :=
    ((hF.base_smooth (F.fst l)).differentiableOn_one.differentiableAt
      (Ioo_mem_nhds h1.1 h1.2)).hasDerivAt
  have hg : HasDerivAt (F.base g) (deriv (F.base g) t) t :=
    ((hF.base_smooth g).differentiableOn_one.differentiableAt
      (Ioo_mem_nhds h2.1 h2.2)).hasDerivAt
  exact ((hb.sub hg).div_const F.dir).deriv

/-- The form at a corner of the pair of the pushed edge of a slab and another edge, at a height
of the slab: the logarithmic derivative of the gap plus or minus the bump. -/
theorem IsAdmissible.form_fst (hF : F.IsAdmissible) (l : Fin k) (ε : Fin k → Bool)
    {g : Fin F.c} (hg : g ≠ F.fst l) {t : ℝ} (h1 : t ∈ F.away l (F.fst l))
    (h2 : t ∈ F.away l g) :
    (F.pic ε).form ((F.fst l, g) : Fin F.c × Fin F.c) t =
      (deriv (F.gap l g) t +
          (((if ε l = F.sg l then (1 : ℝ) else -1) * deriv (F.bump l (F.fst l)) t : ℝ) : ℂ)) /
        (F.gap l g t +
          (((if ε l = F.sg l then (1 : ℝ) else -1) * F.bump l (F.fst l) t : ℝ) : ℂ)) := by
  have hd : F.dir ≠ 0 := hF.dir_ne
  show (deriv ((F.pic ε).pos (F.fst l)) t - deriv ((F.pic ε).pos g) t) /
    ((F.pic ε).pos (F.fst l) t - (F.pic ε).pos g t) = _
  rw [hF.deriv_pos_fst l ε h1, hF.deriv_pos_eq_base l ε hg h2, hF.pos_eq l ε (F.fst l) h1,
    hF.pos_eq_base l ε hg h2, hF.deriv_gap l g ⟨h1.1, h1.2.1⟩ ⟨h2.1, h2.2.1⟩]
  have hn : ∀ a b c : ℂ, a + c * F.dir - b = ((a - b) / F.dir + c) * F.dir := by
    intro a b c
    field_simp
    ring
  rw [hn, hn, mul_div_mul_right _ _ hd]
  rfl

/-- The jump of a pair of edges does not depend on the order of the two edges. -/
theorem jump_swap (F : SlabFrame k) (a b : Fin F.c) (t : ℝ) :
    F.jump (b, a) t = F.jump (a, b) t := by
  have hf : ∀ M : Picture, ∀ x y : Fin M.c, M.form (y, x) t = M.form (x, y) t := by
    intro M x y
    show (deriv (M.pos y) t - deriv (M.pos x) t) / (M.pos y t - M.pos x t) =
      (deriv (M.pos x) t - deriv (M.pos y) t) / (M.pos x t - M.pos y t)
    rw [← neg_sub (deriv (M.pos x) t), ← neg_sub (M.pos x t), neg_div_neg_eq]
  unfold jump
  by_cases h : F.lo a < t ∧ t < F.hi a ∧ F.lo b < t ∧ t < F.hi b
  · rw [if_pos h, if_pos ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩]
    exact congrArg₂ (· - ·) (hf (F.pic fun _ => true) a b) (hf (F.pic fun _ => false) a b)
  · rw [if_neg h, if_neg fun h' => h ⟨h'.2.2.1, h'.2.2.2, h'.1, h'.2.1⟩]

/-- The jump of a pair of twice the same edge vanishes. -/
theorem jump_self (F : SlabFrame k) (a : Fin F.c) (t : ℝ) : F.jump (a, a) t = 0 := by
  unfold jump
  split_ifs
  · simp [Picture.form]
  · rfl

/-- The jump of a pair of edges vanishes at the heights of a slab on which one of the two edges
does not live. -/
theorem IsAdmissible.jump_eq_zero_of_not_alive (hF : F.IsAdmissible) (l : Fin k)
    (q : Fin F.c × Fin F.c)
    (h : ¬((F.lo q.1 < F.bot l ∧ F.top l < F.hi q.1) ∧ F.lo q.2 < F.bot l ∧ F.top l < F.hi q.2))
    {t : ℝ} (ht : t ∈ Icc (F.bot l) (F.top l)) : F.jump q t = 0 := by
  unfold jump
  rw [if_neg]
  intro h'
  exact h ⟨hF.alive_slab l q.1 ht h'.1 h'.2.1, hF.alive_slab l q.2 ht h'.2.2.1 h'.2.2.2⟩

/-- The jump of a pair of edges that does not contain the pushed edge of a slab vanishes at the
heights of the slab. -/
theorem IsAdmissible.jump_eq_zero_of_ne (hF : F.IsAdmissible) (l : Fin k)
    (q : Fin F.c × Fin F.c) (h1 : q.1 ≠ F.fst l) (h2 : q.2 ≠ F.fst l) {t : ℝ}
    (ht : t ∈ Icc (F.bot l) (F.top l)) : F.jump q t = 0 := by
  unfold jump
  split_ifs with h
  · have ha1 : t ∈ F.away l q.1 :=
      hF.slab_subset_away l (hF.alive_slab l q.1 ht h.1 h.2.1) ht
    have ha2 : t ∈ F.away l q.2 :=
      hF.slab_subset_away l (hF.alive_slab l q.2 ht h.2.2.1 h.2.2.2) ht
    have hf : ∀ ε : Fin k → Bool, (F.pic ε).form q t =
        (deriv (F.base q.1) t - deriv (F.base q.2) t) / (F.base q.1 t - F.base q.2 t) := by
      intro ε
      show (deriv ((F.pic ε).pos q.1) t - deriv ((F.pic ε).pos q.2) t) /
        ((F.pic ε).pos q.1 t - (F.pic ε).pos q.2 t) = _
      rw [hF.deriv_pos_eq_base l ε h1 ha1, hF.deriv_pos_eq_base l ε h2 ha2,
        hF.pos_eq_base l ε h1 ha1, hF.pos_eq_base l ε h2 ha2]
    rw [hf, hf, sub_self]
  · rfl

/-- At the heights of a slab on which the edge `g` lives, the jump of the pair of the pushed
edge and `g` is the sign of the slab times the difference of the logarithmic derivatives of
the gap plus the bump and of the gap minus the bump. -/
theorem IsAdmissible.jump_fst (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : g ≠ F.fst l) (hlive : F.lo g < F.bot l ∧ F.top l < F.hi g) {t : ℝ}
    (ht : t ∈ Icc (F.bot l) (F.top l)) :
    F.jump (F.fst l, g) t = (if F.sg l then (1 : ℂ) else -1) * F.logJump l g t := by
  have h1 : t ∈ F.away l (F.fst l) := hF.slab_subset_away l (hF.fst_alive l) ht
  have h2 : t ∈ F.away l g := hF.slab_subset_away l hlive ht
  unfold jump
  rw [if_pos ⟨h1.1, h1.2.1, h2.1, h2.2.1⟩, hF.form_fst l _ hg h1 h2, hF.form_fst l _ hg h1 h2]
  unfold logJump
  cases F.sg l <;> simp [sub_eq_add_neg]

/-- A slab on which an edge lives lies in the common heights of the pushed edge of the slab and
of that edge. -/
theorem IsAdmissible.slab_subset_inter (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hlive : F.lo g < F.bot l ∧ F.top l < F.hi g) :
    Icc (F.bot l) (F.top l) ⊆
      Ioo (F.lo (F.fst l)) (F.hi (F.fst l)) ∩ Ioo (F.lo g) (F.hi g) :=
  fun _ ht => ⟨⟨(hF.fst_alive l).1.trans_le ht.1, ht.2.trans_lt (hF.fst_alive l).2⟩,
    ⟨hlive.1.trans_le ht.1, ht.2.trans_lt hlive.2⟩⟩

/-- The bump of a slab vanishes at the lower end of the slab. -/
theorem IsAdmissible.bump_bot (hF : F.IsAdmissible) (l : Fin k) :
    F.bump l (F.fst l) (F.bot l) = 0 := by
  by_contra h
  exact lt_irrefl _ (hF.bump_supp l (F.fst l) (F.bot l) (hF.fst_alive l).1
    ((hF.bot_lt_top l).trans (hF.fst_alive l).2) h).2.1

/-- The bump of a slab vanishes at the upper end of the slab. -/
theorem IsAdmissible.bump_top (hF : F.IsAdmissible) (l : Fin k) :
    F.bump l (F.fst l) (F.top l) = 0 := by
  by_contra h
  exact lt_irrefl _ (hF.bump_supp l (F.fst l) (F.top l)
    ((hF.fst_alive l).1.trans (hF.bot_lt_top l)) (hF.fst_alive l).2 h).2.2

/-- In a slab the gap between the pushed edge and another edge does not vanish, except for the
second edge of the crossing at the level of the crossing. -/
theorem IsAdmissible.gap_ne_zero (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : g ≠ F.fst l) (hlive : F.lo g < F.bot l ∧ F.top l < F.hi g) {t : ℝ}
    (ht : t ∈ Icc (F.bot l) (F.top l)) (h : g = F.snd l → t ≠ F.level l) : F.gap l g t ≠ 0 :=
  div_ne_zero (sub_ne_zero.2 (hF.base_ne l g t hg ht (hlive.1.trans_le ht.1)
    (ht.2.trans_lt hlive.2) h)) hF.dir_ne

/-- In a slab, where the bump does not vanish, the gap between the pushed edge and another edge
is not real, except for the second edge of the crossing at the level of the crossing. -/
theorem IsAdmissible.gap_im_ne_zero (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : g ≠ F.fst l) (hlive : F.lo g < F.bot l ∧ F.top l < F.hi g) {t : ℝ}
    (ht : t ∈ Icc (F.bot l) (F.top l)) (h : g = F.snd l → t ≠ F.level l)
    (hZ : F.bump l (F.fst l) t ≠ 0) : (F.gap l g t).im ≠ 0 :=
  hF.im_ne l g t hg ht (hlive.1.trans_le ht.1) (ht.2.trans_lt hlive.2) h hZ

/-- The gap between the two edges of the crossing of a slab vanishes at the level of the
crossing. -/
theorem IsAdmissible.gap_level (hF : F.IsAdmissible) (l : Fin k) :
    F.gap l (F.snd l) (F.level l) = 0 := by
  simp [gap, hF.base_level l]

/-- In a slab neither the gap plus the bump nor the gap minus the bump vanishes. -/
theorem IsAdmissible.gap_add_sub_bump_ne_zero (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : g ≠ F.fst l) (hlive : F.lo g < F.bot l ∧ F.top l < F.hi g) {t : ℝ}
    (ht : t ∈ Icc (F.bot l) (F.top l)) :
    F.gap l g t + F.bump l (F.fst l) t ≠ 0 ∧ F.gap l g t - F.bump l (F.fst l) t ≠ 0 := by
  by_cases hZ : F.bump l (F.fst l) t = 0
  · have hne : F.gap l g t ≠ 0 := by
      refine hF.gap_ne_zero l hg hlive ht fun _ htl => ?_
      rw [htl] at hZ
      exact (hF.bump_level l).ne' hZ
    simp [hZ, hne]
  · by_cases hx : g = F.snd l ∧ t = F.level l
    · obtain ⟨rfl, rfl⟩ := hx
      rw [hF.gap_level l]
      simp [hZ]
    · have him := hF.gap_im_ne_zero l hg hlive ht (fun hgB htl => hx ⟨hgB, htl⟩) hZ
      constructor
      · intro h0
        apply him
        simpa using congrArg Complex.im h0
      · intro h0
        apply him
        simpa using congrArg Complex.im h0

/-- The difference of the logarithmic derivatives of the gap plus and minus the bump is
continuous on a slab on which the edge lives. -/
theorem IsAdmissible.continuousOn_logJump (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : g ≠ F.fst l) (hlive : F.lo g < F.bot l ∧ F.top l < F.hi g) :
    ContinuousOn (F.logJump l g) (Icc (F.bot l) (F.top l)) :=
  Analysis.continuousOn_logDeriv_add_sub (isOpen_Ioo.inter isOpen_Ioo)
    (hF.slab_subset_inter l hlive) (hF.contDiffOn_gap l g)
    ((hF.bump_smooth l (F.fst l)).mono inter_subset_left)
    (fun _ ht => (hF.gap_add_sub_bump_ne_zero l hg hlive ht).1)
    (fun _ ht => (hF.gap_add_sub_bump_ne_zero l hg hlive ht).2)

/-- The jump of the pair of the pushed edge of a slab and another edge is integrable over the
slab. -/
theorem IsAdmissible.intervalIntegrable_jump_fst (hF : F.IsAdmissible) (l : Fin k)
    {g : Fin F.c} (hg : g ≠ F.fst l) :
    IntervalIntegrable (F.jump (F.fst l, g)) volume (F.bot l) (F.top l) := by
  have hle : F.bot l ≤ F.top l := (hF.bot_lt_top l).le
  by_cases hlive : F.lo g < F.bot l ∧ F.top l < F.hi g
  · have hc : ContinuousOn (fun t => (if F.sg l then (1 : ℂ) else -1) * F.logJump l g t)
        (uIcc (F.bot l) (F.top l)) := by
      rw [uIcc_of_le hle]
      exact continuousOn_const.mul (hF.continuousOn_logJump l hg hlive)
    refine hc.intervalIntegrable.congr fun t ht => ?_
    rw [uIoc_of_le hle] at ht
    exact (hF.jump_fst l hg hlive (Ioc_subset_Icc_self ht)).symm
  · refine (intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht => ?_
    rw [uIoc_of_le hle] at ht
    exact (hF.jump_eq_zero_of_not_alive l (F.fst l, g) (fun h => hlive h.2)
      (Ioc_subset_Icc_self ht)).symm

/-- The jump of a pair of edges is integrable over every slab. -/
theorem IsAdmissible.intervalIntegrable_jump (hF : F.IsAdmissible) (l : Fin k)
    (q : Fin F.c × Fin F.c) : IntervalIntegrable (F.jump q) volume (F.bot l) (F.top l) := by
  obtain ⟨a, b⟩ := q
  have hle : F.bot l ≤ F.top l := (hF.bot_lt_top l).le
  by_cases ha : a = F.fst l
  · subst ha
    by_cases hb : b = F.fst l
    · subst hb
      have h0 : F.jump (F.fst l, F.fst l) = fun _ => 0 := funext (F.jump_self _)
      rw [h0]
      exact intervalIntegrable_const
    · exact hF.intervalIntegrable_jump_fst l hb
  · by_cases hb : b = F.fst l
    · subst hb
      have hs : F.jump (a, F.fst l) = F.jump (F.fst l, a) := funext (F.jump_swap (F.fst l) a)
      rw [hs]
      exact hF.intervalIntegrable_jump_fst l ha
    · refine (intervalIntegrable_const (c := (0 : ℂ))).congr fun t ht => ?_
      rw [uIoc_of_le hle] at ht
      exact (hF.jump_eq_zero_of_ne l (a, b) ha hb (Ioc_subset_Icc_self ht)).symm

/-- The integral over a slab of the jump of the pair of the pushed edge and another edge:
`2πi` times the signs of the two edges for the second edge of the crossing of the slab, zero
for every other edge. -/
theorem IsAdmissible.integral_jump_fst (hF : F.IsAdmissible) (l : Fin k) {g : Fin F.c}
    (hg : g ≠ F.fst l) :
    ∫ t in F.bot l..F.top l, F.jump (F.fst l, g) t =
      if g = F.snd l then
        2 * Real.pi * Complex.I *
          ((if F.up (F.fst l) then 1 else -1) * (if F.up g then 1 else -1))
      else 0 := by
  have hle : F.bot l ≤ F.top l := (hF.bot_lt_top l).le
  by_cases hlive : F.lo g < F.bot l ∧ F.top l < F.hi g
  · have hcongr : ∫ t in F.bot l..F.top l, F.jump (F.fst l, g) t =
        ∫ t in F.bot l..F.top l, (if F.sg l then (1 : ℂ) else -1) * F.logJump l g t := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      exact hF.jump_fst l hg hlive ht
    rw [hcongr, intervalIntegral.integral_const_mul]
    by_cases hgB : g = F.snd l
    · subst hgB
      rw [if_pos rfl]
      have hlev := hF.level_mem l
      have hd : deriv (F.gap l (F.snd l)) (F.level l) =
          (deriv (F.base (F.fst l)) (F.level l) - deriv (F.base (F.snd l)) (F.level l)) /
            F.dir :=
        hF.deriv_gap l (F.snd l)
          ⟨(hF.fst_alive l).1.trans hlev.1, hlev.2.trans (hF.fst_alive l).2⟩
          ⟨hlive.1.trans hlev.1, hlev.2.trans hlive.2⟩
      have hsign := hF.sign l
      rw [← hd] at hsign
      have hne : ∀ t ∈ Icc (F.bot l) (F.top l), t ≠ F.level l → F.gap l (F.snd l) t ≠ 0 :=
        fun t ht h => hF.gap_ne_zero l hg hlive ht fun _ => h
      have him : ∀ t ∈ Icc (F.bot l) (F.top l), t ≠ F.level l → F.bump l (F.fst l) t ≠ 0 →
          (F.gap l (F.snd l) t).im ≠ 0 :=
        fun t ht h hZ => hF.gap_im_ne_zero l hg hlive ht (fun _ => h) hZ
      rcases lt_trichotomy (deriv (F.gap l (F.snd l)) (F.level l)).im 0 with hneg | hzero | hpos
      · have hI : ∫ t in F.bot l..F.top l, F.logJump l (F.snd l) t =
            -(2 * Real.pi * Complex.I) :=
          Analysis.integral_logDeriv_add_sub_eq_neg_two_pi_I hlev (isOpen_Ioo.inter isOpen_Ioo)
            (hF.slab_subset_inter l hlive) (hF.contDiffOn_gap l (F.snd l))
            ((hF.bump_smooth l (F.fst l)).mono inter_subset_left)
            (fun t _ => hF.bump_nonneg l (F.fst l) t) (hF.bump_bot l) (hF.bump_top l)
            (hF.gap_level l) (hF.bump_level l) hneg hne him
        have hprod := neg_of_mul_pos_left hsign hneg.le
        rw [hI]
        cases hs : F.sg l <;> cases ha : F.up (F.fst l) <;> cases hb : F.up (F.snd l) <;>
          simp [hs, ha, hb] at hprod ⊢ <;> exact absurd hprod (by norm_num)
      · rw [hzero, mul_zero] at hsign
        exact absurd hsign (lt_irrefl _)
      · have hI : ∫ t in F.bot l..F.top l, F.logJump l (F.snd l) t =
            2 * Real.pi * Complex.I :=
          Analysis.integral_logDeriv_add_sub_eq_two_pi_I hlev (isOpen_Ioo.inter isOpen_Ioo)
            (hF.slab_subset_inter l hlive) (hF.contDiffOn_gap l (F.snd l))
            ((hF.bump_smooth l (F.fst l)).mono inter_subset_left)
            (fun t _ => hF.bump_nonneg l (F.fst l) t) (hF.bump_bot l) (hF.bump_top l)
            (hF.gap_level l) (hF.bump_level l) hpos hne him
        have hprod := pos_of_mul_pos_left hsign hpos.le
        rw [hI]
        cases hs : F.sg l <;> cases ha : F.up (F.fst l) <;> cases hb : F.up (F.snd l) <;>
          simp [hs, ha, hb] at hprod ⊢ <;> exact absurd hprod (by norm_num)
    · rw [if_neg hgB]
      have h0 : ∫ t in F.bot l..F.top l, F.logJump l g t = 0 :=
        Analysis.integral_logDeriv_add_sub_eq_zero hle (isOpen_Ioo.inter isOpen_Ioo)
          (hF.slab_subset_inter l hlive) (hF.contDiffOn_gap l g)
          ((hF.bump_smooth l (F.fst l)).mono inter_subset_left) (hF.bump_bot l) (hF.bump_top l)
          (fun t ht => hF.gap_ne_zero l hg hlive ht fun h => absurd h hgB)
          (fun t ht hZ => hF.gap_im_ne_zero l hg hlive ht (fun h => absurd h hgB) hZ)
      rw [h0, mul_zero]
  · have h0 : ∫ t in F.bot l..F.top l, F.jump (F.fst l, g) t =
        ∫ _ in F.bot l..F.top l, (0 : ℂ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le hle] at ht
      exact hF.jump_eq_zero_of_not_alive l (F.fst l, g) (fun h => hlive h.2) ht
    rw [h0, intervalIntegral.integral_zero, if_neg]
    rintro rfl
    exact hlive (hF.snd_alive l)

/-- A pair `e < f` of edges is the pair of the crossing of a slab if and only if its two edges
are the two edges of the crossing, in one order or the other. -/
theorem eq_pair_iff (F : SlabFrame k) (l : Fin k) {q : Fin F.c × Fin F.c} (hq : q.1 < q.2) :
    q = F.pair l ↔
      (q.1 = F.fst l ∧ q.2 = F.snd l) ∨ (q.1 = F.snd l ∧ q.2 = F.fst l) := by
  obtain ⟨a, b⟩ := q
  simp only [pair, Prod.mk.injEq]
  constructor
  · rintro ⟨h1, h2⟩
    rcases le_total (F.fst l) (F.snd l) with h | h
    · exact Or.inl ⟨by rw [h1, min_eq_left h], by rw [h2, max_eq_right h]⟩
    · exact Or.inr ⟨by rw [h1, min_eq_right h], by rw [h2, max_eq_left h]⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · have h : F.fst l ≤ F.snd l := by
        rw [← h1, ← h2]
        exact hq.le
      exact ⟨by rw [h1, min_eq_left h], by rw [h2, max_eq_right h]⟩
    · have h : F.snd l ≤ F.fst l := by
        rw [← h1, ← h2]
        exact hq.le
      exact ⟨by rw [h1, min_eq_right h], by rw [h2, max_eq_left h]⟩

/-- The integral over a slab of the jump of a pair `e < f` of edges: `2πi` times the signs of
the two edges for the pair of the crossing of the slab, zero for every other pair. -/
theorem IsAdmissible.integral_jump (hF : F.IsAdmissible) (l : Fin k) {q : Fin F.c × Fin F.c}
    (hq : q.1 < q.2) :
    ∫ t in F.bot l..F.top l, F.jump q t =
      if q = F.pair l then
        2 * Real.pi * Complex.I *
          ((if F.up q.1 then 1 else -1) * (if F.up q.2 then 1 else -1))
      else 0 := by
  have hpair := F.eq_pair_iff l hq
  obtain ⟨a, b⟩ := q
  have hle : F.bot l ≤ F.top l := (hF.bot_lt_top l).le
  have hab : a ≠ b := hq.ne
  by_cases ha : a = F.fst l
  · subst ha
    rw [hF.integral_jump_fst l (Ne.symm hab)]
    by_cases hb : b = F.snd l
    · rw [if_pos hb, if_pos (hpair.2 (Or.inl ⟨rfl, hb⟩))]
    · rw [if_neg hb, if_neg]
      rw [hpair]
      rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact hb h
      · exact hab h.symm
  · by_cases hb : b = F.fst l
    · subst hb
      have hs : ∫ t in F.bot l..F.top l, F.jump (a, F.fst l) t =
          ∫ t in F.bot l..F.top l, F.jump (F.fst l, a) t := by
        simp only [F.jump_swap (F.fst l) a]
      rw [hs, hF.integral_jump_fst l ha]
      by_cases haB : a = F.snd l
      · rw [if_pos haB, if_pos (hpair.2 (Or.inr ⟨haB, rfl⟩)),
          mul_comm (if F.up (F.fst l) then _ else _)]
      · rw [if_neg haB, if_neg]
        rw [hpair]
        rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact ha h
        · exact haB h
    · have h0 : ∫ t in F.bot l..F.top l, F.jump (a, b) t =
          ∫ _ in F.bot l..F.top l, (0 : ℂ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [uIcc_of_le hle] at ht
        exact hF.jump_eq_zero_of_ne l (a, b) ha hb ht
      rw [h0, intervalIntegral.integral_zero, if_neg]
      rw [hpair]
      rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact ha h
      · exact hb h

end SlabFrame

end Invariance

end Kontsevich

end
