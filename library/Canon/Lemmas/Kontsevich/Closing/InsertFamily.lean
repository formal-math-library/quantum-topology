/-
A string picture at the even places of a family of plat data.
-/
import Canon.Lemmas.Kontsevich.Closing.Augment
import Canon.Lemmas.Kontsevich.Closing.InsertOrder
import Canon.Lemmas.Kontsevich.Closing.Squash
import Canon.Lemmas.Kontsevich.Plat.DatumMorse

/-!
# A string picture in a family of plat data

Let a family of plat data on `2m` strands with the trivial permutation keep the even strands, at
the heights `[-1/4, 1/4]`, at the points `δ • p` of a shrinking copy of the ends of a string
picture `M`, and the odd strands away from that copy.  Squashing `M` into the window
`[-1/6, 1/6]` and putting its shrinking copy there in place of the even strands closes every
string of `M` by the odd strand of its pair.

* `Kontsevich.Closing.insertFamily`: the family of link pictures.
* `Kontsevich.Closing.IsCarrier`: the conditions on the family of plat data.
* `Kontsevich.Closing.isMorseLikeOn_insertFamily`: it is a family of pictures of Morse links.
-/

open Set Filter

open scoped ContDiff Topology

noncomputable section

namespace Kontsevich

namespace Closing

open LinkInvariance Milnor Plat StrandChord.Plat StrandChord.ClosedPlat

variable {m : ℕ}

open Classical in
/-- The string picture `M` in a box of height `h`, squashed into the window `[-1/6, 1/6]`, scaled
by `δ` and put at the even places of the plat data of `F`, the string `i` at the pair `π i`. -/
def insertFamily (M : StringPicture m) (h : ℝ) (π : Equiv.Perm (Fin m)) (F : DatumFamily m)
    (δ : ℝ → ℝ) : LinkPictureFamily m where
  c := M.c + m
  up := insertUp M.up
  lo := Fin.addCases
    (fun x u => if M.IsTip x then windowLevel h (M.lo x) else -F.H (π (M.strand x)) u)
    fun i u => -F.H (π i) u
  hi := Fin.addCases
    (fun x u => if M.IsFirst x then F.H (π (M.strand x)) u else windowLevel h (M.hi x))
    fun i u => F.H (π i) u
  pos := Fin.addCases
    (fun x u t => if t ∈ Ioo (-1 / 6 : ℝ) (1 / 6) then δ u • M.pos x (squash h t)
      else (F.datum u).pos (even (π (M.strand x))) t)
    fun i u => (F.datum u).pos (odd (π i))
  comp := insertComp M.strand
  order := insertOrder M.strand

/-- The conditions on a family of plat data that carries a string picture with ends `p` within
the bound `B`, scaled by `δ`, at the pairs given by `π`, over the set `Λ` of times. -/
structure IsCarrier (F : DatumFamily m) (π : Equiv.Perm (Fin m)) (p : Fin m → ℂ) (B : ℝ)
    (δ : ℝ → ℝ) (Λ : Set ℝ) : Prop where
  /-- The data are plats. -/
  plat : ∀ u ∈ Λ, (F.datum u).IsPlat
  /-- The strands end at the places where they begin. -/
  perm : F.τ = 1
  /-- The configurations are smooth in the time. -/
  smooth_x : ∀ j, ContDiffOn ℝ ∞ (F.x j) Λ
  /-- The tip heights are smooth in the time. -/
  smooth_H : ∀ s, ContDiffOn ℝ ∞ (F.H s) Λ
  /-- The strands are jointly smooth. -/
  smooth_Z : ∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => F.Z j q.1 q.2) (Λ ×ˢ univ)
  /-- The scale is smooth. -/
  smooth_δ : ContDiffOn ℝ ∞ δ Λ
  /-- The scale is positive. -/
  δ_pos : ∀ u ∈ Λ, 0 < δ u
  /-- Around the window the even strands stand at the scaled ends. -/
  inner : ∀ u ∈ Λ, ∀ i, ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), F.Z (even (π i)) u t = δ u • p i
  /-- Around the window the odd strands stay outside the scaled strings. -/
  outer : ∀ u ∈ Λ, ∀ i, ∀ t ∈ Icc (-(1 / 4) : ℝ) (1 / 4), δ u * B < ‖F.Z (odd (π i)) u t‖

/-- Each pair is a component of a plat with the trivial permutation. -/
theorem isBase_one : IsBase (1 : Equiv.Perm (Fin (2 * m))) (id : Fin m → Fin m) id := by
  intro s i
  have hsp : Plat.slotPerm (1 : Equiv.Perm (Fin (2 * m))) = 1 := by
    have hrho : rho (1 : Equiv.Perm (Fin (2 * m))) = id := by
      funext j
      simp [rho, Equiv.Perm.one_def]
    unfold Plat.slotPerm
    split_ifs with hb
    · exact Equiv.ext fun j => congrFun hrho j
    · rfl
  simp [hsp, eq_comm]

/-- A small distance along the square root of a distance. -/
theorem exists_delta_of_eventually {P : ℝ → Prop} (hP : ∀ᶠ v in 𝓝[>] (0 : ℝ), P v) {C : ℝ}
    (hC : 0 < C) : ∃ δ, 0 < δ ∧ δ ≤ 1 ∧ δ ^ 2 < C ∧ ∀ v ∈ Ioo (0 : ℝ) δ, P v := by
  obtain ⟨ε, hε, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hP
  refine ⟨min ε (min 1 (C / 2)), lt_min hε (lt_min one_pos (half_pos hC)),
    (min_le_right _ _).trans (min_le_left _ _), ?_,
    fun v hv => hP ⟨hv.1, hv.2.trans_le (min_le_left _ _)⟩⟩
  have h1 : min ε (min 1 (C / 2)) ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
  have h2 : min ε (min 1 (C / 2)) ≤ C / 2 := (min_le_right _ _).trans (min_le_right _ _)
  have h3 : 0 < min ε (min 1 (C / 2)) := lt_min hε (lt_min one_pos (half_pos hC))
  nlinarith

variable {M : StringPicture m} {h : ℝ} {π : Equiv.Perm (Fin m)} {p : Fin m → ℂ} {B : ℝ}
  {F : DatumFamily m} {δ : ℝ → ℝ} {Λ : Set ℝ}

namespace IsCarrier

variable (hF : IsCarrier F π p B δ Λ)

include hF

/-- The tips are at heights at least `2`. -/
theorem two_le (u : ℝ) (hu : u ∈ Λ) (s : Fin m) : 2 ≤ F.H s u :=
  (hF.plat u hu).two_le_H s

/-- The strands are the edges of the data around the window. -/
theorem pos_eq_Z {u : ℝ} (hu : u ∈ Λ) (j : Fin (2 * m)) {t : ℝ}
    (ht : t ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) : (F.datum u).pos j t = F.Z j u t :=
  (F.datum u).pos_of_abs_le (hF.plat u hu) j (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩)

/-- The edges of the data are smooth. -/
theorem smooth_pos (j : Fin (2 * m)) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (F.datum q.1).pos j q.2)
      {q | q.1 ∈ Λ ∧ -F.H (slot j) q.1 < q.2 ∧ q.2 < F.H (slot j) q.1} := by
  rcases Λ.eq_empty_or_nonempty with rfl | hΛ
  · intro q hq
    exact hq.1.elim
  · have h1 := ((F.isMorseLikeOn hΛ hF.plat hF.smooth_x hF.smooth_H hF.smooth_Z
      (f := id) (g := id) (hF.perm ▸ isBase_one)).smooth j)
    refine h1.mono fun q hq => ⟨hq.1, hq.2.1, ?_⟩
    show q.2 < F.H (slot (F.τ j)) q.1
    rw [hF.perm]
    exact hq.2.2

end IsCarrier

variable (hM : M.IsMorseLike h p) (hh : 0 < h)

include hM in
/-- The lower end of an edge is a height of the box. -/
theorem lo_mem (x : Fin M.c) : M.lo x ∈ Icc 0 h :=
  ⟨(hM.lo_nonneg_and_hi_le x).1,
    (hM.lo_lt_hi x).le.trans (hM.lo_nonneg_and_hi_le x).2⟩

include hM in
/-- The upper end of an edge is a height of the box. -/
theorem hi_mem (x : Fin M.c) : M.hi x ∈ Icc 0 h :=
  ⟨(hM.lo_nonneg_and_hi_le x).1.trans (hM.lo_lt_hi x).le,
    (hM.lo_nonneg_and_hi_le x).2⟩

variable (hF : IsCarrier F π p B δ Λ)

include hM hF in
/-- Above the window only first edges and returning edges live, below only last edges. -/
theorem side_of_alive {u : ℝ} (hu : u ∈ Λ) {x : Fin M.c} {t : ℝ}
    (ha : ((insertFamily M h π F δ).pic u).Alive (Fin.castAdd m x) t) :
    -F.H (π (M.strand x)) u < t ∧ t < F.H (π (M.strand x)) u ∧
      (1 / 6 ≤ t → M.IsFirst x) ∧ (t ≤ -1 / 6 → ¬ M.IsTip x) := by
  have h1 : (insertFamily M h π F δ).lo (Fin.castAdd m x) u < t := ha.1
  have h2 : t < (insertFamily M h π F δ).hi (Fin.castAdd m x) u := ha.2
  simp only [insertFamily, Fin.addCases_left] at h1 h2
  have hH := hF.two_le u hu (π (M.strand x))
  refine ⟨?_, ?_, fun ht => ?_, fun ht => ?_⟩
  · split_ifs at h1
    · linarith [(windowLevel_mem (lo_mem hM x)).1]
    · exact h1
  · split_ifs at h2
    · exact h2
    · linarith [(windowLevel_mem (hi_mem hM x)).2]
  · by_contra hx
    rw [if_neg hx] at h2
    linarith [(windowLevel_mem (hi_mem hM x)).2]
  · intro hx
    rw [if_pos hx] at h1
    linarith [(windowLevel_mem (lo_mem hM x)).1]

include hM hh hF in
/-- In the window an edge of a string lives where the squashed height is alive. -/
theorem alive_insert_iff {u : ℝ} (hu : u ∈ Λ) (x : Fin M.c) {t : ℝ}
    (ht : t ∈ Ioo (-1 / 6 : ℝ) (1 / 6)) :
    ((insertFamily M h π F δ).pic u).Alive (Fin.castAdd m x) t ↔ M.Alive x (squash h t) := by
  have ht' := Ioo_subset_Icc_self ht
  have hH := hF.two_le u hu (π (M.strand x))
  show (insertFamily M h π F δ).lo (Fin.castAdd m x) u < t ∧
    t < (insertFamily M h π F δ).hi (Fin.castAdd m x) u ↔
      M.lo x < squash h t ∧ squash h t < M.hi x
  simp only [insertFamily, Fin.addCases_left]
  refine and_congr ?_ ?_
  · by_cases hx : M.IsTip x
    · rw [if_pos hx, windowLevel_lt_iff hh (lo_mem hM x) ht']
    · rw [if_neg hx, (hM.last x hx).2]
      exact iff_of_true (by linarith [ht.1]) (squash_mem hh ht).1
  · by_cases hx : M.IsFirst x
    · rw [if_pos hx, (hM.first x hx).2]
      exact iff_of_true (by linarith [ht.2]) (squash_mem hh ht).2
    · rw [if_neg hx, lt_windowLevel_iff hh (hi_mem hM x) ht']

include hM hh hF in
/-- An edge of a string keeps a positive length at all times. -/
theorem exists_gap :
    ∃ C, 0 < C ∧ ∀ u ∈ Λ, ∀ e : Fin (insertFamily M h π F δ).c,
      C ≤ (insertFamily M h π F δ).hi e u - (insertFamily M h π F δ).lo e u := by
  classical
  set g : Fin M.c → ℝ := fun x => if M.IsTip x ∧ ¬ M.IsFirst x
    then windowLevel h (M.hi x) - windowLevel h (M.lo x) else 1 with hg
  have hg0 : ∀ x, 0 < g x := by
    intro x
    simp only [hg]
    split_ifs with hx
    · exact sub_pos.2 ((windowLevel_lt_iff hh (lo_mem hM x) (windowLevel_mem (hi_mem hM x))).2 (by
        rw [squash_windowLevel (hi_mem hM x)]
        exact hM.lo_lt_hi x))
    · exact one_pos
  obtain ⟨C, hC, hC1⟩ : ∃ C, 0 < C ∧ C ≤ 1 ∧ ∀ x, C ≤ g x := by
    rcases Finset.eq_empty_or_nonempty (Finset.univ : Finset (Fin M.c)) with he | hne
    · exact ⟨1, one_pos, le_rfl, fun x => absurd (Finset.mem_univ x) (by simp [he])⟩
    · refine ⟨min 1 (Finset.univ.inf' hne g), lt_min one_pos ?_, min_le_left _ _, fun x =>
        (min_le_right _ _).trans (Finset.inf'_le g (Finset.mem_univ x))⟩
      exact (Finset.lt_inf'_iff hne).2 fun x _ => hg0 x
  refine ⟨C, hC, fun u hu (e : Fin (M.c + m)) => ?_⟩
  induction e using Fin.addCases with
  | left x =>
    have hH := hF.two_le u hu (π (M.strand x))
    have h1 := (windowLevel_mem (lo_mem hM x)).2
    have h2 := (windowLevel_mem (hi_mem hM x)).1
    have h3 := hC1.2 x
    simp only [insertFamily, Fin.addCases_left]
    simp only [hg] at h3
    by_cases hT : M.IsTip x <;> by_cases hS : M.IsFirst x <;> simp [hT, hS] at h3 ⊢ <;> linarith
  | right i =>
    simp only [insertFamily, Fin.addCases_right]
    linarith [hC1.1, hF.two_le u hu (π i)]

include hM hh hF in
/-- The positions of the edges of the family are smooth. -/
theorem smooth_insert (e : Fin (insertFamily M h π F δ).c) :
    ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => (insertFamily M h π F δ).pos e q.1 q.2)
      {q | q.1 ∈ Λ ∧ (insertFamily M h π F δ).lo e q.1 < q.2 ∧
        q.2 < (insertFamily M h π F δ).hi e q.1} := by
  induction e using Fin.addCases with
  | right i =>
    simp only [insertFamily, Fin.addCases_right]
    refine (hF.smooth_pos (odd (π i))).mono fun q hq => ?_
    simpa only [slot_odd, Set.mem_ofPred_eq] using hq
  | left x =>
    obtain ⟨g₀, g₁, d, hd, hg0, hg1⟩ := hM.ends
    set S : Set (ℝ × ℝ) := {q | q.1 ∈ Λ ∧ (insertFamily M h π F δ).lo (Fin.castAdd m x) q.1 < q.2 ∧
      q.2 < (insertFamily M h π F δ).hi (Fin.castAdd m x) q.1} with hS
    have hal : ∀ q ∈ S, ((insertFamily M h π F δ).pic q.1).Alive (Fin.castAdd m x) q.2 :=
      fun q hq => ⟨hq.2.1, hq.2.2⟩
    have hδ : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => δ q.1) S :=
      hF.smooth_δ.comp contDiff_fst.contDiffOn fun q hq => hq.1
    have hend : ∀ (g : ℝ → ℂ) (r : ℝ → ℝ), ContDiff ℝ ∞ g → ContDiff ℝ ∞ r →
        ContDiffOn ℝ ∞ (fun q : ℝ × ℝ => δ q.1 • g (r q.2)) S :=
      fun g r hg hr => hδ.smul (hg.comp (hr.comp contDiff_snd)).contDiffOn
    have hangle : ∀ T : ℝ → ℝ, ContDiff ℝ ∞ T →
        ContDiff ℝ ∞ fun t => Real.sqrt h * T (squashAngle t) :=
      fun T hT => contDiff_const.mul (hT.comp contDiff_squashAngle)
    refine contDiffOn_of_locally_contDiffOn fun q hq => ?_
    obtain ⟨hlt, hgt, hfirst, hlast⟩ := side_of_alive hM hF hq.1 (hal q hq)
    by_cases hw : q.2 ∈ Ioo (-1 / 6 : ℝ) (1 / 6)
    · refine ⟨univ ×ˢ Ioo (-1 / 6 : ℝ) (1 / 6), isOpen_univ.prod isOpen_Ioo, ⟨trivial, hw⟩, ?_⟩
      have hsm : ContDiffOn ℝ ∞ (fun r : ℝ × ℝ => δ r.1 • M.pos x (squash h r.2))
          (S ∩ univ ×ˢ Ioo (-1 / 6 : ℝ) (1 / 6)) :=
        (hδ.mono inter_subset_left).smul ((hM.smooth x).comp
          ((contDiff_squash h).comp contDiff_snd).contDiffOn fun r hr =>
            (alive_insert_iff hM hh hF hr.1.1 x hr.2.2).1 (hal r hr.1))
      refine hsm.congr fun r hr => ?_
      simp only [insertFamily, Fin.addCases_left]
      rw [if_pos hr.2.2]
    rcases le_or_gt (1 / 6 : ℝ) q.2 with htop | htop
    · have hx := hfirst htop
      rcases htop.lt_or_eq with htop | htop
      · refine ⟨univ ×ˢ Ioi (1 / 6 : ℝ), isOpen_univ.prod isOpen_Ioi, ⟨trivial, htop⟩, ?_⟩
        refine ((hF.smooth_pos (even (π (M.strand x)))).mono fun r hr => ?_).congr fun r hr => ?_
        · obtain ⟨h1, h2, -, -⟩ := side_of_alive hM hF hr.1.1 (hal r hr.1)
          exact ⟨hr.1.1, by rwa [slot_even], by rwa [slot_even]⟩
        · simp only [insertFamily, Fin.addCases_left]
          rw [if_neg fun hI => lt_asymm hI.2 (mem_Ioi.1 hr.2.2)]
      · obtain ⟨hg, hgp, -, hgd⟩ := hg0 x hx
        have hev : ∀ᶠ t in 𝓝 q.2, Real.sqrt h * Real.cos (squashAngle t) < d ∧
            t ∈ Ioo (-1 / 6 : ℝ) (1 / 4) := by
          refine ((hangle _ Real.contDiff_cos).continuous.tendsto q.2).eventually
            (Iio_mem_nhds ?_) |>.and (Ioo_mem_nhds (by linarith) (by linarith))
          rw [squashAngle_of_ge htop.le, Real.cos_pi_div_two, mul_zero]
          exact hd
        obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 hev
        refine ⟨univ ×ˢ U, isOpen_univ.prod hUo, ⟨trivial, hqU⟩,
          ((hend _ _ hg (hangle _ Real.contDiff_cos)).mono inter_subset_left).congr
            fun r hr => ?_⟩
        obtain ⟨hrd, hrI⟩ := hU r.2 hr.2.2
        simp only [insertFamily, Fin.addCases_left]
        by_cases hI : r.2 ∈ Ioo (-1 / 6 : ℝ) (1 / 6)
        · obtain ⟨ha0, ha1⟩ := squashAngle_mem_Ioo hI
          have hpos : 0 < Real.sqrt h * Real.cos (squashAngle r.2) := mul_pos (Real.sqrt_pos.2 hh)
            (Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], ha1⟩)
          rw [if_pos hI, ← hgd _ ⟨hpos, hrd⟩, (hM.first x hx).2, ← sub_squash_eq_sq hh.le,
            sub_sub_cancel]
        · have h16 : 1 / 6 ≤ r.2 := not_lt.1 fun h' => hI ⟨hrI.1, h'⟩
          rw [if_neg hI, squashAngle_of_ge h16, Real.cos_pi_div_two, mul_zero, hgp,
            hF.pos_eq_Z hr.1.1 _ ⟨by linarith, hrI.2.le⟩,
            hF.inner _ hr.1.1 _ _ ⟨by linarith, hrI.2.le⟩]
    · have hbot : q.2 ≤ -1 / 6 := not_lt.1 fun h' => hw ⟨h', htop⟩
      have hx := hlast hbot
      rcases hbot.lt_or_eq with hbot | hbot
      · refine ⟨univ ×ˢ Iio (-1 / 6 : ℝ), isOpen_univ.prod isOpen_Iio, ⟨trivial, hbot⟩, ?_⟩
        refine ((hF.smooth_pos (even (π (M.strand x)))).mono fun r hr => ?_).congr fun r hr => ?_
        · obtain ⟨h1, h2, -, -⟩ := side_of_alive hM hF hr.1.1 (hal r hr.1)
          exact ⟨hr.1.1, by rwa [slot_even], by rwa [slot_even]⟩
        · simp only [insertFamily, Fin.addCases_left]
          rw [if_neg fun hI => lt_asymm hI.1 (mem_Iio.1 hr.2.2)]
      · obtain ⟨hg, hgp, -, hgd⟩ := hg1 x hx
        have hev : ∀ᶠ t in 𝓝 q.2, Real.sqrt h * Real.sin (squashAngle t) < d ∧
            t ∈ Ioo (-1 / 4 : ℝ) (1 / 6) := by
          refine ((hangle _ Real.contDiff_sin).continuous.tendsto q.2).eventually
            (Iio_mem_nhds ?_) |>.and (Ioo_mem_nhds (by linarith) (by linarith))
          rw [squashAngle_of_le hbot.le, Real.sin_zero, mul_zero]
          exact hd
        obtain ⟨U, hU, hUo, hqU⟩ := eventually_nhds_iff.1 hev
        refine ⟨univ ×ˢ U, isOpen_univ.prod hUo, ⟨trivial, hqU⟩,
          ((hend _ _ hg (hangle _ Real.contDiff_sin)).mono inter_subset_left).congr
            fun r hr => ?_⟩
        obtain ⟨hrd, hrI⟩ := hU r.2 hr.2.2
        simp only [insertFamily, Fin.addCases_left]
        by_cases hI : r.2 ∈ Ioo (-1 / 6 : ℝ) (1 / 6)
        · obtain ⟨ha0, ha1⟩ := squashAngle_mem_Ioo hI
          have hpos : 0 < Real.sqrt h * Real.sin (squashAngle r.2) := mul_pos (Real.sqrt_pos.2 hh)
            (Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos]))
          rw [if_pos hI, ← hgd _ ⟨hpos, hrd⟩, (hM.last x hx).2, ← squash_eq_sq hh.le, zero_add]
        · have h16 : r.2 ≤ -1 / 6 := not_lt.1 fun h' => hI ⟨h', hrI.2⟩
          rw [if_neg hI, squashAngle_of_le h16, Real.sin_zero, mul_zero, hgp,
            hF.pos_eq_Z hr.1.1 _ ⟨by linarith [hrI.1], by linarith⟩,
            hF.inner _ hr.1.1 _ _ ⟨by linarith [hrI.1], by linarith⟩]

variable (hB : ∀ e t, M.Alive e t → ‖M.pos e t‖ ≤ B)

include hF in
/-- A point within the scaled bound is not on an odd strand around the window. -/
theorem smul_ne_return {u : ℝ} (hu : u ∈ Λ) {z : ℂ} (hz : ‖z‖ ≤ B) (i : Fin m) {t : ℝ}
    (ht : t ∈ Icc (-(1 / 4) : ℝ) (1 / 4)) : δ u • z ≠ (F.datum u).pos (odd (π i)) t := by
  intro heq
  refine (hF.outer u hu i t ht).not_ge ?_
  rw [← hF.pos_eq_Z hu _ ht, ← heq, norm_smul, Real.norm_eq_abs,
    abs_of_pos (hF.δ_pos u hu)]
  exact mul_le_mul_of_nonneg_left hz (hF.δ_pos u hu).le

/-- The place of an edge outside the window. -/
def outerPlace (M : StringPicture m) (π : Equiv.Perm (Fin m)) : Fin (M.c + m) → Fin (2 * m) :=
  Fin.addCases (fun x => even (π (M.strand x))) fun i => odd (π i)

include hM hF in
/-- Outside the window an edge is an edge of the data, at a place of its own. -/
theorem outer_of_alive {u : ℝ} (hu : u ∈ Λ) {e : Fin (M.c + m)} {t : ℝ}
    (ht : t ∉ Ioo (-1 / 6 : ℝ) (1 / 6)) (ha : ((insertFamily M h π F δ).pic u).Alive e t) :
    -F.H (slot (outerPlace M π e)) u < t ∧ t < F.H (slot (outerPlace M π e)) u ∧
      (insertFamily M h π F δ).pos e u t = (F.datum u).pos (outerPlace M π e) t ∧
      ∀ f : Fin (M.c + m), ((insertFamily M h π F δ).pic u).Alive f t →
        outerPlace M π f = outerPlace M π e → f = e := by
  refine and_assoc.1 ⟨?_, ?_⟩
  · induction e using Fin.addCases with
    | left x =>
      obtain ⟨h1, h2, -, -⟩ := side_of_alive hM hF hu ha
      simpa [outerPlace] using And.intro h1 h2
    | right i =>
      have h1 : (insertFamily M h π F δ).lo (Fin.natAdd M.c i) u < t := ha.1
      have h2 : t < (insertFamily M h π F δ).hi (Fin.natAdd M.c i) u := ha.2
      simp only [insertFamily, Fin.addCases_right] at h1 h2
      simpa [outerPlace] using And.intro h1 h2
  · induction e using Fin.addCases with
    | left x =>
      refine ⟨?_, fun f hf hfe => ?_⟩
      · simp only [insertFamily, outerPlace, Fin.addCases_left]
        rw [if_neg ht]
      induction f using Fin.addCases with
      | left y =>
        simp only [outerPlace, Fin.addCases_left, even_injective.eq_iff,
          π.injective.eq_iff] at hfe
        obtain ⟨-, -, hxf, hxl⟩ := side_of_alive hM hF hu ha
        obtain ⟨-, -, hyf, hyl⟩ := side_of_alive hM hF hu hf
        refine congrArg _ (by_contra fun hne => ?_)
        rcases le_or_gt (1 / 6 : ℝ) t with h' | h'
        · exact hM.strand_ne_of_isFirst (hyf h') (hxf h') hne hfe
        · have h'' : t ≤ -1 / 6 := not_lt.1 fun h'' => ht ⟨h'', h'⟩
          exact hM.strand_ne_of_not_isTip (hyl h'') (hxl h'') hne hfe
      | right j =>
        simp only [outerPlace, Fin.addCases_left, Fin.addCases_right] at hfe
        exact absurd hfe.symm (even_ne_odd _ _)
    | right i =>
      refine ⟨?_, fun f hf hfe => ?_⟩
      · simp only [insertFamily, outerPlace, Fin.addCases_right]
      induction f using Fin.addCases with
      | left y =>
        simp only [outerPlace, Fin.addCases_left, Fin.addCases_right] at hfe
        exact absurd hfe (even_ne_odd _ _)
      | right j =>
        simp only [outerPlace, Fin.addCases_right, odd_injective.eq_iff, π.injective.eq_iff] at hfe
        rw [hfe]

include hM hh hF hB in
/-- The edges of the family are at different positions on a common height. -/
theorem pos_ne_insert {u : ℝ} (hu : u ∈ Λ) {e f : Fin (M.c + m)} {t : ℝ} (hne : e ≠ f)
    (ha : ((insertFamily M h π F δ).pic u).Alive e t)
    (hb : ((insertFamily M h π F δ).pic u).Alive f t) :
    (insertFamily M h π F δ).pos e u t ≠ (insertFamily M h π F δ).pos f u t := by
  have hD := hF.plat u hu
  by_cases ht : t ∈ Ioo (-1 / 6 : ℝ) (1 / 6)
  · have ht' : t ∈ Icc (-(1 / 4) : ℝ) (1 / 4) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have hδ := hF.δ_pos u hu
    induction e using Fin.addCases with
    | left x =>
      have hx := (alive_insert_iff hM hh hF hu x ht).1 ha
      induction f using Fin.addCases with
      | left y =>
        simp only [insertFamily, Fin.addCases_left, if_pos ht]
        exact fun heq => hM.pos_ne x y _ (fun hc => hne (congrArg _ hc)) hx
          ((alive_insert_iff hM hh hF hu y ht).1 hb) (smul_right_injective ℂ hδ.ne' heq)
      | right j =>
        simp only [insertFamily, Fin.addCases_left, Fin.addCases_right, if_pos ht]
        exact smul_ne_return hF hu (hB x _ hx) j ht'
    | right i =>
      induction f using Fin.addCases with
      | left y =>
        simp only [insertFamily, Fin.addCases_left, Fin.addCases_right, if_pos ht]
        exact (smul_ne_return hF hu (hB y _ ((alive_insert_iff hM hh hF hu y ht).1 hb)) i ht').symm
      | right j =>
        simp only [insertFamily, Fin.addCases_right]
        rw [hF.pos_eq_Z hu _ ht', hF.pos_eq_Z hu _ ht']
        exact fun heq => hne (by rw [π.injective (odd_injective (hD.injective t heq))])
  · obtain ⟨h1, h2, hp, hu1⟩ := outer_of_alive hM hF hu ht ha
    obtain ⟨h1', h2', hp', -⟩ := outer_of_alive hM hF hu ht hb
    rw [hp, hp']
    refine hD.pos_ne (fun hc => hne (hu1 f hb hc.symm).symm) h1 ?_ h1' ?_
    · show t < F.H (slot (F.τ _)) u
      rwa [hF.perm]
    · show t < F.H (slot (F.τ _)) u
      rwa [hF.perm]

/-- The level of an inner critical point in the window. -/
abbrev innerLevel (M : StringPicture m) (h : ℝ) (x : Fin M.c) : ℝ :=
  windowLevel h (M.tipLevel x)

/-- The side of a critical point. -/
abbrev innerSide (M : StringPicture m) (x : Fin M.c) : ℝ :=
  if M.up x then -1 else 1

open Classical in
/-- The charts at the critical points of the family. -/
def insertChart (M : StringPicture m) (h : ℝ) (π : Equiv.Perm (Fin m)) (F : DatumFamily m)
    (δ : ℝ → ℝ) (f : Fin M.c → ℝ → ℂ) : Fin (M.c + m) → ℝ → ℝ → ℂ :=
  Fin.addCases
    (fun x u v => if M.IsTip x then
        δ u • f x (rootParam h (innerLevel M h x) (innerSide M x) v)
      else tipChart (fun j => F.x j u) (even (π (M.strand x))) v)
    fun i u v => tipChart (fun j => F.x j u) (odd (π i)) v

include hM in
/-- The level of an inner critical point of the family. -/
theorem tipLevel_insert_castAdd (u : ℝ) {x : Fin M.c} (hx : M.IsTip x) :
    ((insertFamily M h π F δ).pic u).tipLevel (Fin.castAdd m x) = innerLevel M h x := by
  show (if insertUp M.up (Fin.castAdd m x) then (insertFamily M h π F δ).hi (Fin.castAdd m x) u
    else (insertFamily M h π F δ).lo (Fin.castAdd m x) u) = _
  simp only [insertFamily, insertUp, Fin.addCases_left]
  cases hup : M.up x
  · rw [if_neg Bool.false_ne_true, if_pos hx, innerLevel, StringPicture.tipLevel_eq_lo M hup]
  · rw [if_pos rfl, if_neg (hM.not_isFirst_of_up hup), innerLevel,
      StringPicture.tipLevel_eq_hi M hup]

include hM in
/-- The level of a cup of the family. -/
theorem tipLevel_insert_last (u : ℝ) {x : Fin M.c} (hx : ¬ M.IsTip x) :
    ((insertFamily M h π F δ).pic u).tipLevel (Fin.castAdd m x) = -F.H (π (M.strand x)) u := by
  show (if insertUp M.up (Fin.castAdd m x) then (insertFamily M h π F δ).hi (Fin.castAdd m x) u
    else (insertFamily M h π F δ).lo (Fin.castAdd m x) u) = _
  simp only [insertFamily, insertUp, Fin.addCases_left, (hM.last x hx).1, if_neg hx,
    Bool.false_eq_true, if_false]

/-- The level of a cap of the family. -/
theorem tipLevel_insert_natAdd (u : ℝ) (i : Fin m) :
    ((insertFamily M h π F δ).pic u).tipLevel (Fin.natAdd M.c i) = F.H (π i) u := by
  show (if insertUp M.up (Fin.natAdd M.c i) then (insertFamily M h π F δ).hi (Fin.natAdd M.c i) u
    else (insertFamily M h π F δ).lo (Fin.natAdd M.c i) u) = _
  simp [insertFamily, insertUp]

/-- The height near a critical point of the family. -/
theorem tipHeight_insert (u : ℝ) (e : Fin (M.c + m)) (v : ℝ) :
    ((insertFamily M h π F δ).pic u).tipHeight e v =
      ((insertFamily M h π F δ).pic u).tipLevel e +
        (if insertUp M.up e then -1 else 1) * v ^ 2 := by
  show (if insertUp M.up e then _ - v ^ 2 else _ + v ^ 2) =
    (if insertUp M.up e then _ else _) + _
  split_ifs <;> ring

/-- The successor of an edge of a string. -/
theorem succ_insert_next {x : Fin M.c} (hx : M.IsTip x) :
    (insertFamily M h π F δ).succ (Fin.castAdd m x) = Fin.castAdd m (M.next x) := by
  show (insertOrder M.strand (insertComp M.strand (Fin.castAdd m x))).formPerm _ = _
  rw [insertComp, Fin.addCases_left]
  exact formPerm_insertOrder_next hx

include hM in
/-- The successor of the last edge of a string. -/
theorem succ_insert_last {x : Fin M.c} (hx : ¬ M.IsTip x) :
    (insertFamily M h π F δ).succ (Fin.castAdd m x) = Fin.natAdd M.c (M.strand x) := by
  show (insertOrder M.strand (insertComp M.strand (Fin.castAdd m x))).formPerm _ = _
  rw [insertComp, Fin.addCases_left]
  exact formPerm_insertOrder_last hM hx

include hM in
/-- The successor of a returning edge. -/
theorem succ_insert_natAdd (i : Fin m) :
    ∃ x, M.IsFirst x ∧ M.strand x = i ∧
      (insertFamily M h π F δ).succ (Fin.natAdd M.c i) = Fin.castAdd m x := by
  obtain ⟨x, hx, rfl⟩ := hM.exists_isFirst i
  refine ⟨x, hx, rfl, ?_⟩
  show (insertOrder M.strand (insertComp M.strand (Fin.natAdd M.c (M.strand x)))).formPerm _ = _
  rw [insertComp, Fin.addCases_right]
  exact formPerm_insertOrder_return hM hx

include hM hh hF in
/-- A critical point of the family is on no other edge at its level. -/
theorem chart_ne_insert {f : Fin M.c → ℝ → ℂ}
    (hf0 : ∀ x, M.IsTip x → ‖f x 0‖ ≤ B)
    (hf2 : ∀ x g, M.IsTip x → g ≠ x → g ≠ M.next x → M.Alive g (M.tipLevel x) →
      M.pos g (M.tipLevel x) ≠ f x 0)
    {u : ℝ} (hu : u ∈ Λ) {e g : Fin (M.c + m)} (hg : g ≠ e)
    (hg' : g ≠ (insertFamily M h π F δ).succ e)
    (ha : ((insertFamily M h π F δ).pic u).Alive g
      (((insertFamily M h π F δ).pic u).tipLevel e)) :
    (insertFamily M h π F δ).pos g u (((insertFamily M h π F δ).pic u).tipLevel e) ≠
      insertChart M h π F δ f e u 0 := by
  have hD := hF.plat u hu
  induction e using Fin.addCases with
  | left x =>
    by_cases hx : M.IsTip x
    · rw [tipLevel_insert_castAdd hM u hx] at ha ⊢
      have hy := hM.tipLevel_mem x hx
      have hw := windowLevel_mem_Ioo hy
      simp only [insertChart, Fin.addCases_left, if_pos hx, rootParam_zero]
      induction g using Fin.addCases with
      | left y =>
        rw [alive_insert_iff hM hh hF hu y hw, squash_windowLevel (Ioo_subset_Icc_self hy)] at ha
        simp only [insertFamily, Fin.addCases_left, if_pos hw,
          squash_windowLevel (Ioo_subset_Icc_self hy)]
        rw [succ_insert_next hx] at hg'
        exact fun heq => hf2 x y hx (fun hc => hg (congrArg _ hc))
          (fun hc => hg' (congrArg _ hc)) ha (smul_right_injective ℂ (hF.δ_pos u hu).ne' heq)
      | right j =>
        simp only [insertFamily, Fin.addCases_right]
        exact (smul_ne_return hF hu (hf0 x hx) j
          ⟨by linarith [hw.1], by linarith [hw.2]⟩).symm
    · rw [tipLevel_insert_last hM u hx] at ha ⊢
      have hH := hF.two_le u hu (π (M.strand x))
      have ht : -F.H (π (M.strand x)) u ∉ Ioo (-1 / 6 : ℝ) (1 / 6) :=
        fun hI => by linarith [hI.1]
      obtain ⟨h1, -, hp, -⟩ := outer_of_alive hM hF hu ht ha
      simp only [insertChart, Fin.addCases_left, if_neg hx, tipChart_zero]
      rw [hp, (F.datum u).pos_of_le hD _ (by linarith)]
      have hs : slot (outerPlace M π g) ≠ π (M.strand x) := by
        intro hs
        rw [succ_insert_last hM hx] at hg'
        induction g using Fin.addCases with
        | left y =>
          obtain ⟨-, -, -, hl⟩ := side_of_alive hM hF hu ha
          simp only [outerPlace, Fin.addCases_left, slot_even, π.injective.eq_iff] at hs
          exact hM.strand_ne_of_not_isTip (hl (by linarith)) hx (fun hc => hg (congrArg _ hc)) hs
        | right j =>
          simp only [outerPlace, Fin.addCases_right, slot_odd, π.injective.eq_iff] at hs
          exact hg' (by rw [hs])
      have h3 := hD.cap_ne (outerPlace M π g) (even (π (M.strand x))) (by rwa [slot_even])
        (F.H (π (M.strand x)) u) (by linarith) (show _ ≤ F.H _ u by linarith)
        (show _ ≤ F.H _ u by rw [slot_even])
      simp only [slot_even, DatumFamily.datum, sub_self] at h3
      simpa [DatumFamily.datum, sub_eq_neg_add] using h3
  | right i =>
    rw [tipLevel_insert_natAdd] at ha ⊢
    have hH := hF.two_le u hu (π i)
    have ht : F.H (π i) u ∉ Ioo (-1 / 6 : ℝ) (1 / 6) := fun hI => by linarith [hI.2]
    obtain ⟨-, h2, hp, -⟩ := outer_of_alive hM hF hu ht ha
    obtain ⟨x₀, hx₀, hxi, hsucc⟩ := succ_insert_natAdd (h := h) (π := π) (F := F) (δ := δ) hM i
    simp only [insertChart, Fin.addCases_right, tipChart_zero]
    rw [hp, (F.datum u).pos_of_ge hD _ (by linarith)]
    have hs : slot (outerPlace M π g) ≠ π i := by
      intro hs
      rw [hsucc] at hg'
      induction g using Fin.addCases with
      | left y =>
        obtain ⟨-, -, hf, -⟩ := side_of_alive hM hF hu ha
        simp only [outerPlace, Fin.addCases_left, slot_even, π.injective.eq_iff] at hs
        exact hM.strand_ne_of_isFirst (hf (by linarith)) hx₀ (fun hc => hg' (congrArg _ hc))
          (hs.trans hxi.symm)
      | right j =>
        simp only [outerPlace, Fin.addCases_right, slot_odd, π.injective.eq_iff] at hs
        exact hg (by rw [hs])
    have h3 := hD.cap_ne (outerPlace M π g) (odd (π i)) (by rwa [slot_odd])
      (F.H (π i) u) (by linarith) h2.le (show _ ≤ F.H _ u by rw [slot_odd])
    simp only [slot_odd, DatumFamily.datum, sub_self] at h3
    simpa [DatumFamily.datum, hF.perm] using h3

include hM hF in
/-- Different critical points of the family on one level are at different positions. -/
theorem chart_injective_insert {f : Fin M.c → ℝ → ℂ}
    (hf3 : ∀ x y, M.IsTip x → M.IsTip y → x ≠ y → M.tipLevel x = M.tipLevel y → f x 0 ≠ f y 0)
    {u : ℝ} (hu : u ∈ Λ) {e e' : Fin (M.c + m)} (hne : e ≠ e')
    (hl : ((insertFamily M h π F δ).pic u).tipLevel e =
      ((insertFamily M h π F δ).pic u).tipLevel e') :
    insertChart M h π F δ f e u 0 ≠ insertChart M h π F δ f e' u 0 := by
  have hD := hF.plat u hu
  have hwin : ∀ x, M.IsTip x → innerLevel M h x ∈ Ioo (-1 / 6 : ℝ) (1 / 6) := fun x hx =>
    windowLevel_mem_Ioo (hM.tipLevel_mem x hx)
  have h2 := hF.two_le u hu
  have hcap : ∀ a b : Fin (2 * m), slot a ≠ slot b → F.H (slot a) u = F.H (slot b) u →
      tipChart (fun j => F.x j u) a 0 ≠ tipChart (fun j => F.x j u) b 0 := by
    intro a b hab hH
    rw [tipChart_zero, tipChart_zero]
    have h3 := hD.cap_ne a b hab (F.H (slot a) u) (by linarith [h2 (slot a)]) le_rfl hH.le
    simp only [DatumFamily.datum, sub_self, hH] at h3
    exact h3
  induction e using Fin.addCases with
  | left x =>
    by_cases hx : M.IsTip x
    · rw [tipLevel_insert_castAdd hM u hx] at hl
      induction e' using Fin.addCases with
      | left y =>
        by_cases hy : M.IsTip y
        · rw [tipLevel_insert_castAdd hM u hy] at hl
          simp only [insertChart, Fin.addCases_left, if_pos hx, if_pos hy, rootParam_zero]
          have hl' := congrArg (squash h) hl
          rw [squash_windowLevel (Ioo_subset_Icc_self (hM.tipLevel_mem x hx)),
            squash_windowLevel (Ioo_subset_Icc_self (hM.tipLevel_mem y hy))] at hl'
          exact fun heq => hf3 x y hx hy (fun hc => hne (congrArg _ hc)) hl'
            (smul_right_injective ℂ (hF.δ_pos u hu).ne' heq)
        · rw [tipLevel_insert_last hM u hy] at hl
          linarith [(hwin x hx).1, h2 (π (M.strand y))]
      | right j =>
        rw [tipLevel_insert_natAdd] at hl
        linarith [(hwin x hx).2, h2 (π j)]
    · rw [tipLevel_insert_last hM u hx] at hl
      induction e' using Fin.addCases with
      | left y =>
        by_cases hy : M.IsTip y
        · rw [tipLevel_insert_castAdd hM u hy] at hl
          linarith [(hwin y hy).1, h2 (π (M.strand x))]
        · rw [tipLevel_insert_last hM u hy] at hl
          simp only [insertChart, Fin.addCases_left, if_neg hx, if_neg hy]
          refine hcap _ _ ?_ ?_ <;> simp only [slot_even]
          · exact fun hc => hM.strand_ne_of_not_isTip hx hy (fun hc' => hne (congrArg _ hc'))
              (π.injective hc)
          · linarith
      | right j =>
        rw [tipLevel_insert_natAdd] at hl
        linarith [h2 (π (M.strand x)), h2 (π j)]
  | right i =>
    rw [tipLevel_insert_natAdd] at hl
    induction e' using Fin.addCases with
    | left y =>
      by_cases hy : M.IsTip y
      · rw [tipLevel_insert_castAdd hM u hy] at hl
        linarith [(hwin y hy).2, h2 (π i)]
      · rw [tipLevel_insert_last hM u hy] at hl
        linarith [h2 (π (M.strand y)), h2 (π i)]
    | right j =>
      rw [tipLevel_insert_natAdd] at hl
      simp only [insertChart, Fin.addCases_right]
      refine hcap _ _ ?_ ?_ <;> simp only [slot_odd]
      · exact fun hc => hne (by rw [π.injective hc])
      · exact hl

include hM hh hF hB in
/-- **The closed string picture is a family of pictures of Morse links.** -/
theorem isMorseLikeOn_insertFamily : (insertFamily M h π F δ).IsMorseLikeOn Λ := by
  obtain ⟨f, d, hd, hf1, hf2, hf3⟩ := hM.tips
  obtain ⟨C, hC, hgap⟩ := exists_gap hM hh hF
  have hf0 : ∀ x, M.IsTip x → ‖f x 0‖ ≤ B := fun x hx =>
    norm_chart_le hM hB hd hx (hf1 x hx).1 (hf1 x hx).2.2.1 (hf1 x hx).2.2.2.1
      fun v hv => ((hf1 x hx).2.2.2.2 v hv).2
  have hev : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ x : Fin M.c, M.IsTip x →
      innerLevel M h x + innerSide M x * v ^ 2 ∈ Ioo (-1 / 6 : ℝ) (1 / 6) ∧
        rootParam h (innerLevel M h x) (innerSide M x) v < d := by
    refine eventually_all.2 fun x => eventually_imp_distrib_left.2 fun hx => ?_
    have hw := windowLevel_mem_Ioo (hM.tipLevel_mem x hx)
    have h1 : Continuous fun v : ℝ => innerLevel M h x + innerSide M x * v ^ 2 := by fun_prop
    have h2 := (contDiff_rootParam hh hw (innerSide M x)).continuous
    refine (((h1.tendsto 0).eventually (isOpen_Ioo.mem_nhds ?_)).and
      ((h2.tendsto 0).eventually (Iio_mem_nhds ?_))).filter_mono nhdsWithin_le_nhds
    · simpa [innerLevel] using hw
    · rwa [rootParam_zero]
  obtain ⟨d', hd', hd1, hdC, hd2⟩ := exists_delta_of_eventually hev hC
  refine
    { nodup_order := nodup_insertOrder _
      mem_order := fun e i => mem_insertOrder
      lo_lt_hi := fun u hu e => by linarith [hgap u hu e]
      up_succ := ?_
      hi_succ := ?_
      lo_succ := ?_
      smooth_lo := ?_
      smooth_hi := ?_
      smooth := smooth_insert hM hh hF
      pos_ne := fun u hu e f t hne ha hb => pos_ne_insert hM hh hF hB hu hne ha hb
      tips := ⟨insertChart M h π F δ f, d', hd', fun e => ⟨?_, fun u hu => ⟨?_, ?_, ?_⟩⟩,
        fun u hu e g h1 h2 ha => chart_ne_insert hM hh hF hf0 hf2 hu h1 h2 ha,
        fun u hu e e' h1 h2 => chart_injective_insert hM hF hf3 hu h1 h2⟩ }
  · intro (e : Fin (M.c + m))
    show insertUp M.up _ = !insertUp M.up e
    induction e using Fin.addCases with
    | left x =>
      by_cases hx : M.IsTip x
      · rw [succ_insert_next hx]
        simpa [insertUp] using hM.up_next x hx
      · rw [succ_insert_last hM hx]
        simp [insertUp, (hM.last x hx).1]
    | right i =>
      obtain ⟨x, hx, -, hs⟩ := succ_insert_natAdd (h := h) (π := π) (F := F) (δ := δ) hM i
      rw [hs]
      simp [insertUp, (hM.first x hx).1]
  · intro u hu (e : Fin (M.c + m)) he
    induction e using Fin.addCases with
    | left x =>
      have hup : M.up x = true := by simpa [insertFamily, insertUp] using he
      have hx := hM.isTip_of_up hup
      rw [succ_insert_next hx]
      simp [insertFamily, hM.not_isFirst_of_up hup, hM.hi_next x hx hup,
        (StringPicture.IsTip.not_isFirst_next hx)]
    | right i =>
      obtain ⟨x, hx, hxi, hs⟩ := succ_insert_natAdd (h := h) (π := π) (F := F) (δ := δ) hM i
      rw [hs]
      simp [insertFamily, hx, hxi]
  · intro u hu (e : Fin (M.c + m)) he
    induction e using Fin.addCases with
    | left x =>
      have hup : M.up x = false := by simpa [insertFamily, insertUp] using he
      by_cases hx : M.IsTip x
      · rw [succ_insert_next hx]
        have hn : M.IsTip (M.next x) := hM.isTip_of_up (by rw [hM.up_next x hx, hup]; rfl)
        simp [insertFamily, hx, hn, hM.lo_next x hx hup]
      · rw [succ_insert_last hM hx]
        simp [insertFamily, hx]
    | right i => simp [insertFamily, insertUp] at he
  · intro (e : Fin (M.c + m))
    induction e using Fin.addCases with
    | left x =>
      simp only [insertFamily, Fin.addCases_left]
      split_ifs
      · exact contDiffOn_const
      · exact (hF.smooth_H _).neg
    | right i =>
      simp only [insertFamily, Fin.addCases_right]
      exact (hF.smooth_H _).neg
  · intro (e : Fin (M.c + m))
    induction e using Fin.addCases with
    | left x =>
      simp only [insertFamily, Fin.addCases_left]
      split_ifs
      · exact hF.smooth_H _
      · exact contDiffOn_const
    | right i =>
      simp only [insertFamily, Fin.addCases_right]
      exact hF.smooth_H _
  · revert e
    intro (e : Fin (M.c + m))
    induction e using Fin.addCases with
    | left x =>
      simp only [insertChart, Fin.addCases_left]
      split_ifs with hx
      · exact (hF.smooth_δ.comp contDiff_fst.contDiffOn fun q hq => hq.1).smul
          ((hf1 x hx).1.comp ((contDiff_rootParam hh (windowLevel_mem_Ioo (hM.tipLevel_mem x hx))
            _).comp contDiff_snd)).contDiffOn
      · exact contDiffOn_tipChart hF.smooth_x _
    | right i =>
      simp only [insertChart, Fin.addCases_right]
      exact contDiffOn_tipChart hF.smooth_x _
  · have hne : ∀ q : Fin (2 * m), deriv (tipChart (fun j => F.x j u) q) 0 ≠ 0 := fun q => by
      rw [deriv_tipChart_zero]
      exact div_ne_zero (sub_ne_zero.2 ((hF.plat u hu).injective_x.ne (partner_ne q))) two_ne_zero
    induction e using Fin.addCases with
    | left x =>
      by_cases hx : M.IsTip x
      · have hw := windowLevel_mem_Ioo (hM.tipLevel_mem x hx)
        have h1 : HasDerivAt (f x) (deriv (f x) 0)
            (rootParam h (innerLevel M h x) (innerSide M x) 0) := by
          rw [rootParam_zero]
          exact ((hf1 x hx).1.differentiable (by simp) 0).hasDerivAt
        have h2 := (h1.scomp (0 : ℝ) (hasDerivAt_rootParam hh hw (innerSide M x))).const_smul (δ u)
        have h3 : HasDerivAt (insertChart M h π F δ f (Fin.castAdd m x) u)
            (δ u • Real.sqrt (deriv (squash h) (innerLevel M h x)) • deriv (f x) 0) 0 := by
          refine h2.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
          simp [insertChart, hx]
        rw [h3.deriv]
        exact smul_ne_zero (hF.δ_pos u hu).ne' (smul_ne_zero
          (Real.sqrt_ne_zero'.2 (deriv_squash_pos hh hw)) (hf1 x hx).2.1)
      · have : insertChart M h π F δ f (Fin.castAdd m x) u =
            tipChart (fun j => F.x j u) (even (π (M.strand x))) := by
          funext v
          simp [insertChart, hx]
        rw [this]
        exact hne _
    | right i =>
      have : insertChart M h π F δ f (Fin.natAdd M.c i) u =
          tipChart (fun j => F.x j u) (odd (π i)) := by
        funext v
        simp [insertChart]
      rw [this]
      exact hne _
  · linarith [hgap u hu e]
  · revert e
    intro (e : Fin (M.c + m)) v hv
    have hD := hF.plat u hu
    have hv2 : v ^ 2 ≤ 1 := by nlinarith [hv.1, hv.2]
    rw [show ((insertFamily M h π F δ).pic u).tipHeight e v = _ from tipHeight_insert u e v]
    induction e using Fin.addCases with
    | left x =>
      simp only [insertUp, Fin.addCases_left]
      by_cases hx : M.IsTip x
      · rw [tipLevel_insert_castAdd hM u hx, succ_insert_next hx]
        have hy := hM.tipLevel_mem x hx
        have hw := windowLevel_mem_Ioo hy
        obtain ⟨hI, hr⟩ := hd2 v hv x hx
        have hr0 := rootParam_pos hh hw (innerSide M x) hv.1
        have hkey : squash h (innerLevel M h x + innerSide M x * v ^ 2) =
            M.tipHeight x (rootParam h (innerLevel M h x) (innerSide M x) v) := by
          rw [M.tipHeight_eq, sq_rootParam hh hw, squash_windowLevel (Ioo_subset_Icc_self hy),
            add_sub_cancel]
        obtain ⟨h1, h2⟩ := (hf1 x hx).2.2.2.2 _ ⟨hr0, hr⟩
        simp only [insertFamily, insertChart, Fin.addCases_left, if_pos hx, if_pos hI,
          rootParam_neg, hkey, h1, h2, and_self]
      · rw [tipLevel_insert_last hM u hx, succ_insert_last hM hx]
        have hH := hF.two_le u hu (π (M.strand x))
        simp only [(hM.last x hx).1, Bool.false_eq_true, if_false, one_mul]
        have hI : -F.H (π (M.strand x)) u + v ^ 2 ∉ Ioo (-1 / 6 : ℝ) (1 / 6) :=
          fun hI => by linarith [hI.1]
        have h3 : -F.H (π (M.strand x)) u + v ^ 2 + F.H (π (M.strand x)) u = v ^ 2 := by ring
        simp only [insertFamily, insertChart, Fin.addCases_left, Fin.addCases_right, if_neg hx,
          if_neg hI]
        rw [(F.datum u).pos_of_le hD _ (by linarith), (F.datum u).pos_of_le hD _ (by linarith)]
        simp only [DatumFamily.datum, slot_even, slot_odd, h3]
        exact ⟨legPos_sq _ _ hv.1.le,
          by rw [← partner_even (π (M.strand x)), legPos_partner_sq _ _ hv.1.le]⟩
    | right i =>
      simp only [insertUp, Fin.addCases_right, if_true]
      rw [tipLevel_insert_natAdd]
      obtain ⟨x, hx, hxi, hs⟩ := succ_insert_natAdd (h := h) (π := π) (F := F) (δ := δ) hM i
      rw [hs, neg_one_mul, ← sub_eq_add_neg]
      have hH := hF.two_le u hu (π i)
      have hI : F.H (π i) u - v ^ 2 ∉ Ioo (-1 / 6 : ℝ) (1 / 6) := fun hI => by linarith [hI.2]
      simp only [insertFamily, insertChart, Fin.addCases_left, Fin.addCases_right, if_neg hI]
      rw [(F.datum u).pos_of_ge hD _ (by linarith), (F.datum u).pos_of_ge hD _ (by linarith)]
      simp only [DatumFamily.datum, hF.perm, Equiv.Perm.coe_one, id_eq, slot_odd, slot_even,
        hxi, sub_sub_cancel]
      exact ⟨legPos_sq _ _ hv.1.le,
        by rw [← partner_odd (π i), legPos_partner_sq _ _ hv.1.le]⟩

end Closing

end Kontsevich

end
