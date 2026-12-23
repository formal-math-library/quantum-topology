/-
Stacking framed tangles is associative.
-/
import Canon.Lemmas.FurtherTheorems.NormalTangle.Curves.Ends

/-!
# Stacks of three framed tangles

## Main statements

* `FurtherTheorems.FramedCurves.exists_eqOn`: framed tangles that are the same vertical lines between
  two heights can be glued there.
* `FurtherTheorems.FramedCurves.exists_isStack_isStack`,
  `FurtherTheorems.FramedCurves.exists_isStack_isUpright`: up to isotopy, stacking is associative, and
  vertical lines are neutral.
-/

open Set

noncomputable section

namespace FurtherTheorems

namespace NormalFraming.EqOn

variable {k : ℕ} {M N L : Set (EuclideanSpace ℝ (Fin (k + 2)))} {F : NormalFraming (k + 1) M}
  {G : NormalFraming (k + 1) N} {H : NormalFraming (k + 1) L}
  {s t : Set (EuclideanSpace ℝ (Fin (k + 2)))}

theorem mono (h : F.EqOn G s) (hts : t ⊆ s) : F.EqOn G t := fun x hx => h x (hts hx)

theorem symm (h : F.EqOn G s) : G.EqOn F s := fun x hx =>
  ⟨(h x hx).1.symm, fun h1 h2 => ((h x hx).2 h2 h1).symm⟩

theorem trans (h : F.EqOn G s) (h' : G.EqOn H s) : F.EqOn H s := fun x hx =>
  ⟨(h x hx).1.trans (h' x hx).1, fun h1 h2 =>
    ((h x hx).2 h1 ((h x hx).1.1 h1)).trans ((h' x hx).2 _ h2)⟩

end NormalFraming.EqOn

namespace FramedCurves

variable {k : ℕ} {a b c d w : List Bool} {p : Fin w.length → ℝ}

/-- Tangles that agree with vertical lines are vertical there. -/
theorem Runs.of_eqOn {L : FramedCurves k a b} {M : FramedCurves k c d} {s : Set ℝ}
    {t : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hM : Runs M.carrier M.frameAt s w p)
    (h : L.framing.EqOn M.framing t) (hs : ∀ x, x height ∈ s → x ∈ t) :
    Runs L.carrier L.frameAt s w p := hM.congr fun x hx => by
  obtain ⟨h1, h2⟩ := h x (hs x hx)
  exact ⟨h1, fun hx => by rw [L.frameAt_eq (h1.2 hx), M.frameAt_eq hx, h2]⟩

/-- The same vertical lines agree. -/
theorem Runs.eqOn {L : FramedCurves k a b} {M : FramedCurves k c d} {s : Set ℝ}
    (hL : Runs L.carrier L.frameAt s w p) (hM : Runs M.carrier M.frameAt s w p) :
    L.framing.EqOn M.framing {x | x height ∈ s} := fun x hx => by
  obtain ⟨h1, h2⟩ := hL.agree hM hx
  exact ⟨h1, fun h h' => by rw [← L.frameAt_eq h, ← M.frameAt_eq h', h2 h]⟩

/-- Framed tangles that are the same vertical lines near a height can be glued there. -/
theorem exists_eqOn (M : FramedCurves k a b) (N : FramedCurves k c d) {s : Set ℝ} (hs : IsOpen s)
    {r : ℝ} (hr : r ∈ s) (hr01 : r ∈ Ioo (0 : ℝ) 1) (hM : Runs M.carrier M.frameAt s w p)
    (hN : Runs N.carrier N.frameAt s w p) : ∃ L : FramedCurves k a d,
      L.framing.EqOn M.framing {x | x height ≤ r} ∧
        L.framing.EqOn N.framing {x | r ≤ x height} := by
  let g : EuclideanSpace ℝ (Fin (k + 2)) × ℝ → ℝ := fun y => y.1 height - r
  have hg : Continuous g := by fun_prop
  have hAB : AgreeNear g M.still N.still (fun y => M.frameAt y.1) fun y => N.frameAt y.1 :=
    fun y hy => ⟨{z | z.1 height ∈ s}, hs.preimage (by fun_prop), by
      rw [Set.mem_ofPred_eq, sub_eq_zero.1 hy]
      exact hr, fun z hz => hM.agree hN hz⟩
  have hlo := fun (x : EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ) (hx : x height ≤ r) =>
    hAB.of_nonpos (y := (x, u)) (sub_nonpos.2 hx)
  have hup := fun (x : EuclideanSpace ℝ (Fin (k + 2))) (u : ℝ) (hx : r ≤ x height) =>
    hAB.of_nonneg (y := (x, u)) (sub_nonneg.2 hx)
  have hL := M.isFamily_still.glue N.isFamily_still hg hAB
    (fun u => (M.isFamily_still.bottom u).congr fun x hx =>
      ⟨(hlo x u (le_trans hx hr01.1.le)).1, fun _ => (hlo x u (le_trans hx hr01.1.le)).2⟩)
    fun u => (N.isFamily_still.top u).congr fun x hx => hup x u (hr01.2.le.trans hx)
  exact ⟨hL.curves 0,
    fun x hx => ⟨(hlo x 0 hx).1, fun _ h => (hlo x 0 hx).2.trans (M.frameAt_eq h)⟩,
    fun x hx => ⟨(hup x 0 hx).1, fun _ h => ((hup x 0 hx).2 h).trans (N.frameAt_eq h)⟩⟩

/-- A tangle can be pressed down. -/
theorem exists_lower (M : FramedCurves k a b) {t : ℝ} (h : Runs M.carrier M.frameAt (Ici t) w p) :
    ∃ M' : FramedCurves k a b, M.IsIsotopic M' ∧ Runs M'.carrier M'.frameAt (Ici (t / 3)) w p := by
  have hT := isFamily_lower M.isFamily_still
  refine ⟨hT.curves 0, isIsotopic_raise contDiff_lower (fun t ht => by simp only [lower]; linarith)
    (fun t ht => by simp only [lower]; linarith) (fun t _ => by simp [fderiv_lower]) hT fun x =>
      ⟨Iff.rfl, fun _ => rfl⟩, ?_⟩
  refine Runs.congr (h.raise (ψ := lower) (u := 0) (s' := Ici (t / 3)) fun t' ht => ?_) fun x _ =>
    ⟨Iff.rfl, fun hx => hT.curves_frameAt hx⟩
  simp only [lower, mem_Ici] at ht ⊢
  linarith

/-- A tangle can be pressed up. -/
theorem exists_upper (M : FramedCurves k a b) {t : ℝ} (h : Runs M.carrier M.frameAt (Iic t) w p) :
    ∃ M' : FramedCurves k a b, M.IsIsotopic M' ∧
      Runs M'.carrier M'.frameAt (Iic ((t + 2) / 3)) w p := by
  have hT := isFamily_upper M.isFamily_still
  refine ⟨hT.curves 0, isIsotopic_raise contDiff_upper (fun t ht => by simp only [upper]; linarith)
    (fun t ht => by simp only [upper]; linarith) (fun t _ => by simp [fderiv_upper]) hT fun x =>
      ⟨Iff.rfl, fun _ => rfl⟩, ?_⟩
  refine Runs.congr (h.raise (ψ := upper) (u := 0) (s' := Iic ((t + 2) / 3)) fun t' ht => ?_)
    fun x _ => ⟨Iff.rfl, fun hx => hT.curves_frameAt hx⟩
  simp only [upper, mem_Iic] at ht ⊢
  linarith

/-- Three tangles can be stacked in two ways with the same result, up to isotopy. -/
theorem exists_isStack_isStack (M : FramedCurves k a b) (N : FramedCurves k b c)
    (P : FramedCurves k c d) : ∃ (M' : FramedCurves k a b) (N' : FramedCurves k b c)
      (P' : FramedCurves k c d) (L : FramedCurves k a c) (L' : FramedCurves k b d)
      (X : FramedCurves k a d), M.IsIsotopic M' ∧ N.IsIsotopic N' ∧ P.IsIsotopic P' ∧
        L.IsStack M' N' ∧ L'.IsStack N' P' ∧ X.IsStack L P' ∧ X.IsStack M' L' := by
  obtain ⟨p, hp, hM⟩ := (M.isFamily_still.top 0).exists_runs
  obtain ⟨q, hq, hP⟩ := (P.isFamily_still.bottom 0).exists_runs
  obtain ⟨N', hN', hN₀, hN₁⟩ := N.exists_runs_ends hp (hM.mem_Ioo M.isFamily_still self_mem_Ici) hq
    (hP.mem_Ioo P.isFamily_still self_mem_Iic)
  obtain ⟨M₁, hM₁, h₁⟩ := M.exists_lower hM
  obtain ⟨M', hM', hM₀⟩ := M₁.exists_lower h₁
  obtain ⟨P₁, hP₁, h₂⟩ := P.exists_upper hP
  obtain ⟨P', hP', hP₀⟩ := P₁.exists_upper h₂
  norm_num at hM₀ hP₀
  obtain ⟨L, hLM, hLN⟩ := exists_eqOn M' N' (s := Ioo (1 / 9) (1 / 4)) isOpen_Ioo (r := 1 / 6)
    (by norm_num) (by norm_num) (hM₀.mono fun t ht => ht.1.le) (hN₀.mono fun t ht => ht.2.le)
  obtain ⟨L', hLN', hLP'⟩ := exists_eqOn N' P' (s := Ioo (3 / 4) (8 / 9)) isOpen_Ioo (r := 5 / 6)
    (by norm_num) (by norm_num) (hN₁.mono fun t ht => ht.1.le) (hP₀.mono fun t ht => ht.2.le)
  have hL : Runs L.carrier L.frameAt (Ici (3 / 4)) c q :=
    hN₁.of_eqOn hLN fun x hx => le_trans (show (1 / 6 : ℝ) ≤ 3 / 4 by norm_num) hx
  have hL' : Runs L'.carrier L'.frameAt (Iic (1 / 4)) b p :=
    hN₀.of_eqOn hLN' fun x hx => le_trans hx (show (1 / 4 : ℝ) ≤ 5 / 6 by norm_num)
  obtain ⟨X, hXL, hXP⟩ := exists_eqOn L P' (s := Ioo (3 / 4) (8 / 9)) isOpen_Ioo (r := 5 / 6)
    (by norm_num) (by norm_num) (hL.mono fun t ht => ht.1.le) (hP₀.mono fun t ht => ht.2.le)
  have hM₂ : M'.framing.IsUpright (Ici (1 / 6)) :=
    ((hM₀.mono (Ici_subset_Ici.2 (by norm_num))).isStandard hp).isUpright fun _ => M'.frameAt_eq
  have hP₂ : P'.framing.IsUpright (Iic (5 / 6)) :=
    ((hP₀.mono (Iic_subset_Iic.2 (by norm_num))).isStandard hq).isUpright fun _ => P'.frameAt_eq
  refine ⟨M', N', P', L, L', X, hM₁.trans hM', hN', hP₁.trans hP',
    ⟨1 / 6, by norm_num, hM₂, ?_, hLM, hLN⟩, ⟨5 / 6, by norm_num, ?_, hP₂, hLN', hLP'⟩,
    ⟨5 / 6, by norm_num, ?_, hP₂, hXL, hXP⟩, ⟨1 / 6, by norm_num, hM₂, ?_, ?_, ?_⟩⟩
  · exact ((hN₀.mono (Iic_subset_Iic.2 (by norm_num))).isStandard hp).isUpright fun _ =>
      N'.frameAt_eq
  · exact ((hN₁.mono (Ici_subset_Ici.2 (by norm_num))).isStandard hq).isUpright fun _ =>
      N'.frameAt_eq
  · exact ((hL.mono (Ici_subset_Ici.2 (by norm_num))).isStandard hq).isUpright fun _ => L.frameAt_eq
  · exact ((hL'.mono (Iic_subset_Iic.2 (by norm_num))).isStandard hp).isUpright fun _ =>
      L'.frameAt_eq
  · exact (hXL.mono fun x hx => le_trans hx (show (1 / 6 : ℝ) ≤ 5 / 6 by norm_num)).trans hLM
  · intro x hx
    rcases le_total (x height) (5 / 6) with h | h
    · exact (((hXL.mono (t := {x}) (by simpa using h)).trans (hLN.mono (by simpa using hx))).trans
        (hLN'.symm.mono (by simpa using h))) x rfl
    · exact ((hXP.mono (t := {x}) (by simpa using h)).trans
        (hLP'.symm.mono (by simpa using h))) x rfl

/-- Up to isotopy, stacking with vertical lines changes nothing. -/
theorem exists_isStack_isUpright (M : FramedCurves k a b) : ∃ (M' : FramedCurves k a b)
    (U : FramedCurves k a a) (V : FramedCurves k b b), M.IsIsotopic M' ∧ U.framing.IsUpright univ ∧
      V.framing.IsUpright univ ∧ M'.IsStack U M' ∧ M'.IsStack M' V := by
  obtain ⟨p, hp, hM⟩ := (M.isFamily_still.bottom 0).exists_runs
  obtain ⟨q, hq, hN⟩ := (M.isFamily_still.top 0).exists_runs
  have hp01 := hM.mem_Ioo M.isFamily_still self_mem_Iic
  have hq01 := hN.mem_Ioo M.isFamily_still self_mem_Ici
  obtain ⟨M', hM', h₀, h₁⟩ := M.exists_runs_ends hp hp01 hq hq01
  obtain ⟨U, hU⟩ := exists_runs_univ (k := k) hp hp01
  obtain ⟨V, hV⟩ := exists_runs_univ (k := k) hq hq01
  have hU' := (hU.isStandard hp).isUpright fun _ => U.frameAt_eq
  have hV' := (hV.isStandard hq).isUpright fun _ => V.frameAt_eq
  exact ⟨M', U, V, hM', hU', hV',
    ⟨1 / 4, by norm_num, fun x _ t _ => hU' x trivial t trivial,
      (h₀.isStandard hp).isUpright fun _ => M'.frameAt_eq, h₀.eqOn (hU.mono (subset_univ _)),
      fun _ _ => ⟨Iff.rfl, fun _ _ => rfl⟩⟩,
    ⟨3 / 4, by norm_num, (h₁.isStandard hq).isUpright fun _ => M'.frameAt_eq,
      fun x _ t _ => hV' x trivial t trivial, fun _ _ => ⟨Iff.rfl, fun _ _ => rfl⟩,
      h₁.eqOn (hV.mono (subset_univ _))⟩⟩

end FramedCurves

end FurtherTheorems
