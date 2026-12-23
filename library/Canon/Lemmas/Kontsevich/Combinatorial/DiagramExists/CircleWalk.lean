/-
The walks of the closed curves of a tangle through the cuts of its diagram.
-/
import Canon.Lemmas.Diagram.SlicedOrbit
import Canon.Lemmas.Kontsevich.Combinatorial.DiagramExists.DrawnWrithe
import Canon.Lemmas.Kontsevich.Combinatorial.LevelRows

/-!
# The walk of a closed curve

Let regular levels cut a closed tangle into windows, each with one node or none.  A closed curve
followed once round meets the cuts at finitely many parameters, and between two consecutive ones
it passes one window, from an entrance of the row of pieces of the window to the end to which the
row leads.  The points of the cuts met by a curve, in their order, are therefore the orbit of one
entrance, and every point of a cut is met by exactly one curve, once.

* `Kontsevich.CutWalk.IsCutBy`: regular levels cutting a tangle into windows of given rows.
* `Kontsevich.CutWalk.IsCutBy.exists_walk`: the walks of the closed curves.
-/

open Set Filter Topology Autonomous.WordCat TangleB
open Diagram (Elementary simpleThrough simpleEnds)
open Diagram.Sliced (orbit next cross exit isOuter along numEnds layer)

namespace Kontsevich.CutWalk

variable {k : ℕ}

/-- The levels `z j` cut the closed tangle `T` into windows whose rows of pieces are `rows`, with
the directions `dirs` of the strands along the cuts. -/
structure IsCutBy (T : TangleB 0 k) (z : ℕ → ℝ) (rows : List (List Elementary))
    (dirs : List (List Bool)) : Prop where
  /-- The cuts descend. -/
  lt : ∀ j < rows.length, z (j + 1) < z j
  /-- The tangle lies between the outer cuts. -/
  out : ∀ p ∈ T.carrier, z rows.length < p.2.2 ∧ p.2.2 < z 0
  /-- The cuts carry the directions. -/
  word : ∀ j < rows.length, T.IsLevelWord 0 T.width (z j) ((dirs.getD j []).map not)
  /-- A cut has as many points as the row below it has ends at the top. -/
  length_dirs : ∀ j < rows.length, (dirs.getD j []).length = simpleEnds (layer rows j) true
  /-- A window has no node and vertical strands, or one node and the row of its slab. -/
  window : ∀ j < rows.length,
    ((∀ y ∈ Icc (z (j + 1)) (z j), ∃ l, T.IsLevelWord 0 T.width y l) ∧
      layer rows j = List.replicate (dirs.getD j []).length .id) ∨
    ∃ ζ s, z (j + 1) < ζ ∧ ζ < z j ∧ T.IsLayerAt 0 T.width ζ s ∧
      (∀ y ∈ Icc (z (j + 1)) (z j), y ≠ ζ → ∃ l, T.IsLevelWord 0 T.width y l) ∧
      layer rows j = slabRow s

/-- The points of a closed curve are points of the tangle. -/
theorem circle_mem_carrier (T : TangleB 0 k) (κ : Fin k) (τ : ℝ) :
    T.circle κ τ ∈ T.carrier := by
  rw [carrier_eq_image_jets]
  exact ⟨_, Or.inr ⟨κ, τ, rfl⟩, rfl⟩

namespace IsCutBy

variable {T : TangleB 0 k} {z : ℕ → ℝ} {rows : List (List Elementary)} {dirs : List (List Bool)}
  (hC : IsCutBy T z rows dirs) {κ : Fin k}

include hC

/-- The levels of the cuts decrease with their index. -/
theorem anti {a b : ℕ} (hab : a < b) (hb : b ≤ rows.length) : z b < z a := by
  induction hab with
  | refl => exact hC.lt a (by omega)
  | step h ih => exact (hC.lt _ (by omega)).trans (ih (by omega))

/-- A closed curve lies strictly between the last cut and the first. -/
theorem height_mem (κ : Fin k) (τ : ℝ) :
    z rows.length < circleHeight T κ τ ∧ circleHeight T κ τ < z 0 :=
  hC.out _ (circle_mem_carrier T κ τ)

/-- Different cuts have different levels. -/
theorem eq_of_z_eq {a b : ℕ} (ha : a ≤ rows.length) (hb : b ≤ rows.length) (h : z a = z b) :
    a = b := by
  rcases lt_trichotomy a b with hlt | e | hlt
  · exact absurd h (hC.anti hlt hb).ne'
  · exact e
  · exact absurd h (hC.anti hlt ha).ne

/-- The window of a height between the outer cuts. -/
theorem exists_window (κ : Fin k) (τ : ℝ) :
    ∃ j < rows.length, z (j + 1) ≤ circleHeight T κ τ ∧ circleHeight T κ τ < z j := by
  by_contra hno
  push Not at hno
  have hall : ∀ j ≤ rows.length, circleHeight T κ τ < z j := by
    intro j hj
    induction j with
    | zero => exact (hC.height_mem κ τ).2
    | succ j ih =>
      by_contra hle
      exact (ih (by omega)).not_ge (hno j (by omega) (not_lt.1 hle))
  exact (hC.height_mem κ τ).1.not_gt (hall _ le_rfl)

/-- A passage of a window follows the row of the window. -/
theorem simpleThrough_passage {j : ℕ} (hj : j < rows.length) {t t' : ℝ}
    (hp : IsPassage T (z (j + 1)) (z j) κ t t') :
    simpleThrough (layer rows j)
        (decide (circleHeight T κ t = z j), circlePlace T κ t) =
      (decide (circleHeight T κ t' = z j), circlePlace T κ t') := by
  rcases hC.window j hj with ⟨hreg, hrow⟩ | ⟨ζ, s, hlo, hhi, hlay, hreg, hrow⟩
  · obtain ⟨hne, hpl⟩ := hp.of_regular (hC.lt j hj).le hreg
    have hltj := hC.lt j hj
    have hlt : ∀ τ, circleHeight T κ τ = z j →
        circlePlace T κ τ < (dirs.getD j []).length := fun τ hτ => by
      obtain ⟨-, L, R, he, hL⟩ := eventually_circlePlace (κ := κ) (τ := τ) (hτ ▸ hC.word j hj)
      have := congrArg List.length he
      simp at this
      simp
      omega
    have hplt : circlePlace T κ t < (dirs.getD j []).length := by
      rcases hp.left with e | e
      · rw [hpl]
        exact hlt _ (hp.right.resolve_left fun e' => hne (e.trans e'.symm))
      · exact hlt _ e
    rw [hrow, ← List.append_nil (List.replicate _ _),
      Diagram.simpleThrough_replicate_left _ [] _ _ hplt, hpl]
    rcases hp.left with e | e <;> rcases hp.right with e' | e'
    · exact absurd (e.trans e'.symm) hne
    all_goals simp [e, e', hltj.ne, ne_of_gt hltj] at hne ⊢
  · rw [hrow]
    exact hp.simpleThrough_slabRow hlo hhi hlay hreg

/-- A regular point of a cut. -/
theorem vert_ne_zero {j : ℕ} (hj : j ≤ rows.length) {τ : ℝ} (hτ : circleHeight T κ τ = z j) :
    j < rows.length ∧ 0 < j ∧ (deriv (T.circle κ) τ).2.2 ≠ 0 := by
  have h0 : 0 < j := Nat.pos_of_ne_zero fun e => ((hC.height_mem κ τ).2.ne (e ▸ hτ))
  have hn : j < rows.length :=
    lt_of_le_of_ne hj fun e => (hC.height_mem κ τ).1.ne' (e ▸ hτ)
  exact ⟨hn, h0, vert_ne_zero_of_isLevelWord (hτ ▸ hC.word j hn)⟩

/-- The direction at a point of a cut. -/
theorem dirs_getD_place {j : ℕ} (hj : j < rows.length) {τ : ℝ}
    (hτ : circleHeight T κ τ = z j) :
    circlePlace T κ τ < (dirs.getD j []).length ∧
      (dirs.getD j []).getD (circlePlace T κ τ) false =
        !decide ((deriv (T.circle κ) τ).2.2 < 0) := by
  obtain ⟨-, L, R, he, hL⟩ := eventually_circlePlace (κ := κ) (τ := τ) (hτ ▸ hC.word j hj)
  have hlen := congrArg List.length he
  simp at hlen
  refine ⟨by simp; omega, ?_⟩
  have he' : dirs.getD j [] = (L ++ decide ((deriv (T.circle κ) τ).2.2 < 0) :: R).map not := by
    simp [← he, List.map_map, Function.comp_def]
  rw [he', ← hL]
  simp [List.getD_eq_getElem?_getD]

/-- The first contact with the cuts after a point of a cut. -/
theorem isPassage_of_forall_ne {j : ℕ} (hj : j ≤ rows.length) {t t' : ℝ} (htt' : t < t')
    (ht : circleHeight T κ t = z j) {j' : ℕ} (hj' : j' ≤ rows.length)
    (ht' : circleHeight T κ t' = z j')
    (hno : ∀ τ ∈ Ioo t t', ∀ i ≤ rows.length, circleHeight T κ τ ≠ z i) :
    ∃ l < rows.length, IsPassage T (z (l + 1)) (z l) κ t t' ∧
      ((deriv (T.circle κ) t).2.2 < 0 → l = j) ∧ (¬ (deriv (T.circle κ) t).2.2 < 0 → l + 1 = j) ∧
      ((deriv (T.circle κ) t').2.2 < 0 → j' = l + 1) ∧
      (¬ (deriv (T.circle κ) t').2.2 < 0 → j' = l) := by
  obtain ⟨hjn, hj0, hw⟩ := hC.vert_ne_zero hj ht
  obtain ⟨hjn', hj0', hw'⟩ := hC.vert_ne_zero hj' ht'
  set τ₀ := (t + t') / 2 with hτ₀
  have hmem : τ₀ ∈ Ioo t t' := ⟨by linarith, by linarith⟩
  obtain ⟨l, hl, hl1, hl2⟩ := hC.exists_window κ τ₀
  have hl1' : z (l + 1) < circleHeight T κ τ₀ :=
    hl1.lt_of_ne (hno _ hmem _ (by omega)).symm
  have hin : ∀ τ ∈ Ioo t t', z (l + 1) < circleHeight T κ τ ∧ circleHeight T κ τ < z l := by
    intro τ hτ
    have hsub : uIcc τ₀ τ ⊆ Ioo t t' := ordConnected_Ioo.uIcc_subset hmem hτ
    have ivt := intermediate_value_uIcc (a := τ₀) (b := τ)
      (T.contDiff_circleHeight κ).continuous.continuousOn
    constructor
    · by_contra h
      obtain ⟨r, hr, he⟩ := ivt (mem_uIcc_of_ge (not_lt.1 h) hl1'.le)
      exact hno r (hsub hr) _ (by omega) he
    · by_contra h
      obtain ⟨r, hr, he⟩ := ivt (mem_uIcc_of_le hl2.le (not_lt.1 h))
      exact hno r (hsub hr) _ (by omega) he
  have hclose : ∀ τ ∈ Icc t t', circleHeight T κ τ ∈ Icc (z (l + 1)) (z l) := by
    intro τ hτ
    rw [← closure_Ioo htt'.ne] at hτ
    exact closure_minimal (fun _ h => Ioo_subset_Icc_self h) isClosed_Icc
      (map_mem_closure (T.contDiff_circleHeight κ).continuous hτ fun σ hσ => hin σ hσ)
  have hside : ∀ {i}, i ≤ rows.length → z i ∈ Icc (z (l + 1)) (z l) → i = l ∨ i = l + 1 := by
    intro i hi hmem'
    rcases Nat.lt_trichotomy i l with h | h | h
    · exact absurd hmem'.2 (hC.anti h (by omega)).not_ge
    · exact Or.inl h
    · rcases Nat.lt_or_ge (l + 1) i with h' | h'
      · exact absurd hmem'.1 (hC.anti h' hi).not_ge
      · exact Or.inr (by omega)
  have hsj := hside hj (ht ▸ hclose t (left_mem_Icc.2 htt'.le))
  have hsj' := hside hj' (ht' ▸ hclose t' (right_mem_Icc.2 htt'.le))
  have hp : IsPassage T (z (l + 1)) (z l) κ t t' :=
    ⟨htt', hsj.elim (fun e => Or.inr (ht.trans (by rw [e])))
      (fun e => Or.inl (ht.trans (by rw [e]))),
      hsj'.elim (fun e => Or.inr (ht'.trans (by rw [e])))
      (fun e => Or.inl (ht'.trans (by rw [e]))), hin⟩
  -- the signs of the velocity at the two ends
  have sgn : ∀ σ f : ℝ, (deriv (T.circle κ) σ).2.2 * f > 0 →
      ∀ᶠ τ in 𝓝 σ, τ ≠ σ → 0 < (circleHeight T κ τ - circleHeight T κ σ) * (f * (τ - σ)) :=
    fun σ f hf => eventually_mul_pos ((hasDerivAt_circleHeight T κ σ).sub_const _)
      (by simpa using ((hasDerivAt_id σ).sub_const σ).const_mul f) (sub_self _)
      (by simp) hf
  have right : ∀ σ f, σ = t → (deriv (T.circle κ) σ).2.2 * f > 0 →
      ∃ τ ∈ Ioo t t', 0 < (circleHeight T κ τ - circleHeight T κ t) * f := by
    rintro σ f rfl hf
    obtain ⟨τ, hτ, hτ'⟩ := (Eventually.and (Ioo_mem_nhdsGT htt')
      ((sgn σ f hf).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨τ, hτ, ?_⟩
    have h := hτ' hτ.1.ne'
    rw [← mul_assoc] at h
    exact (mul_pos_iff_of_pos_right (sub_pos.2 hτ.1)).1 h
  have left : ∀ σ f, σ = t' → (deriv (T.circle κ) σ).2.2 * f > 0 →
      ∃ τ ∈ Ioo t t', (circleHeight T κ τ - circleHeight T κ t') * f < 0 := by
    rintro σ f rfl hf
    obtain ⟨τ, hτ, hτ'⟩ := (Eventually.and (Ioo_mem_nhdsLT htt')
      ((sgn σ f hf).filter_mono nhdsWithin_le_nhds)).exists
    refine ⟨τ, hτ, ?_⟩
    have h := hτ' hτ.2.ne
    rw [← mul_assoc] at h
    exact neg_of_mul_pos_left h (sub_neg.2 hτ.2).le
  refine ⟨l, hl, hp, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨τ, hτ, hf⟩ := right t (-1) rfl (by linarith)
    rcases hsj with e | e
    · exact e.symm
    · rw [ht, e] at hf
      linarith [(hin τ hτ).1]
  · obtain ⟨τ, hτ, hf⟩ := right t 1 rfl (by linarith [lt_of_le_of_ne (not_lt.1 h) hw.symm])
    rcases hsj with e | e
    · rw [ht, e] at hf
      linarith [(hin τ hτ).2]
    · exact e.symm
  · obtain ⟨τ, hτ, hf⟩ := left t' (-1) rfl (by linarith)
    rcases hsj' with e | e
    · rw [ht', e] at hf
      linarith [(hin τ hτ).2]
    · exact e
  · obtain ⟨τ, hτ, hf⟩ := left t' 1 rfl (by linarith [lt_of_le_of_ne (not_lt.1 h) hw'.symm])
    rcases hsj' with e | e
    · exact e
    · rw [ht', e] at hf
      linarith [(hin τ hτ).1]

/-- The entrance of the row below or above a point of a cut at which a curve enters it. -/
theorem exists_entrance_data {j : ℕ} (hj : j ≤ rows.length) {τ : ℝ}
    (hτ : circleHeight T κ τ = z j) :
    ∃ g : ℕ × Bool × ℕ, g = (if (deriv (T.circle κ) τ).2.2 < 0 then
        (j, true, circlePlace T κ τ) else (j - 1, false, circlePlace T κ τ)) ∧
      along dirs g = true ∧ Level.cutPoint g = (j, circlePlace T κ τ) := by
  obtain ⟨hjn, hj0, -⟩ := hC.vert_ne_zero hj hτ
  obtain ⟨-, hd⟩ := hC.dirs_getD_place hjn hτ
  simp only [List.getD_eq_getElem?_getD] at hd
  refine ⟨_, rfl, ?_, ?_⟩ <;> split_ifs with h <;>
    simp [along, Level.cutPoint, hd, h, Nat.sub_add_cancel hj0]

/-- Following a passage leads from its entrance to the next one. -/
theorem next_eq_of_passage {j j' : ℕ} (hj : j ≤ rows.length) (hj' : j' ≤ rows.length) {t t' : ℝ}
    (htt' : t < t') (ht : circleHeight T κ t = z j) (ht' : circleHeight T κ t' = z j')
    (hno : ∀ τ ∈ Ioo t t', ∀ i ≤ rows.length, circleHeight T κ τ ≠ z i) :
    let g := if (deriv (T.circle κ) t).2.2 < 0 then
        (j, true, circlePlace T κ t) else (j - 1, false, circlePlace T κ t)
    isOuter rows (exit rows g) = false ∧ next rows g =
      if (deriv (T.circle κ) t').2.2 < 0 then (j', true, circlePlace T κ t')
      else (j' - 1, false, circlePlace T κ t') := by
  intro g
  obtain ⟨l, hl, hp, h1, h2, h3, h4⟩ := hC.isPassage_of_forall_ne hj htt' ht hj' ht' hno
  obtain ⟨hjn, hj0, -⟩ := hC.vert_ne_zero hj ht
  obtain ⟨hjn', hj0', -⟩ := hC.vert_ne_zero hj' ht'
  have hthru := hC.simpleThrough_passage hl hp
  have hg : g = (l, decide (circleHeight T κ t = z l), circlePlace T κ t) := by
    simp only [g, ht]
    split_ifs with h
    · obtain rfl := h1 h
      simp
    · have := h2 h
      subst this
      simp [(hC.lt l hl).ne]
  have hexit : exit rows g = (l, decide (circleHeight T κ t' = z l), circlePlace T κ t') := by
    rw [hg, exit, hthru]
  rw [next, hexit, ht']
  by_cases h : (deriv (T.circle κ) t').2.2 < 0
  · obtain rfl := h3 h
    simp [h, isOuter, Diagram.Sliced.cross, (hC.lt l hl).ne, show ¬ l + 1 = rows.length by omega]
  · obtain rfl := h4 h
    simp [h, isOuter, Diagram.Sliced.cross, show ¬ j' = 0 by omega]

/-- The parameters of one period at which a closed curve meets the cuts are finitely many. -/
theorem finite_hits (κ : Fin k) :
    {τ ∈ Ico (0 : ℝ) 1 | ∃ j ≤ rows.length, circleHeight T κ τ = z j}.Finite := by
  refine Finite.of_finite_image (f := fun τ => T.circle κ τ) ?_ ?_
  · refine (((finite_Iio rows.length).biUnion fun j hj =>
      ((hC.word j hj).2.finite_levelJets.image Prod.fst))).subset ?_
    rintro - ⟨τ, ⟨-, j, hj, hτ⟩, rfl⟩
    exact mem_biUnion (hC.vert_ne_zero hj hτ).1
      ⟨_, hτ ▸ jet_mem_levelJets T κ τ, rfl⟩
  · intro τ hτ τ' hτ' e
    obtain ⟨-, n, hn⟩ := T.circle_eq_imp e
    have h1 : (n : ℝ) < 1 := by linarith [hτ.1.2, hτ'.1.1]
    have h2 : (-1 : ℝ) < n := by linarith [hτ.1.1, hτ'.1.2]
    have h1' : n < 1 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    obtain rfl : n = 0 := by omega
    simpa [sub_eq_zero] using hn

/-- Every closed curve meets a cut. -/
theorem exists_hit_cut (κ : Fin k) : ∃ τ, ∃ j ≤ rows.length, circleHeight T κ τ = z j := by
  by_contra hno
  push Not at hno
  obtain ⟨l, hl, hl1, hl2⟩ := hC.exists_window κ 0
  have hl1' : z (l + 1) < circleHeight T κ 0 := hl1.lt_of_ne (hno _ _ (by omega)).symm
  have hin : ∀ τ, circleHeight T κ τ ∈ Ioo (z (l + 1)) (z l) := by
    intro τ
    have ivt := intermediate_value_uIcc (a := (0 : ℝ)) (b := τ)
      (T.contDiff_circleHeight κ).continuous.continuousOn
    constructor
    · by_contra h
      obtain ⟨r, -, he⟩ := ivt (mem_uIcc_of_ge (not_lt.1 h) hl1'.le)
      exact hno r _ (by omega) he
    · by_contra h
      obtain ⟨r, -, he⟩ := ivt (mem_uIcc_of_le hl2.le (not_lt.1 h))
      exact hno r _ (by omega) he
  have hcrit : ∀ r, (deriv (T.circle κ) r).2.2 = 0 → ∃ ζ s, T.IsLayerAt 0 T.width ζ s ∧
      circleHeight T κ r = ζ ∧ ∀ y ∈ Icc (z (l + 1)) (z l), y ≠ ζ →
        ∃ w, T.IsLevelWord 0 T.width y w := by
    intro r hr
    rcases hC.window l hl with ⟨hreg, -⟩ | ⟨ζ, s, -, -, hlay, hreg, -⟩
    · obtain ⟨w, hw⟩ := hreg _ (Ioo_subset_Icc_self (hin r))
      exact absurd hr (vert_ne_zero_of_isLevelWord hw)
    · refine ⟨ζ, s, hlay, ?_, hreg⟩
      by_contra hne
      obtain ⟨w, hw⟩ := hreg _ (Ioo_subset_Icc_self (hin r)) hne
      exact vert_ne_zero_of_isLevelWord hw hr
  -- all critical points have one height, so the height is constant
  have hext : ∀ g : ℝ → ℝ, Continuous g → Function.Periodic g 1 → ∃ r, ∀ τ, g τ ≤ g r := by
    intro g hg hper
    obtain ⟨r, -, hr⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
      (nonempty_Icc.2 zero_le_one) hg.continuousOn
    refine ⟨r, fun τ => ?_⟩
    obtain ⟨u, hu, he⟩ := hper.exists_mem_Ico₀ zero_lt_one τ
    exact he ▸ hr (Ico_subset_Icc_self hu)
  obtain ⟨a, ha⟩ := hext _ (T.contDiff_circleHeight κ).continuous (T.circleHeight_periodic κ)
  obtain ⟨b, hb⟩ := hext (fun τ => -circleHeight T κ τ) (T.contDiff_circleHeight κ).continuous.neg
    (fun τ => by simp [T.circleHeight_periodic κ τ])
  have ha0 := IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall ha)
    (hasDerivAt_circleHeight T κ a)
  have hb0 := neg_eq_zero.1 (IsLocalMax.hasDerivAt_eq_zero (Eventually.of_forall hb)
    (hasDerivAt_circleHeight T κ b).neg)
  obtain ⟨ζ, s, hlay, hza, hreg⟩ := hcrit a ha0
  obtain ⟨ζ', s', -, hzb, hreg'⟩ := hcrit b hb0
  have hab : circleHeight T κ b = ζ := by
    by_contra hne
    obtain ⟨w, hw⟩ := hreg _ (Ioo_subset_Icc_self (hin b)) hne
    exact vert_ne_zero_of_isLevelWord hw hb0
  have hconst : ∀ τ, circleHeight T κ τ = ζ := fun τ =>
    le_antisymm ((ha τ).trans_eq hza) (hab.symm.le.trans (neg_le_neg_iff.1 (hb τ)))
  obtain ⟨x, u, v, -, -, -, -, hn, hL, hR, -⟩ := hlay.exists_windows
  have hpt : ∀ τ, proj (T.circle κ τ) = (x, ζ) := by
    intro τ
    have hw : (deriv (T.circle κ) τ).2.2 = 0 := IsLocalMax.hasDerivAt_eq_zero
      (Eventually.of_forall fun σ => ((hconst σ).trans (hconst τ).symm).le)
      (hasDerivAt_circleHeight T κ τ)
    obtain ⟨h1, h2, h3, h4⟩ := jet_mem_levelJets T κ τ
    refine Prod.ext ?_ (hconst τ)
    rcases lt_trichotomy (T.circle κ τ).1 x with h | h | h
    · obtain ⟨js, hm, -, hr, -⟩ := hL
      exact absurd hw (hr _ ((hm _).2 ⟨h1, h2.trans (hconst τ), h3, h⟩))
    · exact h
    · obtain ⟨js, hm, -, hr, -⟩ := hR
      exact absurd hw (hr _ ((hm _).2 ⟨h1, h2.trans (hconst τ), h, h4⟩))
  have hmem : ∀ τ, (T.circle κ τ, deriv (T.circle κ) τ) ∈ T.jets := fun τ => Or.inr ⟨κ, τ, rfl⟩
  have two : ∃ p q, ∀ τ, T.circle κ τ = p ∨ T.circle κ τ = q := by
    cases hg : s.gen with
    | box g =>
      rw [hg] at hn
      obtain ⟨J, -, J', -, -, -, -, hall, -⟩ := hn
      exact ⟨J.1, J'.1, fun τ => hall _ (hmem τ) (hpt τ)⟩
    | cup g | cap g =>
      rw [hg] at hn
      obtain ⟨κ', t, -, -, -, -, -, -, hall⟩ := hn
      exact ⟨T.comp κ' t, T.comp κ' t, fun τ => Or.inl (hall _ (hmem τ) (hpt τ))⟩
  obtain ⟨p, q, hpq⟩ := two
  have inj : ∀ a b : ℝ, 0 ≤ a → a < b → b < 1 → T.circle κ a ≠ T.circle κ b := by
    intro a b ha hab hb e
    obtain ⟨-, n, hn⟩ := T.circle_eq_imp e
    have h1 : (n : ℝ) < 0 := by linarith
    have h2 : (-1 : ℝ) < n := by linarith
    have h1' : n < 0 := by exact_mod_cast h1
    have h2' : -1 < n := by exact_mod_cast h2
    omega
  have e₁ := inj (1 / 4) (1 / 2) (by norm_num) (by norm_num) (by norm_num)
  have e₂ := inj (1 / 4) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  have e₃ := inj (1 / 2) (3 / 4) (by norm_num) (by norm_num) (by norm_num)
  rcases hpq (1 / 4) with a1 | a1 <;> rcases hpq (1 / 2) with a2 | a2 <;>
    rcases hpq (3 / 4) with a3 | a3 <;> rw [a1, a2] at e₁ <;> rw [a1, a3] at e₂ <;>
    rw [a2, a3] at e₃ <;> first | exact e₁ rfl | exact e₂ rfl | exact e₃ rfl

/-- The parameters at which a closed curve meets the cuts, in their order, repeated with the
period. -/
theorem exists_hit_seq (κ : Fin k) : ∃ (m : ℕ) (τ : ℕ → ℝ) (J : ℕ → ℕ), 0 < m ∧
    (∀ i, τ i < τ (i + 1)) ∧ τ m = τ 0 + 1 ∧
    (∀ i ≤ m, J i ≤ rows.length ∧ circleHeight T κ (τ i) = z (J i)) ∧ J m = J 0 ∧
    (∀ i < m, ∀ σ ∈ Ioo (τ i) (τ (i + 1)), ∀ j ≤ rows.length, circleHeight T κ σ ≠ z j) ∧
    (∀ i < m, τ i ∈ Ico (0 : ℝ) 1) ∧
    ∀ σ ∈ Ico (0 : ℝ) 1, ∀ j ≤ rows.length, circleHeight T κ σ = z j → ∃ i < m, τ i = σ := by
  classical
  set S := (hC.finite_hits κ).toFinset with hS
  set m := S.card with hm
  set f := S.orderEmbOfFin hm.symm with hf
  have hmem : ∀ i, f i ∈ Ico (0 : ℝ) 1 ∧ ∃ j ≤ rows.length, circleHeight T κ (f i) = z j :=
    fun i => (hC.finite_hits κ).mem_toFinset.1 (S.orderEmbOfFin_mem hm.symm i)
  have hsurj : ∀ σ ∈ Ico (0 : ℝ) 1, ∀ j ≤ rows.length, circleHeight T κ σ = z j →
      ∃ i, f i = σ := fun σ hσ j hj h => by
    have h' : σ ∈ (S : Set ℝ) := by simpa [hS] using ⟨hσ, j, hj, h⟩
    rwa [← S.range_orderEmbOfFin hm.symm] at h'
  have hm0 : 0 < m := by
    obtain ⟨σ, j, hj, h⟩ := hC.exists_hit_cut κ
    obtain ⟨u, hu, he⟩ := (T.circleHeight_periodic κ).exists_mem_Ico₀ zero_lt_one σ
    obtain ⟨i, -⟩ := hsurj u hu j hj (he ▸ h)
    exact i.pos
  choose J hJ hJ' using fun i => (hmem i).2
  let r : ℕ → Fin m := fun i => ⟨i % m, Nat.mod_lt i hm0⟩
  let τ : ℕ → ℝ := fun i => f (r i) + (i / m : ℕ)
  have hper : ∀ (σ : ℝ) (n : ℕ), circleHeight T κ (σ + n) = circleHeight T κ σ := fun σ n => by
    simpa using (T.circleHeight_periodic κ).nat_mul n σ
  have hτlt : ∀ i, i < m → τ i = f (r i) := fun i hi => by
    simp [τ, Nat.div_eq_of_lt hi]
  have hτm : τ m = τ 0 + 1 := by
    simp [τ, r, Nat.mod_self, Nat.div_self hm0, Nat.zero_mod]
  have hstep : ∀ i, i < m → ∀ σ ∈ Ioo (τ i) (τ (i + 1)), ∀ j ≤ rows.length,
      circleHeight T κ σ ≠ z j := by
    intro i hi σ hσ j hj h
    have hσ0 : 0 ≤ σ := ((hmem _).1.1.trans (hτlt i hi).ge).trans hσ.1.le
    have key : ∀ u ∈ Ico (0 : ℝ) 1, circleHeight T κ u = z j → τ i < u →
        ∃ a : Fin m, f a = u ∧ i < a := by
      intro u hu hu' hlt
      obtain ⟨a, ha⟩ := hsurj u hu j hj hu'
      refine ⟨a, ha, ?_⟩
      rw [hτlt i hi, ← ha, f.lt_iff_lt, Fin.lt_def] at hlt
      simpa [r, Nat.mod_eq_of_lt hi] using hlt
    rcases lt_or_ge σ 1 with h1 | h1
    · obtain ⟨a, ha, hia⟩ := key σ ⟨hσ0, h1⟩ h hσ.1
      have h2 := hσ.2
      rw [hτlt (i + 1) (by omega), ← ha, f.lt_iff_lt, Fin.lt_def] at h2
      simp [r, Nat.mod_eq_of_lt (show i + 1 < m by omega)] at h2
      omega
    · rcases Nat.lt_or_ge (i + 1) m with h2 | h2
      · exact (hσ.2.trans_le ((hτlt _ h2).le.trans (hmem _).1.2.le)).not_ge h1
      · rw [show i + 1 = m by omega, hτm, hτlt 0 hm0] at hσ
        have h3 : circleHeight T κ (σ - 1) = z j := by
          rw [(T.circleHeight_periodic κ).sub_eq, h]
        obtain ⟨a, ha⟩ := hsurj (σ - 1)
          ⟨by linarith, by linarith [(hmem (r 0)).1.2, hσ.2]⟩ j hj h3
        have h4 : f a < f (r 0) := by rw [ha]; linarith [hσ.2]
        rw [f.lt_iff_lt, Fin.lt_def] at h4
        simp [r] at h4
  refine ⟨m, τ, fun i => J (r i), hm0, fun i => ?_, hτm, fun i hi => ⟨hJ _, ?_⟩, ?_, hstep,
    fun i hi => by rw [hτlt i hi]; exact (hmem _).1, fun σ hσ j hj h => ?_⟩
  · have hdiv := Nat.div_add_mod i m
    rcases Nat.lt_or_ge (i % m + 1) m with h | h
    · have hd : (i + 1) / m = i / m ∧ (i + 1) % m = i % m + 1 :=
        (Nat.div_mod_unique hm0).2 ⟨by linarith, h⟩
      have hlt : r i < r (i + 1) := Fin.lt_def.2 (by simp only [r]; omega)
      simp only [τ, hd.1]
      linarith [f.lt_iff_lt.2 hlt]
    · have hd : (i + 1) / m = i / m + 1 ∧ (i + 1) % m = 0 :=
        (Nat.div_mod_unique hm0).2 ⟨by
          have := Nat.mod_lt i hm0
          rw [Nat.mul_succ]
          omega, hm0⟩
      simp only [τ, hd.1]
      push_cast
      linarith [(hmem (r i)).1.2, (hmem (r (i + 1))).1.1]
  · simp only [τ]
    rw [hper, hJ']
  · simp [r, Nat.mod_self, Nat.zero_mod]
  · obtain ⟨a, ha⟩ := hsurj σ hσ j hj h
    exact ⟨a, a.2, by rw [hτlt _ a.2, ← ha]; congr 1; ext; simp [r, Nat.mod_eq_of_lt a.2]⟩

/-- **The walks of the closed curves.** Every curve has a non-empty list of points of the cuts that
is the orbit of an entrance at which it runs in its direction and begins at the first of its
downward points; the lists cover every point of every cut once, and the points on the list of a
curve lie on it. -/
theorem exists_walk : ∃ walk : Fin k → List (ℕ × ℕ), (∀ c, walk c ≠ []) ∧
    (∀ c, Level.StartsFirst dirs (walk c)) ∧
    (∀ c, ∃ g : ℕ × Bool × ℕ, along dirs g = true ∧
      (orbit rows g).map Level.cutPoint = walk c) ∧
    (List.ofFn walk).flatten.Perm (Level.cutPoints dirs rows.length) ∧
    ∀ j < rows.length, ∀ c i, (j, i) ∈ walk c → ∃ p ∈ range (T.circle c), p.2.2 = z j ∧
      {q ∈ T.carrier | q.2.2 = z j ∧ q.1 < p.1}.ncard = i := by
  classical
  choose m τ J hm hlt hper hJ hJm hno hmem hsurj using hC.exists_hit_seq
  let G : Fin k → ℕ → ℕ × Bool × ℕ := fun c i =>
    if (deriv (T.circle c) (τ c i)).2.2 < 0 then (J c i, true, circlePlace T c (τ c i))
    else (J c i - 1, false, circlePlace T c (τ c i))
  let P : Fin k → ℕ → ℕ × ℕ := fun c i => (J c i, circlePlace T c (τ c i))
  have hG : ∀ c i, i ≤ m c → along dirs (G c i) = true ∧ Level.cutPoint (G c i) = P c i := by
    intro c i hi
    obtain ⟨g, rfl, h⟩ := hC.exists_entrance_data (hJ c i hi).1 (hJ c i hi).2
    exact h
  have hcount : ∀ c i, i ≤ m c → J c i < rows.length ∧
      {q ∈ T.carrier | q.2.2 = z (J c i) ∧ q.1 < (T.circle c (τ c i)).1}.ncard = (P c i).2 ∧
      (P c i).2 < (dirs.getD (J c i) []).length := by
    intro c i hi
    obtain ⟨h1, h2⟩ := hJ c i hi
    have h3 := (hC.vert_ne_zero h1 h2).1
    refine ⟨h3, ?_, (hC.dirs_getD_place h3 h2).1⟩
    show _ = circlePlace T c (τ c i)
    rw [circlePlace_eq_ncard_carrier, show circleHeight T c (τ c i) = z (J c i) from h2]
  -- the points determine the parameters
  have hinj : ∀ c i c' i', i < m c → i' < m c' → P c i = P c' i' → c = c' ∧ i = i' := by
    intro c i c' i' hi hi' e
    obtain ⟨e1, e2⟩ : J c i = J c' i' ∧ (P c i).2 = (P c' i').2 :=
      ⟨congrArg Prod.fst e, congrArg Prod.snd e⟩
    obtain ⟨h1, h2, -⟩ := hcount c i hi.le
    obtain ⟨-, h2', -⟩ := hcount c' i' hi'.le
    have hpt : T.circle c (τ c i) = T.circle c' (τ c' i') :=
      Plat.eq_of_ncard_left_eq (hC.word _ h1) (circle_mem_carrier T c _) (circle_mem_carrier T c' _)
        (hJ c i hi.le).2 (e1 ▸ (hJ c' i' hi'.le).2) (by rw [h2, e1, h2', e2])
    obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp hpt
    refine ⟨rfl, ?_⟩
    have h3 := hmem c i hi
    have h4 := hmem c i' hi'
    have h5 : (n : ℝ) < 1 := by linarith [h3.2, h4.1]
    have h6 : (-1 : ℝ) < n := by linarith [h3.1, h4.2]
    have h5' : n < 1 := by exact_mod_cast h5
    have h6' : -1 < n := by exact_mod_cast h6
    obtain rfl : n = 0 := by omega
    have hmono : StrictMono (τ c) := strictMono_nat_of_lt_succ (hlt c)
    exact hmono.injective (by simpa [sub_eq_zero] using hn)
  have hnext : ∀ c i, i < m c → isOuter rows (exit rows (G c i)) = false ∧
      next rows (G c i) = G c (i + 1) := fun c i hi =>
    hC.next_eq_of_passage (hJ c i hi.le).1 (hJ c (i + 1) hi).1 (hlt c i) (hJ c i hi.le).2
      (hJ c (i + 1) hi).2 (hno c i hi)
  have hclose : ∀ c, G c (m c) = G c 0 := by
    intro c
    have hd : deriv (T.circle c) (τ c (m c)) = deriv (T.circle c) (τ c 0) := by
      rw [hper, ← deriv_comp_add_const]
      exact congrArg (fun g => deriv g (τ c 0)) (funext (T.circle_periodic c))
    simp only [G, hJm, hd]
    rw [circlePlace, circlePlace, circleHeight, circleHeight, hper, T.circle_periodic c]
  -- the list of a curve is taken from its first downward point
  let down : Fin k → ℕ → Prop := fun c i =>
    (dirs.getD (P c i).1 []).getD (P c i).2 false = false
  have hfirst : ∀ c, ∃ s < m c, ∀ i < m c, down c i →
      down c s ∧ toLex (P c s) ≤ toLex (P c i) := by
    intro c
    by_cases h : ((Finset.range (m c)).filter (down c)).Nonempty
    · obtain ⟨s, hs, hmin⟩ := Finset.exists_min_image _ (fun i => toLex (P c i)) h
      obtain ⟨hs1, hs2⟩ := Finset.mem_filter.1 hs
      exact ⟨s, Finset.mem_range.1 hs1, fun i hi hd =>
        ⟨hs2, hmin i (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hd⟩)⟩⟩
    · exact ⟨0, hm c, fun i hi hd =>
        absurd ⟨i, Finset.mem_filter.2 ⟨Finset.mem_range.2 hi, hd⟩⟩ h⟩
  choose s hs hsmin using hfirst
  let σ : Fin k → ℕ → ℕ := fun c i => (s c + i) % m c
  have hσ : ∀ c i, σ c i < m c := fun c i => Nat.mod_lt _ (hm c)
  have hσinj : ∀ c i i', i < m c → i' < m c → σ c i = σ c i' → i = i' := fun c i i' hi hi' e => by
    have h : i % m c = i' % m c := Nat.ModEq.add_left_cancel' (s c) e
    rwa [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hi'] at h
  have hσstep : ∀ c i, G c (σ c i + 1) = G c (σ c (i + 1)) := by
    intro c i
    have e : σ c (i + 1) = (σ c i + 1) % m c := by simp [σ, Nat.mod_add_mod, Nat.add_assoc]
    rcases (Nat.succ_le_of_lt (hσ c i)).lt_or_eq with h | h
    · rw [e, Nat.mod_eq_of_lt h]
    · rw [e, show σ c i + 1 = m c from h, Nat.mod_self, hclose c]
  let W : Fin k → List (ℕ × ℕ) := fun c => (List.range (m c)).map fun i => P c (σ c i)
  have hwalk : ∀ c, W c =
      ((List.range (m c)).map fun i => G c (σ c i)).map Level.cutPoint := fun c => by
    rw [List.map_map]
    exact List.map_congr_left fun i _ => (hG c _ (hσ c i).le).2.symm
  have hnodup : ∀ c, (W c).Nodup := fun c =>
    List.Nodup.map_on (fun i hi i' hi' e => hσinj c i i' (List.mem_range.1 hi)
      (List.mem_range.1 hi') (hinj c _ c _ (hσ c i) (hσ c i') e).2) List.nodup_range
  have hsub : ∀ c, ∀ x ∈ W c, x ∈ Level.cutPoints dirs rows.length := by
    intro c x hx
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨h1, -, h3⟩ := hcount c (σ c i) (hσ c i).le
    simp only [Level.cutPoints, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨_, h1, _, h3, rfl⟩
  have hlen : (Level.cutPoints dirs rows.length).length ≤ numEnds rows := by
    rw [Level.cutPoints, List.length_flatMap, numEnds]
    have e : rows.map (fun s => simpleEnds s true + simpleEnds s false) =
        (List.range rows.length).map fun j =>
          simpleEnds (layer rows j) true + simpleEnds (layer rows j) false := by
      refine List.ext_getElem (by simp) fun j h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range, layer,
        List.getD_eq_getElem _ _ (show j < rows.length by simpa using h1)]
    rw [e]
    refine List.sum_le_sum fun j hj => ?_
    rw [List.length_map, List.length_range, hC.length_dirs j (List.mem_range.1 hj)]
    exact Nat.le_add_right _ _
  refine ⟨W, fun c => by simp [W, (hm c).ne'], fun c => ?_,
    fun c => ⟨G c (σ c 0), (hG c _ (hσ c 0).le).1, ?_⟩, ?_, ?_⟩
  · intro y hy hd
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hy
    have e : (W c).headD (P c (σ c i)) = P c (s c) := by
      obtain ⟨n, hn⟩ : ∃ n, m c = n + 1 := ⟨m c - 1, by have := hm c; omega⟩
      simp [W, hn, List.range_succ_eq_map, σ, Nat.mod_eq_of_lt (hn ▸ hs c)]
    rw [e]
    exact ⟨(hsmin c _ (hσ c i) hd).1, Prod.Lex.toLex_le_toLex.1 (hsmin c _ (hσ c i) hd).2⟩
  · obtain ⟨n, hn⟩ : ∃ n, m c = n + 1 := ⟨m c - 1, by have := hm c; omega⟩
    rw [hwalk c, Diagram.Sliced.orbit_eq_of_isChain rows (G c (σ c 0))
      ((List.range (m c)).map fun i => G c (σ c i))]
    · rw [hn, List.range_succ_eq_map]
      rfl
    · rw [List.isChain_iff_getElem]
      intro i hi
      simp only [List.length_map, List.length_range] at hi
      simp only [List.getElem_map, List.getElem_range]
      exact (hnext c _ (hσ c i)).2.trans (hσstep c i)
    · intro g hg
      rw [hn, List.range_succ, List.map_append, List.map_singleton, List.dropLast_concat] at hg
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hg
      have hi' : i < n := List.mem_range.1 hi
      refine ⟨(hnext c _ (hσ c i)).1, fun e => ?_⟩
      rw [(hnext c _ (hσ c i)).2, hσstep] at e
      have := congrArg Level.cutPoint e
      rw [(hG c _ (hσ c (i + 1)).le).2, (hG c _ (hσ c 0).le).2] at this
      have := hσinj c (i + 1) 0 (by omega) (hm c) (hinj c _ c _ (hσ c _) (hσ c _) this).2
      omega
    · intro g hg
      rw [hn, List.range_succ, List.map_append, List.map_singleton, List.getLast?_concat] at hg
      obtain rfl := Option.mem_some_iff.1 hg
      refine Or.inr (((hnext c _ (hσ c n)).2.trans (hσstep c n)).trans ?_)
      show G c ((s c + (n + 1)) % m c) = G c ((s c + 0) % m c)
      rw [← hn, Nat.add_mod_right, Nat.add_zero]
    · refine le_trans ?_ hlen
      rw [List.length_map, ← List.length_map (f := fun i => P c (σ c i))]
      exact ((hnodup c).subperm (hsub c)).length_le
  · rw [List.perm_ext_iff_of_nodup]
    · intro x
      simp only [List.mem_flatten, List.mem_ofFn]
      refine ⟨fun ⟨l, ⟨c, hc⟩, hx⟩ => hsub c x (hc ▸ hx), fun hx => ?_⟩
      obtain ⟨j, a⟩ := x
      simp only [Level.cutPoints, List.mem_flatMap, List.mem_map, List.mem_range,
        Prod.mk.injEq] at hx
      obtain ⟨j', hj, a', ha, rfl, rfl⟩ := hx
      -- the point at the place `a'` of the cut
      have hword := hC.word j' hj
      have hcard := hword.2.ncard_levelJets
      rw [List.length_map] at hcard
      obtain ⟨p, hp, hpa⟩ := surj_on_of_inj_on_of_ncard_le
        (fun p _ => (T.levelJets 0 p.1.1 (z j')).ncard)
        (t := {a | a < (dirs.getD j' []).length})
        (fun p hp => by
          obtain ⟨κ, r, rfl⟩ := exists_circle_of_mem_jets hp.1
          have hz : circleHeight T κ r = z j' := hp.2.1
          have h := (hC.dirs_getD_place hj hz).1
          rw [circlePlace, hz] at h
          exact h)
        (fun p q hp hq e => hword.2.eq_of_place_eq hp hq e)
        (by rw [hcard]; exact le_of_eq (by
          rw [show {a | a < (dirs.getD j' []).length} = Iio (dirs.getD j' []).length from rfl,
            ← Finset.coe_range, ncard_coe_finset, Finset.card_range]))
        (finite_Iio _) a' ha
      obtain ⟨κ, r, rfl⟩ := exists_circle_of_mem_jets hp.1
      have hz : circleHeight T κ r = z j' := hp.2.1
      obtain ⟨u, hu, he⟩ := (T.circle_periodic κ).exists_mem_Ico₀ zero_lt_one r
      have hzu : circleHeight T κ u = z j' := by
        simp only [circleHeight] at hz ⊢
        rw [← he, hz]
      obtain ⟨i, hi, hiu⟩ := hsurj κ u hu j' hj.le hzu
      refine ⟨_, ⟨κ, rfl⟩, List.mem_map.2 ⟨(i + (m κ - s κ)) % m κ,
        List.mem_range.2 (Nat.mod_lt _ (hm κ)), ?_⟩⟩
      have hσi : σ κ ((i + (m κ - s κ)) % m κ) = i := by
        have hsκ := hs κ
        show (s κ + (i + (m κ - s κ)) % m κ) % m κ = i
        rw [Nat.add_mod_mod, show s κ + (i + (m κ - s κ)) = i + m κ by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt hi]
      rw [hσi]
      have hJi : J κ i = j' :=
        hC.eq_of_z_eq (hJ κ i hi.le).1 hj.le ((hJ κ i hi.le).2.symm.trans (hiu ▸ hzu))
      simp only [P, hJi, Prod.mk.injEq, true_and]
      rw [hpa, circlePlace, hiu, hzu, ← he]
    · rw [List.nodup_flatten]
      refine ⟨fun l hl => ?_, List.pairwise_ofFn.2 fun c c' hcc x hx hx' => ?_⟩
      · obtain ⟨c, rfl⟩ := List.mem_ofFn.1 hl
        exact hnodup c
      · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
        obtain ⟨i', -, e⟩ := List.mem_map.1 hx'
        exact hcc.ne (hinj c _ c' _ (hσ c i) (hσ c' i') e.symm).1
    · simp [Level.cutPoints, List.nodup_flatMap, List.pairwise_iff_forall_sublist]
      refine ⟨fun j _ => List.Nodup.map (fun a b e => congrArg Prod.snd e) List.nodup_range,
        fun {a b} h x hx hx' => ?_⟩
      have hab : a ≠ b := List.pairwise_iff_forall_sublist.1 (List.nodup_range (n := rows.length)) h
      simp [List.mem_map] at hx hx'
      obtain ⟨_, _, rfl⟩ := hx
      obtain ⟨_, _, e⟩ := hx'
      exact hab (congrArg Prod.fst e).symm
  · intro j _ c i hi
    obtain ⟨i', -, e⟩ := List.mem_map.1 hi
    obtain ⟨e1, e2⟩ := Prod.mk.injEq .. ▸ e
    subst e1
    exact ⟨_, mem_range_self (τ c (σ c i')), (hJ c _ (hσ c i').le).2,
      (hcount c _ (hσ c i').le).2.1.trans e2⟩

end IsCutBy

end Kontsevich.CutWalk
