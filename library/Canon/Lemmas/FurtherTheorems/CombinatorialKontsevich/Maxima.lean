/-
The maxima of a drawn link are those of its diagram, component by component.
-/
import Canon.Lemmas.Kontsevich.Combinatorial.DrawsWalk
import Canon.Lemmas.Kontsevich.Combinatorial.LinkBox
import Canon.Lemmas.Knot.Height
import Canon.Lemmas.SkeinStructure.LoopExpansion.CrossingChange.SelectCircles
import Canon.Lemmas.StatementNotions.Kontsevich.Maxima

/-!
# The maxima of a drawn link

A diagram that draws a closed tangle has one level for every maximum of the height, and the feet of
this level lie on the component of the maximum.  So on every component of a Morse link there are
twice as many critical points as the diagram has maxima.

* `FurtherTheorems.CombinatorialKontsevich.exists_foot`: the left foot of a maximum.
* `FurtherTheorems.CombinatorialKontsevich.numCritical_circleLink3`.
-/

open Set Filter Topology Autonomous.WordCat TangleB
open Kontsevich Kontsevich.CutWalk
open scoped Manifold

namespace FurtherTheorems.CombinatorialKontsevich

variable {k : ℕ} {T : TangleB 0 k}

/-- **The left foot of a maximum.** In a window whose only node is a maximum, the closed curve of
the maximum meets the lower side of the window right after the strands on the left of the
maximum. -/
theorem exists_foot {lo hi ζ : ℝ} {L R : List Bool} {b : Bool} (hlo : lo < ζ) (hhi : ζ < hi)
    (hlay : T.IsLayerAt 0 T.width ζ ⟨L, .cap b, R⟩)
    (hreg : ∀ z ∈ Icc lo hi, z ≠ ζ → ∃ l, T.IsLevelWord 0 T.width z l) {κ : Fin k} {σ : ℝ}
    (hz : circleHeight T κ σ = ζ) (hd : (deriv (T.circle κ) σ).2.2 = 0) :
    ∃ t, circleHeight T κ t = lo ∧ circlePlace T κ t = L.length := by
  obtain ⟨x, u, v, hu₀, hux, hxv, -, -, hL, hR, hLu, -, hmid, -, -, -⟩ := hlay.exists_windows
  have hx : (T.circle κ σ).1 = x := by
    have hjet := jet_mem_levelJets T κ σ
    rw [hz] at hjet
    obtain ⟨hj, -, h0, h1⟩ := hjet
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨js, hm, -, hr, -⟩ := hL
      exact hr _ ((hm _).2 ⟨hj, hz, h0, hlt⟩) hd
    · obtain ⟨js, hm, -, hr, -⟩ := hR
      exact hr _ ((hm _).2 ⟨hj, hz, hgt, h1⟩) hd
  have hev := eventually_circlePlace_node (κ := κ) hz hLu hmid hu₀.le
    (hux.trans_eq hx.symm) (hx.trans_lt hxv)
  obtain ⟨ρ, hρ⟩ := SkeinStructure.LoopExpansion.exists_outside hlay hreg κ
  obtain ⟨t, t', hp, hmem⟩ := exists_passage (hz ▸ hlo) (hz ▸ hhi) hρ
  obtain ⟨⟨a₁, a₂⟩, a₃, a₄⟩ := hp.ends_of_eventually hlo hhi hlay hreg hmem hz
    (Pb := fun n => ∃ i < 2, n = L.length + i) (Pa := fun _ => False)
    (hev.mono fun τ hτ => ⟨fun h => by simpa [Gen.dom] using (hτ.1 h).1,
      fun h => by simpa [Gen.cod] using (hτ.2 h).1⟩)
  have e1 := hp.left.resolve_right a₂
  have e2 := hp.right.resolve_right a₄
  obtain ⟨i, hi₁, p1⟩ := a₁ e1
  obtain ⟨i', hi₂, p2⟩ := a₃ e2
  have hii := hp.place_ne hlo hhi hreg (e1.trans e2.symm)
  rw [p1, p2] at hii
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨t, e1, p1⟩
  · exact ⟨t', e2, by rw [p2]; omega⟩

/-- The maxima of the height of a closed curve repeat with its period. -/
theorem isLocalMax_circleHeight_of_eq {κ κ' : Fin k} {σ σ' : ℝ}
    (h : IsLocalMax (circleHeight T κ) σ) (e : T.circle κ σ = T.circle κ' σ') :
    κ = κ' ∧ IsLocalMax (circleHeight T κ) σ' := by
  obtain ⟨rfl, n, hn⟩ := T.circle_eq_imp e
  refine ⟨rfl, ?_⟩
  have hper : ∀ τ, circleHeight T κ (τ + n) = circleHeight T κ τ := fun τ => by
    simpa using (T.circleHeight_periodic κ).int_mul n τ
  have ht : Tendsto (fun τ : ℝ => τ + n) (𝓝 σ') (𝓝 σ) := by
    have : σ = σ' + n := by linarith
    rw [this]
    exact (continuous_add_const _).tendsto _
  have h' := ht.eventually h
  filter_upwards [h'] with τ hτ
  rw [hper] at hτ
  exact hτ.trans_eq (by rw [← hper σ']; congr 1; linarith)

/-- The second derivative of the height along a closed curve. -/
theorem iteratedDeriv_two_circleHeight (T : TangleB 0 k) (κ : Fin k) (σ : ℝ) :
    iteratedDeriv 2 (fun τ => (T.comp (Sum.inr κ) τ).2.2) σ =
      deriv (deriv (circleHeight T κ)) σ := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  rfl

variable {D : ParenthesizedDiagram k} {z : ℕ → ℝ}

/-- **The level of a critical point.** A critical point of the height of a drawn link lies strictly
inside one window, whose level draws a node there; the window has no other critical point. -/
theorem exists_node_of_critical
    (hout : ∀ p ∈ T.carrier, z D.levels.length < p.2.2 ∧ p.2.2 < z 0)
    (hlev : ∀ j : Fin D.levels.length, T.IsLevelWord 0 T.width (z j) (D.signs j) ∧
      T.IsWordIn 0 T.width (z (j + 1)) (z j) [] (D.slab j D.levels[j]).toList)
    {κ : Fin k} {σ : ℝ} (hd : (deriv (T.circle κ) σ).2.2 = 0) :
    ∃ (j : Fin D.levels.length) (s : Slab RibbonCat.sig), D.slab j D.levels[j] = some s ∧
      z (j + 1) < circleHeight T κ σ ∧ circleHeight T κ σ < z j ∧
      T.IsLayerAt 0 T.width (circleHeight T κ σ) s ∧
      (∀ y ∈ Icc (z (j + 1)) (z j), y ≠ circleHeight T κ σ →
        ∃ l, T.IsLevelWord 0 T.width y l) ∧
      T.IsNode (proj (T.circle κ σ)) s.gen ∧
      ∀ κ' σ', (deriv (T.circle κ') σ').2.2 = 0 → circleHeight T κ' σ' ∈ Icc (z (j + 1)) (z j) →
        T.circle κ' σ' = T.circle κ σ := by
  have hmem := circle_mem_carrier T κ σ
  have hnot : ∀ {κ σ} {y l}, (deriv (T.circle κ) σ).2.2 = 0 → T.IsLevelWord 0 T.width y l →
      circleHeight T κ σ ≠ y := fun hd hl e => vert_ne_zero_of_isLevelWord (e ▸ hl) hd
  obtain ⟨j, hj, hj1, hj2⟩ : ∃ j, j < D.levels.length ∧ z (j + 1) ≤ circleHeight T κ σ ∧
      circleHeight T κ σ < z j := by
    by_contra hno
    push Not at hno
    have hall : ∀ j ≤ D.levels.length, circleHeight T κ σ < z j := by
      intro j hj
      induction j with
      | zero => exact (hout _ hmem).2
      | succ j ih =>
        by_contra hle
        exact (ih (by omega)).not_ge (hno j (by omega) (not_lt.1 hle))
    exact (hout _ hmem).1.not_gt (hall _ le_rfl)
  have hwin := (hlev ⟨j, hj⟩).2
  cases hs : D.slab j D.levels[j] with
  | none =>
    have hwin' : T.IsWordIn 0 T.width (z (j + 1)) (z j) [] [] := by simpa [hs] using hwin
    obtain ⟨l, hl⟩ := hwin'.forall_isLevelWord_of_nil _ ⟨hj1, hj2.le⟩
    exact absurd rfl (hnot hd hl)
  | some s =>
    have hwin' : T.IsWordIn 0 T.width (z (j + 1)) (z j) [] [s] := by simpa [hs] using hwin
    obtain ⟨ζ, h1, h2, hlay, hreg⟩ := hwin'.exists_layer_of_singleton
    have hζ : ∀ {κ σ}, (deriv (T.circle κ) σ).2.2 = 0 →
        circleHeight T κ σ ∈ Icc (z (j + 1)) (z j) → circleHeight T κ σ = ζ := by
      intro κ σ hd hy
      by_contra hne
      obtain ⟨l, hl⟩ := hreg _ hy hne
      exact hnot hd hl rfl
    obtain ⟨x, -, -, hn, hL, hR⟩ := hlay.2
    have hq : ∀ {κ σ}, (deriv (T.circle κ) σ).2.2 = 0 →
        circleHeight T κ σ ∈ Icc (z (j + 1)) (z j) → proj (T.circle κ σ) = (x, ζ) := by
      intro κ σ hd hy
      obtain ⟨hjet, -, h0, h1⟩ := jet_mem_levelJets T κ σ
      refine Prod.ext ?_ (hζ hd hy)
      show (T.circle κ σ).1 = x
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · obtain ⟨js, hm, -, hr, -⟩ := hL
        exact hr _ ((hm _).2 ⟨hjet, hζ hd hy, h0, hlt⟩) hd
      · obtain ⟨js, hm, -, hr, -⟩ := hR
        exact hr _ ((hm _).2 ⟨hjet, hζ hd hy, hgt, h1⟩) hd
    have hqσ := hq hd ⟨hj1, hj2.le⟩
    obtain rfl := hζ hd ⟨hj1, hj2.le⟩
    refine ⟨⟨j, hj⟩, s, hs, h1, h2, hlay, hreg, hqσ ▸ hn, fun κ' σ' hd' hy => ?_⟩
    have hqσ' := hq hd' hy
    have hjet := (jet_mem_levelJets T κ σ).1
    have hjet' := (jet_mem_levelJets T κ' σ').1
    cases hg : s.gen with
    | box b =>
      rw [hg] at hn
      obtain ⟨J, hJ, J', hJ', -, -, -, hall, hw, hw', -⟩ := hn
      rcases hall _ hjet hqσ with e | e
      · exact absurd (T.jets_ext hjet hJ e ▸ hd) hw
      · exact absurd (T.jets_ext hjet hJ' e ▸ hd) hw'
    | cup b | cap b =>
      rw [hg] at hn
      obtain ⟨κ₁, t, -, -, -, -, -, -, hall⟩ := hn
      exact (hall _ hjet' hqσ').trans (hall _ hjet hqσ).symm

/-- A level that draws a maximum has as many strands on its left as the maximum. -/
theorem slab_cap {j : ℕ} (hj : j < D.levels.length) {t : FreeMagma Unit} {i : ℕ} {hi : i < t.length}
    (hl : D.levels[j] = .cap t i (hi := hi)) :
    ∃ L b R, D.slab j D.levels[j] = some ⟨L, .cap b, R⟩ ∧ L.length = i := by
  have hrow := orientedRow_of_isOrientation D.isOrientation (j := j) (by simpa using hj)
  rw [List.getElem_map, hl, Level.Shape.row, List.append_assoc, List.singleton_append] at hrow
  refine ⟨_, _, _, by rw [hl]; rfl, ?_⟩
  rw [List.length_take, ParenthesizedDiagram.signs, List.length_map,
    Nat.min_eq_left (le_length_of_orientedRow_max hrow).1]

/-- A count over a list of all numbers as the size of a set. -/
theorem countP_finRange_eq_ncard {n : ℕ} (P : Fin n → Bool) :
    (List.finRange n).countP P = {j | P j = true}.ncard := by
  rw [ncard_eq_toFinset_card', toFinset_ofPred, Finset.card_filter]
  exact StatementNotions.CombinatorialKontsevich.countP_finRange P

/-- **The maxima of a drawn link.** The height of the closed curve `c` of a drawn tangle has as
many maxima as the component `c` of the diagram. -/
theorem ncard_isLocalMax_eq_numMaxima (hT : D.Draws T) (c : Fin k) :
    {p | ∃ t, T.circle c t = p ∧ IsLocalMax (circleHeight T c) t}.ncard = D.numMaxima c := by
  obtain ⟨z, hz, hout, hlev⟩ := hT
  have hanti : ∀ a b : ℕ, a ≤ b → b ≤ D.levels.length → z b ≤ z a := by
    intro a b hab hb
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b _ ih => exact (hz b (mem_Iio.2 (by omega))).le.trans (ih (by omega))
  have hone : ∀ (j j' : Fin D.levels.length) {h : ℝ}, z (j + 1) < h → h < z j → z (j' + 1) < h →
      h < z j' → j = j' := by
    intro j j' h h1 h2 h3 h4
    rcases lt_trichotomy (j : ℕ) j' with hlt | he | hlt
    · linarith [hanti _ _ hlt j'.isLt.le]
    · exact Fin.ext he
    · linarith [hanti _ _ hlt j.isLt.le]
  let P : Fin D.levels.length → Bool := fun j => match D.levels[j] with
    | .cap _ i => decide (((j : ℕ) + 1, i) ∈ D.walk c)
    | _ => false
  have hP : D.numMaxima c = {j | P j = true}.ncard := countP_finRange_eq_ncard P
  -- the maximum of a level lies on the component of its feet
  have hfoot : ∀ {κ : Fin k} {σ : ℝ} (j : Fin D.levels.length) {t : FreeMagma Unit} {i : ℕ}
      {hi : i < t.length}, D.levels[j] = .cap t i (hi := hi) → (deriv (T.circle κ) σ).2.2 = 0 →
      z (j + 1) < circleHeight T κ σ → circleHeight T κ σ < z j →
      ∀ c', ((j : ℕ) + 1, i) ∈ D.walk c' → c' = κ := by
    intro κ σ j t i hi hl hd h1 h2 c' hc'
    obtain ⟨L, b, R, hs, rfl⟩ := slab_cap j.isLt hl
    obtain ⟨j', s, hs', h1', h2', hlay, hreg, -⟩ :=
      exists_node_of_critical hout (fun j => ⟨(hlev j).1, (hlev j).2.1⟩) hd
    obtain rfl := hone j j' h1 h2 h1' h2'
    obtain rfl : _ = s := Option.some_injective _ (hs.symm.trans hs')
    obtain ⟨τ, hτ, hp⟩ := exists_foot h1 h2 hlay hreg rfl hd
    have hj' : (j : ℕ) + 1 < D.levels.length := by
      have := D.mem_cutPoints_of_mem_walk hc'
      exact (D.mem_cutPoints_iff.1 this).1
    obtain ⟨hl', -, hon⟩ := hlev ⟨j + 1, hj'⟩
    obtain ⟨p, ⟨τ', rfl⟩, hpz, hcard⟩ := hon c' _ hc'
    exact (T.circle_eq_imp (Plat.eq_of_ncard_left_eq hl' (circle_mem_carrier T c' τ')
      (circle_mem_carrier T κ τ) hpz hτ (by
        rw [hcard, ← hp, circlePlace_eq_ncard_carrier, hτ]))).1
  have hcap : ∀ j, P j = true → ∃ (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
      D.levels[j] = .cap t i (hi := hi) ∧ ((j : ℕ) + 1, i) ∈ D.walk c := by
    intro j hj
    simp only [P] at hj
    cases hl : D.levels[j] with
    | @cap t i hi =>
      rw [hl] at hj
      exact ⟨t, i, hi, hl, of_decide_eq_true hj⟩
    | _ =>
      rw [hl] at hj
      exact absurd hj Bool.false_ne_true
  have hmax : ∀ j, P j = true → ∃ p, (∃ t, T.circle c t = p ∧ IsLocalMax (circleHeight T c) t) ∧
      z (j + 1) < p.2.2 ∧ p.2.2 < z j := by
    intro j hj
    obtain ⟨t, i, hi, hl, hc⟩ := hcap j hj
    obtain ⟨L, b, R, hs, rfl⟩ := slab_cap j.isLt hl
    have hwin : T.IsWordIn 0 T.width (z (j + 1)) (z j) [] [⟨L, .cap b, R⟩] := by
      have := (hlev j).2.1
      rwa [show D.slab j D.levels[j] = _ from hs] at this
    obtain ⟨ζ, h1, h2, ⟨-, x, -, -, hn, -, -⟩, -⟩ := hwin.exists_layer_of_singleton
    obtain ⟨κ₁, σ, -, hq, hd, hdd, -⟩ := hn
    rcases κ₁ with i₁ | κ
    · exact i₁.elim0
    have hζ : circleHeight T κ σ = ζ := congrArg Prod.snd hq
    obtain rfl := hfoot j hl hd (hζ ▸ h1) (hζ ▸ h2) c hc
    refine ⟨T.circle c σ, ⟨σ, rfl, isLocalMax_of_deriv_deriv_neg ?_ ?_ ?_⟩, h1.trans_eq hζ.symm,
      hζ.trans_lt h2⟩
    · rw [← iteratedDeriv_two_circleHeight]
      simpa using hdd
    · rw [(hasDerivAt_circleHeight T c σ).deriv]
      exact hd
    · exact (T.contDiff_circleHeight c).continuous.continuousAt
  choose f hf using hmax
  rw [hP]
  refine (ncard_congr f (fun j hj => (hf j hj).1) (fun j j' hj hj' e => ?_) fun p hp => ?_).symm
  · exact hone j j' (hf j hj).2.1 (hf j hj).2.2 (e ▸ (hf j' hj').2.1) (e ▸ (hf j' hj').2.2)
  · obtain ⟨σ, rfl, hσ⟩ := hp
    have hd := hσ.hasDerivAt_eq_zero (hasDerivAt_circleHeight T c σ)
    obtain ⟨j, s, hs, h1, h2, hlay, hreg, hn, huniq⟩ :=
      exists_node_of_critical hout (fun j => ⟨(hlev j).1, (hlev j).2.1⟩) hd
    have hjet := (jet_mem_levelJets T c σ).1
    have hgen : ∃ b, s.gen = .cap b := by
      cases hg : s.gen with
      | cap b => exact ⟨b, rfl⟩
      | box b =>
        rw [hg] at hn
        obtain ⟨J, hJ, J', hJ', -, -, -, hall, hw, hw', -⟩ := hn
        rcases hall _ hjet rfl with e | e
        · exact absurd (T.jets_ext hjet hJ e ▸ hd) hw
        · exact absurd (T.jets_ext hjet hJ' e ▸ hd) hw'
      | cup b =>
        rw [hg] at hn
        obtain ⟨κ₁, t, -, -, hd', hdd, -, -, hall⟩ := hn
        rcases κ₁ with i₁ | κ
        · exact i₁.elim0
        obtain ⟨rfl, hmax⟩ := isLocalMax_circleHeight_of_eq hσ (hall _ hjet rfl)
        rw [if_neg Bool.false_ne_true, iteratedDeriv_two_circleHeight] at hdd
        have hmin := isLocalMin_of_deriv_deriv_pos hdd
          ((hasDerivAt_circleHeight T c t).deriv.trans hd')
          (T.contDiff_circleHeight c).continuous.continuousAt
        have hconst : circleHeight T c =ᶠ[𝓝 t] fun _ => circleHeight T c t :=
          (hmax.and hmin).mono fun τ hτ => le_antisymm hτ.1 hτ.2
        have h0 : deriv (deriv (circleHeight T c)) t = 0 := by
          rw [hconst.deriv.deriv_eq]
          simp
        exact absurd h0 hdd.ne'
    obtain ⟨b, hb⟩ := hgen
    obtain ⟨t, i, hi, hl⟩ : ∃ (t : FreeMagma Unit) (i : ℕ) (hi : i < t.length),
        D.levels[j] = .cap t i (hi := hi) := by
      cases hl : D.levels[j] with
      | @cap t i hi => exact ⟨t, i, hi, hl⟩
      | crossing | cup =>
        rw [hl] at hs
        obtain rfl := Option.some_injective _ hs
        exact absurd hb (by simp)
      | move =>
        rw [hl] at hs
        exact absurd hs (by simp [ParenthesizedDiagram.slab])
    have hc : ((j : ℕ) + 1, i) ∈ D.walk c := by
      have hm := StatementNotions.CombinatorialKontsevich.foot_mem_cutPoints D j.isLt hl
      obtain ⟨l, hl', hm'⟩ := List.mem_flatten.1 (D.covers.mem_iff.2 hm)
      obtain ⟨c', rfl⟩ := (List.mem_ofFn' _ _).1 hl'
      exact hfoot j hl hd h1 h2 c' hm' ▸ hm'
    have hPj : P j = true := by
      simp only [P]
      rw [hl]
      exact decide_eq_true hc
    refine ⟨j, hPj, ?_⟩
    obtain ⟨⟨τ, hτ, hmτ⟩, h3, h4⟩ := hf j hPj
    rw [← hτ]
    exact huniq c τ (hmτ.hasDerivAt_eq_zero (hasDerivAt_circleHeight T c τ))
      ⟨by rw [← hτ] at h3; exact h3.le, by rw [← hτ] at h4; exact h4.le⟩

/-- **The critical points of a drawn link.** In Morse position the link of a drawn tangle has on
every component twice as many critical points of the height as the diagram has maxima. -/
theorem numCritical_circleLink3 (hT : D.Draws T) (hM : (circleLink3 T).IsMorse) (c : Fin k) :
    numCritical (circleLink3 T) c = 2 * D.numMaxima c := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  have himage : {p | ∃ t, circleLink3 T c t = p ∧ IsLocalMax ((circleLink3 T).height c) t} =
      ofBoxSpace '' {p | ∃ t, T.circle c t = p ∧ IsLocalMax (circleHeight T c) t} := by
    have hheight : (circleLink3 T).height c = fun t => circleHeight T c (t / (2 * Real.pi)) := by
      funext t
      show circleLink3 T c t 2 = _
      rw [circleLink3_apply, ofBoxSpace_apply]
      rfl
    ext p
    constructor
    · rintro ⟨t, rfl, ht⟩
      refine ⟨_, ⟨t / (2 * Real.pi), rfl, ?_⟩, rfl⟩
      have h : IsLocalMax ((circleLink3 T).height c) (2 * Real.pi * (t / (2 * Real.pi))) := by
        rwa [mul_div_cancel₀ _ hpi]
      have := h.comp_continuous (g := fun s => 2 * Real.pi * s)
        (continuous_const_mul _).continuousAt
      rw [hheight] at this
      simpa [Function.comp_def, mul_div_cancel_left₀ _ hpi] using this
    · rintro ⟨-, ⟨t, rfl, ht⟩, rfl⟩
      refine ⟨2 * Real.pi * t, ?_, ?_⟩
      · rw [circleLink3_apply, mul_div_cancel_left₀ _ hpi]
      · rw [hheight]
        exact IsLocalMax.comp_continuous (f := circleHeight T c) (g := fun s => s / (2 * Real.pi))
          (by rwa [mul_div_cancel_left₀ _ hpi]) (continuous_id.div_const _).continuousAt
  have h : {s : ℝ | (0 ≤ s ∧ s < 2 * Real.pi) ∧ deriv ((circleLink3 T).height c) s = 0}.encard =
      2 * {p | ∃ t, circleLink3 T c t = p ∧ IsLocalMax ((circleLink3 T).height c) t}.encard :=
    (circleLink3 T).encard_critical_coord_eq_two_mul c 2 (hM c)
  rw [numCritical, Set.ncard, h, ENat.toNat_mul, himage, ofBoxSpace_injective.encard_image,
    ← ncard_isLocalMax_eq_numMaxima hT]
  rfl

end FurtherTheorems.CombinatorialKontsevich
