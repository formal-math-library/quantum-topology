/-
The first stage of a scan is Lee's complex of the diagram in colour coordinates.
-/
import Canon.Lemmas.Khovanov.ColourCycle.Complex
import Canon.Lemmas.Khovanov.ColourCycle.Root
import Canon.Lemmas.Khovanov.ColourScan.Stage

/-!
# The first stage of a scan

Let `Q` name the points at the crossing `c` of a diagram `2 c` and `2 c + 1`.  The stage with no
crossing scanned and one generator is then Lee's complex of the diagram in colour coordinates, up
to the shifts of degree and filtration.  A splitting of it onto the last stage of a scan carries
what that stage says to Khovanov homology and to Lee's second differential.

* `KhovanovB.ColourScan.initialStage`: the stage with no crossing scanned.
* `KhovanovB.ColourScan.subsingleton_homology_of_isSplit`,
  `KhovanovB.ColourScan.nontrivial_homology_of_isSplit`,
  `KhovanovB.ColourScan.leePageDifferential_two_ne_zero_of_isSplit`: what a splitting gives.
-/

noncomputable section

namespace KhovanovB

namespace ColourScan

open ColourCycle Diagram Equiv Finset

/-- The stage with no crossing scanned: one generator and no entries. -/
def initialStage : Stage where
  pos := 0
  size := 1
  delta := 1
  dead := []
  gen _ := ⟨[], 0, 0, []⟩

variable {D : PD} {N : ℕ}

/-- The state on the crossings of a state read at numbers. -/
theorem extendState_val (t : D.State) : (fun c : D.Crossing => extendState t c) = t := by
  funext c
  simp [extendState, c.isLt]

/-- A state read at numbers smooths only crossings. -/
theorem admissible_extendState (t : D.State) :
    Admissible D.numCrossings 0 (extendState t) := by
  intro c hc
  refine ⟨Nat.zero_le c, ?_⟩
  by_contra h
  simp [extendState, h] at hc

/-- An admissible function is the reading of its state. -/
theorem extendState_of_admissible {s : ℕ → Bool} (hs : Admissible D.numCrossings 0 s) :
    extendState (fun c : D.Crossing => s c) = s := by
  funext c
  by_cases h : c < D.numCrossings
  · simp [extendState, h]
  · simp only [extendState, dif_neg h]
    cases hc : s c
    · rfl
    · exact absurd (hs c hc).2 h

/-- Crossings below a bound that satisfy a property, counted in `Fin` and in `ℕ`. -/
theorem card_filter_lt_val {n m : ℕ} (hm : m ≤ n) (s : ℕ → Bool) :
    (univ.filter fun k : Fin n => (k : ℕ) < m ∧ s k = true).card =
      ((range m).filter fun k => s k = true).card := by
  rw [← card_map Fin.valEmbedding]
  congr 1
  ext k
  simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_range]
  exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi, fun hk => ⟨⟨k, by omega⟩, hk, rfl⟩⟩

/-- The 1-smoothed crossings below a bound, counted in a list and in a set. -/
theorem countP_range' (s : ℕ → Bool) : ∀ m : ℕ,
    (List.range' 0 m).countP s = ((range m).filter fun k => s k = true).card
  | 0 => rfl
  | m + 1 => by
    rw [List.range'_1_concat, List.countP_append, countP_range' s m, range_add_one,
      filter_insert]
    cases h : s m <;> simp [h]

/-- The signed sum over the crossings below a bound. -/
theorem edgeSum_range' (k s : ℕ → Bool) (F : (ℕ → Bool) → ℂ) : ∀ m : ℕ,
    edgeSum k (List.range' 0 m) s F = ∑ c ∈ range m, if s c then
      (-1) ^ ((range c).filter fun d => s d = true).card * pairValue k (2 * c, 2 * c + 1) *
        F (Function.update s c false) else 0
  | 0 => rfl
  | m + 1 => by
    rw [List.range'_1_concat, edgeSum_append, edgeSum_range' k s F m, countP_range' s m,
      sum_range_succ]
    simp only [edgeSum, Nat.zero_add, mul_zero, add_zero]
    cases s m <;> simp [mul_assoc]

/-- The number of 1-smoothed crossings of a state. -/
theorem ones_eq_card (D : PD) (s : ℕ → Bool) :
    ones D.numCrossings 0 s = (univ.filter fun c : D.Crossing => s c = true).card := by
  rw [ones, tail, Nat.sub_zero, countP_range', ← card_filter_lt_val le_rfl]
  exact congrArg card (filter_congr fun c _ => by simp [c.isLt])

variable [NeZero N]

omit [NeZero N] in
/-- With no dead points the chains are the chains of a filtration. -/
theorem rfil_empty (e : Perm (Fin N)) (M : ℤ) : RFil ∅ e M = Fil e M := by
  have h : restrict (∅ : Finset (Fin N)) = LinearMap.id := by
    refine LinearMap.ext fun f => funext fun κ => ?_
    simp [restrict_apply]
  simp [RFil, h]

/-- The chains of a diagram as chains of the first stage. -/
def toStage : (D.State → (Fin N → Bool) → ℂ) →ₗ[ℂ] Chain N :=
  letI := Classical.decPred (Admissible D.numCrossings 0)
  { toFun := fun u g s =>
      if g = 0 ∧ Admissible D.numCrossings 0 s then u (fun c => s c) else 0
    map_add' := fun u v => by funext g s; simp only [Pi.add_apply]; split_ifs <;> simp
    map_smul' := fun r u => by funext g s; simp only [Pi.smul_apply]; split_ifs <;> simp }

omit [NeZero N] in
/-- The value at the generator and a state. -/
theorem toStage_apply_of (u : D.State → (Fin N → Bool) → ℂ) {s : ℕ → Bool}
    (hs : Admissible D.numCrossings 0 s) : toStage u 0 s = u fun c => s c := by
  simp [toStage, hs]

omit [NeZero N] in
/-- The values off the generator and the states vanish. -/
theorem toStage_apply_eq_zero (u : D.State → (Fin N → Bool) → ℂ) {g : ℕ} {s : ℕ → Bool}
    (h : ¬ (g = 0 ∧ Admissible D.numCrossings 0 s)) : toStage u g s = 0 := by
  simp [toStage, h]

omit [NeZero N] in
/-- The values at the states of the diagram give the chain back. -/
theorem toStage_extendState (u : D.State → (Fin N → Bool) → ℂ) (t : D.State) :
    toStage u 0 (extendState t) = u t := by
  rw [toStage_apply_of u (admissible_extendState t), extendState_val]

variable {Q : Points D (Fin N)} {o : D.Orientation}

/-- **The differential of the first stage is Lee's.** -/
theorem initialStage_diff_toStage (ha : ∀ c, Q.a c = point N (2 * c))
    (hb : ∀ c, Q.b c = point N (2 * c + 1)) (u : D.State → (Fin N → Bool) → ℂ) :
    initialStage.diff D.numCrossings (toStage u) = toStage (ColourCycle.colourDiff Q u) := by
  funext g s κ
  have hd : initialStage.diff D.numCrossings (toStage u) g s κ =
      edgeSum (onNumbers κ) (List.range' 0 D.numCrossings) s fun s' => toStage u g s' κ := by
    simp [Stage.diff, Stage.inner, Stage.outer, initialStage, tail]
  rw [hd]
  by_cases hgs : g = 0 ∧ Admissible D.numCrossings 0 s
  · obtain ⟨rfl, hs⟩ := hgs
    rw [toStage_apply_of _ hs, colourDiff_apply, edgeSum_range', Finset.sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    by_cases hc : s c = true
    swap
    · rw [if_neg hc, if_neg hc]
    have hup : (fun d : D.Crossing => Function.update s c false d) =
        Function.update (fun d : D.Crossing => s d) c false := by
      funext d
      by_cases hd : d = c
      · simp [hd]
      · rw [Function.update_of_ne hd, Function.update_of_ne fun e => hd (Fin.ext e)]
    have hsign : edgeSign (Function.update (fun d : D.Crossing => s d) c false) c =
        (-1) ^ ((range (c : ℕ)).filter fun d => s d = true).card := by
      rw [edgeSign, ← card_filter_lt_val c.isLt.le]
      refine congrArg (fun S => (-1 : ℤ) ^ card S) (filter_congr fun k _ => ?_)
      by_cases hk : k = c
      · simp [hk]
      · rw [Function.update_of_ne hk, Fin.lt_def]
    have hadm := (admissible_update (mem_tail.2 ⟨Nat.zero_le _, c.isLt⟩) s).2 hs
    rw [if_pos hc, if_pos hc, toStage_apply_of _ hadm, hup, hsign, ha, hb]
    simp only [Int.cast_pow, Int.cast_neg, Int.cast_one]
    rfl
  · rw [toStage_apply_eq_zero _ hgs]
    refine edgeSum_eq_zero fun c hc _ => ?_
    rw [toStage_apply_eq_zero]
    · rfl
    · exact fun h => hgs ⟨h.1, (admissible_update
        (mem_tail.2 ⟨Nat.zero_le _, by simpa using (List.mem_range'_1.1 hc).2⟩) s).1 h.2⟩

variable {h p h' p' : ℤ}

/-- The chains of the first stage in a place, at a value. -/
theorem mem_rfil_initialStage
    (hp : p - ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ) = p')
    (s : ℕ → Bool) {v : (Fin N → Bool) → ℂ} :
    v ∈ RFil (initialStage.deadSet N) (initialStage.perm (statePerm Q) 0 s)
        (p' - (initialStage.gen 0).deg - ones D.numCrossings initialStage.pos s) ↔
      v ∈ Fil (Q.perm fun c => s c)
        (p - ((univ.filter fun c : D.Crossing => s c = true).card : ℤ) -
          ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
          2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ)) := by
  have h1 : initialStage.deadSet N = ∅ := by simp [Stage.deadSet, initialStage]
  have h2 : initialStage.perm (statePerm Q) 0 s = Q.perm fun c => s c := by
    simp [Stage.perm, initialStage, swapsPerm, statePerm]
  rw [h1, h2, rfil_empty, show ones D.numCrossings initialStage.pos s =
    ones D.numCrossings 0 s from rfl, ones_eq_card, ← hp,
    show (initialStage.gen 0).deg = 0 from rfl]
  ring_nf

/-- The chains of the first stage in a place are Lee's chains, shifted. -/
theorem toStage_mem_iff
    (hh : h + ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h')
    (hp : p - ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ) = p')
    {u : D.State → (Fin N → Bool) → ℂ} :
    toStage u ∈ initialStage.complex D.numCrossings (statePerm Q) h' p' ↔
      u ∈ colourFil Q o h p := by
  rw [Stage.mem_complex, mem_colourFil]
  have hplace : ∀ s, initialStage.InPlace D.numCrossings h' 0 s ↔
      Admissible D.numCrossings 0 s ∧ ((univ.filter fun c : D.Crossing => s c = true).card : ℤ) -
        ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h := by
    intro s
    rw [← ones_eq_card, ← hh]
    simp only [Stage.InPlace, initialStage, Nat.cast_zero, zero_add, Nat.zero_lt_one, true_and]
    exact and_congr_right fun _ => by omega
  constructor
  · intro hu t
    obtain ⟨hin, hout⟩ := hu 0 (extendState t)
    have hv : ∀ c : D.Crossing, extendState t c = t c := congrFun (extendState_val t)
    rw [hplace, toStage_extendState] at hin hout
    simp only [mem_rfil_initialStage hp, hv] at hin hout
    exact ⟨fun ht => hin ⟨admissible_extendState t, ht⟩, fun ht => hout fun hh' => ht hh'.2⟩
  · intro hu g s
    by_cases hgs : g = 0 ∧ Admissible D.numCrossings 0 s
    · obtain ⟨rfl, hs⟩ := hgs
      rw [hplace, toStage_apply_of _ hs, mem_rfil_initialStage hp]
      exact ⟨fun hin => (hu _).1 hin.2, fun hout => (hu _).2 fun ht => hout ⟨hs, ht⟩⟩
    · rw [toStage_apply_eq_zero _ hgs]
      exact ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩

/-- Every chain of the first stage comes from the diagram. -/
theorem exists_toStage_eq
    (hh : h + ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h')
    (hp : p - ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ) = p')
    {w : Chain N} (hw : w ∈ initialStage.complex D.numCrossings (statePerm Q) h' p') :
    ∃ u ∈ colourFil Q o h p, toStage u = w := by
  have he : toStage (fun t : D.State => w 0 (extendState t)) = w := by
    funext g s
    by_cases hgs : g = 0 ∧ Admissible D.numCrossings 0 s
    · rw [hgs.1, toStage_apply_of _ hgs.2, extendState_of_admissible hgs.2]
    · rw [toStage_apply_eq_zero _ hgs]
      refine ((Stage.mem_complex.1 hw g s).2 fun hin => hgs ⟨?_, hin.2.1⟩).symm
      exact Nat.lt_one_iff.1 hin.1
  exact ⟨_, (toStage_mem_iff hh hp).1 (by rwa [he]), he⟩

/-- The differential of the first stage squares to zero on chains. -/
theorem initialStage_diff_diff (o : D.Orientation) (hl : D.loops = 0)
    (ha : ∀ c, Q.a c = point N (2 * c)) (hb : ∀ c, Q.b c = point N (2 * c + 1))
    (h' p' : ℤ) (w : Chain N)
    (hw : w ∈ initialStage.complex D.numCrossings (statePerm Q) h' p') :
    initialStage.diff D.numCrossings (initialStage.diff D.numCrossings w) = 0 := by
  obtain ⟨u, hu, rfl⟩ := exists_toStage_eq (o := o)
    (h := h' - ((univ.filter fun c => D.sign o c = -1).card : ℤ))
    (p := p' + ((univ.filter fun c => D.sign o c = 1).card : ℤ) -
      2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ)) (by ring) (by ring) hw
  rw [initialStage_diff_toStage ha hb, initialStage_diff_toStage ha hb,
    colourDiff_comp_colourDiff hl hu, map_zero]

section Split

variable (hl : D.loops = 0) (ha : ∀ c, Q.a c = point N (2 * c))
  (hb : ∀ c, Q.b c = point N (2 * c + 1)) {T : Stage} {ι : Chain N →ₗ[ℂ] Chain N}
  (hsplit : IsSplit (initialStage.diff D.numCrossings)
    (initialStage.complex D.numCrossings (statePerm Q)) (T.diff D.numCrossings)
    (T.complex D.numCrossings (statePerm Q)) ι)
  (hT : IsFiltered (T.diff D.numCrossings) (T.complex D.numCrossings (statePerm Q)))
  (hh : h + ((univ.filter fun c => D.sign o c = -1).card : ℤ) = h')
  (hp : p - ((univ.filter fun c => D.sign o c = 1).card : ℤ) +
    2 * ((univ.filter fun c => D.sign o c = -1).card : ℤ) = p')

include hl ha hb hsplit hT hh hp

/-- **A bidegree without generators at the end of a scan has no homology.** -/
theorem subsingleton_homology_of_isSplit
    (hzero : T.complex D.numCrossings (statePerm Q) h' p' ≤
      T.complex D.numCrossings (statePerm Q) h' (p' + 1)) :
    Subsingleton (homology ℚ D o h p) := by
  refine ColourCycle.subsingleton_homology hl h p fun z (hz : z ∈ colourFil Q o h p) hdz => ?_
  rw [← toStage_mem_iff (h' := h' + 1) (p' := p' + 1) (by omega) (by omega),
    ← initialStage_diff_toStage ha hb] at hdz
  obtain ⟨b, hbmem, hsub⟩ := hsplit.exists_boundary hT (initialStage_diff_diff o hl ha hb) hzero
    ((toStage_mem_iff hh hp).2 hz) hdz
  obtain ⟨b, hb', rfl⟩ := exists_toStage_eq (h := h - 1) (by omega) hp hbmem
  rw [initialStage_diff_toStage ha hb, ← map_sub,
    toStage_mem_iff hh (p := p + 1) (by omega)] at hsub
  exact ⟨b, hb', hsub⟩

/-- **A class at the end of a scan gives homology.** -/
theorem nontrivial_homology_of_isSplit
    (hex : ∃ v ∈ T.complex D.numCrossings (statePerm Q) h' p',
      T.diff D.numCrossings v ∈ T.complex D.numCrossings (statePerm Q) (h' + 1) (p' + 1) ∧
      ∀ w ∈ T.complex D.numCrossings (statePerm Q) (h' - 1) p',
        v - T.diff D.numCrossings w ∉ T.complex D.numCrossings (statePerm Q) h' (p' + 1)) :
    Nontrivial (homology ℚ D o h p) := by
  obtain ⟨v, hv, hdv, hnot⟩ := hex
  obtain ⟨z, hz, hzv⟩ := exists_toStage_eq hh hp (hsplit.map_mem h' p' v hv)
  refine ColourCycle.nontrivial_homology hl hz ?_ fun b hb' hmem => ?_
  · rw [← toStage_mem_iff (h' := h' + 1) (p' := p' + 1) (by omega) (by omega),
      ← initialStage_diff_toStage ha hb, hzv, hsplit.chain h' p' v hv]
    exact hsplit.map_mem _ _ _ hdv
  · refine hsplit.not_mem_boundary hT (initialStage_diff_diff o hl ha hb) (q := p' + 1)
      (by omega) hv hnot (b := toStage b) ((toStage_mem_iff (by omega) hp).2 hb') ?_
    rw [← hzv, initialStage_diff_toStage ha hb, ← map_sub]
    exact (toStage_mem_iff hh (by omega)).2 hmem

/-- **A long differential at the end of a scan gives Lee's second differential.** -/
theorem leePageDifferential_two_ne_zero_of_isSplit
    (hex : ∃ v ∈ T.complex D.numCrossings (statePerm Q) h' p',
      T.diff D.numCrossings v ∈ T.complex D.numCrossings (statePerm Q) (h' + 1) (p' + 8) ∧
      ∀ w ∈ T.complex D.numCrossings (statePerm Q) h' (p' + 1),
        T.diff D.numCrossings v - T.diff D.numCrossings w ∉
          T.complex D.numCrossings (statePerm Q) (h' + 1) (p' + 9)) :
    leePageDifferential D o 2 h p ≠ 0 := by
  obtain ⟨v, hv, hdv, hnot⟩ := hex
  obtain ⟨z, hz, hzv⟩ := exists_toStage_eq hh hp (hsplit.map_mem h' p' v hv)
  refine ColourCycle.leePageDifferential_two_ne_zero hl hz ?_ fun b hb' hmem => ?_
  · rw [← toStage_mem_iff (h' := h' + 1) (p' := p' + 8) (by omega) (by omega),
      ← initialStage_diff_toStage ha hb, hzv, hsplit.chain h' p' v hv]
    exact hsplit.map_mem _ _ _ hdv
  · refine hsplit.not_mem_boundary_of_shift hT (initialStage_diff_diff o hl ha hb) (q := p' + 1)
      (r := p' + 9) (by omega) hv (hT.anti _ _ _ (by omega) hdv) hnot (b := toStage b)
      ((toStage_mem_iff hh (by omega)).2 hb') ?_
    rw [← hzv, initialStage_diff_toStage ha hb, initialStage_diff_toStage ha hb, ← map_sub]
    exact (toStage_mem_iff (by omega) (by omega)).2 hmem

end Split

end ColourScan

end KhovanovB

end
