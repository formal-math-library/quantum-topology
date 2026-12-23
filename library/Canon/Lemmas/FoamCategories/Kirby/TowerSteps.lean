/-
The steps of an annulus that is born or dies.
-/
import Canon.Lemmas.FoamCategories.Kirby.TowerBlocks
import Canon.Lemmas.FoamCategories.Kirby.TowerRows

/-!
# Steps of the movie of an annulus

When the annulus reaches on to one more segment of its component, three stages change: the words
of the two blocks are a birth apart at the first segment, a saddle apart at the last, and moves
apart in between.  The quantum shifts at the marked point make up the degree, so the classes of
maps of each step are the multiples of one class, and the steps in between are isomorphisms.

## Main definitions

* `FoamCat.TangleMarking.stepDegree`: the degree of a step of the movie.

## Main results

* `FoamCat.TangleMarking.isStepWord_level`: the words of one step.
* `FoamCat.TangleMarking.exists_birth_step`, `FoamCat.TangleMarking.exists_death_step`: every
  step of the two movies.
-/

open CategoryTheory BarNatan Diagram.Layered

noncomputable section

namespace FoamCat.TangleMarking

variable {r : ℕ} {u v : List Bool} {T : FramedTangle r u v} (M : TangleMarking T)
  (tX : Fin r → ℤ) (mX : Fin r → ℕ) (i : Fin r) {a : ℕ}

/-- The multiplicities of the segments when the annulus has reached on to the first `p`. -/
def reachedMultiplicity (p : ℕ) (s : ℕ × ℕ) : ℕ :=
  segmentBase T.layers mX s + if s ∈ (M.path i).take p then 2 else 0

/-- The degree of the step that reaches on to the segment number `p`. -/
def stepDegree (p : ℕ) : ℤ := if p = 0 then 1 else if p + 1 = (M.path i).length then -1 else 0

theorem isGrown_reached (p : ℕ) (s : ℕ × ℕ) (σ : Segment r) (hs : segmentAt T.layers s = some σ) :
    IsGrown (cableBase mX) i σ.strand.1 (M.reachedMultiplicity mX i p s) := by
  unfold reachedMultiplicity
  by_cases hm : s ∈ (M.path i).take p
  · obtain ⟨σ', hσ', hc⟩ := (M.isCircuit i).1.2.2.1 s (List.mem_of_mem_take hm)
    obtain rfl : σ = σ' := Option.some_injective _ (hs.symm.trans hσ')
    exact Or.inr ⟨hc, by simp [segmentBase, hs, hm]⟩
  · exact Or.inl (by simp [segmentBase, hs, hm])

theorem mem_take_path_iff {q : ℕ} (hq : q < (M.path i).length) (p : ℕ) :
    (M.path i)[q] ∈ (M.path i).take p ↔ q < p := by
  rw [List.mem_take_iff_getElem]
  refine ⟨fun ⟨x, hx, e⟩ => ?_, fun h => ⟨q, by omega, rfl⟩⟩
  have := ((M.isCircuit i).1.2.1.getElem_inj_iff).1 e
  omega

/-- The multiplicity of a segment of the component. -/
theorem reached_path {q : ℕ} (hq : q < (M.path i).length) (p : ℕ) :
    M.reachedMultiplicity mX i p (M.path i)[q] = mX i + if q < p then 2 else 0 := by
  obtain ⟨σ, hσ, hc⟩ := (M.isCircuit i).1.2.2.1 _ (List.getElem_mem hq)
  simp only [reachedMultiplicity, segmentBase, hσ, Option.elim_some, hc, cableBase,
    M.mem_take_path_iff i hq]

/-- The outer multiplicities of a segment of the component are those of the segments before and
after it. -/
theorem isOuter_path {base : Option (Fin r) → ℕ} {μ : ℕ × ℕ → ℕ} {q q' q'' : ℕ}
    {l : TangleLayer r} (hq : q < (M.path i).length) (hq' : q' < (M.path i).length)
    (hq'' : q'' < (M.path i).length) (h' : q = q' + 1 ∨ q' + 1 = (M.path i).length ∧ q = 0)
    (h'' : q'' = q + 1 ∨ q + 1 = (M.path i).length ∧ q'' = 0)
    (hl : T.layers[((M.path i)[q]).1]? = some l) (X : ℕ) :
    IsOuter l (belowMultiplicities u T.layers base μ ((M.path i)[q]).1)
      (aboveMultiplicities u T.layers base μ (((M.path i)[q]).1 + 1)) ((M.path i)[q]).2 X ↔
      X = μ (M.path i)[q'] ∨ X = μ (M.path i)[q''] := by
  have h2 := M.one_lt_length_path i
  refine isOuter_iff_of_follows hl (M.follows_path i hq' hq h') (M.follows_path i hq hq'' h'')
    (fun e => ?_) (fun e => ?_) X
  all_goals
    have := ((M.isCircuit i).1.2.1.getElem_inj_iff).1 e
    omega

/-- The segments before and after a segment of the component. -/
theorem exists_neighbours {q : ℕ} (hq : q < (M.path i).length) :
    ∃ q' q'' : ℕ, q' < (M.path i).length ∧ q'' < (M.path i).length ∧
      (q = q' + 1 ∨ q' + 1 = (M.path i).length ∧ q = 0) ∧
      (q'' = q + 1 ∨ q + 1 = (M.path i).length ∧ q'' = 0) := by
  refine ⟨if q = 0 then (M.path i).length - 1 else q - 1,
    if q + 1 = (M.path i).length then 0 else q + 1, ?_⟩
  split_ifs <;> omega

/-- No segment of the layer reached next has more parallels than both neighbours. -/
theorem exists_outer_ge {p : ℕ} (hp : p < (M.path i).length) {l : TangleLayer r}
    (hl : T.layers[((M.path i)[p]).1]? = some l) (t X : ℕ)
    (hX : IsOuter l
      (belowMultiplicities u T.layers (cableBase mX) (M.reachedMultiplicity mX i p)
        ((M.path i)[p]).1)
      (aboveMultiplicities u T.layers (cableBase mX) (M.reachedMultiplicity mX i p)
        (((M.path i)[p]).1 + 1)) t X) :
    ∃ Y, IsOuter l
      (belowMultiplicities u T.layers (cableBase mX) (M.reachedMultiplicity mX i p)
        ((M.path i)[p]).1)
      (aboveMultiplicities u T.layers (cableBase mX) (M.reachedMultiplicity mX i p)
        (((M.path i)[p]).1 + 1)) t Y ∧
      M.reachedMultiplicity mX i p (((M.path i)[p]).1, t) ≤ Y := by
  set j := ((M.path i)[p]).1
  by_cases hm : (j, t) ∈ (M.path i).take p
  · obtain ⟨q, hq, e⟩ := List.mem_take_iff_getElem.1 hm
    have hqn : q < (M.path i).length := by omega
    obtain ⟨q', q'', hq', hq'', h', h''⟩ := M.exists_neighbours i hqn
    have hO := M.isOuter_path i (base := cableBase mX) (μ := M.reachedMultiplicity mX i p)
      hqn hq' hq'' h' h'' (l := l) (by rw [e]; exact hl)
    simp only [e] at hO
    have ht := M.reached_path mX i hqn p
    rw [e, if_pos (by omega)] at ht
    rcases Nat.eq_zero_or_pos q with rfl | hpos
    · refine ⟨_, (hO _).2 (Or.inr rfl), ?_⟩
      rw [ht, M.reached_path mX i hq'']
      by_cases hlt : q'' < p
      · simp [hlt]
      · -- the first two segments share an end, so they lie in different layers
        have hp1 : q'' = p := by omega
        subst hp1
        obtain ⟨σ, τ, hσ, hτ, hst⟩ := M.follows_path i hqn hp h''
        obtain ⟨m, m', -, -, hc⟩ := exists_slots_of_sharedEnd (s := (j, t))
          (fun he => by
            have := ((M.isCircuit i).1.2.1.getElem_inj_iff).1 (e.trans he)
            omega)
          (e ▸ hσ) hτ (Or.inr rfl) (Or.inl hst.symm)
        omega
    · refine ⟨_, (hO _).2 (Or.inl rfl), ?_⟩
      rw [ht, M.reached_path mX i hq', if_pos (by omega)]
  · refine ⟨X, hX, ?_⟩
    obtain ⟨σ, hσ⟩ : ∃ σ, (layerSegments l j)[t]? = some σ := by
      rcases hX with ⟨P, hP, -⟩ | ⟨P, hP, -⟩
      exacts [exists_segment_of_slot (map_bottomSlots l j) (List.mem_of_getElem? hP),
        exists_segment_of_slot (map_topSlots l j) (List.mem_of_getElem? hP)]
    simp only [reachedMultiplicity, segmentBase, (segmentAt_eq_some (s := (j, t))).2 ⟨l, hl, hσ⟩,
      Option.elim_some, if_neg hm, Nat.add_zero]
    exact le_of_isOuter T.isPath (M.isGrown_reached mX i p) hl hσ hX

variable (k : Type) [CommRing k] [Nontrivial k]

/-- **The words of one step**, from the block of the layer of the segment number `p`. -/
theorem isStepWord_level (ha : a ≤ mX i) {p : ℕ} (hp : p < (M.path i).length) {l : TangleLayer r}
    {j : ℕ} (hj : j = ((M.path i)[p]).1) (hl : T.layers[j]? = some l) :
    let μ := M.reachedMultiplicity mX i p
    let μ' := M.reachedMultiplicity mX i (p + 1)
    let base := cableBase mX
    let e := fun (ν : ℕ × ℕ → ℕ) (t : ℕ) =>
      ((layerSegments l j)[t]?).elim [] fun σ => parallelStrands (ν (j, t)) σ.strand
    let A := belowMultiplicities u T.layers base μ j
    let C := aboveMultiplicities u T.layers base μ (j + 1)
    belowMultiplicities u T.layers base μ' j = A ∧
      aboveMultiplicities u T.layers base μ' (j + 1) = C ∧
      let w := blockWord a (e μ) l (fun t => μ (j, t)) A C
      let w' := blockWord a (e μ') l (fun t => μ' (j, t)) A C
      IsStepWord k (M.stepDegree i p) A.sum w w' ∧
        (0 < p → p + 1 < (M.path i).length → WordMove A.sum w w') := by
  intro μ μ' base e A C
  subst hj
  set s := (M.path i)[p]
  have hoff : ∀ x, x.1 ≠ s.1 → μ' x = μ x := fun x hx => by
    simp only [μ, μ', reachedMultiplicity, mem_take_succ_iff hp hx]
  have hA : belowMultiplicities u T.layers base μ' s.1 = A := by
    simp only [A]
    cases hj : s.1 with
    | zero => rfl
    | succ j' => simp only [belowMultiplicities, hoff (j', _) (by simp [hj])]
  have hC : aboveMultiplicities u T.layers base μ' (s.1 + 1) = C := by
    simp only [C, aboveMultiplicities, hoff (s.1 + 1, _) (by simp)]
    rfl
  refine ⟨hA, hC, ?_⟩
  obtain ⟨σ, hσ, hc⟩ := (M.isCircuit i).1.2.2.1 s (List.getElem_mem hp)
  obtain ⟨l', hl', hseg⟩ := segmentAt_eq_some.1 hσ
  obtain rfl : l = l' := Option.some_injective _ (hl.symm.trans hl')
  have hs := (List.getElem?_eq_some_iff.1 hseg).1
  have hb : μ (s.1, s.2) = mX i := by
    simpa using M.reached_path mX i hp p
  have hμ' : (fun t => μ' (s.1, t)) =
      Function.update (fun t => μ (s.1, t)) s.2 (mX i + 2) := by
    funext t
    by_cases ht : t = s.2
    · subst ht
      rw [Function.update_self]
      simpa using M.reached_path mX i hp (p + 1)
    · have hne : (s.1, t) ≠ s := fun e => ht (congrArg Prod.snd e)
      rw [Function.update_of_ne ht]
      simp only [μ, μ', reachedMultiplicity, List.take_succ_eq_append_getElem hp,
        List.mem_append, List.mem_singleton]
      simp [s] at hne ⊢
      simp [hne]
  have hr := isRow_layer T.isPath (M.isGrown_reached mX i p) (a := a) ha hl
  have hr' := isRow_layer T.isPath (M.isGrown_reached mX i (p + 1)) (a := a) ha hl
  rw [hA, hC] at hr'
  obtain ⟨q', q'', hq', hq'', h', h''⟩ := M.exists_neighbours i hp
  have hO := M.isOuter_path i (base := base) (μ := μ) hp hq' hq'' h' h'' hl
  have e' : μ (M.path i)[q'] = mX i + if q' < p then 2 else 0 := M.reached_path mX i hq' p
  have e'' : μ (M.path i)[q''] = mX i + if q'' < p then 2 else 0 := M.reached_path mX i hq'' p
  have he : ∀ t < (layerSegments l s.1).length, (e μ t).length = μ (s.1, t) := fun t ht =>
    length_layerParallels ht
  have he' : ∀ t < (layerSegments l s.1).length,
      (e μ' t).length = Function.update (fun t => μ (s.1, t)) s.2 (mX i + 2) t := fun t ht =>
    (length_layerParallels ht).trans (congrFun hμ' t)
  obtain ⟨h₁, h₂, h₃⟩ := isStepWord_block (k := k) (A := A) (C := C)
    (μ := fun t => μ (s.1, t)) (s := s.2) l ha hb hs he he' hr.1 hr.2
    (hμ' ▸ hr'.1) (hμ' ▸ hr'.2)
    (fun X hX => by rcases (hO X).1 hX with rfl | rfl <;> [rw [e']; rw [e'']] <;> split_ifs <;> simp)
    (fun t X hX => M.exists_outer_ge mX i hp hl t X hX)
  rw [← hμ'] at h₁ h₂ h₃
  have hmid : 0 < p → p + 1 < (M.path i).length → _ := fun h₀ h₁ => h₃
    ((hO _).2 (Or.inr (by rw [e'', if_neg (by omega)]; rfl)))
    ((hO _).2 (Or.inl (by rw [e', if_pos (by omega)])))
  refine ⟨?_, fun h₀ h₁' => (hmid h₀ h₁').1⟩
  unfold stepDegree
  split_ifs with h₀ hn
  · exact h₁ fun X hX => by
      rcases (hO X).1 hX with rfl | rfl
      · rw [e', if_neg (by omega), Nat.add_zero]
      · rw [e'', if_neg (by omega), Nat.add_zero]
  · exact h₂ fun X hX => by
      rcases (hO X).1 hX with rfl | rfl
      · rw [e', if_pos (by omega)]
      · rw [e'', if_pos (by omega)]
  · exact (hmid (by omega) (by omega)).2

/-- The shift of a level moves with that of the component marked there. -/
theorem levelShift_add (δ : ℤ) (j : ℕ) :
    M.levelShift (fun c => -tX c + if c = i then δ else 0) j =
      M.levelShift (fun c => -tX c) j + if (M.point i).1 = j then δ else 0 := by
  have hsum : (if (M.point i).1 = j then δ else 0) =
      ∑ c, if (M.point c).1 = j then (if c = i then δ else 0) else 0 := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  rw [hsum, levelShift, levelShift, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => ?_
  split_ifs <;> simp

/-- **A step of the travelling turnbacks**, with any shifts at the marked point that differ only
when the segment reaches its level. -/
theorem exists_turnback_step (ha : a ≤ mX i) {p : ℕ} (hp : p < (M.path i).length) {δ δ' : ℤ}
    (hδ : δ = δ' ∨ p = 0 ∨ p + 1 = (M.path i).length) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : M.turnbackTower tX mX i ((M.path i).take p) a δ = pre ++ x :: y :: z :: post)
      (_ : M.turnbackTower tX mX i ((M.path i).take (p + 1)) a δ' =
        pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter u.length pre) [x', y', z'] =
        towerAfter (towerAfter u.length pre) [x, y, z]),
      pre.length = 2 * ((M.path i)[p]).1 ∧
      (δ - δ' = M.stepDegree i p →
        HasFreeHom (towerComplex k (towerAfter u.length pre) [x, y, z])
          (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z']))) ∧
      (δ' - δ = M.stepDegree i p →
        HasFreeHom (towerComplex k (towerAfter u.length pre) [x', y', z'])
          (castTop hB.symm (towerComplex k (towerAfter u.length pre) [x, y, z]))) ∧
      (0 < p → p + 1 < (M.path i).length → δ = δ' →
        Nonempty (toHtpy.obj (towerComplex k (towerAfter u.length pre) [x, y, z]).1 ≅
            toHtpy.obj (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])).1) ∧
          Nonempty (toHtpy.obj (towerComplex k (towerAfter u.length pre) [x', y', z']).1 ≅
            toHtpy.obj
              (castTop hB.symm (towerComplex k (towerAfter u.length pre) [x, y, z])).1)) := by
  set j := ((M.path i)[p]).1 with hj
  obtain ⟨hjl, hpt⟩ := M.path_layer i hp
  have hl : T.layers[j]? = some T.layers[j] := List.getElem?_eq_getElem hjl
  set μ := M.reachedMultiplicity mX i p
  set μ' := M.reachedMultiplicity mX i (p + 1)
  set base := cableBase mX
  set Q := fun d : ℤ => M.levelShift fun c => -tX c + if c = i then d else 0
  have hlev : δ = δ' ∨ (M.point i).1 = j ∨ (M.point i).1 = j + 1 := hδ.imp_right hpt
  have hμ : ∀ c t, c ≠ j → μ (c, t) = μ' (c, t) := fun c t hc => by
    simp only [μ, μ', reachedMultiplicity, mem_take_succ_iff hp (s := (c, t)) hc]
  have hQ : ∀ c, c ≠ j → c ≠ j + 1 → Q δ c = Q δ' c := fun c h₁ h₂ => by
    simp only [Q, M.levelShift_add]
    rcases hlev with rfl | h | h
    · rfl
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]
  obtain ⟨pre, post, hpre, h, h'⟩ := levelTower_surgery (u := u) (base := base) (μ := μ)
    (μ' := μ') (a := a) (q := Q δ) (q' := Q δ') hjl hμ hQ
  have hpre' : pre = (List.range j).flatMap (levelStages u T.layers base μ a (Q δ)) := by
    have e : levelTower u T.layers base μ a (Q δ) =
        (List.range (T.layers.length + 1)).flatMap (levelStages u T.layers base μ a (Q δ)) := rfl
    rw [h, range_eq_append_pair hjl, List.flatMap_append, List.append_assoc] at e
    exact (List.append_inj e (by
      rw [hpre, length_flatMap_levelStages _ _ _ _ hjl.le])).1
  have hn : towerAfter u.length pre = (belowMultiplicities u T.layers base μ j).sum := by
    rw [hpre']
    exact towerAfter_levels T.isPath (M.isGrown_reached mX i p) (i := i) ha rfl hjl.le
  obtain ⟨hA, hC, hw, hmv⟩ := M.isStepWord_level mX i k (a := a) ha hp rfl hl
  set x := junctionStage u T.layers base μ a (Q δ) j
  set y := layerStage μ T.layers[j] j
  set z := junctionStage u T.layers base μ a (Q δ) (j + 1)
  set x' := junctionStage u T.layers base μ' a (Q δ') j
  set y' := layerStage μ' T.layers[j] j
  set z' := junctionStage u T.layers base μ' a (Q δ') (j + 1)
  have hwrd := word_levelBlock T.isPath (base := base) (μ := μ) (a := a) (q := Q δ) hl
  have hwrd' := word_levelBlock T.isPath (base := base) (μ := μ') (a := a) (q := Q δ') hl
  rw [hA, hC] at hwrd'
  rw [← hn, ← hwrd, ← hwrd'] at hw
  have haft : ∀ (n : ℕ) (s₁ s₂ s₃ : TowerStage),
      towerAfter n [s₁, s₂, s₃] = wordAfter n (s₁.word ++ s₂.word ++ s₃.word) := fun n _ _ _ => by
    rw [wordAfter_append, wordAfter_append]; rfl
  have hca := wordAfter_levelBlock T.isPath (M.isGrown_reached mX i p) (a := a) ha
    (q := Q δ) hl
  have hca' := wordAfter_levelBlock T.isPath (M.isGrown_reached mX i (p + 1)) (a := a) ha
    (q := Q δ') hl
  rw [← hn] at hca
  rw [hA, hC, ← hn] at hca'
  have hB : towerAfter (towerAfter u.length pre) [x', y', z'] =
      towerAfter (towerAfter u.length pre) [x, y, z] := by
    rw [haft, haft]
    exact hca'.trans hca.symm
  obtain ⟨sh, sq⟩ := shift_levelBlock u T.layers base μ a (Q δ) T.layers[j] j
  obtain ⟨sh', sq'⟩ := shift_levelBlock u T.layers base μ' a (Q δ') T.layers[j] j
  have hdiff : Q δ j + Q δ (j + 1) - (Q δ' j + Q δ' (j + 1)) = δ - δ' := by
    simp only [Q, M.levelShift_add]
    rcases hlev with rfl | h₀ | h₀
    · simp
    · simp [h₀]
    · simp [h₀]
  refine ⟨pre, post, x, y, z, x', y', z', (M.turnbackTower_eq ..).trans (h.trans (by simp)),
    (M.turnbackTower_eq ..).trans (h'.trans (by simp)), hB, hpre, fun hd => ?_, fun hd => ?_,
    fun h₀ h₁ hd => ?_⟩
  · exact hasFreeHom_block hw rfl hB (haft _ _ _ _).symm
      ((haft _ _ _ _).symm.trans hB) (sh.trans sh'.symm) (by rw [sq, sq']; omega)
  · exact hasFreeHom_block hw.symm rfl hB.symm (haft _ _ _ _).symm
      ((haft _ _ _ _).symm.trans hB.symm) (sh'.trans sh.symm) (by rw [sq, sq']; omega)
  · have hm := hmv h₀ h₁
    rw [← hn, ← hwrd, ← hwrd'] at hm
    exact ⟨nonempty_iso_block hm rfl hB (haft _ _ _ _).symm (sh.trans sh'.symm)
        (by rw [sq, sq']; omega),
      nonempty_iso_block hm.symm rfl hB.symm (haft _ _ _ _).symm (sh'.trans sh.symm)
        (by rw [sq, sq']; omega)⟩

variable {tY : Fin r → ℤ} {mY : Fin r → ℕ}

/-- **Every step of a birth**: three stages change at the place of the movie, the classes of maps
between them are free on one, and in between the ends they are isomorphic. -/
theorem exists_birth_step (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c) {p : ℕ} (hp : p < (M.path i).length) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : M.birthTower tX tY mX mY i a p = pre ++ x :: y :: z :: post)
      (_ : M.birthTower tX tY mX mY i a (p + 1) = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter u.length pre) [x', y', z'] =
        towerAfter (towerAfter u.length pre) [x, y, z]),
      pre.length = 2 * (((M.path i)[p]?).getD (0, 0)).1 ∧
      HasFreeHom (towerComplex k (towerAfter u.length pre) [x, y, z])
        (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])) ∧
      (0 < p → p + 1 < (M.path i).length →
        Nonempty (toHtpy.obj (towerComplex k (towerAfter u.length pre) [x, y, z]).1 ≅
          toHtpy.obj (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])).1)) := by
  let δ : ℕ → ℤ := fun t => if t = 0 then 0 else if (M.path i).length ≤ t then 0 else -1
  have hB : ∀ t, t ≤ (M.path i).length → M.birthTower tX tY mX mY i a t =
      M.turnbackTower tX mX i ((M.path i).take t) a (δ t) := by
    intro t ht
    rw [birthTower]
    split_ifs with h0 h1
    · subst h0
      simpa [δ] using (M.turnbackTower_nil tX mX i a).symm
    · rw [List.take_of_length_le h1,
        M.turnbackTower_path tX mX i a hi hne (δ := δ t) (by simp [δ, h1, hti]), turnbackTower_nil]
    · simp [δ, h0, h1]
  have h2 := M.one_lt_length_path i
  obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB', hpre, hbirth, -, hiso⟩ :=
    M.exists_turnback_step tX mX i k ha hp (δ := δ p) (δ' := δ (p + 1))
      (by simp only [δ, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega)
  refine ⟨pre, post, x, y, z, x', y', z', (hB p hp.le).trans e, (hB (p + 1) hp).trans e', hB',
    by simpa [hp] using hpre, hbirth ?_, fun h₀ h₁ => (hiso h₀ h₁ ?_).1⟩
  · simp only [δ, stepDegree, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega
  · simp only [δ, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega

/-- **Every step of a death**: the birth run backwards. -/
theorem exists_death_step (ha : a ≤ mX i) (hi : mY i = mX i + 2) (hti : tY i = tX i)
    (hne : ∀ c, c ≠ i → tY c = tX c ∧ mY c = mX c) {p : ℕ} (hp : p < (M.path i).length) :
    ∃ (pre post : List TowerStage) (x y z x' y' z' : TowerStage)
      (_ : M.deathTower tY tX mY mX i a p = pre ++ x :: y :: z :: post)
      (_ : M.deathTower tY tX mY mX i a (p + 1) = pre ++ x' :: y' :: z' :: post)
      (hB : towerAfter (towerAfter u.length pre) [x', y', z'] =
        towerAfter (towerAfter u.length pre) [x, y, z]),
      pre.length = 2 * (((M.path i)[(M.path i).length - 1 - p]?).getD (0, 0)).1 ∧
      HasFreeHom (towerComplex k (towerAfter u.length pre) [x, y, z])
        (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])) ∧
      (0 < p → p + 1 < (M.path i).length →
        Nonempty (toHtpy.obj (towerComplex k (towerAfter u.length pre) [x, y, z]).1 ≅
          toHtpy.obj (castTop hB (towerComplex k (towerAfter u.length pre) [x', y', z'])).1)) := by
  let δ : ℕ → ℤ := fun t => if t = 0 then 0 else if (M.path i).length ≤ t then 0 else 1
  have hD : ∀ t, t ≤ (M.path i).length → M.deathTower tY tX mY mX i a t =
      M.turnbackTower tX mX i ((M.path i).take ((M.path i).length - t)) a (δ t) := by
    intro t ht
    rw [deathTower]
    split_ifs with h0 h1
    · subst h0
      rw [Nat.sub_zero, List.take_length,
        M.turnbackTower_path tX mX i a hi hne (δ := δ 0) (by simp [δ, hti]), turnbackTower_nil]
    · rw [Nat.sub_eq_zero_of_le h1, List.take_zero]
      simpa [δ, h1] using (M.turnbackTower_nil tX mX i a).symm
    · simp [δ, h0, h1]
  have h2 := M.one_lt_length_path i
  set q := (M.path i).length - 1 - p
  have hq : q < (M.path i).length := by omega
  obtain ⟨pre, post, x, y, z, x', y', z', e, e', hB', hpre, -, hdeath, hiso⟩ :=
    M.exists_turnback_step tX mX i k ha hq (δ := δ (p + 1)) (δ' := δ p)
      (by simp only [δ, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega)
  refine ⟨pre, post, x', y', z', x, y, z, ?_, ?_, hB'.symm, by simpa [hq] using hpre,
    hdeath ?_, fun h₀ h₁ => (hiso (by omega) (by omega) ?_).2⟩
  · rw [hD p hp.le, show (M.path i).length - p = q + 1 by omega, e']
  · rw [hD (p + 1) hp, show (M.path i).length - (p + 1) = q by omega, e]
  · simp only [δ, stepDegree, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega
  · simp only [δ, Nat.add_one_ne_zero, if_false]; split_ifs <;> omega

end FoamCat.TangleMarking

end
