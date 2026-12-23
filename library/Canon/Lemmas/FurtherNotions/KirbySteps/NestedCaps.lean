/-
Framed tangles of nested caps between vertical lines.
-/
import Canon.Lemmas.FurtherNotions.KirbyErase.Shapes
import Canon.Lemmas.FurtherNotions.KirbyHandles.StrandPasses
import Canon.Lemmas.FurtherNotions.KirbySteps.DrawnStack
import Canon.Lemmas.Tangle.BendMap

/-!
# Nested caps between vertical lines

Plane curves that rise to one turning point and fall from there on, one inside the other, form a
framed tangle with the blackboard framing, which is drawn by nested maxima.  The images of vertical
lines under the bend of a strip are such curves, and there is room for them between vertical lines.

## Main definitions

* `FurtherNotions.KirbySteps.IsNest`: nested caps.
* `FurtherNotions.KirbySteps.IsNest.tangle`: their framed tangle.

## Main results

* `FurtherNotions.KirbySteps.IsNest.draws_tangle`: nested caps are drawn by nested maxima.
* `FurtherNotions.KirbySteps.isNest_bendMap`: vertical lines that are bent over are nested caps.
* `FurtherNotions.KirbySteps.exists_draws_bent`: bent lines between vertical lines.
-/

open Set TangleB TangleB.Curve CategoryTheory MonoidalCategory Autonomous Autonomous.WordCat
open FurtherNotions.KirbyErase FurtherNotions.KirbyHandles FurtherNotions.KirbyHandles.Undotted
open scoped ContDiff

noncomputable section

namespace FurtherNotions.KirbySteps

/-- **Nested maxima**, read from the innermost one on. -/
theorem drawsClass_maxima : ∀ {n : ℕ} {s : Fin n → Slab RibbonCat.sig}
    (_ : ∀ j : Fin n, ∃ L R : List Bool, L.length = j ∧ R.length = j ∧ s j = ⟨L, .cap true, R⟩)
    {v : List Bool} (hp : IsPath v ((List.finRange n).reverse.map s) []) {A : Undotted}
    (hA : A = bundle n ⊗ bundle n),
    DrawsClass (eqToHom hA ≫ maxima n) (FT.classFunctor.map (RibbonCat.ofWord _ hp))
  | 0, s, hs, v, hp, A, hA => by
    subst hA
    obtain rfl : v = [] := hp
    rw [eqToHom_refl, Category.id_comp]
    exact (FT.classFunctor.map_id _).symm ▸ DrawsClass.id []
  | n + 1, s, hs, v, hp, A, hA => by
    have e : (List.finRange (n + 1)).reverse.map s = s (Fin.last n) ::
        (List.finRange n).reverse.map fun i => s i.castSucc := by
      rw [List.finRange_succ_last, List.reverse_append, ← List.map_reverse]
      simp
    obtain ⟨L, R, hL, hR, hs'⟩ := hs (Fin.last n)
    have hp' := hp
    rw [e, hs'] at hp'
    obtain ⟨rfl, hp2⟩ := hp'
    have hc := DrawsClass.slab (T := capOne) (g := .cap true)
      ((FT.classFunctor_map_cap true).symm ▸ DrawsClass.cap true) L R ⟨rfl, rfl⟩
    rw [hL, hR, Fin.val_last] at hc
    have hm := drawsClass_maxima (s := fun i => s i.castSucc) (fun j => hs j.castSucc) hp2
      (A := bundle n ⊗ 𝟙_ Undotted ⊗ bundle n)
      (congrArg PROB.Presented.mk (show n + (0 + n) = n + n by omega))
    obtain rfl : A = bundle n ⊗ (bundle 1 ⊗ bundle 1) ⊗ bundle n :=
      hA.trans (congrArg PROB.Presented.mk (show n + 1 + (n + 1) = n + (1 + 1 + n) by omega))
    convert (DrawsClass.cons hp2 hc hm).ofWord_congr ((e.trans (by rw [hs'])).symm) rfl rfl using 1
    rw [maxima, innerCap, whisker_assoc, PROB.Presented.associator_eq, PROB.Presented.associator_eq]
    simp

variable {n : ℕ} {w H : ℝ} {γ : Fin n → ℝ → ℝ × ℝ}

/-- The plane curves `γ j`, on the unit interval, are nested caps over the line `z = 0` between the
abscissas `0` and `w`, the first one outside: each of them rises up to the parameter `1 / 2` and
falls from there on. -/
structure IsNest (w : ℝ) (γ : Fin n → ℝ → ℝ × ℝ) : Prop where
  contDiff : ∀ j, ContDiff ℝ ∞ (γ j)
  mem : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (γ j t).1 ∈ Ioo 0 w
  ends : ∀ j, (γ j 0).2 = 0 ∧ (γ j 1).2 = 0
  vertical : ∀ j t, t ≤ 1 / 3 ∨ 2 / 3 ≤ t → (deriv (γ j) t).1 = 0
  up : ∀ j, ∀ t < 1 / 2, 0 < (deriv (γ j) t).2
  down : ∀ j t, 1 / 2 < t → (deriv (γ j) t).2 < 0
  turn : ∀ j, 0 < (deriv (γ j) (1 / 2)).1 ∧ (deriv (γ j) (1 / 2)).2 = 0 ∧
    iteratedDeriv 2 (fun t => (γ j t).2) (1 / 2) < 0
  top : ∀ i j, i < j → (γ j (1 / 2)).2 < (γ i (1 / 2)).2
  left : ∀ i j t t', i < j ∨ i = j ∧ 1 / 2 < t' → t < 1 / 2 → (γ i t).2 = (γ j t').2 →
    (γ i t).1 < (γ j t').1
  right : ∀ i j t t', i < j ∨ i = j ∧ t' < 1 / 2 → 1 / 2 < t → (γ i t).2 = (γ j t').2 →
    (γ j t').1 < (γ i t).1

namespace IsNest

variable (hγ : IsNest w γ)

include hγ

/-- A cap rises up to the parameter `1 / 2`. -/
theorem strictMonoOn (j : Fin n) : StrictMonoOn (fun t => (γ j t).2) (Iic (1 / 2)) := by
  have h1 : ∀ t, HasDerivAt (fun t => (γ j t).2) (deriv (γ j) t).2 t := fun t =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t
      ((hγ.contDiff j).differentiable (by simp) t).hasDerivAt
  refine strictMonoOn_of_deriv_pos (convex_Iic _)
    (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Iic] at ht
  rw [(h1 t).deriv]
  exact hγ.up j t ht

/-- A cap falls from the parameter `1 / 2` on. -/
theorem strictAntiOn (j : Fin n) : StrictAntiOn (fun t => (γ j t).2) (Ici (1 / 2)) := by
  have h1 : ∀ t, HasDerivAt (fun t => (γ j t).2) (deriv (γ j) t).2 t := fun t =>
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t
      ((hγ.contDiff j).differentiable (by simp) t).hasDerivAt
  refine strictAntiOn_of_deriv_neg (convex_Ici _)
    (fun t _ => (h1 t).continuousAt.continuousWithinAt) fun t ht => ?_
  rw [interior_Ici] at ht
  rw [(h1 t).deriv]
  exact hγ.down j t ht

/-- A cap does not rise above its turning point. -/
theorem snd_lt_top (j : Fin n) {t : ℝ} (ht : t ≠ 1 / 2) : (γ j t).2 < (γ j (1 / 2)).2 := by
  obtain ht | ht := ht.lt_or_gt
  · exact hγ.strictMonoOn j (le_of_lt ht) self_mem_Iic ht
  · exact hγ.strictAntiOn j self_mem_Ici (le_of_lt ht) ht

/-- The caps do not meet. -/
theorem eq_of_eq {i j : Fin n} {t t' : ℝ} (h : γ i t = γ j t') : i = j ∧ t = t' := by
  have key : ∀ {i j : Fin n} {t t' : ℝ}, i < j → γ i t ≠ γ j t' := by
    intro i j t t' hij h
    have hz := congrArg Prod.snd h
    have hx := congrArg Prod.fst h
    obtain ht | rfl | ht := lt_trichotomy t (1 / 2)
    · exact (hγ.left i j t t' (Or.inl hij) ht hz).ne hx
    · obtain h1 | h1 := eq_or_ne t' (1 / 2)
      · exact (hγ.top i j hij).ne (h1 ▸ hz).symm
      · exact ((hγ.snd_lt_top j h1).trans (hγ.top i j hij)).ne hz.symm
    · exact (hγ.right i j t t' (Or.inl hij) ht hz).ne' hx
  obtain hij | rfl | hij := lt_trichotomy i j
  · exact (key hij h).elim
  · refine ⟨rfl, ?_⟩
    have hz := congrArg Prod.snd h
    have hx := congrArg Prod.fst h
    obtain ht | rfl | ht := lt_trichotomy t (1 / 2)
    · obtain h1 | h1 := le_or_gt t' (1 / 2)
      · exact (hγ.strictMonoOn i).injOn (le_of_lt ht) h1 hz
      · exact ((hγ.left i i t t' (Or.inr ⟨rfl, h1⟩) ht hz).ne hx).elim
    · by_contra h1
      exact (hγ.snd_lt_top i (Ne.symm h1)).ne' hz
    · obtain h1 | h1 := lt_or_ge t' (1 / 2)
      · exact ((hγ.right i i t t' (Or.inr ⟨rfl, h1⟩) ht hz).ne' hx).elim
      · exact (hγ.strictAntiOn i).injOn (le_of_lt ht) h1 hz
  · exact (key hij h.symm).elim

/-- Inside the unit interval a cap lies above the line. -/
theorem snd_pos (j : Fin n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) : 0 < (γ j t).2 := by
  obtain h | h := le_total t (1 / 2)
  · exact (hγ.ends j).1 ▸ hγ.strictMonoOn j (by norm_num) h ht.1
  · exact (hγ.ends j).2 ▸ hγ.strictAntiOn j h (by norm_num) ht.2

/-- The derivative of a cap, as a curve in space. -/
theorem hasDerivAt (j : Fin n) (t : ℝ) : HasDerivAt (fun t => ((γ j t).1, (0 : ℝ), (γ j t).2))
    ((deriv (γ j) t).1, 0, (deriv (γ j) t).2) t := by
  have h := ((hγ.contDiff j).differentiable (by simp) t).hasDerivAt
  exact (((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t h).prodMk
    ((hasDerivAt_const _ _).prodMk
      (((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t h))

/-- **The framed tangle of nested caps.** -/
def tangle (hw : 0 < w) (hH : 0 < H) (hh : ∀ j, (γ j (1 / 2)).2 < H) : FramedTangleB n 0 where
  width := w
  height := H
  width_pos := hw
  height_pos := hH
  arc j t := ((γ j t).1, 0, (γ j t).2)
  circle j := j.elim0
  arc_contDiff j := (hγ.contDiff j).fst.prodMk (contDiff_const.prodMk (hγ.contDiff j).snd)
  circle_contDiff j := j.elim0
  circle_periodic j := j.elim0
  arc_deriv_ne_zero j t _ e := by
    rw [(hγ.hasDerivAt j t).deriv] at e
    have h1 : (deriv (γ j) t).1 = 0 := congrArg Prod.fst e
    have h2 : (deriv (γ j) t).2 = 0 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
    obtain ht | rfl | ht := lt_trichotomy t (1 / 2)
    · exact (hγ.up j t ht).ne' h2
    · exact (hγ.turn j).1.ne' h1
    · exact (hγ.down j t ht).ne h2
  circle_deriv_ne_zero j := j.elim0
  arc_injective i j t _ t' _ e := hγ.eq_of_eq (Prod.ext
    (congrArg (fun p : ℝ × ℝ × ℝ => p.1) e) (congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e))
  circle_injective j := j.elim0
  arc_ne_circle _ j := j.elim0
  arc_mem_openBox j t ht := by
    have h1 := hγ.mem j t (Ioo_subset_Icc_self ht)
    refine ⟨h1.1, h1.2, by norm_num, by norm_num, hγ.snd_pos j ht, ?_⟩
    obtain rfl | h := eq_or_ne t (1 / 2)
    · exact hh j
    · exact (hγ.snd_lt_top j h).trans (hh j)
  circle_mem_openBox j := j.elim0
  arc_zero_mem j := by
    have h1 := hγ.mem j 0 (left_mem_Icc.2 zero_le_one)
    exact ⟨h1.1, h1.2, rfl, Or.inl (hγ.ends j).1⟩
  arc_one_mem j := by
    have h1 := hγ.mem j 1 (right_mem_Icc.2 zero_le_one)
    exact ⟨h1.1, h1.2, rfl, Or.inl (hγ.ends j).2⟩
  arcFrame _ _ := (0, -1, 0)
  circleFrame _ _ := (0, -1, 0)
  arcFrame_not_tangent j t _ c e := by
    rw [(hγ.hasDerivAt j t).deriv] at e
    have := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) e
    simp at this
  arcFrame_zero _ := rfl
  arcFrame_one _ := rfl
  arcFrame_contDiff _ := contDiff_const
  circleFrame_not_tangent j := j.elim0
  circleFrame_periodic j := j.elim0
  circleFrame_contDiff j := j.elim0

variable (hw : 0 < w) (hH : 0 < H) (hh : ∀ j, (γ j (1 / 2)).2 < H)

/-- The framed tangle of nested caps has the blackboard framing. -/
theorem isBlackboard_tangle : (hγ.tangle hw hH hh).IsBlackboard :=
  ⟨fun _ _ _ => rfl, fun j => j.elim0⟩

/-- The framed tangle of nested caps has vertical ends. -/
theorem hasVerticalEnds_tangle : (hγ.tangle hw hH hh).toTangleB.HasVerticalEnds := fun j => by
  refine ⟨1 / 3, by norm_num, fun t ht => ?_⟩
  change (deriv (fun t => ((γ j t).1, (0 : ℝ), (γ j t).2)) t).1 = 0 ∧
    (deriv (fun t => ((γ j t).1, (0 : ℝ), (γ j t).2)) t).2.1 = 0
  rw [(hγ.hasDerivAt j t).deriv]
  exact ⟨hγ.vertical j t (ht.imp (fun h => h.2) fun h => by linarith [h.1]), rfl⟩

/-- The points of the caps with their velocities. -/
theorem mem_jets_iff {q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ)} :
    q ∈ (hγ.tangle hw hH hh).toTangleB.jets ↔ ∃ j, ∃ t ∈ Icc (0 : ℝ) 1,
      q = (((γ j t).1, 0, (γ j t).2), ((deriv (γ j) t).1, 0, (deriv (γ j) t).2)) := by
  constructor
  · rintro (⟨j, t, ht, e⟩ | ⟨j, -⟩)
    · exact ⟨j, t, ht, e.trans (congrArg (Prod.mk _) (hγ.hasDerivAt j t).deriv)⟩
    · exact j.elim0
  · rintro ⟨j, t, ht, e⟩
    exact Or.inl ⟨j, t, ht, e.trans (congrArg (Prod.mk _) (hγ.hasDerivAt j t).deriv).symm⟩

/-- Before the parameter `1 / 2` a cap takes every height below that of its top. -/
theorem exists_left (j : Fin n) {z : ℝ} (hz : 0 ≤ z) (hz' : z < (γ j (1 / 2)).2) :
    ∃ t ∈ Ico (0 : ℝ) (1 / 2), (γ j t).2 = z := by
  have hc : ContinuousOn (fun t => (γ j t).2) (Icc 0 (1 / 2)) :=
    (hγ.contDiff j).continuous.snd.continuousOn
  obtain ⟨t, ht, e⟩ := intermediate_value_Ico (by norm_num) hc
    (show z ∈ Ico (γ j 0).2 (γ j (1 / 2)).2 from ⟨(hγ.ends j).1.trans_le hz, hz'⟩)
  exact ⟨t, ht, e⟩

/-- After the parameter `1 / 2` a cap takes every height below that of its top. -/
theorem exists_right (j : Fin n) {z : ℝ} (hz : 0 ≤ z) (hz' : z < (γ j (1 / 2)).2) :
    ∃ t ∈ Ioc (1 / 2 : ℝ) 1, (γ j t).2 = z := by
  have hc : ContinuousOn (fun t => (γ j t).2) (Icc (1 / 2) 1) :=
    (hγ.contDiff j).continuous.snd.continuousOn
  obtain ⟨t, ht, e⟩ := intermediate_value_Ioc' (by norm_num) hc
    (show z ∈ Ico (γ j 1).2 (γ j (1 / 2)).2 from ⟨(hγ.ends j).2.trans_le hz, hz'⟩)
  exact ⟨t, ht, e⟩

/-- **The level of a turning point.**  On both sides of the turning point of the cap `j` there are
as many strands as there are caps outside. -/
theorem exists_isLayerAt (j : Fin n) : ∃ L R : List Bool, L.length = j ∧ R.length = j ∧
    (hγ.tangle hw hH hh).toTangleB.IsLayerAt 0 w (γ j (1 / 2)).2 ⟨L, .cap true, R⟩ := by
  set T := (hγ.tangle hw hH hh).toTangleB with hT
  have hz : 0 < (γ j (1 / 2)).2 := hγ.snd_pos j (by norm_num)
  have hcast : ∀ i : Fin j, Fin.castLE j.2.le i < j := fun i => i.2
  choose a ha ha' using fun i : Fin j =>
    hγ.exists_left (Fin.castLE j.2.le i) hz.le (hγ.top _ j (hcast i))
  choose b hb hb' using fun i : Fin j =>
    hγ.exists_right (Fin.castLE j.2.le i) hz.le (hγ.top _ j (hcast i))
  let jet : Fin n → ℝ → (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) := fun i t =>
    (((γ i t).1, 0, (γ i t).2), ((deriv (γ i) t).1, 0, (deriv (γ i) t).2))
  have hjet : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, jet i t ∈ T.jets := fun i t ht =>
    (hγ.mem_jets_iff hw hH hh).2 ⟨i, t, ht, rfl⟩
  have hx := hγ.mem j (1 / 2) (by norm_num)
  -- a point at this level
  have key : ∀ i t, (γ i t).2 = (γ j (1 / 2)).2 → i < j ∨ i = j ∧ t = 1 / 2 := by
    intro i t e
    obtain h | rfl | h := lt_trichotomy i j
    · exact Or.inl h
    · refine Or.inr ⟨rfl, ?_⟩
      by_contra h
      exact (hγ.snd_lt_top i h).ne e
    · obtain rfl | h1 := eq_or_ne t (1 / 2)
      · exact ((hγ.top j i h).ne e).elim
      · exact (((hγ.snd_lt_top i h1).trans (hγ.top j i h)).ne e).elim
  refine ⟨jetSigns (List.ofFn fun i => jet (Fin.castLE j.2.le i) (a i)),
    jetSigns (List.ofFn fun i : Fin j => jet (Fin.castLE j.2.le i.rev) (b i.rev)),
    by simp [jetSigns], by simp [jetSigns], T.isClearLevel_zero_width _, (γ j (1 / 2)).1, hx.1,
    hx.2, ?_, ⟨_, fun q => ?_, ?_, ?_, rfl⟩, ⟨_, fun q => ?_, ?_, ?_, rfl⟩⟩
  · have hd := (hγ.hasDerivAt j (1 / 2)).deriv
    have hd' : deriv (T.comp (Sum.inl j)) (1 / 2) =
      ((deriv (γ j) (1 / 2)).1, 0, (deriv (γ j) (1 / 2)).2) := hd
    refine ⟨Sum.inl j, 1 / 2, by norm_num [familyDomain], rfl, ?_, ?_, ?_, ?_, fun q hq e => ?_⟩
    · rw [hd']
      exact (hγ.turn j).2.1
    · exact (hγ.turn j).2.2
    · rw [hd']
      exact (hγ.turn j).1.ne'
    · rw [hd']
      simpa using (hγ.turn j).1
    · obtain ⟨i, t, ht, rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq
      obtain ⟨rfl, rfl⟩ := hγ.eq_of_eq (i := i) (j := j) (t := t) (t' := 1 / 2) e
      rfl
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨hjet _ _ ⟨(ha i).1, by linarith [(ha i).2]⟩, ha' i, ?_, ?_⟩
      · exact (hγ.mem _ _ ⟨(ha i).1, by linarith [(ha i).2]⟩).1
      · exact hγ.left _ j _ _ (Or.inl (hcast i)) (ha i).2 (ha' i)
    · rintro ⟨hq, hqz, h0, h1⟩
      obtain ⟨i, t, ht, rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq
      obtain hi | ⟨rfl, rfl⟩ := key i t hqz
      · obtain h2 | rfl | h2 := lt_trichotomy t (1 / 2)
        · refine ⟨⟨i, hi⟩, ?_⟩
          have e := (hγ.strictMonoOn i).injOn (le_of_lt (ha ⟨i, hi⟩).2) (le_of_lt h2)
            ((ha' ⟨i, hi⟩).trans hqz.symm)
          exact congrArg (jet i) e
        · exact ((hγ.top i j hi).ne' hqz).elim
        · exact (h1.not_gt (hγ.right i j t _ (Or.inl hi) h2 hqz)).elim
      · exact (lt_irrefl _ h1).elim
  · rw [List.pairwise_ofFn]
    exact fun i i' hi => hγ.left _ _ _ _ (Or.inl hi) (ha i).2 ((ha' i).trans (ha' i').symm)
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact (hγ.up _ _ (ha i).2).ne'
  · rw [List.mem_ofFn]
    constructor
    · rintro ⟨i, rfl⟩
      refine ⟨hjet _ _ ⟨by linarith [(hb i.rev).1], (hb i.rev).2⟩, hb' i.rev, ?_, ?_⟩
      · exact hγ.right _ j _ _ (Or.inl (hcast i.rev)) (hb i.rev).1 (hb' i.rev)
      · exact (hγ.mem _ _ ⟨by linarith [(hb i.rev).1], (hb i.rev).2⟩).2
    · rintro ⟨hq, hqz, h0, h1⟩
      obtain ⟨i, t, ht, rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq
      obtain hi | ⟨rfl, rfl⟩ := key i t hqz
      · obtain h2 | rfl | h2 := lt_trichotomy t (1 / 2)
        · exact (h0.not_gt (hγ.left i j t _ (Or.inl hi) h2 hqz)).elim
        · exact ((hγ.top i j hi).ne' hqz).elim
        · refine ⟨Fin.rev ⟨i, hi⟩, ?_⟩
          have e := (hγ.strictAntiOn i).injOn (le_of_lt (hb ⟨i, hi⟩).1) (le_of_lt h2)
            ((hb' ⟨i, hi⟩).trans hqz.symm)
          rw [Fin.rev_rev]
          exact congrArg (jet i) e
      · exact (lt_irrefl _ h0).elim
  · rw [List.pairwise_ofFn]
    exact fun i i' hi => hγ.right _ _ _ _ (Or.inl (Fin.rev_lt_rev.2 hi)) (hb i'.rev).1
      ((hb' i'.rev).trans (hb' i.rev).symm)
  · intro q hq
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hq
    exact (hγ.down _ _ (hb i.rev).1).ne

/-- A level without turning points is regular. -/
theorem exists_isLevelWord {z : ℝ} (hz : ∀ j, (γ j (1 / 2)).2 ≠ z) :
    ∃ l, (hγ.tangle hw hH hh).toTangleB.IsLevelWord 0 w z l := by
  set T := (hγ.tangle hw hH hh).toTangleB with hT
  have hreg : ∀ q ∈ T.jets, q.1.2.2 = z → q.2.2.2 ≠ 0 := fun q hq e => by
    obtain ⟨i, t, ht, rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq
    obtain h2 | rfl | h2 := lt_trichotomy t (1 / 2)
    · exact (hγ.up i t h2).ne'
    · exact (hz i e).elim
    · exact (hγ.down i t h2).ne
  refine exists_isLevelWord_of_finite (T.isClearLevel_zero_width z)
    ((T.finite_jets_height_eq_of_nondegenerate fun κ t ht e h => ?_).subset fun q hq =>
      ⟨hq.1, hq.2.1⟩) (fun q hq => hreg q hq.1 hq.2.1) fun q hq q' hq' e => ?_
  · exact (hreg _ (T.mem_jets_iff_comp.2 ⟨κ, t, ht, rfl⟩) e h).elim
  · obtain ⟨i, t, ht, rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq.1
    obtain ⟨i', t', ht', rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq'.1
    obtain ⟨rfl, rfl⟩ := hγ.eq_of_eq (i := i) (j := i') (t := t) (t' := t')
      (Prod.ext e (hq.2.1.trans hq'.2.1.symm))
    rfl

/-- The diagram of nested caps is a word of maxima. -/
theorem exists_isMorseWord : ∃ s : Fin n → Slab RibbonCat.sig,
    (∀ j : Fin n, ∃ L R : List Bool, L.length = j ∧ R.length = j ∧ s j = ⟨L, .cap true, R⟩) ∧
      (hγ.tangle hw hH hh).toTangleB.IsMorseWord ((List.finRange n).reverse.map s) := by
  choose L R hL hR h using hγ.exists_isLayerAt hw hH hh
  refine ⟨fun j => ⟨L j, .cap true, R j⟩, fun j => ⟨L j, R j, hL j, hR j, rfl⟩,
    isWordIn_of_forall₂_isLayerAt (zs := (List.finRange n).reverse.map fun j => (γ j (1 / 2)).2)
      ?_ (fun z hz => ?_) ?_ fun z _ hz => hγ.exists_isLevelWord hw hH hh fun j e =>
        hz (List.mem_map.2 ⟨j, by simp, e⟩)⟩
  · rw [List.pairwise_map, List.pairwise_reverse]
    exact (List.pairwise_lt_finRange n).imp fun h => hγ.top _ _ h
  · obtain ⟨j, -, rfl⟩ := List.mem_map.1 hz
    exact ⟨hγ.snd_pos j (by norm_num), hh j⟩
  · rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
    exact fun j _ => h j

/-- **Nested maxima draw nested caps.** -/
theorem draws_tangle : Draws (maxima n) (hγ.tangle hw hH hh) := by
  obtain ⟨s, hs, hW⟩ := hγ.exists_isMorseWord hw hH hh
  set T := hγ.tangle hw hH hh with hT
  have htop : T.topWord = [] := by
    refine (IsLevelWord.eq_topWord (l := []) ⟨T.toTangleB.isClearLevel_zero_width _, [],
      fun q => ?_, .nil, by simp, rfl⟩).symm
    simp only [List.not_mem_nil, false_iff]
    rintro ⟨hq, e, -⟩
    obtain ⟨j, t, -, rfl⟩ := (hγ.mem_jets_iff hw hH hh).1 hq
    obtain rfl | h := eq_or_ne t (1 / 2)
    · exact (hh j).ne e
    · exact ((hγ.snd_lt_top j h).trans (hh j)).ne e
  have hp : IsPath T.botWord ((List.finRange n).reverse.map s) [] := htop ▸ hW.isPath
  have h := drawsClass_maxima hs hp rfl
  rw [eqToHom_refl, Category.id_comp] at h
  exact h.draws (FramedHom.stacking.isClassOf_wordClass_of_botWord_eq _ _
    (hγ.isBlackboard_tangle hw hH hh) (hγ.hasVerticalEnds_tangle hw hH hh) hW hp rfl)

end IsNest

/-! ### Bent lines -/

variable {f : ℝ → ℝ} {C r r' t t' u : ℝ}

/-- The velocity of a vertical line that is bent over. -/
theorem hasDerivAt_bendMap (hf : IsIncrDiffeo f) (C x t : ℝ) :
    HasDerivAt (fun t => bendMap f C (x, t)) (fderiv ℝ (bendMap f C) (x, t) (0, 1)) t :=
  ((contDiff_bendMap hf.contDiff C).differentiable (by simp) (x, t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t x).prodMk (hasDerivAt_id t))

/-- Of two bent lines, the one further away from the centre is further to the left at each level
before the turning point. -/
theorem mul_cos_lt_mul_cos (hr : 0 < r) (hr' : 0 < r') (h : r' < r ∨ 1 / 2 < t') (ht : t < 1 / 2)
    (e : smoothHump t + r * Real.sin (Real.pi * smoothStep t) =
      smoothHump t' + r' * Real.sin (Real.pi * smoothStep t')) :
    r' * Real.cos (Real.pi * smoothStep t') < r * Real.cos (Real.pi * smoothStep t) := by
  have h1 := mul_pos hr (cos_bendAngle_pos ht)
  obtain ht' | ht' := le_or_gt (1 / 2) t'
  · refine lt_of_le_of_lt ?_ h1
    refine mul_nonpos_of_nonneg_of_nonpos hr'.le ?_
    obtain rfl | ht' := ht'.eq_or_lt
    · exact cos_bendAngle_half.le
    · exact (cos_bendAngle_neg ht').le
  have h := h.resolve_right (by linarith)
  by_contra hc
  have hcos : Real.cos (Real.pi * smoothStep t) < Real.cos (Real.pi * smoothStep t') := by
    by_contra hcos
    have h2 := mul_lt_mul_of_pos_right h (cos_bendAngle_pos ht)
    have h3 := mul_le_mul_of_nonneg_left (not_lt.1 hcos) hr'.le
    linarith
  have htt : t' < t := by
    by_contra htt
    have h2 := Real.cos_le_cos_of_nonneg_of_le_pi (bendAngle_mem t).1 (bendAngle_mem t').2
      (mul_le_mul_of_nonneg_left (smoothStep_monotone (not_lt.1 htt)) Real.pi_pos.le)
    linarith
  have h2 := smoothHump_le_of_le_half htt.le ht.le
  have h3 : Real.sin (Real.pi * smoothStep t') < Real.sin (Real.pi * smoothStep t) := by
    have h4 := Real.sin_sq_add_cos_sq (Real.pi * smoothStep t)
    have h5 := Real.sin_sq_add_cos_sq (Real.pi * smoothStep t')
    have h6 := cos_bendAngle_pos ht
    refine lt_of_pow_lt_pow_left₀ 2 (sin_bendAngle_nonneg t) ?_
    nlinarith
  have h4 := sin_bendAngle_nonneg t'
  nlinarith

/-- **Vertical lines that are bent over** are nested caps. -/
theorem isNest_bendMap (hf : IsIncrDiffeo f) {x : Fin n → ℝ} (hx : StrictMono x)
    (hxC : ∀ i, x i < C) (hxu : ∀ i, u < f (x i) ∧ f (2 * C - x i) < u + w) :
    IsNest w fun i t => bendMap f C (x i, t) - (u, 0) := by
  have hd : ∀ i t, deriv (fun t => bendMap f C (x i, t) - (u, 0)) t =
      fderiv ℝ (bendMap f C) (x i, t) (0, 1) := fun i t =>
    ((hasDerivAt_bendMap hf C (x i) t).sub_const (u, 0)).deriv
  have hr : ∀ i, 0 < C - x i := fun i => sub_pos.2 (hxC i)
  refine ⟨fun i => ?_, fun i t ht => ?_, fun i => ?_, fun i t ht => ?_, fun i t ht => ?_,
    fun i t ht => ?_, fun i => ?_, fun i j hij => ?_, fun i j t t' h ht e => ?_,
    fun i j t t' h ht e => ?_⟩
  · exact ((contDiff_bendMap hf.contDiff C).comp (contDiff_const.prodMk contDiff_id)).sub
      contDiff_const
  · have h := bend_abscissa_mem (p := (x i, t)) (hxC i).le
    have h1 := hf.strictMono.monotone h.1
    have h2 := hf.strictMono.monotone h.2
    exact ⟨by simpa [bendMap] using (hxu i).1.trans_le h1,
      by simpa [bendMap] using sub_lt_iff_lt_add'.2 (h2.trans_lt (hxu i).2)⟩
  · constructor
    · simp [bendMap_of_le f C (p := (x i, 0)) (by norm_num)]
    · simp [bendMap_of_ge f C (p := (x i, 1)) (by norm_num)]
  · rw [hd, fderiv_bendMap_snd hf]
    obtain ht | ht := ht
    · simp [smoothStep_of_le ht]
    · simp [smoothStep_of_ge ht]
  · rw [hd, fderiv_bendMap_snd hf]
    have h1 := mul_nonneg (show 0 ≤ 1 - 2 * t by linarith) (deriv_smoothStep_nonneg t)
    have h2 := mul_nonneg (mul_pos (hr i) (cos_bendAngle_pos ht)).le
      (mul_nonneg Real.pi_pos.le (deriv_smoothStep_nonneg t))
    have h3 := smoothStep_lt_half ht
    dsimp only
    linarith
  · rw [hd, fderiv_bendMap_snd hf]
    have h1 := mul_nonneg (show 0 ≤ 2 * t - 1 by linarith) (deriv_smoothStep_nonneg t)
    have h2 := mul_nonpos_of_nonpos_of_nonneg
      (mul_neg_of_pos_of_neg (hr i) (cos_bendAngle_neg ht)).le
      (mul_nonneg Real.pi_pos.le (deriv_smoothStep_nonneg t))
    have h3 := half_lt_smoothStep ht
    dsimp only
    linarith
  · rw [hd, fderiv_bendMap_snd hf]
    have h1 : Real.sin (Real.pi * smoothStep (1 / 2)) = 1 := by
      rw [smoothStep_eq_half_iff.2 rfl, mul_one_div, Real.sin_pi_div_two]
    refine ⟨?_, ?_, ?_⟩
    · dsimp only
      rw [h1, smoothStep_hasDerivAt_half.deriv]
      have := hf.deriv_pos (C - (C - x i) * Real.cos (Real.pi * smoothStep (1 / 2)))
      have := hr i
      positivity
    · dsimp only
      rw [cos_bendAngle_half, smoothStep_eq_half_iff.2 rfl]
      ring
    · have h2 : deriv (fun t => (bendMap f C (x i, t) - (u, 0)).2) = fun t =>
          1 + ((-2) * smoothStep t + (1 - 2 * t) * deriv smoothStep t) +
            (C - x i) * Real.cos (Real.pi * smoothStep t) *
              (Real.pi * deriv smoothStep t) := by
        funext t
        have h := ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt).comp_hasDerivAt t
          ((hasDerivAt_bendMap hf C (x i) t).sub_const (u, 0))
        rw [fderiv_bendMap_snd hf] at h
        exact h.deriv
      have h3 := ((contDiff_infty_iff_deriv.1 smoothStep_contDiff).2.differentiable
        (by simp) (1 / 2)).hasDerivAt
      have h4 := smoothStep_hasDerivAt_half
      have h5 := (((h4.const_mul (-2)).add ((((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).const_sub
        1).mul h3)).const_add 1).add (((h4.const_mul Real.pi).cos.const_mul (C - x i)).mul
          (h3.const_mul Real.pi))
      rw [iteratedDeriv_succ, iteratedDeriv_one, h2]
      refine (h5.deriv).trans_lt ?_
      rw [cos_bendAngle_half, h1, h4.deriv]
      have := hr i
      have : 0 < (C - x i) * Real.pi ^ 2 := by positivity
      simp only [id]
      nlinarith
  · have h1 : Real.sin (Real.pi * smoothStep (1 / 2)) = 1 := by
      rw [smoothStep_eq_half_iff.2 rfl, mul_one_div, Real.sin_pi_div_two]
    have := hx hij
    simp only [bendMap, Prod.snd_sub, h1]
    linarith
  · have h1 : C - x j < C - x i ∨ 1 / 2 < t' :=
      h.imp (fun h => by linarith [hx h]) fun h => h.2
    have h2 := mul_cos_lt_mul_cos (hr i) (hr j) h1 ht (by simpa [bendMap] using e)
    simpa [bendMap] using hf.strictMono (sub_lt_sub_left h2 C)
  · have h1 : C - x j < C - x i ∨ 1 / 2 < 1 - t' :=
      h.imp (fun h => by linarith [hx h]) fun h => by linarith [h.2]
    have h2 := mul_cos_lt_mul_cos (hr i) (hr j) h1 (t := 1 - t) (by linarith) (by
      simp only [smoothHump_one_sub, smoothStep_one_sub, mul_sub, mul_one, Real.sin_pi_sub]
      simpa [bendMap] using e)
    simp only [smoothStep_one_sub, mul_sub, mul_one, Real.cos_pi_sub] at h2
    have h3 : C - (C - x j) * Real.cos (Real.pi * smoothStep t') <
        C - (C - x i) * Real.cos (Real.pi * smoothStep t) := by
      linarith
    simpa [bendMap] using hf.strictMono h3

/-- **Nested caps between vertical lines.** -/
theorem exists_draws_bent {p n q : ℕ} {f : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f) {C w H : ℝ}
    {y : Fin p → ℝ} {x : Fin n → ℝ} {z : Fin q → ℝ} (hy : StrictMono y) (hx : StrictMono x)
    (hz : StrictMono z) (hxC : ∀ i, x i < C) (hy0 : ∀ i, y i ∈ Ioo 0 w)
    (hx0 : ∀ i, 0 < f (x i) ∧ f (2 * C - x i) < w) (hz0 : ∀ i, z i ∈ Ioo 0 w)
    (hyx : ∀ i j, y i < f (x j)) (hyz : ∀ i j, y i < z j)
    (hxz : ∀ i j, f (2 * C - x i) < z j) (hw : 0 < w) (hH : 1 < H)
    (hCH : ∀ i, C - x i + 1 / 2 < H) :
    ∃ (a c : ℕ) (S : FramedTangleB a c), Draws (bundle p ◁ maxima n ▷ bundle q) S ∧
      S.width = w ∧ S.height = H ∧ S.toTangleB.HasVerticalEnds ∧ S.HasBlackboardEnds ∧
      S.framing = upright ((range y ∪ range z) ×ˢ Icc 0 H ∪
        {u | ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, u = TangleB.bendMap f C (x i, t)}) := by
  obtain ⟨u, ⟨hu0, hyu⟩, huw, hux, huz⟩ : ∃ u, (0 < u ∧ ∀ i, y i < u) ∧ u < w ∧
      (∀ i, u < f (x i)) ∧ ∀ i, u < z i := by
    simpa [or_imp, forall_and] using Order.exists_between_finsets (insert 0 (Finset.univ.image y))
      (insert w (Finset.univ.image (fun i => f (x i)) ∪ Finset.univ.image z))
      (by simpa [or_imp, forall_and] using ⟨⟨hw, fun i => (hy0 i).2⟩,
        ⟨fun i => (hx0 i).1, hyx⟩, fun i => (hz0 i).1, hyz⟩)
  obtain ⟨v, ⟨huv, hxv⟩, hvw, hvz⟩ : ∃ v, (u < v ∧ ∀ i, f (2 * C - x i) < v) ∧ v < w ∧
      ∀ i, v < z i := by
    simpa using Order.exists_between_finsets
      (insert u (Finset.univ.image fun i => f (2 * C - x i))) (insert w (Finset.univ.image z))
      (by simpa using ⟨⟨huw, huz⟩, fun i => ⟨(hx0 i).2, hxz i⟩⟩)
  have hγ := isNest_bendMap (u := u) (w := v - u) hf hx hxC fun i =>
    ⟨hux i, by linarith [hxv i]⟩
  have hh : ∀ i, (bendMap f C (x i, 1 / 2) - (u, 0)).2 < H := fun i => by
    have := bendMap_snd_le f (p := (x i, 1 / 2)) (hxC i).le
    simp only [Prod.snd_sub, sub_zero]
    linarith [hCH i]
  have hw' : 0 < v - u := sub_pos.2 huv
  have hH' : 0 < H := by linarith
  obtain ⟨a, c, S, hS, hSw, hSh, hSv, hSb, hSf⟩ := (hγ.draws_tangle hw' hH' hh).exists_between
    (hγ.hasVerticalEnds_tangle hw' hH' hh) (hγ.isBlackboard_tangle hw' hH' hh).hasBlackboardEnds
    (bundle p) (bundle q) (x₀ := u) (w := w) (P := Finset.univ.image y) (P' := Finset.univ.image z)
    hu0 (by change u + (v - u) < w; linarith)
    (Finset.forall_mem_image.2 fun i _ => ⟨(hy0 i).1, hyu i⟩)
    (Finset.forall_mem_image.2 fun i _ =>
      ⟨by change u + (v - u) < z i; linarith [hvz i], (hz0 i).2⟩)
    (by rw [Finset.card_image_of_injective _ hy.injective, Finset.card_univ, Fintype.card_fin])
    (by rw [Finset.card_image_of_injective _ hz.injective, Finset.card_univ, Fintype.card_fin])
  refine ⟨a, c, S, ?_, hSw, hSh, hSv, hSb, ?_⟩
  · rwa [id_tensorHom, tensorHom_id] at hS
  · rw [hSf]
    ext q
    constructor
    · rintro (⟨h1, h2, h3, h4⟩ | ⟨_, ⟨i, t, ht, rfl⟩ | ⟨j, -⟩, rfl⟩)
      · exact ⟨(q.1.1, q.1.2.2), Or.inl ⟨by simpa using h1, h3⟩,
          Prod.ext (Prod.ext rfl (Prod.ext h2 rfl)) h4⟩
      · refine ⟨_, Or.inr ⟨i, t, ht, rfl⟩, ?_⟩
        simp [IsNest.tangle]
      · exact j.elim0
    · rintro ⟨r, ⟨h1, h2⟩ | ⟨i, t, ht, rfl⟩, rfl⟩
      · exact Or.inl ⟨by simpa using h1, rfl, h2, rfl⟩
      · refine Or.inr ⟨_, Or.inl ⟨i, t, ht, rfl⟩, ?_⟩
        simp [IsNest.tangle]

end FurtherNotions.KirbySteps

end
