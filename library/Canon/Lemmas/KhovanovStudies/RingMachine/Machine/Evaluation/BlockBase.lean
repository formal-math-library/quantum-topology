/-
The lasagna machine over a commutative ring: block base (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.BlockBase
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.BlockValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Value

/-!
# Over a commutative ring: block base

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.BlockBase`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.IsBlock.fold_base`: **Evaluations from below a block.**  The signed evaluation of
  the whole system on a state of the outer one is the outer evaluation, with the signed evaluation
  of the inner system on the class of the empty link as the class of the point of the block.
* `CappedSystem.IsBlock.value_eq_outer`: **The value of a block** is the value of the outer system
  with the value of the inner one as the class of the point of the block.
-/

open Set Metric
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem Lasagna.GlTwo.CappedSystem.IsBlock

namespace KhovanovStudies.RingMachine.CappedSystem.IsBlock

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {ι₁ ι₂ : Type} [DecidableEq ι₁] [DecidableEq ι₂] {X : CappedSystem P (ι₁ ⊕ ι₂)}
  {Y : CappedSystem P (Option ι₂)} {Z : CappedSystem P ι₁} {p : P} {base lo hi : Set (P × ℝ)}
  {R b s : ℝ} (H : IsBlock X Y Z p base lo hi R b s) {k : Type} [CommRing k] {A : SpaceTheory k}
  (B : BallProduct A) {aZ : ι₁ → ℝ} {aY : Option ι₂ → ℝ}
  (haX : ∀ q, (p, Sum.elim aZ (fun i => aY (some i)) q) ∈ (X.sect q).dom)
  (haY : ∀ q, (p, aY q) ∈ (Y.sect q).dom) (haZ : ∀ j, (p, aZ j) ∈ (Z.sect j).dom)
  {d₁ : ι₁ → ℤ} {dY : Option ι₂ → ℤ}
  (vX : ∀ q, A.space (X.sectLink (haX q)) (Sum.elim d₁ (fun i => dY (some i)) q))
  (vY : ∀ q, A.space (Y.sectLink (haY q)) (dY q))
  (vZ : ∀ j, A.space (Z.sectLink (haZ j)) (d₁ j))
  {r : ι₁ ⊕ ι₂ → ℕ} {rY : Option ι₂ → ℕ} {rZ : ι₁ → ℕ}
include H

/-- **Evaluations from below a block.**  The signed evaluation of the whole system on a state of
the outer one is the outer evaluation, with the signed evaluation of the inner system on the class
of the empty link as the class of the point of the block. -/
theorem fold_base (hs : aY none = s)
    (hvl : ∀ j, vX (.inl j) = A.relabel (X.sect_regular' (.inl j) _ (haX (.inl j)))
      (H.sectLink_inl (haX (.inl j)) (haZ j)) (X.isLevelLink_sectLink (haX (.inl j))) _ (vZ j))
    (hvr : ∀ i, vX (.inr i) = A.relabel (X.sect_regular' (.inr i) _ (haX (.inr i)))
      (H.sectLink_inr (haX (.inr i)) (haY (some i))) (X.isLevelLink_sectLink (haX (.inr i))) _
      (vY (some i)))
    (hr : Function.Injective r) (hrY : Function.Injective rY) (hrZ : Function.Injective rZ)
    (hrl : ∀ j j', r (.inl j) < r (.inl j') ↔ rZ j < rZ j')
    (hrr : ∀ i i', r (.inr i) < r (.inr i') ↔ rY (some i) < rY (some i'))
    (hrm : ∀ j i, r (.inl j) < r (.inr i) ↔ rY none < rY (some i))
    (hgood : ∀ a ∈ range aZ ∪ range aY, X.IsGood (p, a) ∧ Y.IsGood (p, a) ∧ Z.IsGood (p, a))
    (hgb : X.IsGood (p, b) ∧ Y.IsGood (p, b)) (hbs : b ≤ s)
    (hbZ : ∀ j, b ≤ aZ j) (hZs : ∀ j, aZ j ≤ s)
    (hballZ : ∀ j, closedBall (Z.centre j p) (Z.radius j (p, aZ j)) ⊆ ball (Y.centre none p) R)
    (hballY : ∀ i, b ≤ aY (some i) → aY (some i) ≤ s → Disjoint (closedBall (Y.centre none p) R)
      (closedBall (Y.centre (some i) p) (Y.radius (some i) (p, aY (some i)))))
    {J₁ : Finset ι₁} (hJ₁ : ∀ j, j ∈ J₁) {lZ : List ι₁} (hZ : Z.IsSchedule p aZ J₁ b lZ s)
    (eZ : 0 + (lZ.map d₁).sum = dY none) (hz : (Z.link hZ.start).1 = 0)
    (hκ : vY none = A.relabel (Y.sect_regular' none _ (haY none))
      (hs ▸ H.sectLink_none hbs (hs ▸ haY none) hZ.finish) (Y.isLevelLink_sectLink (haY none)) _
      ((negOnePow k (koszulExp d₁ rZ lZ)) • CappedSystem.fold Z B haZ vZ J₁ b lZ s hZ eZ (B.one _
          hz))) :
    ∀ (J : Finset ι₂) {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)}
      (hJX : JX = Finset.disjSum J₁ J) (hJY : JY = Finset.insertNone J) {u τ : ℝ}
      (hu : u ≤ b) (hτ : s ≤ τ) {lX : List (ι₁ ⊕ ι₂)} {lY : List (Option ι₂)}
      (hX : X.IsSchedule p (Sum.elim aZ fun i => aY (some i)) JX u lX τ)
      (hY : Y.IsSchedule p aY JY u lY τ)
      (_ : ∀ i ∈ J, u ≤ aY (some i) ∧ aY (some i) ≤ τ) {n m : ℤ}
      (eX : n + (lX.map (Sum.elim d₁ fun i => dY (some i))).sum = m)
      (eY : n + (lY.map dY).sum = m) (y : A.space (Y.link hY.start) n),
      (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX)) •
          CappedSystem.fold X B haX vX JX u lX τ hX eX (A.relabel hX.start.isRegular
            (H.baseLink hJ₁ hJX hJY hu hX.start hY.start) (X.isLevelLink_link hX.start) n y) =
        A.relabel hX.finish.isRegular (H.topLink hτ hX.finish hY.finish)
          (X.isLevelLink_link hX.finish) m
          ((negOnePow k (koszulExp dY rY lY)) • CappedSystem.fold Y B haY vY JY u lY τ hY eY y) :=
              by
  subst hs
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro JX JY hJX hJY u τ hu hτ lX lY hX hY hJ n m eX eY y
    subst hJX hJY
    have hgoodY : ∀ q, X.IsGood (p, aY q) ∧ Y.IsGood (p, aY q) ∧ Z.IsGood (p, aY q) :=
      fun q => hgood _ (Or.inr ⟨q, rfl⟩)
    have hdomX := (X.dom_family' _ _).1 hX.start.mem
    have hdomY := (Y.dom_family' _ _).1 hY.start.mem
    have hbX : ∀ q, Sum.elim aZ (fun i => aY (some i)) q < X.height q p + X.cap q p := fun q => by
      have h := haX q
      rw [X.dom_sect'] at h
      exact h.2
    have hbY : ∀ q, aY q < Y.height q p + Y.cap q p := fun q => by
      have h := haY q
      rw [Y.dom_sect'] at h
      exact h.2
    -- the levels at a height that comes next
    have hlev : ∀ a, (X.IsGood (p, a) ∧ Y.IsGood (p, a)) → u ≤ a → a ≤ b →
        (∀ i ∈ J, a ≤ aY (some i)) →
        X.IsLevel (Finset.disjSum J₁ J) (p, a) ∧ Y.IsLevel (Finset.insertNone J) (p, a) :=
      fun a hg hua hab ha =>
      ⟨X.isLevel_of_isGood hg.1 <| (X.dom_family' _ _).2 ⟨fun q hq => by
          rcases q with j | i
          · exact (hab.trans (hbZ j)).trans_lt (hbX (.inl j))
          · exact (ha i (by simpa using hq)).trans_lt (hbX (.inr i)),
          fun q hq => (hdomX.2 q hq).trans_le hua⟩,
        Y.isLevel_of_isGood hg.2 <| (Y.dom_family' _ _).2 ⟨fun q hq => by
          rcases q with _ | i
          · exact (hab.trans hbs).trans_lt (hbY none)
          · exact (ha i (by simpa using hq)).trans_lt (hbY (some i)),
          fun q hq => (hdomY.2 q hq).trans_le hua⟩⟩
    have hgoodX : ∀ q, X.IsGood (p, Sum.elim aZ (fun i => aY (some i)) q) := fun q => by
      rcases q with j | i
      exacts [(hgood _ (Or.inl ⟨j, rfl⟩)).1, (hgoodY (some i)).1]
    have hsched : ∀ (J' : Finset ι₂) {a : ℝ}, J' ⊆ J → a ≤ b → (∀ i ∈ J', a ≤ aY (some i)) →
        X.IsLevel (Finset.disjSum J₁ J') (p, a) → Y.IsLevel (Finset.insertNone J') (p, a) →
        ∃ lX' lY', X.IsSchedule p (Sum.elim aZ fun i => aY (some i)) (Finset.disjSum J₁ J') a lX' τ
            ∧
          Y.IsSchedule p aY (Finset.insertNone J') a lY' τ := fun J' a hsub hab ha hlX hlY => by
      obtain ⟨lX', hX'⟩ := X.exists_isSchedule_of_heights haX hX.finish _ hlX
        (hab.trans (hbs.trans hτ)) fun q hq => by
          rcases q with j | i
          · exact ⟨hgoodX _, hab.trans (hbZ j), (hZs j).trans hτ⟩
          · have hi : i ∈ J' := by simpa using hq
            exact ⟨hgoodX _, ha i hi, (hJ i (hsub hi)).2⟩
      obtain ⟨lY', hY'⟩ := Y.exists_isSchedule_of_heights haY hY.finish _ hlY
        (hab.trans (hbs.trans hτ)) fun q hq => by
          rcases q with _ | i
          · exact ⟨(hgoodY _).2.1, hab.trans hbs, hτ⟩
          · have hi : i ∈ J' := by simpa using hq
            exact ⟨(hgoodY _).2.1, ha i hi, (hJ i (hsub hi)).2⟩
      exact ⟨lX', lY', hX', hY'⟩
    -- the slab up to a height below the block
    have hslab : ∀ {a : ℝ} (hua : u ≤ a) (hab : a ≤ b) (hlX : X.IsLevel (Finset.disjSum J₁ J) (p,
        a))
        (hlY : Y.IsLevel (Finset.insertNone J) (p, a)),
        CappedSystem.slab X A hua hX.start hlX n (A.relabel hX.start.isRegular
          (H.baseLink hJ₁ rfl rfl hu hX.start hY.start) (X.isLevelLink_link hX.start) n y) =
        A.relabel hlX.isRegular (H.baseLink hJ₁ rfl rfl hab hlX hlY) (X.isLevelLink_link hlX) n
          (CappedSystem.slab Y A hua hY.start hlY n y) := fun {a} hua hab hlX hlY => by
      have hg : ∀ t, slabPath p u a t ∈ base ∩ ((X.family (Finset.disjSum J₁ J)).dom ∩
          (Y.family (Finset.insertNone J)).dom) := fun t => by
        refine ⟨?_, (X.isTransversal_slabPath hua hX.start hlX).2.2.1 t,
          (Y.isTransversal_slabPath hua hY.start hlY).2.2.1 t⟩
        rw [slabPath_eq]
        exact H.mem_base _ (by simp only [slabHeight]; nlinarith [(restProfile_mem_Icc t).2])
      exact LinearMap.congr_fun ((LevelFamily.AgreeOn.pathMap_relabel
          (H.agree_base J₁ J _ _ hJ₁ rfl rfl)) A
        (slabPath_zero p u a) (slabPath_one p u a) hg
        (X.isTransversal_slabPath hua hX.start hlX) (Y.isTransversal_slabPath hua hY.start hlY)
        hX.start.isRegular hlX.isRegular (X.isLevelLink_link hX.start) (X.isLevelLink_link hlX)
        (H.baseLink hJ₁ rfl rfl hu hX.start hY.start) (H.baseLink hJ₁ rfl rfl hab hlX hlY)
        (Y.isLevelLink_link _) (Y.isLevelLink_link _) n) y
    by_cases hge : ∀ i ∈ J, b ≤ aY (some i)
    · -- up to the block
      obtain ⟨hlX, hlY⟩ := hlev b hgb hu le_rfl hge
      obtain ⟨lX', lY', hX', hY'⟩ := hsched J subset_rfl le_rfl hge hlX hlY
      have eX' : n + (lX'.map (Sum.elim d₁ fun i => dY (some i))).sum = m := by
        rw [hX'.sum_eq, ← hX.sum_eq, eX]
      have eY' : n + (lY'.map dY).sum = m := by rw [hY'.sum_eq, ← hY.sum_eq, eY]
      have hlow := CappedSystem.IsBlock.fold_lower H B haX haY haZ vX vY vZ rfl hvl hvr hr hrY hrZ
          hrl hrr hrm hgood hZs
        hballZ hballY _ J₁ J rfl rfl rfl le_rfl hbs hτ hX' hY' hZ (fun j _ => hbZ j)
        (fun i hi => ⟨hge i hi, (hJ i hi).2⟩) (add_zero n) eX' eY' eZ
        (CappedSystem.slab Y A hu hY.start hlY n y) (B.one _ hz) hκ
      rw [zero_mul, negOnePow_zero, one_smul] at hlow
      have hjoin : A.relabel hlX.isRegular (H.baseLink hJ₁ rfl rfl le_rfl hlX hlY)
          (X.isLevelLink_link hlX) n (CappedSystem.slab Y A hu hY.start hlY n y) =
          CappedSystem.IsBlock.join H B rfl rfl le_rfl hbs hlX hlY hZ.start (add_zero n)
              (CappedSystem.slab Y A
              hu hY.start hlY n y)
            (B.one _ hz) :=
        (B.levelMul_one_right hz _ hlX.isRegular _ _ _ (add_zero n) _).symm
      let F := fun w => (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX')) •
        CappedSystem.fold X B haX vX (Finset.disjSum J₁ J) b lX' τ hX' eX' w
      refine (CappedSystem.fold_start_apply X B haX vX hr hX hX' hu eX eX' _).trans ?_
      refine (congrArg F ((hslab hu le_rfl hlX hlY).trans hjoin)).trans (hlow.trans ?_)
      exact congrArg _ (CappedSystem.fold_start_apply Y B haY vY hrY hY hY' hu eY eY' y).symm
    -- an outer point below the block
    push Not at hge
    obtain ⟨i₀, hi₀, hlt⟩ := hge
    obtain ⟨i, hi, hmin⟩ := J.exists_min_image (fun i => aY (some i)) ⟨i₀, hi₀⟩
    have hab : aY (some i) ≤ b := (hmin i₀ hi₀).trans hlt.le
    have hui := (hJ i hi).1
    obtain ⟨hlX, hlY⟩ := hlev (aY (some i)) ⟨(hgoodY _).1, (hgoodY _).2.1⟩ hui hab hmin
    have hiX : Sum.inr i ∈ Finset.disjSum J₁ J := by simpa using hi
    have hiY : some i ∈ Finset.insertNone J := by simpa using hi
    have hJX' : (Finset.disjSum J₁ J).erase (.inr i) = Finset.disjSum J₁ (J.erase i) := by
      ext (a | a) <;> simp
    have hJY' : (Finset.insertNone J).erase (some i) = Finset.insertNone (J.erase i) := by
      ext (_ | a) <;> simp
    have hlX' := hlX.erase hiX (haX (.inr i))
    have hlY' := hlY.erase hiY (haY (some i))
    obtain ⟨lX', lY', hX', hY'⟩ : ∃ lX' lY',
        X.IsSchedule p (Sum.elim aZ fun i => aY (some i))
          ((Finset.disjSum J₁ J).erase (.inr i)) (aY (some i)) lX' τ ∧
        Y.IsSchedule p aY ((Finset.insertNone J).erase (some i)) (aY (some i)) lY' τ := by
      rw [hJX', hJY']
      exact hsched (J.erase i) (Finset.erase_subset _ _) hab
        (fun i' hi' => hmin i' (Finset.mem_of_mem_erase hi')) (hJX' ▸ hlX') (hJY' ▸ hlY')
    have cX : n + dY (some i) + (lX'.map (Sum.elim d₁ fun i => dY (some i))).sum = m := by
      rw [← eX, hX.sum_eq, hX'.sum_eq, ← Finset.add_sum_erase _ _ hiX, Sum.elim_inr]; ring
    have cY : n + dY (some i) + (lY'.map dY).sum = m := by
      rw [← eY, hY.sum_eq, hY'.sum_eq, ← Finset.add_sum_erase _ _ hiY]; ring
    have hsum : dY none = ∑ j ∈ J₁, d₁ j := by rw [← eZ, hZ.sum_eq, zero_add]
    have hlow : lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inr i) (Finset.disjSum J₁ J) =
        lowExp dY rY (some i) (Finset.insertNone J) := by
      by_cases hni : rY none < rY (some i)
      · simp [lowExp, Finset.sum_filter, hrr, hrm, hni, hsum]
      · simp [lowExp, Finset.sum_filter, hrr, hrm, hni]
    have hag := H.agree_base J₁ J _ _ hJ₁ rfl rfl
    have hag' := H.agree_base J₁ (J.erase i) _ _ hJ₁ hJX' hJY'
    have hins : CappedSystem.ins X B hiX hlX (haX (.inr i)) rfl (vX (.inr i))
        (CappedSystem.slab X A hui hX.start hlX n (A.relabel hX.start.isRegular
          (H.baseLink hJ₁ rfl rfl hu hX.start hY.start) (X.isLevelLink_link hX.start) n y)) =
        A.relabel hlX'.isRegular (H.baseLink hJ₁ hJX' hJY' hab hlX' hlY')
          (X.isLevelLink_link hlX') _
          (CappedSystem.ins Y B hiY hlY (haY (some i)) rfl (vY (some i))
              (CappedSystem.slab Y A hui hY.start hlY
              n y)) := by
      rw [hvr i]
      exact (congrArg _ (hslab hui hab hlX hlY)).trans (CappedSystem.IsBlock.ins_agree H B hiX hiY
          hag
        ⟨H.mem_base _ hab, hlX.mem, hlY.mem⟩ hag' ⟨H.mem_base _ hab, hlX'.mem, hlY'.mem⟩ hlX hlY
        (haX (.inr i)) (haY (some i)) rfl _ (vY (some i)))
    refine (CappedSystem.fold_step_apply X B haX vX hr hX hiX hui hlX hX' eX rfl cX _).trans ?_
    rw [hlow, CappedSystem.fold_step_apply Y B haY vY hrY hY hiY hui hlY hY' eY rfl cY y]
    refine Eq.trans ?_ (map_smul _ _ _).symm
    congr 1
    refine (congrArg (fun w => (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX')) •
      CappedSystem.fold X B haX vX ((Finset.disjSum J₁ J).erase (.inr i)) _ lX' τ hX' cX w)
          hins).trans ?_
    exact ih (J.erase i) (Finset.erase_ssubset hi) hJX' hJY' hab hτ hX' hY'
      (fun q hq => ⟨hmin q (Finset.mem_of_mem_erase hq), (hJ q (Finset.mem_of_mem_erase hq)).2⟩)
      cX cY _

/-- **The value of a block** is the value of the outer system with the value of the inner one as
the class of the point of the block. -/
theorem value_eq_outer [Fintype ι₁] [Fintype ι₂] (hs : aY none = s)
    (hvl : ∀ j, vX (.inl j) = A.relabel (X.sect_regular' (.inl j) _ (haX (.inl j)))
      (H.sectLink_inl (haX (.inl j)) (haZ j)) (X.isLevelLink_sectLink (haX (.inl j))) _ (vZ j))
    (hvr : ∀ i, vX (.inr i) = A.relabel (X.sect_regular' (.inr i) _ (haX (.inr i)))
      (H.sectLink_inr (haX (.inr i)) (haY (some i))) (X.isLevelLink_sectLink (haX (.inr i))) _
      (vY (some i)))
    (hr : Function.Injective r) (hrY : Function.Injective rY) (hrZ : Function.Injective rZ)
    (hrl : ∀ j j', r (.inl j) < r (.inl j') ↔ rZ j < rZ j')
    (hrr : ∀ i i', r (.inr i) < r (.inr i') ↔ rY (some i) < rY (some i'))
    (hrm : ∀ j i, r (.inl j) < r (.inr i) ↔ rY none < rY (some i))
    (hgood : ∀ a ∈ range aZ ∪ range aY, X.IsGood (p, a) ∧ Y.IsGood (p, a) ∧ Z.IsGood (p, a))
    (hgb : X.IsGood (p, b) ∧ Y.IsGood (p, b) ∧ Z.IsGood (p, b)) (hbs : b ≤ s)
    (hbZ : ∀ j, b ≤ aZ j) (hZs : ∀ j, aZ j ≤ s)
    (hballZ : ∀ j, closedBall (Z.centre j p) (Z.radius j (p, aZ j)) ⊆ ball (Y.centre none p) R)
    (hballY : ∀ i, b ≤ aY (some i) → aY (some i) ≤ s → Disjoint (closedBall (Y.centre none p) R)
      (closedBall (Y.centre (some i) p) (Y.radius (some i) (p, aY (some i)))))
    {τ : ℝ} (hsτ : s ≤ τ) (hYτ : ∀ i, aY (some i) ≤ τ) (hX : X.IsLevel ∅ (p, τ))
    (hY : Y.IsLevel ∅ (p, τ)) (hZ : Z.IsLevel ∅ (p, s)) {m : ℤ}
    (eX : ∑ q, Sum.elim d₁ (fun i => dY (some i)) q = m) (eY : ∑ q, dY q = m)
    (eZ : ∑ j, d₁ j = dY none)
    (hκ : vY none = A.relabel (Y.sect_regular' none _ (haY none))
      (hs ▸ H.sectLink_none hbs (hs ▸ haY none) hZ) (Y.isLevelLink_sectLink (haY none)) _
      (CappedSystem.value Z B haZ hZ rZ eZ vZ)) :
    CappedSystem.value X B haX hX r eX vX =
      A.relabel hX.isRegular (H.topLink hsτ hX hY) (X.isLevelLink_link hX) m
        (CappedSystem.value Y B haY hY rY eY vY) := by
  have hbnd : ∀ {ι : Type} [DecidableEq ι] (W : CappedSystem P ι) (a : ι → ℝ),
      (∀ i, (p, a i) ∈ (W.sect i).dom) →
      ∀ i, W.height i p < a i ∧ a i < W.height i p + W.cap i p := fun W a ha i => by
    have h := ha i
    rw [W.dom_sect'] at h
    exact h
  have hdomZ : (p, b) ∈ (Z.family Finset.univ).dom := (Z.dom_family' _ _).2
    ⟨fun j _ => (hbZ j).trans_lt (hbnd Z aZ haZ j).2, fun j hj => absurd (Finset.mem_univ j) hj⟩
  obtain ⟨lZ, hlZ⟩ := Z.exists_isSchedule_of_heights haZ hZ Finset.univ
    (Z.isLevel_of_isGood hgb.2.2 hdomZ) hbs
    fun j _ => ⟨(hgood _ (Or.inl ⟨j, rfl⟩)).2.2, hbZ j, hZs j⟩
  have hrunZ : Z.IsRun p s aZ b lZ :=
    ⟨hlZ, fun u hu => H.empty_base u hu _ Finset.mem_univ⟩
  -- a height below both surfaces
  obtain ⟨U₁, hU₁, t₁, ht₁⟩ := X.exists_empty' p
  obtain ⟨U₂, hU₂, t₂, ht₂⟩ := Y.exists_empty' p
  obtain ⟨c, hc⟩ := (Set.finite_range fun i => aY (some i)).bddBelow
  set t := min (min t₁ t₂) (min b c)
  have htb : t ≤ b := (min_le_right _ _).trans (min_le_left _ _)
  have htY : ∀ i, t ≤ aY (some i) := fun i =>
    ((min_le_right _ _).trans (min_le_right _ _)).trans (hc ⟨i, rfl⟩)
  have htX : ∀ q, t ≤ Sum.elim aZ (fun i => aY (some i)) q := fun q => by
    rcases q with j | i
    exacts [htb.trans (hbZ j), htY i]
  have htY' : ∀ q, t ≤ aY q := fun q => by
    rcases q with _ | i
    exacts [hs ▸ htb.trans hbs, htY i]
  have hdX : ∀ u ≤ t, (p, u) ∈ (X.family Finset.univ).dom := fun u hu => (X.dom_family' _ _).2
    ⟨fun q _ => (hu.trans (htX q)).trans_lt (hbnd X _ haX q).2,
      fun q hq => absurd (Finset.mem_univ q) hq⟩
  have hdY : ∀ u ≤ t, (p, u) ∈ (Y.family Finset.univ).dom := fun u hu => (Y.dom_family' _ _).2
    ⟨fun q _ => (hu.trans (htY' q)).trans_lt (hbnd Y _ haY q).2,
      fun q hq => absurd (Finset.mem_univ q) hq⟩
  have heX : ∀ u ≤ t, ∀ x, ((p, u), x) ∉ (X.family Finset.univ).carrier := fun u hu x =>
    ht₁ p (mem_of_mem_nhds hU₁) u (hu.trans ((min_le_left _ _).trans (min_le_left _ _))) _ x
      (hdX u hu)
  have heY : ∀ u ≤ t, ∀ x, ((p, u), x) ∉ (Y.family Finset.univ).carrier := fun u hu x =>
    ht₂ p (mem_of_mem_nhds hU₂) u (hu.trans ((min_le_left _ _).trans (min_le_right _ _))) _ x
      (hdY u hu)
  obtain ⟨lX, hlX⟩ := X.exists_isSchedule_of_heights haX hX Finset.univ (t := t)
    ⟨hdX t le_rfl, hdX t le_rfl, fun U g _ x hx => absurd hx.2 (heX t le_rfl x)⟩
    (htb.trans (hbs.trans hsτ)) fun q _ => by
      refine ⟨?_, htX q, ?_⟩
      · rcases q with j | i
        exacts [(hgood _ (Or.inl ⟨j, rfl⟩)).1, (hgood _ (Or.inr ⟨some i, rfl⟩)).1]
      · rcases q with j | i
        exacts [(hZs j).trans hsτ, hYτ i]
  obtain ⟨lY, hlY⟩ := Y.exists_isSchedule_of_heights haY hY Finset.univ (t := t)
    ⟨hdY t le_rfl, hdY t le_rfl, fun U g _ x hx => absurd hx.2 (heY t le_rfl x)⟩
    (htb.trans (hbs.trans hsτ)) fun q _ => by
      refine ⟨(hgood _ (Or.inr ⟨q, rfl⟩)).2.1, htY' q, ?_⟩
      rcases q with _ | i
      exacts [hs ▸ hsτ, hYτ i]
  have hrunX : X.IsRun p τ (Sum.elim aZ fun i => aY (some i)) t lX := ⟨hlX, heX⟩
  have hrunY : Y.IsRun p τ aY t lY := ⟨hlY, heY⟩
  rw [CappedSystem.value_eq X B haX hX hr eX haX hrunX, CappedSystem.value_eq Y B haY hY hrY eY haY
      hrunY]
  simp only [runValue, MultilinearMap.coe_mk]
  rw [show (fun q => CappedSystem.sectMove X A (haX q) (haX q) _ (vX q)) = vX from
      funext fun q => by rw [(CappedSystem.sectMove_self X)]; rfl,
    show (fun q => CappedSystem.sectMove Y A (haY q) (haY q) _ (vY q)) = vY from
      funext fun q => by rw [(CappedSystem.sectMove_self Y)]; rfl]
  rw [CappedSystem.value_eq Z B haZ hZ hrZ eZ haZ hrunZ] at hκ
  simp only [runValue, MultilinearMap.coe_mk] at hκ
  rw [show (fun j => CappedSystem.sectMove Z A (haZ j) (haZ j) _ (vZ j)) = vZ from
      funext fun j => by rw [(CappedSystem.sectMove_self Z)]; rfl] at hκ
  have hJX : (Finset.univ : Finset (ι₁ ⊕ ι₂)) =
      Finset.disjSum (Finset.univ : Finset ι₁) (Finset.univ : Finset ι₂) := by
    ext (a | a) <;> simp
  have hJY : (Finset.univ : Finset (Option ι₂)) = Finset.insertNone (Finset.univ : Finset ι₂) := by
    ext (_ | a) <;> simp
  have key := CappedSystem.IsBlock.fold_base H B haX haY haZ vX vY vZ hs hvl hvr hr hrY hrZ hrl hrr
      hrm hgood
    ⟨hgb.1, hgb.2.1⟩ hbs hbZ hZs hballZ hballY Finset.mem_univ hlZ _ hrunZ.link_fst_eq_zero hκ
    Finset.univ hJX hJY htb hsτ hlX hlY (fun i _ => ⟨htY i, hYτ i⟩)
    (sum_run _ hlX.nodup hlX.toFinset_eq.2 eX) (sum_run _ hlY.nodup hlY.toFinset_eq.2 eY)
    (B.one _ hrunY.link_fst_eq_zero)
  have h1 : A.relabel hlX.start.isRegular (H.baseLink Finset.mem_univ hJX hJY htb hlX.start
      hlY.start)
      (X.isLevelLink_link hlX.start) 0 (B.one _ hrunY.link_fst_eq_zero) =
      B.one _ hrunX.link_fst_eq_zero :=
    B.pathMap_one hlX.start.isRegular.isTransversal_const (fun _ => heX t le_rfl) _ _ _ _
  rw [h1] at key
  exact key

end KhovanovStudies.RingMachine.CappedSystem.IsBlock

end
