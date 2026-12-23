/-
The lasagna machine over a commutative ring: block (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Block
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Steps

/-!
# Over a commutative ring: block

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.Block`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.IsBlock.join`: the product of classes of the two parts at a level below the top of
  the block.
* `CappedSystem.IsBlock.slab_lower`: **Slabs below the top of the block act on the two parts.**
* `CappedSystem.IsBlock.ins_agree`: an outer insertion where both families agree is that of the
  outer system.
* `CappedSystem.IsBlock.fold_upper`: **Above the block the evaluations are those of the outer
  system.**
-/

open Set Metric
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo Lasagna.GlTwo.CappedSystem

namespace KhovanovStudies.RingMachine.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [DecidableEq ι₁]
  [DecidableEq ι₂]

namespace IsBlock

open Lasagna.GlTwo.CappedSystem.IsBlock

variable [FiniteDimensional ℝ P] {X : CappedSystem P (ι₁ ⊕ ι₂)} {Y : CappedSystem P (Option ι₂)}
  {Z : CappedSystem P ι₁} {p : P} {base lo hi : Set (P × ℝ)} {R b s : ℝ}
  (H : IsBlock X Y Z p base lo hi R b s) {k : Type} [CommRing k] {A : SpaceTheory k}
      (B : BallProduct
      A)
include H

/-- The product of classes of the two parts at a level below the top of the block. -/
def join {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J₁ : Finset ι₁} {J₂ : Finset ι₂}
    (hJX : JX = Finset.disjSum J₁ J₂) (hJY : JY = Finset.insertNone J₂) {u : ℝ} (hub : b ≤ u)
    (hu : u ≤ s)
    (hX : X.IsLevel JX (p, u)) (hY : Y.IsLevel JY (p, u)) (hZ : Z.IsLevel J₁ (p, u))
    {nY nZ n : ℤ} (e : nY + nZ = n) :
    A.space (Y.link hY) nY →ₗ[k] A.space (Z.link hZ) nZ →ₗ[k] A.space (X.link hX) n :=
  B.levelMul (H.lowerLink hJX hJY hub hu hX hY hZ).choose hX.isRegular
    (H.lowerLink hJX hJY hub hu hX hY hZ).choose_spec (X.isLevelLink_link hX) e

/-- **Slabs below the top of the block act on the two parts.** -/
theorem slab_lower {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J₁ : Finset ι₁}
    {J₂ : Finset ι₂} (hJX : JX = Finset.disjSum J₁ J₂) (hJY : JY = Finset.insertNone J₂)
    {u a : ℝ} (hub : b ≤ u) (hu : u ≤ s) (ha : a ≤ s) (hua : u ≤ a) (hX : X.IsLevel JX (p, u))
    (hY : Y.IsLevel JY (p, u)) (hZ : Z.IsLevel J₁ (p, u)) (hX' : X.IsLevel JX (p, a))
    (hY' : Y.IsLevel JY (p, a)) (hZ' : Z.IsLevel J₁ (p, a)) {nY nZ n : ℤ} (e : nY + nZ = n)
    (y : A.space (Y.link hY) nY) (z : A.space (Z.link hZ) nZ) :
    CappedSystem.slab X A hua hX hX' n (CappedSystem.IsBlock.join H B hJX hJY hub hu hX hY hZ e y z)
        =
      CappedSystem.IsBlock.join H B hJX hJY (hub.trans hua) ha hX' hY' hZ' e
          (CappedSystem.slab Y A hua hY hY'
          nY y) (CappedSystem.slab Z A hua hZ hZ' nZ z) := by
  have TX := X.isTransversal_slabPath hua hX hX'
  have TY := Y.isTransversal_slabPath hua hY hY'
  have TZ := Z.isTransversal_slabPath hua hZ hZ'
  have hle : ∀ t, slabHeight u a t ≤ s := fun t => by
    simp only [slabHeight]; nlinarith [(restProfile_mem_Icc t).2]
  have hge : ∀ t, b ≤ slabHeight u a t := fun t => by
    simp only [slabHeight]; nlinarith [(restProfile_mem_Icc t).1]
  have hpath : ∀ t, slabPath p u a t = (p, slabHeight u a t) := fun t => by rw [slabPath_eq]
  exact B.levelMul_natural (H.union J₁ J₂ JX JY hJX hJY)
    (fun t => ⟨hpath t ▸ H.mem_lo _ (hge t) (hle t), TX.2.2.1 t, TY.2.2.1 t, TZ.2.2.1 t⟩) TX TY TZ
    (oF := fun _ => Y.centre none p) (ρF := fun _ => R) contDiff_const contDiff_const
    (o₁ := Y.centre none p) (ρ₁ := R) ⟨1, one_pos, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩
    (fun _ => H.radius_pos)
    (fun t x hx => H.outside _ (hge t) (hle t) J₂ JY hJY (hpath t ▸ TY.2.2.1 t) x (hpath t ▸ hx))
    (fun t x hx => H.inside _ (hge t) (hle t) J₁ (hpath t ▸ TZ.2.2.1 t) x (hpath t ▸ hx))
    (slabPath_zero p u a) (slabPath_one p u a) (Y.isLevelLink_link hY) (Y.isLevelLink_link hY')
    (Z.isLevelLink_link hZ) (Z.isLevelLink_link hZ') _ _ hX.isRegular hX'.isRegular _ _
    (X.isLevelLink_link hX) (X.isLevelLink_link hX') e y z

variable {aZ : ι₁ → ℝ} {aY : Option ι₂ → ℝ}
  (haX : ∀ q, (p, Sum.elim aZ (fun i => aY (some i)) q) ∈ (X.sect q).dom)
  (haY : ∀ q, (p, aY q) ∈ (Y.sect q).dom)
  {d₁ : ι₁ → ℤ} {dY : Option ι₂ → ℤ}
  (vX : ∀ q, A.space (X.sectLink (haX q)) (Sum.elim d₁ (fun i => dY (some i)) q))
  (vY : ∀ q, A.space (Y.sectLink (haY q)) (dY q))
  {r : ι₁ ⊕ ι₂ → ℕ} {rY : Option ι₂ → ℕ}

/-- An outer insertion where both families agree is that of the outer system. -/
theorem ins_agree {O O' : Set (P × ℝ)} {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {i : ι₂}
    (hiX : Sum.inr i ∈ JX) (hiY : some i ∈ JY) {u : ℝ}
    (h : (X.family JX).AgreeOn (Y.family JY) O) (hu : (p, u) ∈ O)
    (h' : (X.family (JX.erase (.inr i))).AgreeOn (Y.family (JY.erase (some i))) O')
    (hu' : (p, u) ∈ O') (hX : X.IsLevel JX (p, u)) (hY : Y.IsLevel JY (p, u))
    (hdX : (p, u) ∈ (X.sect (.inr i)).dom) (hdY : (p, u) ∈ (Y.sect (some i)).dom) {n w m : ℤ}
    (e : n + w = m) (y : A.space (Y.link hY) n) (v : A.space (Y.sectLink hdY) w) :
    CappedSystem.ins X B hiX hX hdX e
        (A.relabel (X.sect_regular' _ _ hdX) (H.sectLink_inr hdX hdY)
          (X.isLevelLink_sectLink hdX) w v)
        (A.relabel hX.isRegular (h.isLevelLink hu hY.isRegular (Y.isLevelLink_link hY))
          (X.isLevelLink_link hX) n y) =
      A.relabel (hX.erase hiX hdX).isRegular
        (h'.isLevelLink hu' (hY.erase hiY hdY).isRegular (Y.isLevelLink_link _))
        (X.isLevelLink_link (hX.erase hiX hdX)) m (CappedSystem.ins Y B hiY hY hdY e v y) := by
  have hlX := hX.erase hiX hdX
  have hlY := hY.erase hiY hdY
  have hL := h.isLevelLink hu hY.isRegular (Y.isLevelLink_link hY)
  have sY := Y.isBallSplit hiY hY hdY
  have sX : IsBallSplit (Y.link hY) (Y.sectLink hdY) (X.centre (.inr i) p)
      (Y.radius (some i) (p, u)) := by
    rw [H.centre_inr]
    exact sY
  have hLK := h'.isLevelLink hu' hlY.isRegular (Y.isLevelLink_insert hiY hY hdY)
  have hh := CappedSystem.ins_relabel X B hiX hX hdX hL (H.sectLink_inr hdX hdY)
      (X.isLevelLink_link hlX) sX
    (BallProduct.isLevelLink_insert (X.isUnion' JX _ hiX) ⟨hX.mem, hdX⟩ hX.isRegular
      (X.sect_regular' _ _ hdX) hL (H.sectLink_inr hdX hdY) sX) e y v
  refine ((LinearMap.congr_fun
    (A.pathMap_const hlX.isRegular (X.isLevelLink_link hlX) _) _).symm.trans hh).trans ?_
  refine (LinearMap.congr_fun₂ (B.levelMul_centre (H.centre_inr i) sX sY hlX.isRegular _ hLK
    (X.isLevelLink_link hlX) e) y v).trans ?_
  refine (B.relabel_levelMul sY hlX.isRegular hLK
    (h'.isLevelLink hu' hlY.isRegular (Y.isLevelLink_link _))
    (X.isLevelLink_link hlX) e y v).symm.trans (congrArg _ ?_)
  exact LinearMap.congr_fun₂ (B.levelMul_agree h' hu' sY hlX.isRegular hlY.isRegular hLK
    (Y.isLevelLink_insert hiY hY hdY) (h'.isLevelLink hu' hlY.isRegular (Y.isLevelLink_link _))
    (Y.isLevelLink_link hlY) e) y v

/-- **Above the block the evaluations are those of the outer system.** -/
theorem fold_upper
    (hv : ∀ i, vX (.inr i) = A.relabel (X.sect_regular' (.inr i) _ (haX (.inr i)))
      (H.sectLink_inr (haX (.inr i)) (haY (some i))) (X.isLevelLink_sectLink (haX (.inr i))) _ (vY
          (some i)))
    (hr : Function.Injective r) (hrY : Function.Injective rY)
    (hrY' : ∀ i i', r (.inr i) < r (.inr i') ↔ rY (some i) < rY (some i'))
    (hgood : ∀ i, X.IsGood (p, aY (some i)) ∧ Y.IsGood (p, aY (some i))) :
    ∀ (J : Finset ι₂) {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)}
      (hJX : JX = Finset.disjSum ∅ J) (hJY : JY = J.map Function.Embedding.some) {u τ : ℝ}
      (hu : s ≤ u) (hτ : s ≤ τ) {lX : List (ι₁ ⊕ ι₂)} {lY : List (Option ι₂)}
      (hX : X.IsSchedule p (Sum.elim aZ fun i => aY (some i)) JX u lX τ)
      (hY : Y.IsSchedule p aY JY u lY τ)
      (_ : ∀ i ∈ J, u ≤ aY (some i) ∧ aY (some i) ≤ τ)
      {n m : ℤ} (eX : n + (lX.map (Sum.elim d₁ fun i => dY (some i))).sum = m)
      (eY : n + (lY.map dY).sum = m) (y : A.space (Y.link hY.start) n),
      (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX)) •
          CappedSystem.fold X B haX vX JX u lX τ hX eX (A.relabel hX.start.isRegular
            (H.upperLink hJX hJY hu hX.start hY.start) (X.isLevelLink_link hX.start) n y) =
        A.relabel hX.finish.isRegular (H.topLink hτ hX.finish hY.finish)
          (X.isLevelLink_link hX.finish) m
          ((negOnePow k (koszulExp dY rY lY)) • CappedSystem.fold Y B haY vY JY u lY τ hY eY y) :=
              by
  intro J
  induction J using Finset.strongInduction with
  | H J ih =>
    intro JX JY hJX hJY u τ hu hτ lX lY hX hY hJ n m eX eY y
    rcases J.eq_empty_or_nonempty with rfl | hne
    · obtain rfl : JX = ∅ := hJX
      obtain rfl : JY = ∅ := hJY
      obtain rfl : lX = [] := List.toFinset_eq_empty_iff _ |>.1 hX.toFinset_eq.2
      obtain rfl : lY = [] := List.toFinset_eq_empty_iff _ |>.1 hY.toFinset_eq.2
      obtain rfl : n = m := by simpa using eX
      simp only [koszulExp, negOnePow_zero, one_smul, fold, LinearMap.comp_apply,
        SpaceTheory.castDeg_rfl]
      have hut : u ≤ τ := hX.le_finish
      have hg : ∀ t, slabPath p u τ t ∈ hi ∩ ((X.family ∅).dom ∩ (Y.family ∅).dom) := fun t => by
        refine ⟨?_, (X.isTransversal_slabPath hut hX.start hX.finish).2.2.1 t,
          (Y.isTransversal_slabPath hut hY.start hY.finish).2.2.1 t⟩
        rw [slabPath_eq]
        exact H.mem_hi _ (by simp only [slabHeight]; nlinarith [(restProfile_mem_Icc t).1])
      exact LinearMap.congr_fun ((LevelFamily.AgreeOn.pathMap_relabel (H.agree_hi ∅ ∅ ∅ rfl rfl)) A
        (slabPath_zero p u τ) (slabPath_one p u τ) hg
        (X.isTransversal_slabPath hut hX.start hX.finish)
        (Y.isTransversal_slabPath hut hY.start hY.finish) hX.start.isRegular hX.finish.isRegular
        (X.isLevelLink_link hX.start) (X.isLevelLink_link hX.finish)
        (H.topLink hu hX.start hY.start)
        (H.topLink hτ hX.finish hY.finish) (Y.isLevelLink_link _)
        (Y.isLevelLink_link _) n) y
    obtain ⟨i, hi', hmin⟩ := J.exists_min_image (fun i => aY (some i)) hne
    obtain ⟨hui, hiτ⟩ := hJ i hi'
    set a := aY (some i)
    have hdomX := (X.dom_family' JX _).1 hX.start.mem
    have hdomY := (Y.dom_family' JY _).1 hY.start.mem
    have hlevX : X.IsLevel JX (p, a) := X.isLevel_of_isGood (hgood i).1 <| (X.dom_family' _ _).2
      ⟨fun q hq => by
        subst hJX
        rcases q with j | i'
        · simp at hq
        · have h := haX (.inr i')
          rw [X.dom_sect'] at h
          exact lt_of_le_of_lt (hmin i' (by simpa using hq)) h.2,
      fun q hq => (hdomX.2 q hq).trans_le hui⟩
    have hlevY : Y.IsLevel JY (p, a) := Y.isLevel_of_isGood (hgood i).2 <| (Y.dom_family' _ _).2
      ⟨fun q hq => by
        subst hJY
        obtain ⟨i', hi'', rfl⟩ := Finset.mem_map.1 hq
        have h := haY (some i')
        rw [Y.dom_sect'] at h
        exact lt_of_le_of_lt (hmin i' hi'') h.2,
      fun q hq => (hdomY.2 q hq).trans_le hui⟩
    have hiX : Sum.inr i ∈ JX := by simp [hJX, hi']
    have hiY : some i ∈ JY := by simp [hJY, hi']
    have hJX' : JX.erase (.inr i) = Finset.disjSum ∅ (J.erase i) := by
      subst hJX; ext (j | j) <;> simp
    have hJY' : JY.erase (some i) = (J.erase i).map Function.Embedding.some := by
      subst hJY; ext (_ | j) <;> simp
    obtain ⟨lX', hX'⟩ := X.exists_isSchedule_of_heights haX hX.finish (JX.erase (.inr i))
      (hlevX.erase hiX (haX (.inr i))) hiτ fun q hq => by
        rw [hJX'] at hq
        rcases q with j | i'
        · simp at hq
        · obtain ⟨-, hq'⟩ := Finset.mem_erase.1 (Finset.inr_mem_disjSum.1 hq)
          exact ⟨(hgood i').1, hmin i' hq', (hJ i' hq').2⟩
    obtain ⟨lY', hY'⟩ := Y.exists_isSchedule_of_heights haY hY.finish (JY.erase (some i))
      (hlevY.erase hiY (haY (some i))) hiτ fun q hq => by
        rw [hJY'] at hq
        obtain ⟨i', hq', rfl⟩ := Finset.mem_map.1 hq
        exact ⟨(hgood i').2, hmin i' (Finset.mem_of_mem_erase hq'),
          (hJ i' (Finset.mem_of_mem_erase hq')).2⟩
    have cX : n + dY (some i) + (lX'.map (Sum.elim d₁ fun i => dY (some i))).sum = m := by
      rw [← eX, hX.sum_eq, hX'.sum_eq, ← Finset.add_sum_erase JX _ hiX, Sum.elim_inr]; ring
    have cY : n + dY (some i) + (lY'.map dY).sum = m := by
      rw [← eY, hY.sum_eq, hY'.sum_eq, ← Finset.add_sum_erase JY _ hiY]; ring
    rw [← LinearMap.smul_apply, CappedSystem.fold_step X B haX vX hr hX hiX hui hlevX hX' eX rfl cX,
      ← LinearMap.smul_apply, CappedSystem.fold_step Y B haY vY hrY hY hiY hui hlevY hY' eY rfl cY]
    have hlow : lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inr i) JX =
        lowExp dY rY (some i) JY := by
      subst hJX hJY
      simp [lowExp, Finset.sum_filter, hrY']
    rw [hlow]
    simp only [LinearMap.smul_apply, LinearMap.comp_apply]
    -- the slab
    have hg : ∀ t, slabPath p u a t ∈ hi ∩ ((X.family JX).dom ∩ (Y.family JY).dom) := fun t => by
      refine ⟨?_, (X.isTransversal_slabPath hui hX.start hlevX).2.2.1 t,
        (Y.isTransversal_slabPath hui hY.start hlevY).2.2.1 t⟩
      rw [slabPath_eq]
      exact H.mem_hi _ (by simp only [slabHeight]; nlinarith [(restProfile_mem_Icc t).1])
    have hsa : s ≤ a := hu.trans hui
    have hslab := LinearMap.congr_fun ((LevelFamily.AgreeOn.pathMap_relabel
        (H.agree_hi J JX JY hJX hJY)) A
      (slabPath_zero p u a) (slabPath_one p u a) hg
      (X.isTransversal_slabPath hui hX.start hlevX) (Y.isTransversal_slabPath hui hY.start hlevY)
      hX.start.isRegular hlevX.isRegular (X.isLevelLink_link hX.start) (X.isLevelLink_link hlevX)
      (H.upperLink hJX hJY hu hX.start hY.start) (H.upperLink hJX hJY hsa hlevX hlevY)
      (Y.isLevelLink_link _) (Y.isLevelLink_link _) n) y
    -- the insertion
    have hlX := hlevX.erase hiX (haX (.inr i))
    have hlY := hlevY.erase hiY (haY (some i))
    have hag := H.agree_hi (J.erase i) _ _ hJX' hJY'
    have hmem : (p, a) ∈ hi ∩ ((X.family (JX.erase (.inr i))).dom ∩
        (Y.family (JY.erase (some i))).dom) := ⟨H.mem_hi a hsa, hlX.mem, hlY.mem⟩
    have hins : ∀ z : A.space (Y.link hlevY) n, CappedSystem.ins X B hiX hlevX (haX (.inr i)) rfl
        (vX (.inr i))
          (A.relabel hlevX.isRegular (H.upperLink hJX hJY hsa hlevX hlevY)
            (X.isLevelLink_link hlevX) n z) =
        A.relabel hlX.isRegular (H.upperLink hJX' hJY' hsa hlX hlY) (X.isLevelLink_link hlX) _
          (CappedSystem.ins Y B hiY hlevY (haY (some i)) rfl (vY (some i)) z) := fun z => by
      rw [hv i]
      exact CappedSystem.IsBlock.ins_agree H B hiX hiY (H.agree_hi J JX JY hJX hJY) ⟨H.mem_hi a
          hsa, hlevX.mem, hlevY.mem⟩
        hag hmem hlevX hlevY (haX (.inr i)) (haY (some i)) rfl z (vY (some i))
    refine (congrArg (fun z => (negOnePow k (lowExp dY rY (some i) JY)) •
      (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX')) •
        CappedSystem.fold X B haX vX (JX.erase (.inr i)) _ lX' τ hX' cX
          (CappedSystem.ins X B hiX hlevX (haX (.inr i)) rfl (vX (.inr i)) z)) hslab).trans ?_
    refine Eq.trans ?_ (map_smul _ _ _).symm
    congr 1
    refine (congrArg (fun z => (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX')) •
      CappedSystem.fold X B haX vX (JX.erase (.inr i)) _ lX' τ hX' cX z) (hins _)).trans ?_
    exact ih (J.erase i) (Finset.erase_ssubset hi') hJX' hJY' hsa hτ hX' hY'
      (fun q hq => ⟨hmin q (Finset.mem_of_mem_erase hq), (hJ q (Finset.mem_of_mem_erase hq)).2⟩)
      cX cY _

end IsBlock

end KhovanovStudies.RingMachine.CappedSystem

end
