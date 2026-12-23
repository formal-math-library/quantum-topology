/-
Two capped systems that make up a third one.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Steps
import Mathlib.Data.Finset.Option
import Mathlib.Data.Finset.Sum

/-!
# Blocks

A capped system is a block of `Z` in `Y` at a parameter when up to a height in the cap of a point of
`Y` its families are those of `Y`, outside a ball round that point, together with those of `Z`,
inside, and from that height on they are those of `Y`, where the top of `Z` is the section of the
point.  Below a lower height `Z` has no points and the families are again those of `Y`.  Above the
upper height its evaluations are those of `Y`.

## Main definitions and results

* `CappedSystem.IsBlock`: the relation.
* `CappedSystem.IsBlock.fold_upper`: above the block the evaluations agree.
* `CappedSystem.IsBlock.slab_lower`: slabs below it act on the two parts.
-/

open Set Metric
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {ι₁ ι₂ : Type} [DecidableEq ι₁]
  [DecidableEq ι₂]

/-- Over `p` the system `X` is `Y` with `Z` in the ball of radius `R` round the point `none`,
between the heights `b` and `s`. -/
structure IsBlock (X : CappedSystem P (ι₁ ⊕ ι₂)) (Y : CappedSystem P (Option ι₂))
    (Z : CappedSystem P ι₁) (p : P) (base lo hi : Set (P × ℝ)) (R b s : ℝ) : Prop where
  /-- The radius is positive. -/
  radius_pos : 0 < R
  /-- The inner points are those of `Z`. -/
  centre_inl : ∀ j, X.centre (.inl j) p = Z.centre j p
  /-- The outer points are those of `Y`. -/
  centre_inr : ∀ i, X.centre (.inr i) p = Y.centre (some i) p
  /-- The inner sections are those of `Z`. -/
  agree_inl : ∀ j, (X.sect (.inl j)).AgreeOn (Z.sect j)
    ((X.sect (.inl j)).dom ∩ (Z.sect j).dom)
  /-- The outer sections are those of `Y`. -/
  agree_inr : ∀ i, (X.sect (.inr i)).AgreeOn (Y.sect (some i))
    ((X.sect (.inr i)).dom ∩ (Y.sect (some i)).dom)
  /-- The lowest region reaches up to `b`. -/
  mem_base : ∀ u ≤ b, (p, u) ∈ base
  /-- The lower region reaches from `b` to `s`. -/
  mem_lo : ∀ u, b ≤ u → u ≤ s → (p, u) ∈ lo
  /-- The upper one reaches down to `s`. -/
  mem_hi : ∀ u, s ≤ u → (p, u) ∈ hi
  /-- Below `b` the inner system has no points. -/
  empty_base : ∀ u ≤ b, ∀ J₁ : Finset ι₁, (∀ j, j ∈ J₁) → ∀ x, ((p, u), x) ∉ (Z.family J₁).carrier
  /-- There the families with all inner points are those of `Y`. -/
  agree_base : ∀ J₁ J JX JY, (∀ j, j ∈ J₁) → JX = Finset.disjSum J₁ J →
    JY = Finset.insertNone J →
    (X.family JX).AgreeOn (Y.family JY) (base ∩ ((X.family JX).dom ∩ (Y.family JY).dom))
  /-- Below, the families are unions. -/
  union : ∀ J₁ J₂ JX JY, JX = Finset.disjSum J₁ J₂ → JY = Finset.insertNone J₂ →
    LevelFamily.IsUnion (X.family JX) (Y.family JY) (Z.family J₁)
      (lo ∩ ((X.family JX).dom ∩ ((Y.family JY).dom ∩ (Z.family J₁).dom)))
  /-- In both regions the top of `Z` is the section at `none`. -/
  agree_none : (Y.sect none).AgreeOn (Z.family ∅)
    ((lo ∩ hi) ∩ ((Y.sect none).dom ∩ (Z.family ∅).dom))
  /-- Above, the families are those of `Y`. -/
  agree_hi : ∀ J JX JY, JX = Finset.disjSum (∅ : Finset ι₁) J →
    JY = J.map Function.Embedding.some →
    (X.family JX).AgreeOn (Y.family JY) (hi ∩ ((X.family JX).dom ∩ (Y.family JY).dom))
  /-- Below, the outer part stays out of the ball. -/
  outside : ∀ u, b ≤ u → u ≤ s → ∀ (J : Finset ι₂) JY, JY = Finset.insertNone J →
    (p, u) ∈ (Y.family JY).dom →
    ∀ x, ((p, u), x) ∈ (Y.family JY).carrier → x ∉ closedBall (Y.centre none p) R
  /-- The inner part stays in it. -/
  inside : ∀ u, b ≤ u → u ≤ s → ∀ J₁, (p, u) ∈ (Z.family J₁).dom →
    ∀ x, ((p, u), x) ∈ (Z.family J₁).carrier → x ∈ ball (Y.centre none p) R

namespace IsBlock

variable [FiniteDimensional ℝ P] {X : CappedSystem P (ι₁ ⊕ ι₂)} {Y : CappedSystem P (Option ι₂)}
  {Z : CappedSystem P ι₁} {p : P} {base lo hi : Set (P × ℝ)} {R b s : ℝ}
  (H : IsBlock X Y Z p base lo hi R b s) {k : Type} [Field k] {A : SpaceTheory k} (B : BallProduct A)
include H

theorem upperLink {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J : Finset ι₂}
    (hJX : JX = Finset.disjSum ∅ J) (hJY : JY = J.map Function.Embedding.some) {u : ℝ}
    (hu : s ≤ u) (hX : X.IsLevel JX (p, u)) (hY : Y.IsLevel JY (p, u)) :
    (X.family JX).IsLevelLink (p, u) (Y.link hY) :=
  (H.agree_hi J JX JY hJX hJY).isLevelLink ⟨H.mem_hi u hu, hX.mem, hY.mem⟩ hY.isRegular
    (Y.isLevelLink_link hY)

/-- The link of the outer system at the top parametrises that of the whole. -/
theorem topLink {τ : ℝ} (hτ : s ≤ τ) (hX : X.IsLevel ∅ (p, τ)) (hY : Y.IsLevel ∅ (p, τ)) :
    (X.family ∅).IsLevelLink (p, τ) (Y.link hY) :=
  H.upperLink (J := ∅) (JX := ∅) (JY := ∅) rfl rfl hτ hX hY

theorem lowerLink {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J₁ : Finset ι₁}
    {J₂ : Finset ι₂} (hJX : JX = Finset.disjSum J₁ J₂) (hJY : JY = Finset.insertNone J₂) {u : ℝ}
    (hub : b ≤ u) (hu : u ≤ s) (hX : X.IsLevel JX (p, u)) (hY : Y.IsLevel JY (p, u))
    (hZ : Z.IsLevel J₁ (p, u)) :
    ∃ hs : IsBallSplit (Y.link hY) (Z.link hZ) (Y.centre none p) R,
      (X.family JX).IsLevelLink (p, u) ((Y.link hY).insert (Z.link hZ) hs) :=
  ⟨BallProduct.isBallSplit (Y.isLevelLink_link hY) (Z.isLevelLink_link hZ) H.radius_pos
      (H.outside u hub hu J₂ JY hJY hY.mem) (H.inside u hub hu J₁ hZ.mem),
    BallProduct.isLevelLink_insert (H.union J₁ J₂ JX JY hJX hJY)
      ⟨H.mem_lo u hub hu, hX.mem, hY.mem, hZ.mem⟩ hY.isRegular hZ.isRegular
      (Y.isLevelLink_link hY) (Z.isLevelLink_link hZ) _⟩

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
    X.slab A hua hX hX' n (H.join B hJX hJY hub hu hX hY hZ e y z) =
      H.join B hJX hJY (hub.trans hua) ha hX' hY' hZ' e (Y.slab A hua hY hY' nY y) (Z.slab A hua hZ hZ' nZ z) := by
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

/-- An outer section's link parametrises that of the whole system. -/
theorem sectLink_inr {i : ι₂} {u : ℝ} (hX : (p, u) ∈ (X.sect (.inr i)).dom)
    (hY : (p, u) ∈ (Y.sect (some i)).dom) :
    (X.sect (.inr i)).IsLevelLink (p, u) (Y.sectLink hY) :=
  (H.agree_inr i).isLevelLink ⟨hX, hY⟩ (Y.sect_regular' _ _ hY) (Y.isLevelLink_sectLink _)

/-- An outer insertion where both families agree is that of the outer system. -/
theorem ins_agree {O O' : Set (P × ℝ)} {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {i : ι₂}
    (hiX : Sum.inr i ∈ JX) (hiY : some i ∈ JY) {u : ℝ}
    (h : (X.family JX).AgreeOn (Y.family JY) O) (hu : (p, u) ∈ O)
    (h' : (X.family (JX.erase (.inr i))).AgreeOn (Y.family (JY.erase (some i))) O')
    (hu' : (p, u) ∈ O') (hX : X.IsLevel JX (p, u)) (hY : Y.IsLevel JY (p, u))
    (hdX : (p, u) ∈ (X.sect (.inr i)).dom) (hdY : (p, u) ∈ (Y.sect (some i)).dom) {n w m : ℤ}
    (e : n + w = m) (y : A.space (Y.link hY) n) (v : A.space (Y.sectLink hdY) w) :
    X.ins B hiX hX hdX e
        (A.relabel (X.sect_regular' _ _ hdX) (H.sectLink_inr hdX hdY)
          (X.isLevelLink_sectLink hdX) w v)
        (A.relabel hX.isRegular (h.isLevelLink hu hY.isRegular (Y.isLevelLink_link hY))
          (X.isLevelLink_link hX) n y) =
      A.relabel (hX.erase hiX hdX).isRegular
        (h'.isLevelLink hu' (hY.erase hiY hdY).isRegular (Y.isLevelLink_link _))
        (X.isLevelLink_link (hX.erase hiX hdX)) m (Y.ins B hiY hY hdY e v y) := by
  have hlX := hX.erase hiX hdX
  have hlY := hY.erase hiY hdY
  have hL := h.isLevelLink hu hY.isRegular (Y.isLevelLink_link hY)
  have sY := Y.isBallSplit hiY hY hdY
  have sX : IsBallSplit (Y.link hY) (Y.sectLink hdY) (X.centre (.inr i) p)
      (Y.radius (some i) (p, u)) := by
    rw [H.centre_inr]
    exact sY
  have hLK := h'.isLevelLink hu' hlY.isRegular (Y.isLevelLink_insert hiY hY hdY)
  have hh := X.ins_relabel B hiX hX hdX hL (H.sectLink_inr hdX hdY) (X.isLevelLink_link hlX) sX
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
      (H.sectLink_inr (haX (.inr i)) (haY (some i))) (X.isLevelLink_sectLink (haX (.inr i))) _ (vY (some i)))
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
      ((-1 : k) ^ koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX) •
          X.fold B haX vX JX u lX τ hX eX (A.relabel hX.start.isRegular
            (H.upperLink hJX hJY hu hX.start hY.start) (X.isLevelLink_link hX.start) n y) =
        A.relabel hX.finish.isRegular (H.topLink hτ hX.finish hY.finish)
          (X.isLevelLink_link hX.finish) m
          (((-1 : k) ^ koszulExp dY rY lY) • Y.fold B haY vY JY u lY τ hY eY y) := by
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
      simp only [koszulExp, zpow_zero, one_smul, fold, LinearMap.comp_apply,
        SpaceTheory.castDeg_rfl]
      have hut : u ≤ τ := hX.le_finish
      have hg : ∀ t, slabPath p u τ t ∈ hi ∩ ((X.family ∅).dom ∩ (Y.family ∅).dom) := fun t => by
        refine ⟨?_, (X.isTransversal_slabPath hut hX.start hX.finish).2.2.1 t,
          (Y.isTransversal_slabPath hut hY.start hY.finish).2.2.1 t⟩
        rw [slabPath_eq]
        exact H.mem_hi _ (by simp only [slabHeight]; nlinarith [(restProfile_mem_Icc t).1])
      exact LinearMap.congr_fun ((H.agree_hi ∅ ∅ ∅ rfl rfl).pathMap_relabel A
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
    rw [← LinearMap.smul_apply, X.fold_step B haX vX hr hX hiX hui hlevX hX' eX rfl cX,
      ← LinearMap.smul_apply, Y.fold_step B haY vY hrY hY hiY hui hlevY hY' eY rfl cY]
    have hlow : lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inr i) JX = lowExp dY rY (some i) JY := by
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
    have hslab := LinearMap.congr_fun ((H.agree_hi J JX JY hJX hJY).pathMap_relabel A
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
    have hins : ∀ z : A.space (Y.link hlevY) n, X.ins B hiX hlevX (haX (.inr i)) rfl (vX (.inr i))
          (A.relabel hlevX.isRegular (H.upperLink hJX hJY hsa hlevX hlevY)
            (X.isLevelLink_link hlevX) n z) =
        A.relabel hlX.isRegular (H.upperLink hJX' hJY' hsa hlX hlY) (X.isLevelLink_link hlX) _
          (Y.ins B hiY hlevY (haY (some i)) rfl (vY (some i)) z) := fun z => by
      rw [hv i]
      exact H.ins_agree B hiX hiY (H.agree_hi J JX JY hJX hJY) ⟨H.mem_hi a hsa, hlevX.mem, hlevY.mem⟩
        hag hmem hlevX hlevY (haX (.inr i)) (haY (some i)) rfl z (vY (some i))
    refine (congrArg (fun z => ((-1 : k) ^ lowExp dY rY (some i) JY) •
      ((-1 : k) ^ koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX') •
        X.fold B haX vX (JX.erase (.inr i)) _ lX' τ hX' cX
          (X.ins B hiX hlevX (haX (.inr i)) rfl (vX (.inr i)) z)) hslab).trans ?_
    refine Eq.trans ?_ (map_smul _ _ _).symm
    congr 1
    refine (congrArg (fun z => ((-1 : k) ^ koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX') •
      X.fold B haX vX (JX.erase (.inr i)) _ lX' τ hX' cX z) (hins _)).trans ?_
    exact ih (J.erase i) (Finset.erase_ssubset hi') hJX' hJY' hsa hτ hX' hY'
      (fun q hq => ⟨hmin q (Finset.mem_of_mem_erase hq), (hJ q (Finset.mem_of_mem_erase hq)).2⟩)
      cX cY _

end IsBlock

end Lasagna.GlTwo.CappedSystem

end
