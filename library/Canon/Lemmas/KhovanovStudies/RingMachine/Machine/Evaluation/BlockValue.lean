/-
The lasagna machine over a commutative ring: block value (the lasagna machine).
-/
import Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.BlockValue
import Canon.Lemmas.KhovanovStudies.RingMachine.Machine.Evaluation.Block

/-!
# Over a commutative ring: block value

The statements of
`Canon.Lemmas.FloerLinks.LasagnaMachine.Evaluation.BlockValue`
for theories with coefficients in a commutative ring.

Route: the proofs given there for a field, with signs written as `negOnePow` and the Künneth
maps asked to be injective, and bijective when one factor is flat.

## Main definitions and results

* `CappedSystem.IsBlock.ins_inner`: **An inner insertion acts on the inner factor.**
* `CappedSystem.IsBlock.ins_outer`: **An outer insertion acts on the outer factor, past the inner
  one.**
* `CappedSystem.IsBlock.ins_none`: **The top of the block inserts the inner state.**
* `CappedSystem.IsBlock.fold_lower`: **Evaluations through a block.**  The signed evaluation of
  the whole system on a product of a state of the outer and one of the inner system is the outer
  one, with the signed evaluation of the inner system as the class of the point of the block, up
  to the sign of moving the inner state to its place.
-/

open Set Metric
open scoped ContDiff

noncomputable section

open Lasagna Lasagna.GlTwo

namespace KhovanovStudies.RingMachine

namespace CappedSystem.IsBlock

open Lasagna.GlTwo.CappedSystem
open Lasagna.GlTwo.CappedSystem.IsBlock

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

/-- **An inner insertion acts on the inner factor.** -/
theorem ins_inner {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J₁ : Finset ι₁}
    {J₂ : Finset ι₂} (hJX : JX = Finset.disjSum J₁ J₂) (hJY : JY = Finset.insertNone J₂)
    {j : ι₁} (hj : j ∈ J₁) {a : ℝ} (hab : b ≤ a) (ha : a ≤ s) (hX : X.IsLevel JX (p, a))
    (hY : Y.IsLevel JY (p, a)) (hZ : Z.IsLevel J₁ (p, a)) (hjX : Sum.inl j ∈ JX)
    (hJX' : JX.erase (.inl j) = Finset.disjSum (J₁.erase j) J₂)
    (hdX : (p, a) ∈ (X.sect (.inl j)).dom) (hdZ : (p, a) ∈ (Z.sect j).dom)
    (hball : closedBall (Z.centre j p) (Z.radius j (p, a)) ⊆ ball (Y.centre none p) R)
    {nY nZ n w nZ' n' : ℤ} (e : nY + nZ = n) (ew : n + w = n') (ez : nZ + w = nZ')
    (e' : nY + nZ' = n') (y : A.space (Y.link hY) nY) (z : A.space (Z.link hZ) nZ)
    (v : A.space (Z.sectLink hdZ) w) :
    CappedSystem.ins X B hjX hX hdX ew
        (A.relabel (X.sect_regular' _ _ hdX) (H.sectLink_inl hdX hdZ)
          (X.isLevelLink_sectLink hdX) w v)
        (CappedSystem.IsBlock.join H B hJX hJY hab ha hX hY hZ e y z) =
      CappedSystem.IsBlock.join H B hJX' hJY hab ha (hX.erase hjX hdX) hY (hZ.erase hj hdZ) e' y
        (CappedSystem.ins Z B hj hZ hdZ ez v z) := by
  have hW := (hX.erase hjX hdX).isRegular
  have hZ' := hZ.erase hj hdZ
  obtain ⟨s₂, h₁₂⟩ := H.lowerLink hJX hJY hab ha hX hY hZ
  have hsect : ∀ x, ((p, a), x) ∈ (X.sect (.inl j)).carrier →
      x ∈ ball (Z.centre j p) (Z.radius j (p, a)) := fun x hx =>
    Z.sect_mem_ball' j _ hdZ x (((H.agree_inl j).carrier _ ⟨hdX, hdZ⟩ x).1 hx)
  have hout : ∀ x, ((p, a), x) ∈ (X.family JX).carrier →
      x ∉ closedBall (Z.centre j p) (Z.radius j (p, a)) := fun x hx => by
    rcases ((H.union J₁ J₂ JX JY hJX hJY).carrier _
      ⟨H.mem_lo a hab ha, hX.mem, hY.mem, hZ.mem⟩ x).1 hx with hy | hz
    · exact fun h => H.outside a hab ha J₂ JY hJY hY.mem x hy (ball_subset_closedBall (hball h))
    · exact Z.family_notMem_ball' J₁ j hj _ hZ.mem hdZ x hz
  have hK := H.sectLink_inl hdX hdZ
  have hU := X.isUnion' JX _ hjX
  have rX := X.sect_regular' _ _ hdX
  have t₃ : IsBallSplit (X.link hX) (Z.sectLink hdZ) (Z.centre j p) (Z.radius j (p, a)) :=
    BallProduct.isBallSplit (X.isLevelLink_link hX) hK (Z.radius_pos hdZ) hout hsect
  have t₃' : IsBallSplit (X.link hX) (Z.sectLink hdZ) (X.centre (.inl j) p)
      (Z.radius j (p, a)) := by
    rw [H.centre_inl]
    exact t₃
  have hMW := BallProduct.isLevelLink_insert hU ⟨hX.mem, hdX⟩ hX.isRegular rX
    (X.isLevelLink_link hX) hK t₃
  have hMW' := BallProduct.isLevelLink_insert hU ⟨hX.mem, hdX⟩ hX.isRegular rX
    (X.isLevelLink_link hX) hK t₃'
  have h := CappedSystem.ins_relabel X B hjX hX hdX (X.isLevelLink_link hX) hK
    (X.isLevelLink_link (hX.erase hjX hdX)) t₃' hMW' ew (CappedSystem.IsBlock.join H B hJX hJY hab
        ha hX hY hZ e y z) v
  have hid : ∀ {K : Finset (ι₁ ⊕ ι₂)} (hl : X.IsLevel K (p, a)) {m : ℤ}
      (x : A.space (X.link hl) m),
      A.relabel hl.isRegular (X.isLevelLink_link hl) (X.isLevelLink_link hl) m x = x :=
    fun hl m x => LinearMap.congr_fun (A.pathMap_const hl.isRegular (X.isLevelLink_link hl) m) x
  erw [hid, hid] at h
  refine h.trans ((LinearMap.congr_fun₂ (B.levelMul_centre (H.centre_inl j) t₃' t₃ hW hMW' hMW
    (X.isLevelLink_link _) ew) _ v).trans ?_)
  have hq : (p, a) ∈ lo ∩ ((X.family (JX.erase (.inl j))).dom ∩
      ((Y.family JY).dom ∩ (Z.family (J₁.erase j)).dom)) :=
    ⟨H.mem_lo a hab ha, (hX.erase hjX hdX).mem, hY.mem, hZ'.mem⟩
  obtain ⟨t₂, hW₂⟩ := H.lowerLink hJX' hJY hab ha (hX.erase hjX hdX) hY hZ'
  exact B.levelMul_assoc hU (H.union (J₁.erase j) J₂ _ JY hJX' hJY) ⟨hX.mem, hdX⟩ hq hX.isRegular rX
    hY.isRegular hZ'.isRegular hW (Y.isLevelLink_link hY) hK s₂
    (Z.isBallSplit hj hZ hdZ) h₁₂ (Z.isLevelLink_insert hj hZ hdZ) (X.isLevelLink_link hX)
    (Z.isLevelLink_link hZ') t₃ t₂ hball hMW hW₂ (X.isLevelLink_link _) e ez ew e' y z v

/-- **An outer insertion acts on the outer factor, past the inner one.** -/
theorem ins_outer {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J₁ : Finset ι₁}
    {J₂ : Finset ι₂} (hJX : JX = Finset.disjSum J₁ J₂) (hJY : JY = Finset.insertNone J₂)
    {i : ι₂} {a : ℝ} (hab : b ≤ a) (ha : a ≤ s) (hX : X.IsLevel JX (p, a))
    (hY : Y.IsLevel JY (p, a)) (hZ : Z.IsLevel J₁ (p, a)) (hiX : Sum.inr i ∈ JX)
    (hiY : some i ∈ JY) (hJX' : JX.erase (.inr i) = Finset.disjSum J₁ (J₂.erase i))
    (hJY' : JY.erase (some i) = Finset.insertNone (J₂.erase i))
    (hdX : (p, a) ∈ (X.sect (.inr i)).dom) (hdY : (p, a) ∈ (Y.sect (some i)).dom)
    (hball : Disjoint (closedBall (Y.centre none p) R)
      (closedBall (Y.centre (some i) p) (Y.radius (some i) (p, a))))
    {nY nZ n w nY' n' : ℤ} (e : nY + nZ = n) (ew : n + w = n') (ey : nY + w = nY')
    (e' : nY' + nZ = n') (y : A.space (Y.link hY) nY) (z : A.space (Z.link hZ) nZ)
    (v : A.space (Y.sectLink hdY) w) :
    CappedSystem.ins X B hiX hX hdX ew
        (A.relabel (X.sect_regular' _ _ hdX) (H.sectLink_inr hdX hdY)
          (X.isLevelLink_sectLink hdX) w v)
        (CappedSystem.IsBlock.join H B hJX hJY hab ha hX hY hZ e y z) =
      (negOnePow k ((nZ * w))) • CappedSystem.IsBlock.join H B hJX' hJY' hab ha (hX.erase hiX hdX)
          (hY.erase hiY hdY) hZ e'
        (CappedSystem.ins Y B hiY hY hdY ey v y) z := by
  have hW := (hX.erase hiX hdX).isRegular
  have hY' := hY.erase hiY hdY
  obtain ⟨s₂, h₁₂⟩ := H.lowerLink hJX hJY hab ha hX hY hZ
  have hsect : ∀ x, ((p, a), x) ∈ (X.sect (.inr i)).carrier →
      x ∈ ball (Y.centre (some i) p) (Y.radius (some i) (p, a)) := fun x hx =>
    Y.sect_mem_ball' _ _ hdY x (((H.agree_inr i).carrier _ ⟨hdX, hdY⟩ x).1 hx)
  have hout : ∀ x, ((p, a), x) ∈ (X.family JX).carrier →
      x ∉ closedBall (Y.centre (some i) p) (Y.radius (some i) (p, a)) := fun x hx => by
    rcases ((H.union J₁ J₂ JX JY hJX hJY).carrier _
      ⟨H.mem_lo a hab ha, hX.mem, hY.mem, hZ.mem⟩ x).1 hx with hy | hz
    · exact Y.family_notMem_ball' JY _ hiY _ hY.mem hdY x hy
    · exact fun h => Set.disjoint_left.1 hball
        (ball_subset_closedBall (H.inside a hab ha J₁ hZ.mem x hz)) h
  have hK := H.sectLink_inr hdX hdY
  have hU := X.isUnion' JX _ hiX
  have rX := X.sect_regular' _ _ hdX
  have t₃ : IsBallSplit (X.link hX) (Y.sectLink hdY) (Y.centre (some i) p)
      (Y.radius (some i) (p, a)) :=
    BallProduct.isBallSplit (X.isLevelLink_link hX) hK (Y.radius_pos hdY) hout hsect
  have t₃' : IsBallSplit (X.link hX) (Y.sectLink hdY) (X.centre (.inr i) p)
      (Y.radius (some i) (p, a)) := by
    rw [H.centre_inr]
    exact t₃
  have hMW := BallProduct.isLevelLink_insert hU ⟨hX.mem, hdX⟩ hX.isRegular rX
    (X.isLevelLink_link hX) hK t₃
  have hMW' := BallProduct.isLevelLink_insert hU ⟨hX.mem, hdX⟩ hX.isRegular rX
    (X.isLevelLink_link hX) hK t₃'
  have h := CappedSystem.ins_relabel X B hiX hX hdX (X.isLevelLink_link hX) hK
    (X.isLevelLink_link (hX.erase hiX hdX)) t₃' hMW' ew (CappedSystem.IsBlock.join H B hJX hJY hab
        ha hX hY hZ e y z) v
  have hid : ∀ {K : Finset (ι₁ ⊕ ι₂)} (hl : X.IsLevel K (p, a)) {m : ℤ}
      (x : A.space (X.link hl) m),
      A.relabel hl.isRegular (X.isLevelLink_link hl) (X.isLevelLink_link hl) m x = x :=
    fun hl m x => LinearMap.congr_fun (A.pathMap_const hl.isRegular (X.isLevelLink_link hl) m) x
  erw [hid, hid] at h
  refine h.trans ((LinearMap.congr_fun₂ (B.levelMul_centre (H.centre_inr i) t₃' t₃ hW hMW' hMW
    (X.isLevelLink_link _) ew) _ v).trans ?_)
  have hq : (p, a) ∈ lo ∩ ((X.family (JX.erase (.inr i))).dom ∩
      ((Y.family (JY.erase (some i))).dom ∩ (Z.family J₁).dom)) :=
    ⟨H.mem_lo a hab ha, (hX.erase hiX hdX).mem, hY'.mem, hZ.mem⟩
  obtain ⟨t₂, hW₂⟩ := H.lowerLink hJX' hJY' hab ha (hX.erase hiX hdX) hY' hZ
  exact B.levelMul_comm hU (H.union J₁ (J₂.erase i) _ _ hJX' hJY') ⟨hX.mem, hdX⟩ hq hX.isRegular rX
    hY'.isRegular hZ.isRegular hW (Z.isLevelLink_link hZ) hK s₂
    (Y.isBallSplit hiY hY hdY) h₁₂ (Y.isLevelLink_insert hiY hY hdY) (X.isLevelLink_link hX)
    (Y.isLevelLink_link hY') t₃ t₂ hball hMW hW₂ (X.isLevelLink_link _) e ey ew e' y z v

/-- **The top of the block inserts the inner state.** -/
theorem ins_none {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)} {J₂ : Finset ι₂}
    (hJX : JX = Finset.disjSum ∅ J₂) (hJY : JY = Finset.insertNone J₂) (hn : none ∈ JY)
    (hJY' : JY.erase none = J₂.map Function.Embedding.some) (hbs : b ≤ s) (hX : X.IsLevel JX (p, s))
    (hY : Y.IsLevel JY (p, s)) (hZ : Z.IsLevel ∅ (p, s)) (hdY : (p, s) ∈ (Y.sect none).dom)
    {nY nZ n : ℤ} (e : nY + nZ = n) (y : A.space (Y.link hY) nY) (z : A.space (Z.link hZ) nZ) :
    A.relabel hX.isRegular (H.upperLink hJX hJY' le_rfl hX (hY.erase hn hdY))
        (X.isLevelLink_link hX) n
        (CappedSystem.ins Y B hn hY hdY e
          (A.relabel (Y.sect_regular' _ _ hdY) (H.sectLink_none hbs hdY hZ)
            (Y.isLevelLink_sectLink hdY) nZ z) y) =
      CappedSystem.IsBlock.join H B hJX hJY hbs le_rfl hX hY hZ e y z := by
  obtain ⟨hs, hI⟩ := H.lowerLink hJX hJY hbs le_rfl hX hY hZ
  have hY' := hY.erase hn hdY
  have hK := H.sectLink_none hbs hdY hZ
  have hLK := BallProduct.isLevelLink_insert (Y.isUnion' JY none hn) ⟨hY.mem, hdY⟩ hY.isRegular
    (Y.sect_regular' _ _ hdY) (Y.isLevelLink_link hY) hK hs
  have h := CappedSystem.ins_relabel Y B hn hY hdY (Y.isLevelLink_link hY) hK (Y.isLevelLink_link
      hY') hs hLK
    e y z
  have hid : ∀ {K : Finset (Option ι₂)} (hl : Y.IsLevel K (p, s)) {m : ℤ}
      (x : A.space (Y.link hl) m),
      A.relabel hl.isRegular (Y.isLevelLink_link hl) (Y.isLevelLink_link hl) m x = x :=
    fun hl m x => LinearMap.congr_fun (A.pathMap_const hl.isRegular (Y.isLevelLink_link hl) m) x
  erw [hid, hid] at h
  have hag := H.agree_hi J₂ JX _ hJX hJY'
  have hmem : (p, s) ∈ hi ∩ ((X.family JX).dom ∩ (Y.family (JY.erase none)).dom) :=
    ⟨H.mem_hi s le_rfl, hX.mem, hY'.mem⟩
  rw [h, ← LinearMap.congr_fun₂ (B.levelMul_agree hag hmem hs hX.isRegular hY'.isRegular hI hLK
    (H.upperLink hJX hJY' le_rfl hX hY') (Y.isLevelLink_link hY') e) y z]
  exact B.relabel_levelMul hs hX.isRegular hI _ (X.isLevelLink_link hX) e y z

/-- **Evaluations through a block.**  The signed evaluation of the whole system on a product of a
state of the outer and one of the inner system is the outer one, with the signed evaluation of the
inner system as the class of the point of the block, up to the sign of moving the inner state to
its place. -/
theorem fold_lower (hs : aY none = s)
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
    (hZs : ∀ j, aZ j ≤ s)
    (hballZ : ∀ j, closedBall (Z.centre j p) (Z.radius j (p, aZ j)) ⊆ ball (Y.centre none p) R)
    (hballY : ∀ i, b ≤ aY (some i) → aY (some i) ≤ s → Disjoint (closedBall (Y.centre none p) R)
      (closedBall (Y.centre (some i) p) (Y.radius (some i) (p, aY (some i))))) :
    ∀ (N : ℕ) (J₁ : Finset ι₁) (J₂ : Finset ι₂) (_ : J₁.card + J₂.card = N)
      {JX : Finset (ι₁ ⊕ ι₂)} {JY : Finset (Option ι₂)}
      (hJX : JX = Finset.disjSum J₁ J₂) (hJY : JY = Finset.insertNone J₂) {u τ : ℝ}
      (hub : b ≤ u) (hu : u ≤ s) (hτ : s ≤ τ) {lX : List (ι₁ ⊕ ι₂)} {lY : List (Option ι₂)} {lZ :
          List ι₁}
      (hX : X.IsSchedule p (Sum.elim aZ fun i => aY (some i)) JX u lX τ)
      (hY : Y.IsSchedule p aY JY u lY τ) (hZ : Z.IsSchedule p aZ J₁ u lZ s)
      (_ : ∀ j ∈ J₁, u ≤ aZ j) (_ : ∀ i ∈ J₂, u ≤ aY (some i) ∧ aY (some i) ≤ τ)
      {nY D nX m : ℤ} (e : nY + D = nX)
      (eX : nX + (lX.map (Sum.elim d₁ fun i => dY (some i))).sum = m)
      (eY : nY + (lY.map dY).sum = m) (eZ : D + (lZ.map d₁).sum = dY none)
      (y : A.space (Y.link hY.start) nY) (z : A.space (Z.link hZ.start) D)
      (_ : vY none = A.relabel (Y.sect_regular' none _ (haY none))
        (hs ▸ H.sectLink_none (hub.trans hu) (hs ▸ haY none) hZ.finish) (Y.isLevelLink_sectLink
            (haY none)) _
        ((negOnePow k (koszulExp d₁ rZ lZ)) • CappedSystem.fold Z B haZ vZ J₁ u lZ s hZ eZ z)),
      (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX)) •
          CappedSystem.fold X B haX vX JX u lX τ hX eX
            (CappedSystem.IsBlock.join H B hJX hJY hub hu hX.start hY.start hZ.start e y z) =
        (negOnePow k ((D * ∑ i ∈ J₂ with rY (some i) < rY none, dY (some i)))) •
          A.relabel hX.finish.isRegular (H.topLink hτ hX.finish hY.finish)
            (X.isLevelLink_link hX.finish) m
            ((negOnePow k (koszulExp dY rY lY)) • CappedSystem.fold Y B haY vY JY u lY τ hY eY y) :=
                by
  subst hs
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro J₁ J₂ hN JX JY hJX hJY u τ hub hu hτ lX lY lZ hX hY hZ h₁ h₂ nY D nX m e eX eY eZ y z hκ
    subst hJX hJY
    have hgoodY : ∀ q, X.IsGood (p, aY q) ∧ Y.IsGood (p, aY q) ∧ Z.IsGood (p, aY q) :=
      fun q => hgood _ (Or.inr ⟨q, rfl⟩)
    have hgoodX : ∀ q, X.IsGood (p, Sum.elim aZ (fun i => aY (some i)) q) ∧
        Y.IsGood (p, Sum.elim aZ (fun i => aY (some i)) q) ∧
        Z.IsGood (p, Sum.elim aZ (fun i => aY (some i)) q) := fun q => by
      rcases q with j | i
      exacts [hgood _ (Or.inl ⟨j, rfl⟩), hgoodY (some i)]
    have hdomX := (X.dom_family' _ _).1 hX.start.mem
    have hdomY := (Y.dom_family' _ _).1 hY.start.mem
    have hdomZ := (Z.dom_family' _ _).1 hZ.start.mem
    have hbX : ∀ q, Sum.elim aZ (fun i => aY (some i)) q < X.height q p + X.cap q p := fun q => by
      have h := haX q
      rw [X.dom_sect'] at h
      exact h.2
    have hbY : ∀ q, aY q < Y.height q p + Y.cap q p := fun q => by
      have h := haY q
      rw [Y.dom_sect'] at h
      exact h.2
    have hbZ : ∀ j, aZ j < Z.height j p + Z.cap j p := fun j => by
      have h := haZ j
      rw [Z.dom_sect'] at h
      exact h.2
    -- the levels at a height that comes next
    have hlev : ∀ a, (X.IsGood (p, a) ∧ Y.IsGood (p, a) ∧ Z.IsGood (p, a)) → u ≤ a → a ≤ (aY none) →
        (∀ j ∈ J₁, a ≤ aZ j) → (∀ i ∈ J₂, a ≤ aY (some i)) →
        X.IsLevel (Finset.disjSum J₁ J₂) (p, a) ∧ Y.IsLevel (Finset.insertNone J₂) (p, a) ∧
          Z.IsLevel J₁ (p, a) := fun a hg hua has ha₁ ha₂ =>
      ⟨X.isLevel_of_isGood hg.1 <| (X.dom_family' _ _).2 ⟨fun q hq => by
          rcases q with j | i
          · exact (ha₁ j (by simpa using hq)).trans_lt (hbX (.inl j))
          · exact (ha₂ i (by simpa using hq)).trans_lt (hbX (.inr i)),
          fun q hq => (hdomX.2 q hq).trans_le hua⟩,
        Y.isLevel_of_isGood hg.2.1 <| (Y.dom_family' _ _).2 ⟨fun q hq => by
          rcases q with _ | i
          · exact has.trans_lt (hbY none)
          · exact (ha₂ i (by simpa using hq)).trans_lt (hbY (some i)),
          fun q hq => (hdomY.2 q hq).trans_le hua⟩,
        Z.isLevel_of_isGood hg.2.2 <| (Z.dom_family' _ _).2
          ⟨fun j hj => (ha₁ j hj).trans_lt (hbZ j), fun j hj => (hdomZ.2 j hj).trans_le hua⟩⟩
    by_cases hsw : J₁ = ∅ ∧ ∀ i ∈ J₂, (aY none) ≤ aY (some i)
    · -- the top of the block
      obtain ⟨rfl, hge⟩ := hsw
      obtain rfl : lZ = [] := List.toFinset_eq_empty_iff _ |>.1 hZ.toFinset_eq.2
      obtain rfl : D = dY none := by simpa using eZ
      obtain ⟨lX', lY', h⟩ : ∃ lX' lY', ∃ hl : X.IsLevel (Finset.disjSum ∅ J₂) (p, (aY none)) ∧
          Y.IsLevel (Finset.insertNone J₂) (p, (aY none)) ∧ Z.IsLevel ∅ (p, (aY none)),
          X.IsSchedule p (Sum.elim aZ fun i => aY (some i)) (Finset.disjSum ∅ J₂) (aY none) lX' τ ∧
            Y.IsSchedule p aY ((Finset.insertNone J₂).erase none) (aY none) lY' τ := by
        have hl := hlev (aY none) (hgoodY none) hu le_rfl (by simp) hge
        obtain ⟨lX', hX'⟩ := X.exists_isSchedule_of_heights haX hX.finish _ hl.1 hτ fun q hq => by
          rcases q with j | i
          · simp at hq
          · have hi : i ∈ J₂ := by simpa using hq
            exact ⟨(hgoodX _).1, hge i hi, (h₂ i hi).2⟩
        obtain ⟨lY', hY'⟩ := Y.exists_isSchedule_of_heights haY hY.finish _
          (hl.2.1.erase (Finset.none_mem_insertNone) (haY none)) hτ fun q hq => by
          rcases q with _ | i
          · simp at hq
          · have hi : i ∈ J₂ := by simpa using hq
            exact ⟨(hgoodY _).2.1, hge i hi, (h₂ i hi).2⟩
        exact ⟨lX', lY', hl, hX', hY'⟩
      obtain ⟨⟨hlX, hlY, hlZ⟩, hX', hY'⟩ := h
      have eX' : nX + (lX'.map (Sum.elim d₁ fun i => dY (some i))).sum = m := by
        rw [hX'.sum_eq, ← hX.sum_eq, eX]
      have eY' : nX + (lY'.map dY).sum = m := by
        rw [← e, ← eY, hY.sum_eq, hY'.sum_eq,
          ← Finset.add_sum_erase _ _ (Finset.none_mem_insertNone (s := J₂))]
        ring
      have hJY' : (Finset.insertNone J₂).erase none = J₂.map Function.Embedding.some := by
        ext (_ | i) <;> simp
      have hlow : lowExp dY rY none (Finset.insertNone J₂) =
          dY none * ∑ i' ∈ J₂ with rY (some i') < rY none, dY (some i') := by
        simp [lowExp, Finset.sum_filter]
      set ys := CappedSystem.slab Y A hu hY.start hlY nY y
      set zs := CappedSystem.slab Z A hu hZ.start hlZ (dY none) z
      have hz : vY none = A.relabel (Y.sect_regular' none _ (haY none))
          (H.sectLink_none (hub.trans hu) (haY none) hlZ) (Y.isLevelLink_sectLink (haY none)) _ zs
              := by
        rw [hκ]
        simp only [koszulExp, negOnePow_zero, one_smul, fold, LinearMap.comp_apply,
          SpaceTheory.castDeg_rfl]
        rfl
      have hins : A.relabel hlX.isRegular
          (H.upperLink rfl hJY' le_rfl hlX (hlY.erase Finset.none_mem_insertNone (haY none)))
          (X.isLevelLink_link hlX) nX
          (CappedSystem.ins Y B Finset.none_mem_insertNone hlY (haY none) e (vY none) ys) =
          CappedSystem.IsBlock.join H B rfl rfl (hub.trans hu) le_rfl hlX hlY hlZ e ys zs := by
        rw [hz]
        exact CappedSystem.IsBlock.ins_none H B rfl rfl Finset.none_mem_insertNone hJY' (hub.trans
            hu) hlX hlY hlZ (haY none) e ys zs
      have hup := CappedSystem.IsBlock.fold_upper H B haX haY vX vY hvr hr hrY hrr
        (fun i => ⟨(hgoodY _).1, (hgoodY _).2.1⟩) J₂ rfl hJY' le_rfl hτ hX' hY'
        (fun i hi => ⟨hge i hi, (h₂ i hi).2⟩) eX' eY'
        (CappedSystem.ins Y B Finset.none_mem_insertNone hlY (haY none) e (vY none) ys)
      let F := fun w => (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r lX')) •
        CappedSystem.fold X B haX vX (Finset.disjSum ∅ J₂) (aY none) lX' τ hX' eX' w
      refine (CappedSystem.fold_start_apply X B haX vX hr hX hX' hu eX eX' _).trans ?_
      refine (congrArg F ((CappedSystem.IsBlock.slab_lower H B rfl rfl hub hu le_rfl hu hX.start
          hY.start hZ.start hlX hlY
        hlZ e y z).trans hins.symm)).trans (hup.trans ?_)
      refine Eq.trans ?_ (congrArg _ (congrArg _ (CappedSystem.fold_step_apply Y B haY vY hrY hY
        Finset.none_mem_insertNone hu hlY hY' eY e eY' y).symm))
      rw [hlow]
      refine Eq.trans ?_ (congrArg _ (map_smul _ _ _).symm)
      rw [smul_smul, negOnePow_mul_self, one_smul]
    -- the next point is below the top
    obtain ⟨q, hq, hmin⟩ := (Finset.disjSum J₁ J₂).exists_min_image
      (Sum.elim aZ fun i => aY (some i)) (by
        by_contra hne
        refine hsw ⟨?_, fun i hi => absurd ⟨.inr i, by simpa using hi⟩ hne⟩
        exact Finset.eq_empty_of_forall_notMem fun j hj => hne ⟨.inl j, by simpa using hj⟩)
    have hm₁ : ∀ j ∈ J₁, Sum.elim aZ (fun i => aY (some i)) q ≤ aZ j := fun j hj =>
      hmin (.inl j) (by simpa using hj)
    have hm₂ : ∀ i ∈ J₂, Sum.elim aZ (fun i => aY (some i)) q ≤ aY (some i) := fun i hi =>
      hmin (.inr i) (by simpa using hi)
    have hqs : Sum.elim aZ (fun i => aY (some i)) q ≤ (aY none) := by
      rcases J₁.eq_empty_or_nonempty with hJ | ⟨j, hj⟩
      · by_contra hlt
        exact hsw ⟨hJ, fun i hi => (not_le.1 hlt).le.trans (hm₂ i hi)⟩
      · exact (hm₁ j hj).trans (hZs j)
    rcases q with j | i
    · -- an inner point
      have hj : j ∈ J₁ := by simpa using hq
      obtain ⟨hlX, hlY, hlZ⟩ := hlev (aZ j) (hgoodX (.inl j)) (h₁ j hj) hqs hm₁ hm₂
      have hjX : Sum.inl j ∈ Finset.disjSum J₁ J₂ := hq
      have hJX' : (Finset.disjSum J₁ J₂).erase (.inl j) = Finset.disjSum (J₁.erase j) J₂ := by
        ext (a | a) <;> simp
      obtain ⟨lX', hX'⟩ : ∃ l, X.IsSchedule p (Sum.elim aZ fun i => aY (some i))
          ((Finset.disjSum J₁ J₂).erase (.inl j)) (Sum.elim aZ (fun i => aY (some i)) (.inl j)) l τ
              :=
        X.exists_isSchedule_of_heights haX hX.finish _
        (hlX.erase hjX (haX (.inl j))) (hqs.trans hτ) fun q' hq' => by
          rw [hJX'] at hq'
          rcases q' with j' | i'
          · have hj' : j' ∈ J₁ := Finset.mem_of_mem_erase (by simpa using hq')
            exact ⟨(hgoodX _).1, hm₁ j' hj', (hZs j').trans hτ⟩
          · have hi' : i' ∈ J₂ := by simpa using hq'
            exact ⟨(hgoodX _).1, hm₂ i' hi', (h₂ i' hi').2⟩
      obtain ⟨lY', hY'⟩ := Y.exists_isSchedule_of_heights haY hY.finish _ hlY (hqs.trans hτ)
        fun q' hq' => by
          rcases q' with _ | i'
          · exact ⟨(hgoodY _).2.1, hqs, hτ⟩
          · have hi' : i' ∈ J₂ := by simpa using hq'
            exact ⟨(hgoodY _).2.1, hm₂ i' hi', (h₂ i' hi').2⟩
      obtain ⟨lZ', hZ'⟩ := Z.exists_isSchedule_of_heights haZ hZ.finish (J₁.erase j)
        (hlZ.erase hj (haZ j)) hqs fun j' hj' =>
          ⟨(hgoodX (.inl j')).2.2, hm₁ j' (Finset.mem_of_mem_erase hj'), hZs j'⟩
      have cX : nX + d₁ j + (lX'.map (Sum.elim d₁ fun i => dY (some i))).sum = m := by
        rw [← eX, hX.sum_eq, hX'.sum_eq, ← Finset.add_sum_erase _ _ hjX]
        simp only [Sum.elim_inl]; ring
      have cY : nY + (lY'.map dY).sum = m := by rw [hY'.sum_eq, ← hY.sum_eq, eY]
      have cZ : D + d₁ j + (lZ'.map d₁).sum = dY none := by
        rw [← eZ, hZ.sum_eq, hZ'.sum_eq, ← Finset.add_sum_erase _ _ hj]; ring
      have hlow : lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inl j) (Finset.disjSum J₁ J₂) =
          lowExp d₁ rZ j J₁ + d₁ j * ∑ i' ∈ J₂ with rY (some i') < rY none, dY (some i') := by
        have hiff : ∀ i, r (.inr i) < r (.inl j) ↔ rY (some i) < rY none := fun i => by
          have h := hrm j i
          have h' : rY none ≠ rY (some i) := hrY.ne (by simp)
          have h'' : r (.inl j) ≠ r (.inr i) := hr.ne (by simp)
          omega
        simp [lowExp, Finset.sum_filter, hrl, hiff, mul_add]
      set ys := CappedSystem.slab Y A (h₁ j hj) hY.start hlY nY y
      set z' := CappedSystem.ins Z B hj hlZ (haZ j) rfl (vZ j)
          (CappedSystem.slab Z A (h₁ j hj) hZ.start hlZ D
          z) with hz'
      have hn' : nY + (D + d₁ j) = nX + d₁ j := by rw [← e, add_assoc]
      have h := ih _ (by rw [← hN]; exact Nat.add_lt_add_right (Finset.card_erase_lt_of_mem hj) _)
        (J₁.erase j) J₂ rfl hJX' rfl (hub.trans (h₁ j hj)) hqs hτ hX' hY' hZ'
        (fun j' hj' => hm₁ j' (Finset.mem_of_mem_erase hj'))
        (fun i hi => ⟨hm₂ i hi, (h₂ i hi).2⟩) hn' cX cY cZ
        ys ((negOnePow k (lowExp d₁ rZ j J₁)) • z') (by
          rw [hκ, CappedSystem.fold_step_apply Z B haZ vZ hrZ hZ hj (h₁ j hj) hlZ hZ' eZ rfl cZ z]
          exact congrArg _ (((congrArg _ (map_smul _ _ _)).trans (smul_comm _ _ _)).symm))
      let F := fun w => (negOnePow k (lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inl j)
        (Finset.disjSum J₁ J₂))) • (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r
            lX')) •
          CappedSystem.fold X B haX vX ((Finset.disjSum J₁ J₂).erase (.inl j)) _ lX' τ hX' cX w
      refine (CappedSystem.fold_step_apply X B haX vX hr hX hjX (h₁ j hj) hlX hX' eX rfl cX
          _).trans ?_
      have hstep : CappedSystem.ins X B hjX hlX (haX (.inl j)) rfl (vX (.inl j))
          (CappedSystem.slab X A (h₁ j hj) hX.start hlX nX
            (CappedSystem.IsBlock.join H B rfl rfl hub hu hX.start hY.start hZ.start e y z)) =
          CappedSystem.IsBlock.join H B hJX' rfl (hub.trans (h₁ j hj)) hqs (hlX.erase hjX (haX
              (.inl j))) hlY (hlZ.erase hj (haZ j)) hn'
            ys z' := by
        rw [hvl j]
        exact (congrArg _ (CappedSystem.IsBlock.slab_lower H B rfl rfl hub hu hqs (h₁ j hj)
            hX.start hY.start hZ.start hlX
          hlY hlZ e y z)).trans (CappedSystem.IsBlock.ins_inner H B rfl rfl hj (hub.trans (h₁ j
              hj)) hqs hlX hlY hlZ hjX hJX' (haX (.inl j))
            (haZ j) (hballZ j) e rfl rfl hn' ys _ (vZ j))
      have h' := eq_smul_of_map_smul (((negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r
          lX'))
          • CappedSystem.fold X B haX vX ((Finset.disjSum J₁ J₂).erase (.inl j)) _ lX' τ hX' cX) ∘ₗ
          CappedSystem.IsBlock.join H B hJX' rfl (hub.trans (h₁ j hj)) hqs (hlX.erase hjX (haX
              (.inl j))) hlY (hlZ.erase hj (haZ j)) hn' ys)
        (negOnePow_mul_self k _) h
      refine ((congrArg F hstep).trans (congrArg (fun w =>
          (negOnePow k (lowExp (Sum.elim d₁ fun i =>
        dY (some i)) r (.inl j) (Finset.disjSum J₁ J₂))) • w) h')).trans ?_
      refine Eq.trans ?_ (congrArg _ (congrArg _
        (CappedSystem.fold_start_apply Y B haY vY hrY hY hY' (h₁ j hj) eY cY y).symm))
      refine (smul_smul _ _ _).trans ((smul_smul _ _ _).trans (congrArg (fun c : k => c • _) ?_))
      rw [hlow]
      simp only [← negOnePow_add k]
      exact negOnePow_congr k (d₁ j * ∑ i' ∈ J₂ with rY (some i') < rY none, dY (some i') +
        lowExp d₁ rZ j J₁) (by ring)
    · -- an outer point
      have hi : i ∈ J₂ := by simpa using hq
      obtain ⟨hlX, hlY, hlZ⟩ := hlev (aY (some i)) (hgoodY _) (h₂ i hi).1 hqs hm₁ hm₂
      have hiX : Sum.inr i ∈ Finset.disjSum J₁ J₂ := hq
      have hiY : some i ∈ Finset.insertNone J₂ := by simpa using hi
      have hJX' : (Finset.disjSum J₁ J₂).erase (.inr i) = Finset.disjSum J₁ (J₂.erase i) := by
        ext (a | a) <;> simp
      have hJY' : (Finset.insertNone J₂).erase (some i) = Finset.insertNone (J₂.erase i) := by
        ext (_ | a) <;> simp
      obtain ⟨lX', hX'⟩ : ∃ l, X.IsSchedule p (Sum.elim aZ fun i => aY (some i))
          ((Finset.disjSum J₁ J₂).erase (.inr i)) (Sum.elim aZ (fun i => aY (some i)) (.inr i)) l τ
              :=
        X.exists_isSchedule_of_heights haX hX.finish _
        (hlX.erase hiX (haX (.inr i))) (hqs.trans hτ) fun q' hq' => by
          rw [hJX'] at hq'
          rcases q' with j' | i'
          · have hj' : j' ∈ J₁ := by simpa using hq'
            exact ⟨(hgoodX _).1, hm₁ j' hj', (hZs j').trans hτ⟩
          · have hi' : i' ∈ J₂ := Finset.mem_of_mem_erase (by simpa using hq')
            exact ⟨(hgoodX _).1, hm₂ i' hi', (h₂ i' hi').2⟩
      obtain ⟨lY', hY'⟩ := Y.exists_isSchedule_of_heights haY hY.finish _
        (hlY.erase hiY (haY (some i))) (hqs.trans hτ) fun q' hq' => by
          rw [hJY'] at hq'
          rcases q' with _ | i'
          · exact ⟨(hgoodY _).2.1, hqs, hτ⟩
          · have hi' : i' ∈ J₂ := Finset.mem_of_mem_erase (by simpa using hq')
            exact ⟨(hgoodY _).2.1, hm₂ i' hi', (h₂ i' hi').2⟩
      obtain ⟨lZ', hZ'⟩ := Z.exists_isSchedule_of_heights haZ hZ.finish J₁ hlZ hqs fun j' hj' =>
          ⟨(hgoodX (.inl j')).2.2, hm₁ j' hj', hZs j'⟩
      have cX : nX + dY (some i) + (lX'.map (Sum.elim d₁ fun i => dY (some i))).sum = m := by
        rw [← eX, hX.sum_eq, hX'.sum_eq, ← Finset.add_sum_erase _ _ hiX]
        simp only [Sum.elim_inr]; ring
      have cY : nY + dY (some i) + (lY'.map dY).sum = m := by
        rw [← eY, hY.sum_eq, hY'.sum_eq, ← Finset.add_sum_erase _ _ hiY]; ring
      have cZ : D + (lZ'.map d₁).sum = dY none := by rw [hZ'.sum_eq, ← hZ.sum_eq, eZ]
      have hsum : dY none = D + ∑ j ∈ J₁, d₁ j := by rw [← eZ, hZ.sum_eq]
      have hlow : lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inr i) (Finset.disjSum J₁ J₂) =
          lowExp dY rY (some i) (Finset.insertNone J₂) -
            if rY none < rY (some i) then dY (some i) * D else 0 := by
        by_cases hni : rY none < rY (some i)
        · simp [lowExp, Finset.sum_filter, hrr, hrm, hni, hsum]
          ring
        · simp [lowExp, Finset.sum_filter, hrr, hrm, hni]
      set ys := CappedSystem.slab Y A (h₂ i hi).1 hY.start hlY nY y
      set zs := CappedSystem.slab Z A (h₂ i hi).1 hZ.start hlZ D z
      set y' := CappedSystem.ins Y B hiY hlY (haY (some i)) rfl (vY (some i)) ys
      have hn' : nY + dY (some i) + D = nX + dY (some i) := by rw [← e]; ring
      have h := ih _ (by rw [← hN]; exact Nat.add_lt_add_left (Finset.card_erase_lt_of_mem hi) _)
        J₁ (J₂.erase i) rfl hJX' hJY' (hub.trans (h₂ i hi).1) hqs hτ hX' hY' hZ' hm₁
        (fun i' hi' => ⟨hm₂ i' (Finset.mem_of_mem_erase hi'),
          (h₂ i' (Finset.mem_of_mem_erase hi')).2⟩)
        hn' cX cY cZ y' zs (by
          rw [hκ, CappedSystem.fold_start_apply Z B haZ vZ hrZ hZ hZ' (h₂ i hi).1 eZ cZ z])
      let F := fun w => (negOnePow k (lowExp (Sum.elim d₁ fun i => dY (some i)) r (.inr i)
        (Finset.disjSum J₁ J₂))) • (negOnePow k (koszulExp (Sum.elim d₁ fun i => dY (some i)) r
            lX')) •
          CappedSystem.fold X B haX vX ((Finset.disjSum J₁ J₂).erase (.inr i)) _ lX' τ hX' cX w
      refine (CappedSystem.fold_step_apply X B haX vX hr hX hiX (h₂ i hi).1 hlX hX' eX rfl cX
          _).trans ?_
      have hstep : CappedSystem.ins X B hiX hlX (haX (.inr i)) rfl (vX (.inr i))
          (CappedSystem.slab X A (h₂ i hi).1 hX.start hlX nX
            (CappedSystem.IsBlock.join H B rfl rfl hub hu hX.start hY.start hZ.start e y z)) =
          (negOnePow k ((D * dY (some i)))) • CappedSystem.IsBlock.join H B hJX' hJY'
              (hub.trans (h₂ i
              hi).1) hqs (hlX.erase hiX (haX (.inr i)))
            (hlY.erase hiY (haY (some i))) hlZ hn' y' zs := by
        rw [hvr i]
        exact (congrArg _ (CappedSystem.IsBlock.slab_lower H B rfl rfl hub hu hqs (h₂ i hi).1
            hX.start hY.start hZ.start hlX
          hlY hlZ e y z)).trans (CappedSystem.IsBlock.ins_outer H B rfl rfl (hub.trans (h₂ i hi).1)
              hqs hlX hlY hlZ hiX hiY hJX' hJY'
            (haX (.inr i)) (haY (some i)) (hballY i (hub.trans (h₂ i hi).1) hqs) e rfl rfl hn' ys
                zs (vY (some i)))
      refine ((congrArg F hstep).trans ((congrArg _ (congrArg _ (map_smul _ _ _))).trans
        ((congrArg _ (smul_comm _ _ _)).trans (congrArg _ (congrArg _ h))))).trans ?_
      refine Eq.trans ?_ (congrArg _ ((congrArg _ (CappedSystem.fold_step_apply Y B haY vY hrY hY
          hiY
        (h₂ i hi).1 hlY hY' eY rfl cY y)).trans (map_smul _ _ _)).symm)
      refine (smul_smul _ _ _).trans ((smul_smul _ _ _).trans (Eq.trans
        (congrArg (fun c : k => c • _) ?_) (smul_smul _ _ _).symm))
      rw [hlow]
      simp only [← negOnePow_add k]
      have hβ : ∑ i' ∈ J₂ with rY (some i') < rY none, dY (some i') =
          (∑ i' ∈ J₂.erase i with rY (some i') < rY none, dY (some i')) +
            if rY (some i) < rY none then dY (some i) else 0 := by
        simp only [Finset.sum_filter]
        rw [← Finset.add_sum_erase _ _ hi, add_comm]
      rw [hβ]
      have hne : rY none ≠ rY (some i) := hrY.ne (by simp)
      by_cases hni : rY none < rY (some i)
      · rw [if_pos hni, if_neg hni.not_gt]
        exact negOnePow_congr k 0 (by ring)
      · rw [if_neg hni, if_pos (lt_of_le_of_ne (not_lt.1 hni) hne.symm)]
        exact negOnePow_congr k 0 (by ring)

end CappedSystem.IsBlock

end KhovanovStudies.RingMachine

end
