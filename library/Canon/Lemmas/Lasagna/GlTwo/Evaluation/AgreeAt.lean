/-
Two capped systems with the same surface over a parameter of each.
-/
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Steps
import Canon.Lemmas.Lasagna.GlTwo.Evaluation.Value
import Canon.Lemmas.Lasagna.GlTwo.LevelFamily.AgreeAlong

/-!
# Systems that agree at two parameters

Two capped systems agree at a parameter of each when the cone points are at the same places and
heights and, wherever both families are defined, their levels and co-orientations agree along
paths of heights.  The caps and the balls may differ.  Then slabs, moves along caps, insertions and
composites along a common schedule commute with the comparisons of the parametrisations.

## Main definitions and results

* `CappedSystem.AgreeAt`: the relation, with `AgreeAt.linkMap` and `AgreeAt.sectMap`.
* `AgreeAt.slab_linkMap`, `AgreeAt.sectMove_sectMap`, `AgreeAt.ins_linkMap`: the steps commute.
* `AgreeAt.fold_linkMap`: so do composites.
-/

open Set
open scoped ContDiff

noncomputable section

namespace Lasagna.GlTwo.CappedSystem

variable {P P' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup P']
  [NormedSpace ℝ P'] {ι : Type} [DecidableEq ι]

/-- The two systems have one surface over `p` and `p'`, wherever both families are defined. -/
structure AgreeAt (X : CappedSystem P ι) (Y : CappedSystem P' ι) (p : P) (p' : P') : Prop where
  /-- The points have the same heights. -/
  height : ∀ i, X.height i p = Y.height i p'
  /-- They have the same places. -/
  centre : ∀ i, X.centre i p = Y.centre i p'
  /-- The families agree along paths of heights. -/
  family : ∀ J g, ContDiff ℝ ∞ g → (∀ t, (p, g t) ∈ (X.family J).dom) →
    (∀ t, (p', g t) ∈ (Y.family J).dom) → LevelFamily.AgreeAlong (X.family J) (fun t => (p, g t))
      (Y.family J) fun t => (p', g t)
  /-- So do the sections. -/
  sect : ∀ i g, ContDiff ℝ ∞ g → (∀ t, (p, g t) ∈ (X.sect i).dom) →
    (∀ t, (p', g t) ∈ (Y.sect i).dom) → LevelFamily.AgreeAlong (X.sect i) (fun t => (p, g t))
      (Y.sect i) fun t => (p', g t)

namespace AgreeAt

variable {X : CappedSystem P ι} {Y : CappedSystem P' ι} {p : P} {p' : P'} (h : X.AgreeAt Y p p')
  {J : Finset ι} {i : ι} {t a b τ : ℝ}
include h

/-- A level of one system is one of the other, where its family lives. -/
theorem isLevel (hX : X.IsLevel J (p, t)) (hY : (p', t) ∈ (Y.family J).dom) :
    Y.IsLevel J (p', t) :=
  ⟨hY, (h.family J (fun _ => t) contDiff_const (fun _ => hX.mem) fun _ => hY).isRegular
    hX.isRegular hY⟩

/-- With the same links. -/
theorem isLevelLink (hX : X.IsLevel J (p, t)) (hY : Y.IsLevel J (p', t)) {L : SpaceLink}
    (hL : (X.family J).IsLevelLink (p, t) L) : (Y.family J).IsLevelLink (p', t) L :=
  (h.family J (fun _ => t) contDiff_const (fun _ => hX.mem) fun _ => hY.mem).isLevelLink
    hX.isRegular hY.isRegular hL

/-- The sections have the same links. -/
theorem isLevelLink_sect (hX : (p, t) ∈ (X.sect i).dom) (hY : (p', t) ∈ (Y.sect i).dom)
    {L : SpaceLink} (hL : (X.sect i).IsLevelLink (p, t) L) :
    (Y.sect i).IsLevelLink (p', t) L :=
  (h.sect i (fun _ => t) contDiff_const (fun _ => hX) fun _ => hY).isLevelLink
    (X.sect_regular' i _ hX) (Y.sect_regular' i _ hY) hL

variable {k : Type} [Field k] (A : SpaceTheory k)

/-- The comparison of the two parametrisations of one level. -/
def linkMap (hX : X.IsLevel J (p, t)) (hY : Y.IsLevel J (p', t)) (n : ℤ) :
    A.space (X.link hX) n →ₗ[k] A.space (Y.link hY) n :=
  A.relabel hY.isRegular (h.isLevelLink hX hY (X.isLevelLink_link hX)) (Y.isLevelLink_link hY) n

/-- The comparison of the two parametrisations of one section. -/
def sectMap (hX : (p, t) ∈ (X.sect i).dom) (hY : (p', t) ∈ (Y.sect i).dom) (n : ℤ) :
    A.space (X.sectLink hX) n →ₗ[k] A.space (Y.sectLink hY) n :=
  A.relabel (Y.sect_regular' i _ hY) (h.isLevelLink_sect hX hY (X.isLevelLink_sectLink hX))
    (Y.isLevelLink_sectLink hY) n

/-- **Slabs commute with the comparisons.** -/
theorem slab_linkMap (hab : a ≤ b) (ha : X.IsLevel J (p, a)) (hb : X.IsLevel J (p, b))
    (ha' : Y.IsLevel J (p', a)) (hb' : Y.IsLevel J (p', b)) (n : ℤ) :
    Y.slab A hab ha' hb' n ∘ₗ h.linkMap A ha ha' n =
      h.linkMap A hb hb' n ∘ₗ X.slab A hab ha hb n := by
  have T := X.isTransversal_slabPath hab ha hb
  have T' := Y.isTransversal_slabPath hab ha' hb'
  have hag : LevelFamily.AgreeAlong (X.family J) (slabPath p a b) (Y.family J)
      (slabPath p' a b) := by
    rw [slabPath_eq, slabPath_eq] at *
    exact h.family J (slabHeight a b) (contDiff_slabHeight a b) T.2.2.1 T'.2.2.1
  exact hag.pathMap_relabel A (slabPath_zero p' a b) (slabPath_one p' a b) T T' ha'.isRegular
    hb'.isRegular _ _ _ _ _ _ n

/-- **Moves along caps commute with the comparisons.** -/
theorem sectMove_sectMap (ha : (p, a) ∈ (X.sect i).dom) (hb : (p, b) ∈ (X.sect i).dom)
    (ha' : (p', a) ∈ (Y.sect i).dom) (hb' : (p', b) ∈ (Y.sect i).dom) (n : ℤ) :
    Y.sectMove A ha' hb' n ∘ₗ h.sectMap A ha ha' n =
      h.sectMap A hb hb' n ∘ₗ X.sectMove A ha hb n := by
  have hag : LevelFamily.AgreeAlong (X.sect i) (slabPath p a b) (Y.sect i) (slabPath p' a b) := by
    have hd := X.slabPath_mem_sect_dom ha hb
    have hd' := Y.slabPath_mem_sect_dom ha' hb'
    rw [slabPath_eq] at hd hd' ⊢
    rw [slabPath_eq]
    exact h.sect i (slabHeight a b) (contDiff_slabHeight a b) hd hd'
  exact hag.pathMap_relabel A (slabPath_zero p' a b) (slabPath_one p' a b)
    (X.isTransversal_sect_slabPath ha hb) (Y.isTransversal_sect_slabPath ha' hb')
    (Y.sect_regular' i _ ha') (Y.sect_regular' i _ hb') _ _ _ _ _ _ n

variable {A} (B : BallProduct A)

omit [DecidableEq ι] h in
/-- A product only sees the place of the ball through its value. -/
private theorem mul_place {L K : SpaceLink} {o o' : R3} {ρ : ℝ} (eo : o = o')
    (hs : IsBallSplit L K o ρ) {u w c : ℤ} (e : u + w = c) (x : A.space L u) (y : A.space K w) :
    B.mul (eo ▸ hs : IsBallSplit L K o' ρ) e x y = B.mul hs e x y := by
  subst eo
  rfl

variable [FiniteDimensional ℝ P] [FiniteDimensional ℝ P']

/-- **Insertions commute with the comparisons**, whatever the balls are. -/
theorem ins_linkMap (hiJ : i ∈ J) (hX : X.IsLevel J (p, t)) (hY : Y.IsLevel J (p', t))
    (hXi : (p, t) ∈ (X.sect i).dom) (hYi : (p', t) ∈ (Y.sect i).dom) {u w c : ℤ} (e : u + w = c)
    (y : A.space (X.sectLink hXi) w) :
    Y.ins B hiJ hY hYi e (h.sectMap A hXi hYi w y) ∘ₗ h.linkMap A hX hY u =
      h.linkMap A (hX.erase hiJ hXi) (hY.erase hiJ hYi) c ∘ₗ X.ins B hiJ hX hXi e y := by
  ext x
  have hag := h.family (J.erase i) (fun _ => t) contDiff_const (fun _ => (hX.erase hiJ hXi).mem)
    fun _ => (hY.erase hiJ hYi).mem
  have hI := X.isLevelLink_insert hiJ hX hXi
  have hI' := h.isLevelLink (hX.erase hiJ hXi) (hY.erase hiJ hYi) hI
  have hM' := h.isLevelLink (hX.erase hiJ hXi) (hY.erase hiJ hYi)
    (X.isLevelLink_link (hX.erase hiJ hXi))
  have hr := (hY.erase hiJ hYi).isRegular
  have hs : IsBallSplit (X.link hX) (X.sectLink hXi) (Y.centre i p') (X.radius i (p, t)) :=
    h.centre i ▸ X.isBallSplit hiJ hX hXi
  have key := Y.ins_relabel B hiJ hY hYi (h.isLevelLink hX hY (X.isLevelLink_link hX))
    (h.isLevelLink_sect hXi hYi (X.isLevelLink_sectLink hXi))
    (Y.isLevelLink_link (hY.erase hiJ hYi)) hs hI' e x y
  rw [show A.relabel hr (Y.isLevelLink_link _) (Y.isLevelLink_link _) c = LinearMap.id from
    A.pathMap_const hr _ c] at key
  refine key.trans ?_
  refine (B.levelMul_apply hs hr hI' _ e x y).trans ?_
  rw [show B.mul hs e x y = B.mul (X.isBallSplit hiJ hX hXi) e x y from
    mul_place B (h.centre i) (X.isBallSplit hiJ hX hXi) e x y]
  refine (LinearMap.congr_fun (A.relabel_relabel hr hI' hM' (Y.isLevelLink_link _) c) _).symm.trans
    (congrArg (h.linkMap A (hX.erase hiJ hXi) (hY.erase hiJ hYi) c) ?_)
  exact LinearMap.congr_fun (hag.pathMap_eq A (hX.erase hiJ hXi).isRegular.isTransversal_const
    hr.isTransversal_const hI (X.isLevelLink_link _) hI' hM' c) _

variable {a : ι → ℝ} (ha : ∀ i, (p, a i) ∈ (X.sect i).dom)
  (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom) {d : ι → ℤ} (v : ∀ i, A.space (X.sectLink (ha i)) (d i))

omit [FiniteDimensional ℝ P] in
/-- A schedule of one system is one of the other, if its heights are in the caps. -/
theorem isSchedule (hb : ∀ i, (p', a i) ∈ (Y.sect i).dom) : ∀ {J : Finset ι} {t : ℝ} {l : List ι}
    {τ : ℝ}, X.IsSchedule p a J t l τ → (p', t) ∈ (Y.family J).dom → Y.IsSchedule p' a J t l τ
  | J, t, [], τ, hs, ht => ⟨hs.1, hs.2.1, h.isLevel hs.2.2.1 ht,
      h.isLevel hs.2.2.2 <| (Y.dom_family' ∅ _).2 ⟨fun i hi => absurd hi (by simp), fun i hi =>
        h.height i ▸ ((X.dom_family' ∅ _).1 hs.2.2.2.mem).2 i hi⟩⟩
  | J, t, i :: l, τ, hs, ht => by
    have hd := (Y.dom_family' J _).1 ht
    have hai : (p', a i) ∈ (Y.family J).dom := (Y.dom_family' J _).2
      ⟨fun j hj => by
        have hj' := hb j
        rw [Y.dom_sect'] at hj'
        refine lt_of_le_of_lt ?_ hj'.2
        rcases List.mem_cons.1 ((hs.mem_iff j).2 hj) with rfl | hjl
        exacts [le_rfl, hs.2.2.2.2.2.le_height j hjl],
      fun j hj => (hd.2 j hj).trans_le hs.2.1⟩
    exact ⟨hs.1, hs.2.1, h.isLevel hs.2.2.1 ht, h.isLevel hs.2.2.2.1 hai, hb i,
      isSchedule hb hs.2.2.2.2.2 ((h.isLevel hs.2.2.2.1 hai).erase hs.1 (hb i)).mem⟩

/-- **Composites along a common schedule commute with the comparisons.** -/
theorem fold_linkMap : ∀ {J : Finset ι} {t : ℝ} {l : List ι} {τ : ℝ}
    (hs : X.IsSchedule p a J t l τ) (hs' : Y.IsSchedule p' a J t l τ) {n m : ℤ}
    (e : n + (l.map d).sum = m),
    Y.fold B hb (fun i => h.sectMap A (ha i) (hb i) (d i) (v i)) J t l τ hs' e ∘ₗ
        h.linkMap A hs.start hs'.start n =
      h.linkMap A hs.finish hs'.finish m ∘ₗ X.fold B ha v J t l τ hs e
  | J, t, [], τ, hs, hs', n, m, e => by
    obtain rfl : n = m := by simpa using e
    obtain rfl : J = ∅ := hs.1
    ext x
    exact LinearMap.congr_fun
      (h.slab_linkMap A hs.2.1 hs.2.2.1 hs.2.2.2 hs'.2.2.1 hs'.2.2.2 n) x
  | J, t, i :: l, τ, hs, hs', n, m, e => by
    have e₂ : n + d i + (l.map d).sum = m := by simpa [add_assoc] using e
    rw [X.fold_cons B ha v hs e rfl e₂, Y.fold_cons B hb _ hs' e rfl e₂,
      LinearMap.comp_assoc, LinearMap.comp_assoc,
      h.slab_linkMap A hs.2.1 hs.2.2.1 hs.2.2.2.1 hs'.2.2.1 hs'.2.2.2.1,
      ← LinearMap.comp_assoc (X.slab A _ _ _ n) (h.linkMap A _ _ n),
      h.ins_linkMap B hs.1 hs.2.2.2.1 hs'.2.2.2.1 (ha i) (hb i) rfl (v i)]
    simp only [← LinearMap.comp_assoc]
    rw [fold_linkMap hs.2.2.2.2.2 hs'.2.2.2.2.2 e₂]

end AgreeAt

end Lasagna.GlTwo.CappedSystem

end
