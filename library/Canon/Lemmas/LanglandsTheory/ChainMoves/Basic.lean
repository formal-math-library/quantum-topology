import Canon.LanglandsStatement.SatakeFunctor.ChainPoint

/-!
# Moves between sections of the bundles of a chain

Two bundles of a chain are one bundle on the disc of any node to which both restrict. So two
sections of them differ there by one point of the group, the move from the first to the second.
Moves multiply along three bundles, and change on the two sides with the sections. For the chain
of convolution this says that the loop of the composite is the product of those of the steps.

## Main results

* `LanglandsTheory.ChainMoves.existsUnique_isMove`: any two sections have exactly one move.
* `LanglandsTheory.ChainMoves.IsMove.trans`: moves multiply.
* `LanglandsTheory.ChainMoves.IsMove.act_right`, `IsMove.act_left`: change of the sections.
* `LanglandsTheory.ChainMoves.IsMove.restrict`: restriction to a smaller disc.
-/

noncomputable section

universe u w

open CategoryTheory CartesianMonoidalCategory AlgebraicGeometry LanglandsStatement
open scoped MonObj

namespace LanglandsTheory.ChainMoves

variable {k : Type u} [CommRing k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] {C : ChainPoint.{u, w} X G}
  {n m l N N' : ChainNode C.operation}

/-- The test scheme of the functions on the disc of a node of a chain. -/
abbrev Disc (C : ChainPoint.{u, w} X G) (n : ChainNode C.operation) :
    Over (Spec (CommRingCat.of k)) :=
  testScheme (PuncturedDiscData.functionsFunctor.obj (n.disc C.points))

/-- The inclusion of the disc of a node into that of a node that restricts to it. -/
abbrev discMap (h : n ≤ N) : Disc C N ⟶ Disc C n :=
  functionsTestHom X (ChainNode.discHom C.disjoint h)

/-- Inclusions of discs compose. -/
theorem discMap_comp (h : n ≤ N) (h' : N ≤ N') : discMap h' ≫ discMap h = discMap (h.trans h') :=
  ChainPoint.functionsTestHom_comp _ _ _ (Category.id_comp _)

/-- A section of the bundle at a node, read on the disc of a node to which it restricts. -/
def sectionAt (h : n ≤ N) (s : Disc C n ⟶ (C.torsor n).tot)
    (hs : s ≫ (C.torsor n).proj = 𝟙 _) : Disc C N ⟶ (C.torsor N).tot :=
  (C.restrict h).isPullback.lift (discMap h ≫ s) (𝟙 _)
    (by rw [Category.id_comp, Category.assoc, hs]; exact Category.comp_id _)

/-- It is a section. -/
theorem sectionAt_proj (h : n ≤ N) (s : Disc C n ⟶ (C.torsor n).tot)
    (hs : s ≫ (C.torsor n).proj = 𝟙 _) : sectionAt h s hs ≫ (C.torsor N).proj = 𝟙 _ :=
  (C.restrict h).isPullback.lift_snd _ _ _

/-- It restricts to the section. -/
theorem sectionAt_restrict (h : n ≤ N) (s : Disc C n ⟶ (C.torsor n).tot)
    (hs : s ≫ (C.torsor n).proj = 𝟙 _) :
    sectionAt h s hs ≫ (C.restrict h).hom = discMap h ≫ s :=
  (C.restrict h).isPullback.lift_fst _ _ _

/-- It is the only one. -/
theorem eq_sectionAt (h : n ≤ N) (s : Disc C n ⟶ (C.torsor n).tot)
    (hs : s ≫ (C.torsor n).proj = 𝟙 _) {F : Disc C N ⟶ (C.torsor N).tot}
    (hF : F ≫ (C.torsor N).proj = 𝟙 _) (hF' : F ≫ (C.restrict h).hom = discMap h ≫ s) :
    F = sectionAt h s hs :=
  (C.restrict h).isPullback.hom_ext (hF'.trans (sectionAt_restrict h s hs).symm)
    (hF.trans (sectionAt_proj h s hs).symm)

/-- A section moved by a point of the group is a section. -/
theorem act_proj_eq_id (n : ChainNode C.operation) {t : Disc C n ⟶ (C.torsor n).tot}
    (ht : t ≫ (C.torsor n).proj = 𝟙 _) (a : Disc C n ⟶ G) :
    (lift t a ≫ (C.torsor n).act) ≫ (C.torsor n).proj = 𝟙 _ := by
  rw [Category.assoc, (C.torsor n).act_proj, lift_fst_assoc, ht]

/-- The section at a node of a section moved by a point of the group. -/
theorem sectionAt_act (h : n ≤ N) (s : Disc C n ⟶ (C.torsor n).tot)
    (hs : s ≫ (C.torsor n).proj = 𝟙 _) (a : Disc C n ⟶ G) :
    sectionAt h (lift s a ≫ (C.torsor n).act) (act_proj_eq_id n hs a) =
      lift (sectionAt h s hs) (discMap h ≫ a) ≫ (C.torsor N).act := by
  refine (eq_sectionAt h _ _ (act_proj_eq_id N (sectionAt_proj h s hs) _) ?_).symm
  rw [Category.assoc]
  refine ((congrArg (_ ≫ ·) (C.restrict h).act_hom).trans ?_)
  rw [← Category.assoc (discMap h), comp_lift, comp_lift_assoc, lift_snd, lift_fst_assoc,
    sectionAt_restrict]

variable (hn : n ≤ N) (hm : m ≤ N) (hl : l ≤ N)
  {s : Disc C n ⟶ (C.torsor n).tot} (hs : s ≫ (C.torsor n).proj = 𝟙 _)
  {t : Disc C m ⟶ (C.torsor m).tot} (ht : t ≫ (C.torsor m).proj = 𝟙 _)
  {r : Disc C l ⟶ (C.torsor l).tot} (hr : r ≫ (C.torsor l).proj = 𝟙 _)

/-- On the disc of `N` the section `s` moved by `b` is the section `t`. -/
def IsMove (b : Disc C N ⟶ G) : Prop :=
  lift (sectionAt hn s hs) b ≫ (C.torsor N).act = sectionAt hm t ht

/-- **Two sections differ by exactly one point of the group.** -/
theorem existsUnique_isMove : ∃! b, IsMove hn hm hs ht b := by
  let T := C.torsor N
  let d := T.isPullback.lift (sectionAt hm t ht) (sectionAt hn s hs)
    ((sectionAt_proj hm t ht).trans (sectionAt_proj hn s hs).symm)
  refine ⟨d ≫ snd _ _, ?_, fun b hb => ?_⟩
  · change lift (sectionAt hn s hs) (d ≫ snd _ _) ≫ T.act = sectionAt hm t ht
    rw [show lift (sectionAt hn s hs) (d ≫ snd _ _) = d from
      CartesianMonoidalCategory.hom_ext _ _
        ((lift_fst _ _).trans (T.isPullback.lift_snd _ _ _).symm) (lift_snd _ _)]
    exact T.isPullback.lift_fst _ _ _
  · have e : lift (sectionAt hn s hs) b = d := T.isPullback.hom_ext
      (hb.trans (T.isPullback.lift_fst _ _ _).symm)
      ((lift_fst _ _).trans (T.isPullback.lift_snd _ _ _).symm)
    exact (lift_snd _ _).symm.trans (congrArg (· ≫ snd _ _) e)

variable {hn hm hl hs ht hr} {b b' : Disc C N ⟶ G}

/-- A section has one move to another. -/
theorem IsMove.unique (h : IsMove hn hm hs ht b) (h' : IsMove hn hm hs ht b') : b = b' :=
  (existsUnique_isMove hn hm hs ht).unique h h'

variable (hn hs) in
/-- The move of a section to itself is one. -/
theorem isMove_one : IsMove hn hn hs hs 1 :=
  (C.torsor N).action.act_one_point _

/-- **Moves multiply.** -/
theorem IsMove.trans (h : IsMove hn hm hs ht b) (h' : IsMove hm hl ht hr b') :
    IsMove hn hl hs hr (b * b') := by
  rw [IsMove] at h h' ⊢
  rw [(C.torsor N).action.act_mul, h, h']

/-- The move back is the inverse. -/
theorem IsMove.symm (h : IsMove hn hm hs ht b) : IsMove hm hn ht hs b⁻¹ := by
  obtain ⟨c, hc, -⟩ := existsUnique_isMove hm hn ht hs
  obtain rfl : b⁻¹ = c := inv_eq_of_mul_eq_one_right ((h.trans hc).unique (isMove_one hn hs))
  exact hc

/-- Moving the target section moves on the right. -/
theorem IsMove.act_right (h : IsMove hn hm hs ht b) (a : Disc C m ⟶ G) :
    IsMove hn hm hs (act_proj_eq_id m ht a) (b * (discMap hm ≫ a)) := by
  rw [IsMove] at h ⊢
  rw [(C.torsor N).action.act_mul, h, sectionAt_act]

/-- Moving the source section moves on the left. -/
theorem IsMove.act_left (h : IsMove hn hm hs ht b) (a : Disc C n ⟶ G) :
    IsMove hn hm (act_proj_eq_id n hs a) ht ((discMap hn ≫ a)⁻¹ * b) := by
  rw [IsMove] at h ⊢
  rw [sectionAt_act hn s hs, (C.torsor N).action.act_mul, ← (C.torsor N).action.act_mul
    (sectionAt hn s hs), mul_inv_cancel, (C.torsor N).action.act_one_point, h]

/-- Moves restrict to smaller discs. -/
theorem IsMove.restrict (h : IsMove hn hm hs ht b) (hN : N ≤ N') :
    IsMove (hn.trans hN) (hm.trans hN) hs ht (discMap hN ≫ b) := by
  have key : ∀ {p : ChainNode C.operation} (hp : p ≤ N) (q : Disc C p ⟶ (C.torsor p).tot)
      (hq : q ≫ (C.torsor p).proj = 𝟙 _),
      sectionAt (hp.trans hN) q hq = sectionAt hN (sectionAt hp q hq) (sectionAt_proj hp q hq) :=
    fun hp q hq => (eq_sectionAt _ _ _ (sectionAt_proj _ _ _) (by
      rw [← C.restrict_trans hp hN, ← Category.assoc, sectionAt_restrict, Category.assoc,
        sectionAt_restrict, ← Category.assoc, discMap_comp])).symm
  rw [IsMove, key hn s hs, key hm t ht, ← sectionAt_act]
  congr 1

end LanglandsTheory.ChainMoves

end
