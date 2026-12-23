import Canon.Lemmas.Jacobi.Fuse
import Canon.Lemmas.Jacobi.SetLegs

/-!
# Merging two disjoint pairs of legs

Merging the legs `p`, `q` and then the legs `p'`, `q'` of a Jacobi diagram on a skeleton, or the
two pairs in the other order, gives identified diagrams.
-/

namespace Jacobi

namespace TangleDiagram

open Diagram

variable {S : Type}

/-- The bijection between the legs that remain when `q` and then `q'` are removed and those that
remain when `q'` and then `q` are removed: the underlying leg is kept. -/
def dropLegsComm {L : Type*} (q q' : L) (hqq' : q ≠ q') :
    {l : {l : L // l ≠ q} // l ≠ ⟨q', hqq'.symm⟩} ≃
      {l : {l : L // l ≠ q'} // l ≠ ⟨q, hqq'⟩} where
  toFun x := ⟨⟨x.1.1, fun h => x.2 (Subtype.ext h)⟩, fun h => x.1.2 (congrArg Subtype.val h)⟩
  invFun y := ⟨⟨y.1.1, fun h => y.2 (Subtype.ext h)⟩, fun h => y.1.2 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Removing `q'` and then `q` from a list gives the list obtained by removing `q` and then
`q'`, up to the bijection `dropLegsComm`. -/
theorem filterMap_dropLegsComm {L : Type*} [DecidableEq L] (q q' : L) (hqq' : q ≠ q')
    (l : List L) :
    (l.filterMap fun x =>
        if h : x ≠ q' then some (⟨x, h⟩ : {x : L // x ≠ q'}) else none).filterMap
        (fun x => if h : x ≠ ⟨q, hqq'⟩ then
          some (⟨x, h⟩ : {x : {x : L // x ≠ q'} // x ≠ ⟨q, hqq'⟩}) else none)
      = ((l.filterMap fun x =>
        if h : x ≠ q then some (⟨x, h⟩ : {x : L // x ≠ q}) else none).filterMap
        (fun x => if h : x ≠ ⟨q', hqq'.symm⟩ then
          some (⟨x, h⟩ : {x : {x : L // x ≠ q} // x ≠ ⟨q', hqq'.symm⟩}) else none)).map
        (dropLegsComm q q' hqq') := by
  rw [List.filterMap_filterMap, List.filterMap_filterMap, List.map_filterMap]
  refine List.filterMap_congr fun x _ => ?_
  by_cases h1 : x = q
  · subst h1
    simp [hqq']
  · by_cases h2 : x = q'
    · subst h2
      simp [h1]
    · simp [h1, h2, dropLegsComm]

/-- Two disjoint pairs of legs can be merged in either order. -/
theorem iso_fuse_fuse_comm (κ : S → SiteKind) (D : TangleDiagram S) {p q p' q' : D.L}
    (hpq : p ≠ q) (hp'q' : p' ≠ q') (hpp' : p ≠ p') (hpq' : p ≠ q') (hqp' : q ≠ p')
    (hqq' : q ≠ q') :
    Iso κ
      ((D.fuse p q hpq).fuse ⟨p', hqp'.symm⟩ ⟨q', hqq'.symm⟩
        fun h => hp'q' (congrArg Subtype.val h))
      ((D.fuse p' q' hp'q').fuse ⟨p, hpq'⟩ ⟨q, hqq'⟩ fun h => hpq (congrArg Subtype.val h)) := by
  have hA : (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q}) ≠ ⟨q', hqq'.symm⟩ :=
    fun h => hp'q' (congrArg Subtype.val h)
  have hB : (⟨p, hpq'⟩ : {l : D.L // l ≠ q'}) ≠ ⟨q, hqq'⟩ :=
    fun h => hpq (congrArg Subtype.val h)
  -- the half-edges of `D` sit in the two diagrams in corresponding places
  have key : ∀ y : HalfEdge D.V D.L,
      halfEdgeEquiv (Equiv.swap (none : Option (Option D.V)) (some none))
          (dropLegsComm q q' hqq')
          (fuseEquiv (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q}) ⟨q', hqq'.symm⟩ hA
            (Sum.inl (fuseEquiv p q hpq (Sum.inl y))))
        = fuseEquiv (⟨p, hpq'⟩ : {l : D.L // l ≠ q'}) ⟨q, hqq'⟩ hB
          (Sum.inl (fuseEquiv p' q' hp'q' (Sum.inl y))) := by
    rintro (⟨v, i⟩ | l)
    · rw [fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl, fuseEquiv_inl_inl]
      change Sum.inl (Equiv.swap none (some none) (some (some v)), i) = _
      rw [Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)]
    · by_cases h1 : l = q
      · subst h1
        rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inl,
          fuseEquiv_inl_inr_of_ne p' q' hp'q' hqq' hqp', fuseEquiv_inl_inr_right]
        change Sum.inl (Equiv.swap none (some none) (some none), 1) = _
        rw [Equiv.swap_apply_right]
      · by_cases h2 : l = p
        · subst h2
          rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inl,
            fuseEquiv_inl_inr_of_ne p' q' hp'q' hpq' hpp', fuseEquiv_inl_inr_left]
          change Sum.inl (Equiv.swap none (some none) (some none), 2) = _
          rw [Equiv.swap_apply_right]
        · rw [fuseEquiv_inl_inr_of_ne p q hpq h1 h2]
          by_cases h3 : l = q'
          · subst h3
            rw [fuseEquiv_inl_inr_right, fuseEquiv_inl_inr_right, fuseEquiv_inl_inl]
            change Sum.inl (Equiv.swap none (some none) none, 1) = _
            rw [Equiv.swap_apply_left]
          · by_cases h4 : l = p'
            · subst h4
              rw [fuseEquiv_inl_inr_left, fuseEquiv_inl_inr_left, fuseEquiv_inl_inl]
              change Sum.inl (Equiv.swap none (some none) none, 2) = _
              rw [Equiv.swap_apply_left]
            · rw [fuseEquiv_inl_inr_of_ne _ _ hA (fun h => h3 (congrArg Subtype.val h))
                  (fun h => h4 (congrArg Subtype.val h)),
                fuseEquiv_inl_inr_of_ne p' q' hp'q' h3 h4,
                fuseEquiv_inl_inr_of_ne _ _ hB (fun h => h1 (congrArg Subtype.val h))
                  (fun h => h2 (congrArg Subtype.val h))]
              rfl
  -- the leg `p` of the first merge, in the two diagrams
  have keyp : halfEdgeEquiv (Equiv.swap (none : Option (Option D.V)) (some none))
      (dropLegsComm q q' hqq')
      (fuseEquiv (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q}) ⟨q', hqq'.symm⟩ hA
        (Sum.inl (Sum.inr ⟨p, hpq⟩)))
      = Sum.inr ⟨⟨p, hpq'⟩, hB⟩ := by
    rw [fuseEquiv_inl_inr_of_ne _ _ hA (fun h => hpq' (congrArg Subtype.val h))
      (fun h => hpp' (congrArg Subtype.val h))]
    rfl
  -- slot `0` of the vertex of the first merge, in the two diagrams
  have key0 : halfEdgeEquiv (Equiv.swap (none : Option (Option D.V)) (some none))
      (dropLegsComm q q' hqq')
      (fuseEquiv (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q}) ⟨q', hqq'.symm⟩ hA
        (Sum.inl (Sum.inl (none, 0))))
      = Sum.inl (none, 0) := by
    rw [fuseEquiv_inl_inl]
    change Sum.inl (Equiv.swap none (some none) (some none), 0) = _
    rw [Equiv.swap_apply_right]
  refine Iso.of_fuse (D.fuse p q hpq) hA (Equiv.swap none (some none))
    (dropLegsComm q q' hqq') (fun x => ?_) ?_ (fun s => ?_)
  · rcases fuse_cases D hpq x with ⟨y, rfl⟩ | rfl | rfl
    · refine (congrArg _ (key y)).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (Equiv.swap none (some none))
        (dropLegsComm q q' hqq') (fuseEquiv (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q})
          ⟨q', hqq'.symm⟩ hA (Sum.inl z))) (fuse_pair_emb D hpq y).symm)
      refine Eq.trans ?_ (key (D.graph.pair y)).symm
      refine (fuse_pair_emb (D.fuse p' q' hp'q') hB _).trans ?_
      exact congrArg (fun z => fuseEquiv (⟨p, hpq'⟩ : {l : D.L // l ≠ q'}) ⟨q, hqq'⟩ hB
        (Sum.inl z)) (fuse_pair_emb D hp'q' y)
    · refine (congrArg _ key0).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (Equiv.swap none (some none))
        (dropLegsComm q q' hqq') (fuseEquiv (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q})
          ⟨q', hqq'.symm⟩ hA (Sum.inl z))) (fuse_pair_none_zero D hpq).symm)
      exact (fuse_pair_none_zero (D.fuse p' q' hp'q') hB).trans keyp.symm
    · refine (congrArg _ keyp).trans ?_
      refine Eq.trans ?_ (congrArg (fun z => halfEdgeEquiv (Equiv.swap none (some none))
        (dropLegsComm q q' hqq') (fuseEquiv (⟨p', hqp'.symm⟩ : {l : D.L // l ≠ q})
          ⟨q', hqq'.symm⟩ hA (Sum.inl z))) (fuse_pair_leg D hpq).symm)
      exact (fuse_pair_leg (D.fuse p' q' hp'q') hB).trans key0.symm
  · have hf : Equiv.swap (none : Option (Option D.V)) (some none) none = some none :=
      Equiv.swap_apply_left _ _
    refine (congrArg (fun v => ((D.fuse p' q' hp'q').fuse ⟨p, hpq'⟩ ⟨q, hqq'⟩ hB).graph.pair
      (Sum.inl (v, 0))) hf).trans ?_
    refine (fuse_pair_emb (D.fuse p' q' hp'q') hB (Sum.inl (none, 0))).trans ?_
    refine (congrArg (fun z => fuseEquiv (⟨p, hpq'⟩ : {l : D.L // l ≠ q'}) ⟨q, hqq'⟩ hB
      (Sum.inl z)) (fuse_pair_none_zero D hp'q')).trans ?_
    exact fuseEquiv_inl_inr_of_ne _ _ hB (fun h => hqp'.symm (congrArg Subtype.val h))
      (fun h => hpp'.symm (congrArg Subtype.val h))
  · exact SiteKind.SameLegs.of_eq _ (filterMap_dropLegsComm q q' hqq' (D.legs s))

end TangleDiagram

end Jacobi
