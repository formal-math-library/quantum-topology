import Canon.Lemmas.Links2.Proofs.TemperleyLieb.Diagram
import Canon.Lemmas.Links2.Proofs.TemperleyLieb.TopLine
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.RowBend
import Canon.Published2.TemperleyLieb.Bend

/-!
# Temperley–Lieb diagrams as matchings of a row

The proofs move all end points of a planar matching to the top edge and number them there from left
to right; the numbering is arbitrary as long as no strands cross. The official row starts at the
first bottom point and goes round the strip, and the official bends move the points around the right
or the left side.

## Main results

* `partner_topEquiv_rowEquiv`: the row of the proofs is the official row with its points renumbered.
* `topEquiv_rightBend`, `flip_rightBend`: the bend of the proofs around the right side is the
  official row, and the official bend up to a reflection in a horizontal line, because officially
  the points end on the bottom edge.
* `matchingEquiv_leftBend`: the two bends around the left side agree.
-/

namespace Published2.Links.TemperleyLieb

open Canon Published2.TemperleyLieb Published3.TemperleyLieb

variable {a b n : ℕ}

/-- The other end of the arc at a point of the top edge, in the two ways in which the proofs write
it, is the official partner of the point. -/
theorem rowMap_eq_partner (D : PlanarMatching 0 n) (i : Fin n) :
    D.rowMap i = (topEquiv n D).partner i :=
  Sum.inr_injective ((D.partner_inr_eq i).symm.trans (BHMVPlanar.partner_inr D i))

/-- In the official row the two ends of a strand are partners, a point having the place that the
proofs give it when the row starts at the first bottom point. -/
theorem partner_rowMatching_rightPlace (d : TemperleyLiebB.Diagram a b) (x : Fin a ⊕ Fin b) :
    (rowMatching d).partner (PlanarMatching.rightPlace a b x) =
      PlanarMatching.rightPlace a b (d.1 x) := by
  let e : Fin a ⊕ Fin b ≃ Fin (a + b) :=
    (Equiv.sumCongr (Equiv.refl _) Fin.revPerm).trans finSumFinEquiv
  have he : PlanarMatching.rightPlace a b = e := by
    refine Equiv.ext ?_
    rintro (i | j)
    · rfl
    · refine Fin.ext ?_
      have := j.isLt
      simp only [e, PlanarMatching.rightPlace_inr, Equiv.trans_apply, Equiv.sumCongr_apply,
        Sum.map_inr, Fin.revPerm_apply, finSumFinEquiv_apply_right, Fin.val_natAdd, Fin.val_rev]
      omega
  rw [he]
  exact congrArg (fun y => e (d.1 y)) (e.symm_apply_apply x)

/-- For every numbering `e` of the end points under which the strands do not cross, the row of the
proofs is the official row with its points renumbered along `e`. -/
theorem partner_topEquiv_rowEquiv (e : Fin a ⊕ Fin b ≃ Fin n) (he he')
    (D : PlanarMatching a b) (i : Fin (a + b)) :
    (topEquiv n (PlanarMatching.rowEquiv e he he' D)).partner
        (e ((PlanarMatching.rightPlace a b).symm i)) =
      e ((PlanarMatching.rightPlace a b).symm ((rowMatching (matchingEquiv a b D)).partner i)) := by
  obtain ⟨x, rfl⟩ := (PlanarMatching.rightPlace a b).surjective i
  rw [partner_rowMatching_rightPlace, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    ← rowMap_eq_partner]
  exact PlanarMatching.rowMap_rowEquiv D x

/-- The bend of the proofs around the right side of the strip gives the official row. -/
theorem topEquiv_rightBend (D : PlanarMatching a b) :
    topEquiv (a + b) (PlanarMatching.rightBend D) = rowMatching (matchingEquiv a b D) := by
  refine Spider.CrossinglessMatching.ext (funext fun i => ?_)
  obtain ⟨x, rfl⟩ := (PlanarMatching.rightPlace a b).surjective i
  rw [partner_rowMatching_rightPlace, ← rowMap_eq_partner]
  exact PlanarMatching.rowMap_rightBend D x

/-- The official bend of all points to the bottom edge, around the right side of the strip: a strand
joins the places of the two points that it joined before. -/
theorem bend_inl {m : ℕ} (h : a + b = m + 0) (d : TemperleyLiebB.Diagram a b)
    (x : Fin a ⊕ Fin b) :
    (bend h d).1 (.inl ((PlanarMatching.rightPlace a b x).cast h)) =
      .inl ((PlanarMatching.rightPlace a b (d.1 x)).cast h) := by
  have hb (y : Fin a ⊕ Fin b) :
      bendPoints h y = .inl ((PlanarMatching.rightPlace a b y).cast h) := by
    refine (boundaryEquiv m 0).injective (Fin.ext ?_)
    rw [val_boundaryEquiv, boundaryPos_bendPoints, val_boundaryEquiv]
    rcases y with i | j
    · rfl
    · exact (PlanarMatching.rightPlace_inr j).symm
  rw [← hb, ← hb]
  exact congrArg (fun y => bendPoints h (d.1 y)) ((bendPoints h).symm_apply_apply x)

/-- The bend of the proofs around the right side of the strip is the official one, followed by a
reflection in a horizontal line: the proofs put all points on the top edge and keep their order,
officially they are bent down to the bottom edge. -/
theorem flip_rightBend (D : PlanarMatching a b) :
    (matchingEquiv 0 (a + b) (PlanarMatching.rightBend D)).flip =
      bend (a := a) (b := b) (c := a + b) (d := 0) rfl (matchingEquiv a b D) := by
  refine Subtype.ext (funext ?_)
  rintro (i | i)
  · obtain ⟨x, rfl⟩ := (PlanarMatching.rightPlace a b).surjective i
    have h1 : (bend (a := a) (b := b) (c := a + b) (d := 0) rfl (matchingEquiv a b D)).1
        (.inl (PlanarMatching.rightPlace a b x)) =
          .inl (PlanarMatching.rightPlace a b (D.partner x)) :=
      bend_inl (a := a) (b := b) (m := a + b) rfl (matchingEquiv a b D) x
    have h2 : (PlanarMatching.rightBend D).partner (.inr (PlanarMatching.rightPlace a b x)) =
        .inr (PlanarMatching.rightPlace a b (D.partner x)) := by
      rw [PlanarMatching.partner_inr_eq, PlanarMatching.rowMap_rightBend]
    exact (congrArg Sum.swap h2).trans h1.symm
  · exact i.elim0

/-- The two bends around the left side of the strip agree. -/
theorem matchingEquiv_leftBend (D : PlanarMatching a b) :
    matchingEquiv 0 (a + b) (PlanarMatching.leftBend D) =
      bendLeft (Nat.zero_add _).symm (matchingEquiv a b D) := by
  have h : b + a = a + b + 0 := Nat.add_comm b a
  have hrev : ∀ x : Fin a ⊕ Fin b, (PlanarMatching.leftPlace a b x).rev =
      (PlanarMatching.rightPlace b a (TemperleyLiebB.rotEquiv a b x)).cast h := by
    rintro (i | j) <;> refine Fin.ext ?_
    · rw [TemperleyLiebB.rotEquiv_inl, Fin.val_rev, PlanarMatching.leftPlace_inl, Fin.val_cast,
        PlanarMatching.rightPlace_inr, Fin.val_rev]
      omega
    · rw [TemperleyLiebB.rotEquiv_inr, Fin.val_rev, PlanarMatching.leftPlace_inr, Fin.val_cast,
        PlanarMatching.rightPlace_inl, Fin.val_rev]
      omega
  refine Subtype.ext (funext ?_)
  rintro (i | i)
  · exact i.elim0
  · obtain ⟨x, rfl⟩ := (PlanarMatching.leftPlace a b).surjective i
    change (PlanarMatching.leftBend D).partner (.inr _) =
      TemperleyLiebB.rotEquiv (a + b) 0 ((bend h (matchingEquiv a b D).rot).1
        (.inl (PlanarMatching.leftPlace a b x).rev))
    rw [hrev, bend_inl, PlanarMatching.partner_inr_eq, PlanarMatching.rowMap_leftBend]
    change _ = Sum.inr (Fin.rev (Fin.cast h (PlanarMatching.rightPlace b a
      (TemperleyLiebB.rotEquiv a b (D.partner (TemperleyLiebB.rotEquiv b a
        (TemperleyLiebB.rotEquiv a b x)))))))
    rw [TemperleyLiebB.rotEquiv_rotEquiv, ← hrev, Fin.rev_rev]

end Published2.Links.TemperleyLieb
