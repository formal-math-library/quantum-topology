import Canon.Lemmas.HigherCat.KanEdge
import Canon.Lemmas.HigherCat.LoopClasses

/-!
# Components of a homotopy fibre product over a Kan complex

The components of a homotopy fibre product map onto the pairs of components of the legs with one
image in the base.

## Main results

* `HigherCat.exists_π₀_hoPullback_of_eq`: every such pair comes from a component.
* `HigherCat.range_mapπ₀_hoPullback_fst`: the components that one projection reaches.
-/

universe u

open CategoryTheory Simplicial

namespace HigherCat

variable {A B C : SSet.{u}} (a : A ⟶ C) (b : B ⟶ C)

/-- The two parts of a component have one image in the base. -/
theorem mapπ₀_fst_eq_mapπ₀_snd (s : SSet.π₀ (hoPullback a b)) :
    SSet.mapπ₀ a (SSet.mapπ₀ (hoPullback.fst a b) s) =
      SSet.mapπ₀ b (SSet.mapπ₀ (hoPullback.snd a b) s) := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
  exact SSet.π₀.sound (pathEdge a b p)

variable [SSet.KanComplex C]

/-- **Components with one image in the base are the parts of a component** of the homotopy fibre
product. -/
theorem exists_π₀_hoPullback_of_eq {s : SSet.π₀ A} {t : SSet.π₀ B}
    (h : SSet.mapπ₀ a s = SSet.mapπ₀ b t) : ∃ w : SSet.π₀ (hoPullback a b),
      SSet.mapπ₀ (hoPullback.fst a b) w = s ∧ SSet.mapπ₀ (hoPullback.snd a b) w = t := by
  obtain ⟨p, rfl⟩ := SSet.π₀.mk_surjective s
  obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective t
  obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq C h
  obtain ⟨v, hx, hy, -⟩ := exists_pathClass_eq (a := a) (b := b) (x := p) (y := q) (edgeHom e)
  exact ⟨SSet.π₀.mk v, congrArg SSet.π₀.mk hx, congrArg SSet.π₀.mk hy⟩

/-- The projection to the first leg reaches the components whose image in the base comes from the
second leg. -/
theorem range_mapπ₀_hoPullback_fst : Set.range (SSet.mapπ₀ (hoPullback.fst a b)) =
    {s | ∃ t, SSet.mapπ₀ b t = SSet.mapπ₀ a s} :=
  Set.ext fun _ => ⟨fun ⟨w, hw⟩ => ⟨SSet.mapπ₀ (hoPullback.snd a b) w,
      (mapπ₀_fst_eq_mapπ₀_snd a b w).symm.trans (congrArg _ hw)⟩,
    fun ⟨_, ht⟩ => (exists_π₀_hoPullback_of_eq a b ht.symm).imp fun _ h => h.1⟩

/-- The projection to the second leg reaches the components whose image in the base comes from the
first leg. -/
theorem range_mapπ₀_hoPullback_snd : Set.range (SSet.mapπ₀ (hoPullback.snd a b)) =
    {t | ∃ s, SSet.mapπ₀ a s = SSet.mapπ₀ b t} :=
  Set.ext fun _ => ⟨fun ⟨w, hw⟩ => ⟨SSet.mapπ₀ (hoPullback.fst a b) w,
      (mapπ₀_fst_eq_mapπ₀_snd a b w).trans (congrArg _ hw)⟩,
    fun ⟨_, hs⟩ => (exists_π₀_hoPullback_of_eq a b hs).imp fun _ h => h.2⟩

end HigherCat
