/-
A dot on one of a number of straight strands, as a map of shifted smoothings.
-/
import Canon.Khovanov.JonesWenzlProjector.Stacking
import Canon.Lemmas.BarNatan.DottedHandle
import Canon.Lemmas.BarNatan.DottedGrading
import Canon.Lemmas.BarNatan.JonesWenzl.LocalMoves
import Canon.Lemmas.BarNatan.JonesWenzl.OneSummand

/-!
# A dot on a straight strand

Among Bar-Natan's dotted cobordisms the product of straight strands with one dot on the curtain
over a chosen strand has degree `-2`.

## Main definitions

* `FoamCat.strandDot`: this dotted product, as a map of degree zero from `q` to `q + 2`.
* `FoamCat.oneSummandHom`: a map of objects as a map of complexes with one summand.
-/

open CategoryTheory BarNatan

noncomputable section

namespace FoamCat

/-- A product cobordism with one dot on it has degree `-2`. -/
theorem deg_id_addDots {n : ℕ} (O : Smoothing n) (x : Port O O) :
    ((DottedCobordism.id O).addDots x 1).deg = -2 := by
  classical
  let C := (DottedCobordism.id O).addDots x 1
  have h₀ : C.toCobordism.deg = 0 :=
    (congrArg Cobordism.deg (show C.toCobordism = Cobordism.id O from rfl)).trans
      ((Cobordism.id O).degree_eq_sub.symm.trans (Cobordism.degree_id O))
  have hd : ∀ y, C.dots y = if C.rel.r x y then 1 else 0 := fun y => Nat.zero_add _
  have h₁ : C.totalDots = 1 := by
    have hc : (C.closed.map Prod.snd).sum = 0 := rfl
    rw [DottedCobordism.totalDots, hc, add_zero,
      Finset.sum_eq_single (C.toCobordism.cls x)]
    · refine le_antisymm (Finset.sup_le fun y _ => ?_) ?_
      · rw [hd]; split <;> omega
      · refine le_trans ?_ (Finset.le_sup ((Cobordism.mem_cls _).2 (C.rel.refl x)))
        rw [hd, if_pos (C.rel.refl x)]
    · intro s hs hne
      obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hs
      refine Nat.eq_zero_of_le_zero (Finset.sup_le fun y hy => ?_)
      rw [hd, if_neg fun hxy => hne (C.toCobordism.cls_eq_of_rel
        (C.rel.trans ((Cobordism.mem_cls _).1 hy) (C.rel.symm hxy)))]
    · intro h
      exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ x)) h
  change C.deg = -2
  rw [DottedCobordism.deg, h₀, h₁]
  norm_num

variable (k : Type) [CommRing k]

/-- The dot on the strand `p` of `n` straight strands, from the shift `q` to the shift `q + 2`. -/
def strandDot (n : ℕ) (p : Fin n) (q : ℤ) :
    ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) q ⟶
      ShiftedDotted.of k (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id n)) (q + 2) :=
  ShiftedDotted.homMk k
    (Cob3Dotl.homMk k ((DottedCobordism.id _).addDots (Sum.inl (Fin.castAdd n p)) 1))
    (ShiftedDotted.homMk_mem_shiftedHom_of_deg _ (by rw [deg_id_addDots]; ring))

variable {k}

/-- A map of objects as a map of complexes with one summand in one degree. -/
def oneSummandHom {C : Type*} [Category C] [Preadditive C] {c : ComplexShape ℤ} (r : ℤ) {X Y : C}
    (f : X ⟶ Y) : BarNatan.oneSummand c r X ⟶ BarNatan.oneSummand c r Y where
  f _ := fun _ _ => f
  comm' _ _ _ := Limits.comp_zero.trans Limits.zero_comp.symm

end FoamCat

end
