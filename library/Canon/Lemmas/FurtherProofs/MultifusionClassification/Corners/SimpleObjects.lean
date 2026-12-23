/-
Every corner of a multifusion 2-category with simple centre has a simple object.
-/
import Canon.Lemmas.BraidRep.SimpleMap
import Canon.Lemmas.HigherFusion.FusionTwo.Components
import Canon.Lemmas.FurtherProofs.MultifusionClassification.Corners.Nonzero

/-!
# Simple objects of corners

Two of the idempotents that split the unit of a multifusion 2-category cut a summand out of some
object, which is not zero.  A simple summand of it lies in the corner, and its 1-endomorphisms there
are those in the 2-category.

* `FurtherProofs.MultifusionClassification.Framed.IsSplit.exists_simple`: the statement.
-/

universe u

open CategoryTheory Bicategory HigherFusion TensorCat

namespace FurtherProofs.MultifusionClassification

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
  {X : Framed.{u, u} k (Fin (n + 1)) (SuperVec k).1}

/-- **Every corner has a simple object.** -/
theorem Framed.IsSplit.exists_simple (hX : X.IsSplit) (i j : Fin (n + 1)) :
    ∃ x : (Framed.corners.obj X).toGrayCat.hom i j, Simple (𝟙 x) := by
  have hC := hX.isMultifusion.isFiniteSemisimpleTwoCategory
  obtain ⟨x, hx⟩ := exists_scalar_comp_coscalar_ne_zero hX.isMultifusion hX.isEquivalence_lift
    (hX.ne_zero i) (hX.ne_zero j)
  obtain ⟨y, l, r, s, p, hsp, h₁, h₂⟩ := exists_cutDown hC (hX.idempotent i) (hX.idempotent j) x
  obtain ⟨S⟩ := exists_simpleSummands hC y
  obtain ⟨t⟩ : Nonempty (Fin S.n) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hr : Limits.IsZero r := S.isZero_of_ι (k := k) fun t => h.elim t
    exact hx (by rw [← hsp, (LinearTwoCat.isZero_comp_left l hr).eq_zero_of_src p,
      Limits.comp_zero])
  let R := S.retract t
  let c := S.obj t
  have h₃ : scalar X.toCentralCat.toGrayCat (X.frame i) c = 𝟙 _ :=
    eq_id_of_summand (scaled_eq _ _) (s := R.r) (p := R.i) R.retract (S.unit t)
      (by rw [h₁, Category.comp_id])
  have h₄ : coscalar X.toCentralCat.toGrayCat (X.frame j) c = 𝟙 _ :=
    eq_id_of_summand (coscalar_whiskerRight _ _ _) (s := R.r) (p := R.i) R.retract (S.unit t)
      (by rw [h₂, Category.comp_id])
  let z : (Framed.corners.obj X).toGrayCat.hom i j := ⟨c, cornerPart_obj_iff.2 (h₃.trans h₄.symm)⟩
  let I := X.part.ideal i j
  let Q : (c ⟶ c) ⥤ (z ⟶ z) := I.projection c c
  have : Q.Additive := inferInstanceAs (I.projection c c).Additive
  have hQ {f g : c ⟶ c} (θ : f ⟶ g) (h : Q.map θ = 0) : θ = 0 := by
    have h : scaled _ (X.frame i) f ≫ θ = 0 := (Submodule.Quotient.mk_eq_zero _).1 h
    simpa [scaled, h₃] using h
  have : Q.IsEquivalence :=
    { full := ⟨fun {f g} θ => Submodule.Quotient.mk_surjective (I.mem f g) θ⟩
      faithful := ⟨fun {f g a b} h => sub_eq_zero.1 (hQ _ (by rw [Q.map_sub, h, sub_self]))⟩
      essSurj := ⟨fun f => ⟨f, ⟨Iso.refl _⟩⟩⟩ }
  exact ⟨z, (BraidRep.simple_map_iff Q (𝟙 c)).2 (S.simple t)⟩

end FurtherProofs.MultifusionClassification
