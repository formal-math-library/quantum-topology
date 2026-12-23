import Canon.Lemmas.InfinityCat.SpacesHomotopyProduct
import Canon.Lemmas.InfinityCat.TwoCells
import Canon.Lemmas.SSet.JoyalHorn.Dual
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Products in the homotopy category of an opposite quasicategory

The edges of the opposite of a quasicategory are its edges turned round, and so are their
composites in the homotopy category.  So a family of edges out of a vertex is a product in the
homotopy category exactly when, turned round, it is a coproduct in that of the opposite.

## Main definitions and results

* `InfinityCat.oppositeEdge`: an edge turned round.
* `InfinityCat.nonempty_isLimit_fan_iff_oppositeEdge`: the criterion.
-/

universe v u

open CategoryTheory Simplicial Opposite SSet Limits

noncomputable section

namespace InfinityCat

variable {X : SSet.{u}} {x y z : X _⦋0⦌}

/-- An edge turned round. -/
def oppositeEdge (e : SSet.Edge x y) :
    SSet.Edge (X := X.op) (opObjEquiv.symm y) (opObjEquiv.symm x) :=
  SSet.Edge.mk (opObjEquiv.symm e.edge) (by simp [e.tgt_eq]) (by simp [e.src_eq])

/-- An edge of the opposite, turned round. -/
def unoppositeEdge {a b : X.op _⦋0⦌} (e : SSet.Edge a b) :
    SSet.Edge (X := X) (opObjEquiv b) (opObjEquiv a) :=
  SSet.Edge.mk (opObjEquiv e.edge)
    (by
      have h := e.tgt_eq
      simp only [op_δ] at h
      exact opObjEquiv.symm.injective (by simpa using h))
    (by
      have h := e.src_eq
      simp only [op_δ] at h
      exact opObjEquiv.symm.injective (by simpa using h))

/-- Turning an edge of the opposite round twice gives it back. -/
theorem oppositeEdge_unoppositeEdge {a b : X.op _⦋0⦌} (e : SSet.Edge a b) :
    oppositeEdge (unoppositeEdge e) = e := rfl

variable [Quasicategory X]

/-- Turned round, composites in the homotopy category are composed the other way. -/
theorem homotopyHom_comp_eq_iff_opposite (f : SSet.Edge x y) (g : SSet.Edge y z)
    (h : SSet.Edge x z) :
    homotopyHom f ≫ homotopyHom g = homotopyHom h ↔
      homotopyHom (oppositeEdge g) ≫ homotopyHom (oppositeEdge f) =
        homotopyHom (oppositeEdge h) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  rw [← TwoCells.nonempty_compStruct_iff, ← TwoCells.nonempty_compStruct_iff]
  constructor
  · rintro ⟨s⟩
    exact ⟨SSet.Edge.CompStruct.mk (opObjEquiv.symm s.simplex) (by simp [oppositeEdge, s.d₀])
      (by simp [oppositeEdge, s.d₂]) (by simp [oppositeEdge, s.d₁])⟩
  · rintro ⟨s⟩
    have h₀ := s.d₀
    have h₁ := s.d₁
    have h₂ := s.d₂
    rw [op_δ] at h₀ h₁ h₂
    exact ⟨SSet.Edge.CompStruct.mk (opObjEquiv s.simplex) (opObjEquiv.symm.injective h₀)
      (opObjEquiv.symm.injective h₂) (opObjEquiv.symm.injective h₁)⟩

/-- Turned round, edges have equal classes exactly when the edges have. -/
theorem homotopyHom_eq_iff_opposite (f g : SSet.Edge x y) :
    homotopyHom f = homotopyHom g ↔
      homotopyHom (oppositeEdge f) = homotopyHom (oppositeEdge g) := by
  have h := homotopyHom_comp_eq_iff_opposite f (SSet.Edge.id y) g
  have e : oppositeEdge (SSet.Edge.id y) = SSet.Edge.id (X := X.op) (opObjEquiv.symm y) :=
    SSet.Edge.ext (by simp [oppositeEdge])
  have hy : homotopyHom (SSet.Edge.id y) = 𝟙 _ := Truncated.HomotopyCategory.homMk_id _
  have hy' : homotopyHom (SSet.Edge.id (X := X.op) (opObjEquiv.symm y)) = 𝟙 _ :=
    Truncated.HomotopyCategory.homMk_id _
  rw [e, hy, hy', Category.comp_id, Category.id_comp] at h
  exact h

/-- A family of edges out of a vertex is a product in the homotopy category exactly when it is,
turned round, a coproduct in the homotopy category of the opposite. -/
theorem nonempty_isLimit_fan_iff_oppositeEdge {I : Type v} {x : I → X _⦋0⦌}
    (e : ∀ i, SSet.Edge z (x i)) :
    Nonempty (IsLimit (Fan.mk _ fun i => homotopyHom (e i))) ↔
      Nonempty (IsColimit (Cofan.mk _ fun i => homotopyHom (oppositeEdge (e i)))) := by
  have : Quasicategory X.op := JoyalHorn.quasicategory_op
  constructor
  · rintro ⟨L⟩
    have key : ∀ t : Cofan fun i => homotopyObj (opObjEquiv.symm (x i)),
        ∃! m, ∀ i, homotopyHom (oppositeEdge (e i)) ≫ m = t.inj i := by
      rintro ⟨pt, g⟩
      obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective pt
      choose d hd using fun i => TwoCells.exists_homMk_eq (g.app ⟨i⟩)
      obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq
        (L.lift (Fan.mk _ fun i => homotopyHom (unoppositeEdge (d i))))
      have hl' : ∀ i, homotopyHom l ≫ homotopyHom (e i) = homotopyHom (unoppositeEdge (d i)) :=
        fun i => (congrArg (· ≫ _) hl).trans (L.fac _ ⟨i⟩)
      refine ⟨homotopyHom (oppositeEdge l), fun i => ?_, fun m hm => ?_⟩
      · exact ((homotopyHom_comp_eq_iff_opposite _ _ _).1 (hl' i)).trans (hd i)
      · obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m
        refine ((homotopyHom_eq_iff_opposite (unoppositeEdge m) l).1
          (L.hom_ext fun ⟨i⟩ => ?_))
        refine Eq.trans ?_ (hl' i).symm
        exact (homotopyHom_comp_eq_iff_opposite _ _ _).2 ((hm i).trans (hd i).symm)
    exact ⟨Cofan.IsColimit.mk _ (fun t => (key t).choose)
      (fun t i => (key t).choose_spec.1 i) (fun t m hm => (key t).choose_spec.2 m hm)⟩
  · rintro ⟨L⟩
    have key : ∀ t : Fan fun i => homotopyObj (x i),
        ∃! m, ∀ i, m ≫ homotopyHom (e i) = t.proj i := by
      rintro ⟨pt, g⟩
      obtain ⟨w, rfl⟩ := Truncated.HomotopyCategory.mk_surjective pt
      choose d hd using fun i => TwoCells.exists_homMk_eq (g.app ⟨i⟩)
      obtain ⟨l, hl⟩ := TwoCells.exists_homMk_eq
        (L.desc (Cofan.mk _ fun i => homotopyHom (oppositeEdge (d i))))
      have hl' : ∀ i, homotopyHom (oppositeEdge (e i)) ≫ homotopyHom l =
          homotopyHom (oppositeEdge (d i)) :=
        fun i => (congrArg (_ ≫ ·) hl).trans (L.fac _ ⟨i⟩)
      refine ⟨homotopyHom (unoppositeEdge l), fun i => ?_, fun m hm => ?_⟩
      · exact ((homotopyHom_comp_eq_iff_opposite _ _ _).2 (hl' i)).trans (hd i)
      · obtain ⟨m, rfl⟩ := TwoCells.exists_homMk_eq m
        refine ((homotopyHom_eq_iff_opposite m (unoppositeEdge l)).2
          (L.hom_ext fun ⟨i⟩ => ?_))
        refine Eq.trans ?_ (hl' i).symm
        exact (homotopyHom_comp_eq_iff_opposite _ _ _).1 ((hm i).trans (hd i).symm)
    exact ⟨Fan.IsLimit.mk _ (fun t => (key t).choose)
      (fun t i => (key t).choose_spec.1 i) (fun t m hm => (key t).choose_spec.2 m hm)⟩

end InfinityCat

end
