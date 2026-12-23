import Canon.Lemmas.InfinityCat.AdjunctionFinal
import Canon.AlgebraicTopology.Quasicategory.Stable
import Canon.InfinityCat.Equivalence

/-!
# Right adjoints of the identity

An object of an infinity-category is a retract, in the homotopy category, of its image under a
right adjoint of the identity: the unit and the counit at the object compose to the identity by
the first triangle.  Naturally equivalent maps have isomorphic values.

## Main results

* `InfinityCat.nonempty_retract_of_adjunction_id`;
* `InfinityCat.nonempty_hoObj_iso_of_areNaturallyEquivalent`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

attribute [local instance] Adjunction.quasicategory_obj

/-- An object is a retract of its image under a right adjoint of the identity. -/
theorem nonempty_retract_of_adjunction_id {C : SSet.QCat.{u}} {F G : C ⟶ C}
    (adj : Adjunction F G) (hF : F = 𝟙 C) (x : C.obj _⦋0⦌) :
    Nonempty (Retract (SSet.hoObj x) (SSet.hoObj (G.hom.app _ x))) := by
  subst hF
  obtain ⟨σ, h₂, h₀, h₁⟩ := adj.left_triangle
  have hid : (𝟙 C : C ⟶ C).hom = 𝟙 C.obj := rfl
  rw [hid, Category.comp_id] at h₂
  rw [hid, id_whiskerRight, Category.id_comp] at h₀
  rw [hid] at h₁
  have u₁ : ι₁ ≫ adj.unit = G.hom := adj.ι₁_unit.trans (Category.id_comp _)
  have c₀ : ι₀ ≫ adj.counit = G.hom := adj.ι₀_counit.trans (Category.comp_id _)
  obtain ⟨s⟩ := MapEdge.nonempty_compStruct_component (f := 𝟙 C.obj) (g := G.hom) (j := 𝟙 C.obj)
    (a₀ := adj.ι₀_unit) (a₁ := u₁) (b₀ := c₀) (b₁ := adj.ι₁_counit)
    (c₀ := ι₀_fst_assoc _ _) (c₁ := ι₁_fst_assoc _ _) h₂ h₀ h₁ x
  have t := Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated
  rw [MapEdge.component_fst] at t
  exact ⟨⟨_, _, t.trans (Truncated.HomotopyCategory.homMk_id _)⟩⟩

/-- Naturally equivalent maps have isomorphic values in the homotopy category. -/
theorem nonempty_hoObj_iso_of_areNaturallyEquivalent {X Y : SSet.{u}} [SSet.Quasicategory Y]
    {f g : X ⟶ Y} (h : AreNaturallyEquivalent f g) (x : X _⦋0⦌) :
    Nonempty (SSet.hoObj (f.app _ x) ≅ SSet.hoObj (g.app _ x)) := by
  obtain ⟨H, h₀, h₁, hH⟩ := h
  have key : ∀ {a b a' b' : Y _⦋0⦌} (p : SSet.Edge a b) (q : SSet.Edge a' b'),
      p.edge = q.edge → IsInvertibleEdge p → IsInvertibleEdge q := by
    intro a b a' b' p q hpq hp
    obtain rfl : a = a' := p.src_eq.symm.trans ((congrArg _ hpq).trans q.src_eq)
    obtain rfl : b = b' := p.tgt_eq.symm.trans ((congrArg _ hpq).trans q.tgt_eq)
    obtain rfl : p = q := SSet.Edge.ext hpq
    exact hp
  obtain ⟨g', l, ⟨s⟩, ⟨t⟩⟩ := key (SSet.Edge.mk' _)
    (MapEdge.component H h₀ h₁ x) rfl (hH x)
  have hs := (Truncated.HomotopyCategory.homMk_comp_homMk s.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have ht := (Truncated.HomotopyCategory.homMk_comp_homMk t.toTruncated).trans
    (Truncated.HomotopyCategory.homMk_id _)
  have : IsIso (Truncated.HomotopyCategory.homMk (MapEdge.component H h₀ h₁ x).toTruncated) :=
    ⟨⟨_, hs, (congrArg (· ≫ _) ((Category.id_comp _).symm.trans ((congrArg (· ≫ _) ht.symm).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) hs).trans (Category.comp_id _)))))).trans ht⟩⟩
  exact ⟨@asIso _ _ _ _ _ this⟩

end InfinityCat
