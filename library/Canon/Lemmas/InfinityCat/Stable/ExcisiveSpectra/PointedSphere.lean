import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.SpacesInvariance
import Canon.Lemmas.FoundationalLemmas.SigmaInfinity.TwoPoints
import Canon.Lemmas.InfinityCat.Stable.ExcisiveSpectra.PointedMaps
import Canon.Lemmas.SSet.ComponentSubcomplex
import Canon.Lemmas.SSet.UliftWeakEquivalence

/-!
# Pointed spheres of dimension zero

A pointed space weakly equivalent to the boundary of the interval is, in the homotopy category of
spaces, the coproduct of its base point and another point.

## Main results

* `FoundationalLemmas.SigmaInfinity.nonempty_twoPoints_iso`: such a space is isomorphic to two
  points.
* `FoundationalLemmas.SigmaInfinity.exists_coproduct_basePoint`: the coproduct.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat InfinityCat.SpacesProduct

noncomputable section

namespace FoundationalLemmas.SigmaInfinity

/-- The boundary of the interval is the simplicial set of two points. -/
theorem nonempty_boundary_iso_twoKan :
    Nonempty ((∂Δ[1] : SSet.{u}) ≅ twoKan.{u}.obj) := by
  have hc : ∀ {d : SimplexCategoryᵒᵖ} (s : (∂Δ[1] : SSet.{u}).obj d) (a b : Fin (d.unop.len + 1)),
      stdSimplex.asOrderHom s.1 a = stdSimplex.asOrderHom s.1 b := by
    intro d s a b
    by_contra h
    refine s.2 fun y => ?_
    obtain rfl | rfl : stdSimplex.asOrderHom s.1 a = y ∨ stdSimplex.asOrderHom s.1 b = y := by omega
    exacts [⟨a, rfl⟩, ⟨b, rfl⟩]
  let s : (∂Δ[1] : SSet.{u}) ⟶ twoKan.{u}.obj :=
    { app := fun _ => ↾fun a => (⟨stdSimplex.asOrderHom a.1 0⟩ : ULift.{u} (Fin 2))
      naturality := fun _ _ θ => by
        ext a
        exact congrArg ULift.up (hc a _ _) }
  have : IsIso s := by
    rw [NatTrans.isIso_iff_isIso_app]
    intro d
    rw [isIso_iff_bijective]
    refine ⟨fun a b h => Subtype.ext (SSet.stdSimplex.ext _ _ fun l => ?_), fun y => ?_⟩
    · exact (hc a l 0).trans ((congrArg ULift.down h).trans (hc b 0 l))
    · refine ⟨⟨(Δ[1] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm (show ULift.{u} (Fin 2) from y).down), fun h => ?_⟩, rfl⟩
      obtain ⟨l, hl⟩ := h ((show ULift.{u} (Fin 2) from y).down + 1)
      replace hl : (show ULift.{u} (Fin 2) from y).down = _ := hl
      omega
  exact ⟨asIso s⟩

/-- A morphism from the point to two points is one of two different inclusions. -/
theorem exists_homotopyHom_eq_of_ne {i : Fin 2 → Edge kanComplexNerve.point.{u}
    SpacesPoint.twoPoints.{u}} (hi : homotopyHom (i 0) ≠ homotopyHom (i 1))
    (b : homotopyObj kanComplexNerve.point.{u} ⟶ homotopyObj SpacesPoint.twoPoints.{u}) :
    ∃ j, homotopyHom (i j) = b := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  have hcl : ∀ b : homotopyObj (CoherentNerve.vertexOf pointKan.{u}) ⟶
      homotopyObj (CoherentNerve.vertexOf twoKan.{u}), ∃ k : Fin 2,
        b = homotopyHom (edgeOfHom (twoKanPoint k)) := fun b => by
    obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq b
    obtain ⟨f, rfl⟩ := exists_edgeOfHom_eq e
    refine ⟨(show ULift.{u} (Fin 2) from f.hom.app _ (stdSimplex.obj₀Equiv.symm 0)).down,
      congrArg (fun f => homotopyHom (edgeOfHom f)) (ObjectProperty.hom_ext _ ?_)⟩
    ext d a
    obtain rfl : a = (Δ[0] : SSet.{u}).map (SimplexCategory.const d.unop ⦋0⦌ 0).op
        (stdSimplex.obj₀Equiv.symm 0) :=
      stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)
    exact NatTrans.naturality_apply f.hom _ _
  have key : ∀ b₀ b₁ b : homotopyObj (CoherentNerve.vertexOf pointKan.{u}) ⟶
      homotopyObj (CoherentNerve.vertexOf twoKan.{u}), b₀ ≠ b₁ → b₀ = b ∨ b₁ = b := by
    intro b₀ b₁ b h
    obtain ⟨k₀, rfl⟩ := hcl b₀
    obtain ⟨k₁, rfl⟩ := hcl b₁
    obtain ⟨k, rfl⟩ := hcl b
    have hk : k₀ ≠ k₁ := fun e => h (by rw [e])
    obtain rfl | rfl : k₀ = k ∨ k₁ = k := by omega
    exacts [Or.inl rfl, Or.inr rfl]
  rw [← show kanComplexNerve.point.{u} = CoherentNerve.vertexOf pointKan from
      SpacesPoint.vertex_ext _ _ rfl,
    ← show SpacesPoint.twoPoints.{u} = CoherentNerve.vertexOf twoKan from
      SpacesPoint.vertex_ext _ _ rfl] at key
  exact (key _ _ b hi).elim (fun h => ⟨0, h⟩) fun h => ⟨1, h⟩

/-- A space weakly equivalent to the boundary of the interval is isomorphic to two points. -/
theorem nonempty_twoPoints_iso {v : kanComplexNerve.{u} _⦋0⦌}
    {f : (∂Δ[1] : SSet.{u}) ⟶ (v.obj ⟨⟨0⟩⟩).obj} (hf : SSet.IsWeakEquivalence f) :
    Nonempty (homotopyObj SpacesPoint.twoPoints.{u} ≅ homotopyObj v) := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨Z, rfl⟩ := exists_vertexOf_eq v
  obtain ⟨s⟩ := nonempty_boundary_iso_twoKan.{u}
  let h : twoKan.{u} ⟶ Z := ObjectProperty.homMk (s.inv ≫ f)
  have : SSet.KanComplex Z.obj := Z.property
  have : SSet.KanComplex twoKan.{u}.obj := twoKan.{u}.property
  have hh : IsHomotopyEquivalence h.hom := isHomotopyEquivalence_of_isWeakEquivalence
    ((HigherCat.isWeakEquivalence_of_isIso s.inv).comp
      ((Ulift.isWeakEquivalence_iff_higherCat f).1 hf))
  have := (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_edgeOfHom_iff h).2 hh)
  rw [show SpacesPoint.twoPoints.{u} = CoherentNerve.vertexOf twoKan from
    SpacesPoint.vertex_ext _ _ rfl]
  exact ⟨asIso (homotopyHom (edgeOfHom h))⟩

/-- **A pointed sphere of dimension zero is the coproduct of its base point and another point.** -/
theorem exists_coproduct_basePoint
    {x : (pointedObjectCategory kanComplexNerve.{u} : SSet.{u + 1}) _⦋0⦌}
    {f : (∂Δ[1] : SSet.{u}) ⟶
      (((pointedObjectCategory.forget kanComplexNerve.{u}).app _ x).obj ⟨⟨0⟩⟩).obj}
    (hf : SSet.IsWeakEquivalence f) :
    ∃ t : Edge kanComplexNerve.point.{u}
        ((pointedObjectCategory.forget kanComplexNerve.{u}).app _ x),
      ∀ (z : kanComplexNerve.{u} _⦋0⦌)
        (a : homotopyObj ((SSet.evalAt kanComplexNerve.{u}
          (stdSimplex.obj₀Equiv.symm 0)).app _ x.1) ⟶ homotopyObj z)
        (b : homotopyObj kanComplexNerve.point.{u} ⟶ homotopyObj z),
        ∃! m : homotopyObj ((pointedObjectCategory.forget kanComplexNerve.{u}).app _ x) ⟶
          homotopyObj z, homOfArrow x.1 rfl rfl ≫ m = a ∧ homotopyHom t ≫ m = b := by
  have : Quasicategory kanComplexNerve.{u} := CoherentNerve.quasicategory_simplicialNerve
  obtain ⟨φ⟩ := nonempty_twoPoints_iso hf
  obtain ⟨i, hi, hu⟩ := exists_twoPoints_coproduct.{u}
  have hb := (isStronglyFinal_iff_isHomTerminal _).2 (isHomTerminal_evalAt_zero x)
  have hp := (isStronglyFinal_iff_isHomTerminal _).2 SSet.isHomTerminal_pt.{u}
  obtain ⟨β⟩ := hb.nonempty_edge kanComplexNerve.point.{u}
  have hβ := (isInvertibleEdge_iff_isIso_class _).1 (hp.isInvertibleEdge hb β)
  let A : homotopyObj ((SSet.evalAt kanComplexNerve.{u} (stdSimplex.obj₀Equiv.symm 0)).app _ x.1) ⟶
      homotopyObj ((pointedObjectCategory.forget kanComplexNerve.{u}).app _ x) :=
    homOfArrow x.1 rfl rfl
  obtain ⟨j, hj⟩ := exists_homotopyHom_eq_of_ne hi (homotopyHom β ≫ A ≫ φ.inv)
  obtain ⟨t, ht⟩ := TwoCells.exists_homMk_eq (homotopyHom (i (j + 1)) ≫ φ.hom)
  have key : ∀ {z : kanComplexNerve.{u} _⦋0⦌} (a : homotopyObj ((SSet.evalAt kanComplexNerve.{u}
      (stdSimplex.obj₀Equiv.symm 0)).app _ x.1) ⟶ homotopyObj z)
      (b : homotopyObj kanComplexNerve.point.{u} ⟶ homotopyObj z)
      (m : homotopyObj ((pointedObjectCategory.forget kanComplexNerve.{u}).app _ x) ⟶
        homotopyObj z), A ≫ m = a ∧ homotopyHom t ≫ m = b ↔
          ∀ k, homotopyHom (i k) ≫ φ.hom ≫ m = if k = j then homotopyHom β ≫ a else b := by
    intro z a b m
    have h₁ : homotopyHom (i j) ≫ φ.hom ≫ m = homotopyHom β ≫ A ≫ m := by
      rw [hj]
      simp
    have h₂ : homotopyHom (i (j + 1)) ≫ φ.hom ≫ m = homotopyHom t ≫ m := by
      rw [← Category.assoc, ← ht]
    have h₃ : j + 1 ≠ j := by omega
    refine ⟨fun ⟨ha, hb⟩ k => ?_, fun h => ⟨?_, ?_⟩⟩
    · obtain rfl | rfl : k = j ∨ k = j + 1 := by omega
      · rw [if_pos rfl, h₁, ha]
      · rw [if_neg h₃, h₂, hb]
    · exact (cancel_epi _).1 (h₁.symm.trans ((h j).trans (if_pos rfl)))
    · exact h₂.symm.trans ((h (j + 1)).trans (if_neg h₃))
  refine ⟨t, fun z a b => ?_⟩
  obtain ⟨m, hm, hm'⟩ := hu z fun k => if k = j then homotopyHom β ≫ a else b
  refine ⟨φ.inv ≫ m, (key a b _).2 fun k => ?_, fun m₂ h₂ => ?_⟩
  · rw [Iso.hom_inv_id_assoc]
    exact hm k
  · rw [← hm' _ ((key a b m₂).1 h₂), Iso.inv_hom_id_assoc]

end FoundationalLemmas.SigmaInfinity
