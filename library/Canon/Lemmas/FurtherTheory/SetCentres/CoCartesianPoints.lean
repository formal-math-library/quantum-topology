import Canon.Lemmas.FurtherTheory.SetCentres.PointExtension

/-!
# CoCartesian morphisms of families of points

A coCartesian morphism of families of unions of cubes of dimension zero is surjective on points:
up to an isomorphism it sends the members of its source to their disjoint unions.

## Main results

* `FurtherTheory.SetCentres.exists_point_of_rectCoCartesian`
-/

universe w

open CategoryTheory SSet Simplicial Opposite InfinityCat FactorizationHomology Limits

noncomputable section

namespace FurtherTheory.SetCentres

/-- On the nerve of the category of families of unions of cubes, the structure map sends a family
to its set of members. -/
theorem rectNerve_comp_proj (n : ℕ) :
    rectNerve.{w} n ≫ cubeFamilies.proj n = nerveMap (RectFam.index n) := by
  rw [rectNerve, Category.assoc, RectFam.nerveIso_hom_comp_proj]
  ext d x
  exact CoherentNerve.toNerveApp_ofOrderFunctor RectFam.isConstantOnEdges_index d.unop.len x

/-- A coCartesian morphism of families of unions of points reaches every point of its target. -/
theorem exists_point_of_rectCoCartesian {X Y : RectFam.{w} 0} {f : X ⟶ Y}
    (hf : rectCoCartesian 0 f) (j : Fin Y.1.card) (y : (Y.1.piece j).pts) :
    ∃ (i : Fin X.1.card) (e : Emb1 (X.1.piece i) (Y.1.piece j)) (x : (X.1.piece i).pts),
      f.1.1 i = Sum.inr ⟨j, e⟩ ∧ e.map x = y := by
  have := isIso_rectNerve_zero.{w}
  have hu := (isCoCartesianEdge_nerveMap_mk₁_iff (RectFam.index 0) f).1
    (IsCoCartesianEdge.of_isPullback (g := 𝟙 NFin.{w}) (IsPullback.of_horiz_isIso
      ⟨(rectNerve_comp_proj 0).trans (Category.comp_id _).symm⟩) hf)
  obtain ⟨m, k, rfl⟩ := RectFam.exists_eq_cubes X
  let α : Fin m → Option (Fin Y.1.card) := (RectFam.index 0).map f
  -- the disjoint unions of the members of the source
  let e : ∀ j, (Σ i : {i // α i = some j}, Fin (k i)) ≃
      Fin (Fintype.card (Σ i : {i // α i = some j}, Fin (k i))) := fun j => Fintype.equivFin _
  obtain ⟨h, ⟨hi, hfh⟩, -⟩ := hu (RectFam.unionHom e) some (funext fun i =>
    (Option.bind_fun_some (α i)).trans (congrFun (RectFam.index_unionHom.{w} (n := 0) e) i).symm)
  have hcomp : ∀ i, FrFam.Slot.comp h.1.1 (f.1.1 i) = RectFam.unionSlot e i := fun i =>
    congrArg (fun g : RectFam.cubes k ⟶ RectFam.cubes _ => g.1.1 i) hfh
  obtain ⟨ε, hε⟩ : ∃ ε, h.1.1 j = Sum.inr ⟨j, ε⟩ := by
    have hj : (h.1.1 j).index = some j := congrFun hi j
    rcases hs : h.1.1 j with u | ⟨j', ε⟩ <;> rw [hs] at hj
    · exact absurd hj.symm (Option.some_ne_none j)
    · obtain rfl : j' = j := Option.some_injective _ hj
      exact ⟨ε, rfl⟩
  -- the point of the target is a point of a member of the source in the union
  obtain ⟨⟨i, a⟩, ha⟩ := (e j).surjective (ε.map y).1
  obtain ⟨j₁, ε₁, ε₂, hf₁, hh₁, hc⟩ :=
    FrFam.Slot.comp_eq_inr ((hcomp i.1).trans (RectFam.unionSlot_of_some e i.2))
  obtain rfl : j₁ = j := Option.some_injective _
    ((congrFun hi j₁).symm.trans (congrArg FrFam.Slot.index hh₁))
  obtain rfl : ε₂ = ε := eq_of_heq (Sigma.mk.inj (Sum.inr.inj (hh₁.symm.trans hε))).2
  exact ⟨i.1, ε₁, (a, zeroCube), hf₁, ε₂.injective_map (Prod.ext
    ((congrArg (fun δ => (δ.map (a, zeroCube)).1) hc.symm).trans ha)
    (Subtype.ext (Subsingleton.elim _ _)))⟩

end FurtherTheory.SetCentres

end
