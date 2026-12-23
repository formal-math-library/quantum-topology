import Canon.Lemmas.HigherCat.HoPullbackComplete

/-!
# Invertible arrows of a homotopy fibre product

In a levelwise homotopy pullback square of simplicial spaces with complete Segal spaces at the three
other corners, an arrow of the fourth corner whose two images are invertible lies in the path
component of an identity arrow.

## Main results

* `HigherCat.exists_π₀_mk_σ_eq_of_isHomotopyPullback`
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory

namespace HigherCat

variable {W A C D : SimplicialObject SSet.{u}} {a : W ⟶ A} {b : W ⟶ D} {f : A ⟶ C} {g : D ⟶ C}

/-- The ends of an arrow in the path component of an identity arrow lie in one path component. -/
theorem π₀_mk_edgeSource_eq {x : (W _⦋0⦌) _⦋0⦌} {e : (W _⦋1⦌) _⦋0⦌}
    (h : SSet.π₀.mk ((W.σ 0).app (op ⦋0⦌) x) = SSet.π₀.mk e) :
    SSet.π₀.mk (edgeSource W e) = SSet.π₀.mk (edgeTarget W e) := by
  have key : ∀ k : Fin 2, SSet.π₀.mk ((W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op).app (op ⦋0⦌)
      ((W.σ 0).app (op ⦋0⦌) x)) =
        SSet.π₀.mk ((W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op).app (op ⦋0⦌) e) := fun k =>
    congrArg (SSet.mapπ₀ (W.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ k).op)) h
  exact (key 0).symm.trans ((congrArg SSet.π₀.mk ((mapSpace.edgeSource_σ W x).trans
    (mapSpace.edgeTarget_σ W x).symm)).trans (key 1))

/-- An arrow of a levelwise homotopy fibre product of complete Segal spaces lies in the path
component of an identity arrow when its two images are invertible. -/
theorem exists_π₀_mk_σ_eq_of_isHomotopyPullback
    (h : ∀ K, IsHomotopyPullback (a.app K) (b.app K) (f.app K) (g.app K))
    (hA : IsCompleteSegalSpace A) (hC : IsCompleteSegalSpace C) (hD : IsCompleteSegalSpace D)
    {e : (W _⦋1⦌) _⦋0⦌} (ha : IsInvertible A ((a.app (op ⦋1⦌)).app (op ⦋0⦌) e))
    (hb : IsInvertible D ((b.app (op ⦋1⦌)).app (op ⦋0⦌) e)) :
    ∃ x : (W _⦋0⦌) _⦋0⦌, SSet.π₀.mk ((W.σ 0).app (op ⦋0⦌) x) = SSet.π₀.mk e := by
  have := hA.1.1 1
  have := hC.1.1 1
  have := hD.1.1 1
  have := kanComplex_invSpace hA.1.1
  have := kanComplex_invSpace hC.1.1
  have := kanComplex_invSpace hD.1.1
  -- the maps between the spaces of invertible arrows
  let f' : (invSpace A : SSet.{u}) ⟶ (invSpace C : SSet.{u}) :=
    SSet.Subcomplex.lift ((invSpace A).ι ≫ f.app (op ⦋1⦌))
      (range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map f)
  let g' : (invSpace D : SSet.{u}) ⟶ (invSpace C : SSet.{u}) :=
    SSet.Subcomplex.lift ((invSpace D).ι ≫ g.app (op ⦋1⦌))
      (range_le_invSpace _ fun t => (isInvertible_of_mem_invSpace t.2).map g)
  have hf' : f' ≫ (invSpace C).ι = (invSpace A).ι ≫ f.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hg' : g' ≫ (invSpace C).ι = (invSpace D).ι ≫ g.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hf : f.app (op ⦋0⦌) ≫ toInvSpace C = toInvSpace A ≫ f' := by
    rw [← cancel_mono (invSpace C).ι, Category.assoc, Category.assoc, toInvSpace_ι, hf',
      toInvSpace_ι_assoc]
    exact (f.naturality (SimplexCategory.σ 0).op).symm
  have hg : g.app (op ⦋0⦌) ≫ toInvSpace C = toInvSpace D ≫ g' := by
    rw [← cancel_mono (invSpace C).ι, Category.assoc, Category.assoc, toInvSpace_ι, hg',
      toInvSpace_ι_assoc]
    exact (g.naturality (SimplexCategory.σ 0).op).symm
  have h₀ : IsHomotopyPullback (a.app (op ⦋0⦌) ≫ toInvSpace A) (b.app (op ⦋0⦌) ≫ toInvSpace D)
      f' g' :=
    (isHomotopyPullback_iff_of_isWeakEquivalence (isWeakEquivalence_id _) hA.2 hD.2 hC.2
      (Category.id_comp _).symm (Category.id_comp _).symm hf hg (h _).w (by
        rw [Category.assoc, Category.assoc, ← hf, ← hg, reassoc_of% (h (op ⦋0⦌)).w])).1 (h _)
  -- the point over the two invertible arrows
  let p : Δ[0] ⟶ (invSpace A : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.const e ≫ a.app (op ⦋1⦌)) (range_le_invSpace _ fun t => by
      rwa [SSet.const_comp, const_app_vertex])
  let q : Δ[0] ⟶ (invSpace D : SSet.{u}) :=
    SSet.Subcomplex.lift (SSet.const e ≫ b.app (op ⦋1⦌)) (range_le_invSpace _ fun t => by
      rwa [SSet.const_comp, const_app_vertex])
  have hp : p ≫ (invSpace A).ι = SSet.const e ≫ a.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hq : q ≫ (invSpace D).ι = SSet.const e ≫ b.app (op ⦋1⦌) := SSet.Subcomplex.lift_ι _ _
  have hpq : p ≫ f' = q ≫ g' := by
    rw [← cancel_mono (invSpace C).ι, Category.assoc, Category.assoc, hf', hg', reassoc_of% hp,
      reassoc_of% hq, (h (op ⦋1⦌)).w]
  obtain ⟨c, hc⟩ := h₀.isWeakEquivalence_lift.bijective_mapπ₀.2
    (SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift hpq)))
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective c
  refine ⟨x, (h _).isWeakEquivalence_lift.bijective_mapπ₀.1 ?_⟩
  let m := hoPullback.map (invSpace A).ι (invSpace D).ι (invSpace C).ι hf' hg'
  have e₁ : W.σ 0 ≫ hoPullback.lift (h (op ⦋1⦌)).w = hoPullback.lift h₀.w ≫ m := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    refine hoPullback.lift_congr _ ?_ ?_
    · rw [Category.assoc, toInvSpace_ι]
      exact a.naturality (SimplexCategory.σ 0).op
    · rw [Category.assoc, toInvSpace_ι]
      exact b.naturality (SimplexCategory.σ 0).op
  have e₂ : hoPullback.lift hpq ≫ m = SSet.const e ≫ hoPullback.lift (h (op ⦋1⦌)).w := by
    rw [hoPullback.lift_map, hoPullback.comp_lift]
    exact hoPullback.lift_congr _ hp hq
  have e₃ := congrArg (SSet.mapπ₀ m) hc
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk, ← SSet.yonedaEquiv_comp, e₂, SSet.const_comp,
    SSet.yonedaEquiv_const, ← NatTrans.comp_app_apply, ← e₁] at e₃
  exact e₃

end HigherCat
