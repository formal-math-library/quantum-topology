import Canon.Lemmas.InfinityCat.CoCartesianSlice
import Canon.Lemmas.InfinityCat.RelativelyInitial

/-!
# CoCartesian edges give objects of a slice that are initial over a nerve

Let `p : C ⟶ nerve D` be a map from a quasicategory and `a` a vertex of `C`.  If the image of
the slice under `a` is seen by a map `q` to the nerve of a category `E` with a faithful functor
to `D`, then every object of the slice with `p`-coCartesian edge out of `a` is initial over `q`
(compare Lurie, *Higher topos theory*, Proposition 2.4.4.3).

## Main results

* `InfinityCat.altSlice.isInitialOver_of_isCoCartesianEdge`.
-/

universe v w

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat.altSlice

variable {D E : Type w} [Category.{v} D] [Category.{v} E] {C : SSet.{max w v}} [Quasicategory C]
  {p : C ⟶ nerve D} {a : C _⦋0⦌}

/-- An object of the slice under `a` whose edge out of `a` is coCartesian is initial over the
map to the nerve of a category that sees the image of the slice. -/
theorem isInitialOver_of_isCoCartesianEdge
    (q : altSlice (SSet.const a : Δ[0] ⟶ C) ⟶ nerve E) {X : D} (U : E ⥤ D) [U.Faithful]
    (α : (Functor.const E).obj X ⟶ U)
    (hq : (q ▷ Δ[1]) ≫ nerveHomotopy α = pointCylinder a ≫ p)
    {s : (altSlice (SSet.const a : Δ[0] ⟶ C)) _⦋0⦌}
    (hs : IsCoCartesianEdge p (homotopyEdge (pointCylinder a) s).edge) :
    IsInitialOver q s := by
  intro n f u hfu h0
  let A : (Δ[n + 1] : SSet.{max w v}).Subcomplex := ∂Δ[n + 1]
  have : InnerFibration p := innerFibration_of_quasicategory_nerve p
  have hA : ∀ b, b ∈ A.obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial
  let g : Δ[1] ⊗ (A : SSet.{max w v}) ⟶ C := (β_ _ _).hom ≫ (f ▷ Δ[1]) ≫ pointCylinder a
  let v' : Δ[1] ⊗ Δ[n + 1] ⟶ nerve D := (β_ _ _).hom ≫ (u ▷ Δ[1]) ≫ nerveHomotopy α
  have hswap : ∀ Z : SSet.{max w v},
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (𝟙 Z) ≫ (β_ Δ[1] Z).hom = ι₀ := fun Z => rfl
  let X₀ : (nerve D) _⦋0⦌ := nerveEquiv.symm X
  have hα₀ : ι₀ ≫ nerveHomotopy α = SSet.const X₀ :=
    (ι₀_nerveHomotopy α).trans (nerveMap_const X)
  have hpa : p.app _ a = X₀ := by
    have h : ι₀ ≫ (q ▷ Δ[1]) ≫ nerveHomotopy α = q ≫ SSet.const X₀ := by
      rw [ι₀_comp_assoc, hα₀]
    rw [hq, ← Category.assoc ι₀, ι₀_pointCylinder, const_comp, comp_const] at h
    have h' := congrArg (fun φ : _ ⟶ nerve D => φ.app _ s) h
    rwa [const_app_zero, const_app_zero] at h'
  obtain ⟨l, hlA, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := p) A hA g (SSet.const a) v'
    (by rw [comp_const, ← Category.assoc, hswap, ι₀_comp_assoc, ι₀_pointCylinder, comp_const])
    (by
      have h₁ : (f ▷ Δ[1]) ≫ pointCylinder a ≫ p =
          (A.ι ▷ Δ[1]) ≫ (u ▷ Δ[1]) ≫ nerveHomotopy α := by
        rw [← hq, ← comp_whiskerRight_assoc, hfu, comp_whiskerRight_assoc]
      simp only [g, v', Category.assoc, h₁, BraidedCategory.braiding_naturality_right_assoc])
    (by rw [const_comp, hpa, ← Category.assoc, hswap, ι₀_comp_assoc, hα₀, comp_const])
    (fun m b hb hbA => by
      -- a simplex outside the boundary starts at the vertex `0`
      have h₀ : (Δ[n + 1] : SSet.{max w v}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
          (boundaryVertex.{max w v} n 0).1 := by
        have hsur : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hbA h
        obtain ⟨i, hi⟩ := hsur 0
        refine stdSimplex.ext _ _ fun j => le_antisymm ?_ (Fin.zero_le _)
        exact ((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le
      rw [show (⟨_, hA _⟩ : (A : SSet.{max w v}) _⦋0⦌) = boundaryVertex n 0 from Subtype.ext h₀]
      have e : CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n 0)) ≫ g =
          CartesianMonoidalCategory.lift (SSet.const s) (𝟙 Δ[1]) ≫ pointCylinder a := by
        simp only [g, ← Category.assoc]
        congr 1
        ext d t
        · exact (NatTrans.naturality_apply f _ (boundaryVertex n 0)).trans
            (congrArg _ h0)
        · rfl
      refine Eq.mp (congrArg (IsCoCartesianEdge p) ?_) hs
      exact (component_eq_app_σ (pointCylinder a) _).symm.trans
        (congrArg SSet.yonedaEquiv e.symm))
  obtain ⟨F, hF⟩ := exists_map_of_cylinder a ((β_ Δ[n + 1] Δ[1]).hom ≫ l) (by
    rw [← Category.assoc]
    exact hl₀)
  have hFA : A.ι ≫ F = f := pointCylinder_hom_ext a (by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hF, ← Category.assoc,
      BraidedCategory.braiding_naturality_left, Category.assoc, hlA]
    simp [g])
  refine ⟨F, hFA, ?_⟩
  have key : ((F ≫ q) ▷ Δ[1]) ≫ nerveHomotopy α = (u ▷ Δ[1]) ≫ nerveHomotopy α := by
    rw [MonoidalCategory.comp_whiskerRight, Category.assoc, hq, ← Category.assoc _ (pointCylinder a),
      hF, Category.assoc, hlp]
    simp [v']
  have hU : (F ≫ q) ≫ nerveMap U = u ≫ nerveMap U := by
    have := congrArg (ι₁ ≫ ·) key
    simpa [ι₁_comp_assoc] using this
  -- the vertices agree, so faithfulness gives the morphisms
  have hv : A.ι ≫ F ≫ q = A.ι ≫ u := by rw [← Category.assoc, hFA, hfu]
  refine SSet.hom_ext fun d => ConcreteCategory.hom_ext _ _ fun x => ?_
  have hobj : ∀ i : Fin (d.unop.len + 1),
      ((F ≫ q).app d x : ComposableArrows E d.unop.len).obj i =
        (u.app d x : ComposableArrows E d.unop.len).obj i := fun i => by
    let y := (Δ[n + 1] : SSet.{max w v}).map (SimplexCategory.const ⦋0⦌ d.unop i).op x
    have e : (F ≫ q).app _ y = u.app _ y :=
      congrArg (fun φ : (A : SSet.{max w v}) ⟶ nerve E => φ.app _ ⟨y, hA y⟩) hv
    rw [NatTrans.naturality_apply, NatTrans.naturality_apply] at e
    exact congrArg (fun z : ComposableArrows E 0 => z.obj 0) e
  refine CategoryTheory.Functor.ext hobj fun i j h => U.map_injective ?_
  have e := Functor.congr_hom
    (congrArg (fun φ : Δ[n + 1] ⟶ nerve D => φ.app d x) hU) h
  rw [U.map_comp, U.map_comp, eqToHom_map, eqToHom_map]
  exact e

end InfinityCat.altSlice
