import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RightAdjointColimit
import Canon.Lemmas.InfinityCat.UnderObjectsCorrespondence

/-!
# Colimits of objects that are initial over a base

An object under a vertex `a` given by a coCartesian edge out of `a` is initial over the objects
under the image of `a`.  A cocone whose values and vertex are initial over a base is a colimit
cocone when its image is one (Lurie, *Higher topos theory*, Proposition 4.3.1.5).

## Main results

* `InfinityCat.underObjects.isInitialOver_postcompTo_of_isCoCartesianEdge`.
* `InfinityCat.IsColimitCocone.of_isInitialOver`: reflection of colimit cocones.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

noncomputable section

namespace InfinityCat

variable {C D E K : SSet.{u}}

/-- **A cocone of objects initial over a base is a colimit cocone when its image is one.** -/
theorem IsColimitCocone.of_isInitialOver (q : E ⟶ D) {h : K ⊗ Δ[1] ⟶ E} {x : E _⦋0⦌}
    (hx : ι₁ ≫ h = SSet.const x) (hh : IsColimitCocone (h ≫ q) (q.app _ x))
    (hK : ∀ k, IsInitialOver q ((ι₀ ≫ h).app _ k)) (hi : IsInitialOver q x) :
    IsColimitCocone h x := by
  let p : K ⟶ E := ι₀ ≫ h
  refine (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := p) h x rfl hx).2
    fun n σ hσ => ?_
  obtain ⟨G, v, hG₀, hG₁, rfl⟩ := altSlice.exists_lift_eq σ
  let i0 : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ := boundaryVertex n 0
  have hG00 : ((K ◁ SSet.yonedaEquiv.symm i0) ▷ Δ[1]) ≫ G = (fst K Δ[0] ▷ Δ[1]) ≫ h :=
    congrArg (fun t : (altSlice p) _⦋0⦌ => t.1.1) hσ
  have hv : SSet.yonedaEquiv.symm i0 ≫ v = SSet.const x :=
    congrArg (fun t : (altSlice p) _⦋0⦌ => t.1.2) hσ
  have hv0 : v.app _ i0 = x := by
    rw [← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv.eq_symm_apply, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply] at hv
    exact hv
  obtain ⟨hx', -⟩ := id hh
  obtain ⟨τ, hτ⟩ := (isColimitCocone_iff_isStronglyInitial_coconeVertexOf (p := p ≫ q) (h ≫ q)
    (q.app _ x) (Category.assoc _ _ _).symm hx').1 hh n
    (altSlice.lift (G ≫ q) (v ≫ q) (by rw [← Category.assoc, hG₀, Category.assoc])
      (by rw [← Category.assoc, hG₁, Category.assoc])) (by
      refine altSlice.obj_ext ?_ ?_
      · change ((K ◁ SSet.yonedaEquiv.symm i0) ▷ Δ[1]) ≫ G ≫ q =
          (fst K Δ[0] ▷ Δ[1]) ≫ h ≫ q
        rw [← Category.assoc, hG00, Category.assoc]
      · change SSet.yonedaEquiv.symm i0 ≫ v ≫ q = SSet.const (q.app _ x)
        rw [← Category.assoc, hv, const_comp])
  obtain ⟨U, w, hU₀, hU₁, rfl⟩ := altSlice.exists_lift_eq τ
  rw [altSlice.comp_lift] at hτ
  obtain ⟨hUG, hwv⟩ := altSlice.eq_of_lift_eq hτ
  obtain ⟨wE, hwE, hwEq⟩ := IsInitialOver.exists_extension (π := q) ∂Δ[n + 1]
    (fun d => by simp [boundary_obj_eq_univ]) v w hwv.symm fun k s _ hsA => by
      have hfirst : s 0 = 0 := by
        have hsurj : Function.Surjective (stdSimplex.asOrderHom s) := by
          by_contra h
          exact hsA h
        obtain ⟨j, hj⟩ := hsurj 0
        exact le_antisymm
          (((stdSimplex.asOrderHom s).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
      refine Eq.mpr (congrArg (IsInitialOver q) ?_) hi
      refine Eq.trans ?_ hv0
      exact congrArg (v.app _) (Subtype.ext (SSet.stdSimplex.ext _ _ fun _ => hfirst))
  let S : (K ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).preimage (snd K _)
  let r : (S : SSet.{u}) ⟶ K ⊗ (∂Δ[n + 1] : SSet.{u}) :=
    lift (S.ι ≫ fst _ _) (Subcomplex.lift (S.ι ≫ snd _ _) (by
      rintro k _ ⟨y, rfl⟩
      exact y.2))
  have hr : r ≫ (K ◁ ∂Δ[n + 1].ι) = S.ι := rfl
  obtain ⟨UE, hUES, hUE₀, hUE₁, hUEq⟩ := IsInitialOver.exists_cylinder_lift (π := q) S
    ((r ▷ Δ[1]) ≫ G) (g₀ := fst _ _ ≫ p) (g₁ := snd _ _ ≫ wE)
    (by rw [ι₀_comp_assoc, hG₀]; rfl) (by rw [ι₁_comp_assoc, hG₁, ← hwE]; rfl) U
    (by rw [Category.assoc, ← hUG, ← comp_whiskerRight_assoc, hr])
    (by rw [hU₀, Category.assoc])
    (by rw [hU₁, Category.assoc, hwEq])
    fun k c _ => hK _
  refine ⟨altSlice.lift UE wE hUE₀ hUE₁, ?_⟩
  rw [altSlice.comp_lift]
  congr 1
  ext k ⟨⟨c, d⟩, t⟩
  exact congrArg (fun φ => φ.app k (⟨(c, d.1), d.2⟩, t)) hUES

/-- **An object under a vertex given by a coCartesian edge is initial over the objects under the
image of the vertex.** -/
theorem underObjects.isInitialOver_postcompTo_of_isCoCartesianEdge [Quasicategory C] {π : C ⟶ D}
    [InnerFibration π] {a : C _⦋0⦌} {c : D _⦋0⦌} (hc : π.app _ a = c)
    {w : (underObjects (𝟙 C) a) _⦋0⦌}
    (hw : IsCoCartesianEdge π (homotopyEdge (homotopy (𝟙 (underObjects (𝟙 C) a))) w).edge) :
    IsInitialOver (postcompTo π hc) w := by
  intro n σ τ hστ hσ
  let A : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  have hA : ∀ b, b ∈ A.obj (op ⦋0⦌) := fun b => by
    rw [boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]; trivial
  let g : Δ[1] ⊗ (A : SSet.{u}) ⟶ C := (β_ _ _).hom ≫ homotopy σ
  let v : Δ[1] ⊗ Δ[n + 1] ⟶ D := (β_ _ _).hom ≫ homotopy τ
  have hswap : ∀ Z : SSet.{u},
      CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 2)))
        (𝟙 Z) ≫ (β_ Δ[1] Z).hom = ι₀ := fun Z => rfl
  obtain ⟨l, hlA, hl₀, hlp⟩ := exists_lift_homotopy_zero (p := π) A hA g (SSet.const a) v
    (by rw [comp_const, ← Category.assoc, hswap, (homotopy_ends σ).1])
    (by
      have h₁ : homotopy σ ≫ π = (A.ι ▷ Δ[1]) ≫ homotopy τ := by
        rw [← homotopy_comp_postcompTo hc, hστ, homotopy_comp]
      simp only [g, v, Category.assoc, h₁, BraidedCategory.braiding_naturality_right_assoc])
    (by rw [const_comp, hc, ← Category.assoc, hswap, (homotopy_ends τ).1])
    (fun m b hb hbA => by
      have h₀ : (Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op b =
          (boundaryVertex.{u} n 0).1 := by
        have hsur : Function.Surjective (stdSimplex.asOrderHom b) := by
          by_contra h
          exact hbA h
        obtain ⟨i, hi⟩ := hsur 0
        refine SSet.stdSimplex.ext _ _ fun j => le_antisymm ?_ (Fin.zero_le _)
        exact ((stdSimplex.asOrderHom b).monotone (Fin.zero_le i)).trans hi.le
      rw [show (⟨_, hA _⟩ : (A : SSet.{u}) _⦋0⦌) = boundaryVertex n 0 from Subtype.ext h₀]
      have e : CartesianMonoidalCategory.lift (𝟙 Δ[1]) (SSet.const (boundaryVertex n 0)) ≫ g =
          CartesianMonoidalCategory.lift (SSet.const w) (𝟙 Δ[1]) ≫
            homotopy (𝟙 (underObjects (𝟙 C) a)) := by
        simp only [g]
        rw [show homotopy σ = (σ ▷ Δ[1]) ≫ homotopy (𝟙 _) by rw [← homotopy_comp, Category.comp_id],
          ← Category.assoc, ← Category.assoc]
        congr 1
        refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
        · refine (?_ : SSet.const (boundaryVertex n 0) ≫ σ = SSet.const w)
          rw [const_comp, hσ]
        · rfl
      refine Eq.mp (congrArg (IsCoCartesianEdge π) ?_) hw
      exact (component_eq_app_σ (homotopy (𝟙 (underObjects (𝟙 C) a))) _).symm.trans
        (congrArg SSet.yonedaEquiv e.symm))
  let H : Δ[n + 1] ⊗ Δ[1] ⟶ C := (β_ _ _).hom ≫ l
  have hH₀ : ι₀ ≫ H = SSet.const a := by
    rw [← hl₀, ← Category.assoc]
    exact congrArg (· ≫ l) (CartesianMonoidalCategory.lift_braiding_hom _ _)
  have hHA : (A.ι ▷ Δ[1]) ≫ H = homotopy σ := by
    simp [H, g, hlA]
  have hHπ : H ≫ π = homotopy τ := by
    simp [H, v, hlp]
  have hl : A.ι ≫ mk (ι₁ ≫ H) H hH₀ (Category.comp_id _).symm = σ := by
    refine hom_ext ?_ ?_
    · rw [Category.assoc, mk_base, ← ι₁_comp_assoc, hHA, (homotopy_ends σ).2, Category.comp_id]
    · rw [homotopy_comp, homotopy_mk, hHA]
  refine ⟨mk (ι₁ ≫ H) H hH₀ (Category.comp_id _).symm, hl, hom_ext ?_ ?_⟩
  · rw [comp_postcompTo_base, mk_base, Category.assoc, hHπ, (homotopy_ends τ).2, Category.comp_id]
  · rw [homotopy_comp_postcompTo, homotopy_mk, hHπ]

end InfinityCat

end
