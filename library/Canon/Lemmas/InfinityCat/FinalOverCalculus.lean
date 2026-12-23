import Canon.Lemmas.InfinityCat.HomInitialStronglyInitial
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.StronglyFinal

/-!
# Composition and cancellation for relatively final vertices

For maps `π : Z ⟶ Y` and `ρ : Y ⟶ S`, a vertex final over `π` with image final over `ρ` is final
over the composite, and conversely it is final over `π` if it is final over the composite and its
image over `ρ` (dual to Lurie, *Higher topos theory*, Proposition 4.3.1.5).

## Main results

* `InfinityCat.isFinalOver_of_hasLiftingProperty`: everything is final over a trivial fibration.
* `InfinityCat.IsFinalOver.comp`, `InfinityCat.IsFinalOver.of_comp`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {Z Y S : SSet.{u}} {π : Z ⟶ Y} {ρ : Y ⟶ S} {z : Z _⦋0⦌}

/-- Every vertex is final over a map that lifts against all boundary inclusions. -/
theorem isFinalOver_of_hasLiftingProperty
    (hπ : ∀ n : ℕ, HasLiftingProperty (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).ι π)
    (z : Z _⦋0⦌) : IsFinalOver π z := by
  intro n σ τ h _
  have := hπ (n + 1)
  have sq : CommSq σ (∂Δ[n + 1] : (Δ[n + 1] : SSet.{u}).Subcomplex).ι π τ := ⟨h⟩
  exact ⟨sq.lift, sq.fac_left, sq.fac_right⟩

/-- A vertex final over `π` whose image is final over `ρ` is final over the composite. -/
theorem IsFinalOver.comp (hπ : IsFinalOver π z) (hρ : IsFinalOver ρ (π.app _ z)) :
    IsFinalOver (π ≫ ρ) z := by
  intro n σ τ h hv
  obtain ⟨l, hl, hlρ⟩ := hρ n (σ ≫ π) τ (by rw [Category.assoc, h]) (congrArg (π.app _) hv)
  obtain ⟨L, hL, hLπ⟩ := hπ n σ l hl.symm hv
  exact ⟨L, hL, by rw [← Category.assoc, hLπ, hlρ]⟩

/-- Cancellation: over an inner fibration to a quasicategory, a vertex final over the composite
with a map over which its image is final is final over the fibration. -/
theorem IsFinalOver.of_comp [InnerFibration π] [Quasicategory Y]
    (hπρ : IsFinalOver (π ≫ ρ) z) (hρ : IsFinalOver ρ (π.app _ z)) : IsFinalOver π z := by
  intro n σ τ hστ hσ
  obtain ⟨τ', hτ', hτ'ρ⟩ := hπρ n σ (τ ≫ ρ) (by rw [← Category.assoc, hστ, Category.assoc]) hσ
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  -- in `Y` a homotopy relative to the boundary from the given simplex to the image of the lift
  obtain ⟨f, hf₀, hf₁, hfG⟩ := HomInitial.exists_glue_ends D (snd Δ[1] (D : SSet.{u}) ≫ σ ≫ π)
    τ (τ' ≫ π)
    (by rw [lift_snd_assoc, Category.id_comp, hστ])
    (by rw [lift_snd_assoc, Category.id_comp, ← Category.assoc, ← hτ'])
  let A : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).Subcomplex :=
    (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).unionProd D
  have hA : ∀ b : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inl (by simp [D, boundary_obj_eq_univ]))
  obtain ⟨H, hH, -⟩ := IsFinalOver.exists_extension (π := ρ) A hA f (snd _ _ ≫ τ ≫ ρ)
    (by
      ext d ⟨⟨t, y⟩, hy⟩
      rcases (Subcomplex.mem_unionProd_iff (∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex) D (t, y)).1 hy
        with h | h
      · refine (congrArg (ρ.app d) (hfG d _ h)).trans ?_
        exact congrArg (fun φ : (D : SSet.{u}) ⟶ Y => ρ.app d (φ.app d ⟨y, h⟩)) hστ
      · obtain ⟨i, rfl⟩ := exists_eq_endSimplex_of_mem_boundary h
        obtain rfl | rfl : i = 0 ∨ i = 1 := (by decide : ∀ j : Fin 2, j = 0 ∨ j = 1) i
        · exact congrArg (ρ.app d) (hf₀ d _ rfl)
        · refine (congrArg (ρ.app d) (hf₁ d _ rfl)).trans ?_
          exact congrArg (fun φ : (Δ[n + 1] : SSet.{u}) ⟶ S => φ.app d y) hτ'ρ)
    (fun m b _ hb => by
      obtain ⟨hbD, -⟩ := not_or.1 fun e => hb ((Subcomplex.mem_unionProd_iff _ D b).2 e)
      obtain ⟨i, hi⟩ := not_not.1 hbD (Fin.last _)
      have h1 : stdSimplex.asOrderHom b.2 (Fin.last _) = Fin.last _ :=
        le_antisymm (Fin.le_last _)
          (hi.ge.trans ((stdSimplex.asOrderHom b.2).monotone (Fin.le_last i)))
      have e : ((Δ[n + 1] : SSet.{u}).map
          (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last (m + 1))).op b.2) =
          (boundaryVertex n (Fin.last _)).1 := stdSimplex.ext _ _ fun _ => h1
      convert hρ using 1
      refine (hfG _ _ (by simp [D, boundary_obj_eq_univ])).trans ?_
      rw [← hσ]
      exact congrArg (fun w => π.app _ (σ.app _ w)) (Subtype.ext e))
  have hend : ∀ (i : Fin 2) d (y : (Δ[n + 1] : SSet.{u}).obj d),
      ((endSimplex d i, y) : (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj d) ∈ A.obj d := fun i d y =>
    (Subcomplex.mem_unionProd_iff _ _ _).2 (Or.inr
      ((∂Δ[1] : (Δ[1] : SSet.{u}).Subcomplex).map _ (by simp [boundary_obj_eq_univ])))
  have hA' : ∀ b : (Δ[n + 1] : SSet.{u}) _⦋0⦌, b ∈ D.obj (op ⦋0⦌) := fun b => by
    simp [D, boundary_obj_eq_univ]
  obtain ⟨l, hl, -, hlπ⟩ := exists_lift_homotopy_one (p := π) D hA' (snd _ _ ≫ σ) τ' H
    (by rw [lift_snd_assoc, Category.id_comp]; exact hτ'.symm)
    (by
      ext d ⟨t, y⟩
      exact ((congrArg (fun φ => φ.app d ⟨(t, y.1), (Subcomplex.mem_unionProd_iff _ _ _).2
        (Or.inl y.2)⟩) hH).trans (hfG d _ y.2)).symm)
    (by
      ext d y
      exact ((congrArg (fun φ => φ.app d ⟨(endSimplex d 1, y), hend 1 d y⟩) hH).trans
        (hf₁ d _ rfl)).symm)
    (fun m b _ _ => by
      let w : (D : SSet.{u}) _⦋0⦌ :=
        ⟨(Δ[n + 1] : SSet.{u}).map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op b, hA' _⟩
      refine ⟨(Edge.InvStruct.invStructId (σ.app _ w)).ofEq ?_⟩
      rw [Edge.id_edge, Edge.mk'_edge, lift_snd_assoc]
      refine Eq.trans ?_ (congrArg SSet.yonedaEquiv (const_comp _ _)).symm
      exact (const_app_edge (σ.app _ w)
        (SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{u})))).symm)
  refine ⟨lift (const (stdSimplex.obj₀Equiv.symm 0)) (𝟙 _) ≫ l, ?_, ?_⟩
  · ext d y
    exact congrArg (fun φ => φ.app d (endSimplex d 0, y)) hl
  · ext d y
    refine (congrArg (fun φ => φ.app d (endSimplex d 0, y)) hlπ).trans ?_
    exact (congrArg (fun φ => φ.app d ⟨(endSimplex d 0, y), hend 0 d y⟩) hH).trans
      (hf₀ d _ rfl)

end InfinityCat
