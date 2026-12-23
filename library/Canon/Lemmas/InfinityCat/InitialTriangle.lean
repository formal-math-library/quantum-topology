import Canon.Lemmas.InfinityCat.ConstantDiagramInitial
import Canon.Lemmas.InfinityCat.StronglyInitialExtension

/-!
# Triangles from an initial object with a constant last edge

A triangle `a ⟶ b ⟶ b` with `a` strongly initial and the edge `b ⟶ b` constant is initial over
evaluation at its middle vertex: the edge opposite to `a` is determined by its first value, and
whatever begins at `a` extends.

## Main results

* `InfinityCat.isInitialOver_evalAt_middle`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {E : SSet.{u}}

/-- **A triangle from a strongly initial vertex whose opposite edge is constant is initial over
its middle vertex.** -/
theorem isInitialOver_evalAt_middle [Quasicategory E] {z : ((ihom Δ[2]).obj E) _⦋0⦌} (b : E _⦋0⦌)
    (hz₀ : IsStronglyInitial
      (((homVertexEquiv Δ[2] E).symm z).app _ (stdSimplex.obj₀Equiv.symm 0)))
    (hz : stdSimplex.δ 0 ≫ (homVertexEquiv Δ[2] E).symm z = const b) :
    IsInitialOver (SSet.evalAt E (stdSimplex.obj₀Equiv.symm (1 : Fin 3))) z := by
  intro n σ τ hστ hσ
  rw [comp_evalAt] at hστ
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let σ' : (D : SSet.{u}) ⟶ (ihom Δ[1]).obj E :=
    MonoidalClosed.curry ((stdSimplex.δ 0 ▷ (D : SSet.{u})) ≫ MonoidalClosed.uncurry σ)
  -- the edge opposite to the first vertex
  have hz' : (homVertexEquiv Δ[1] E).symm (σ'.app _ (boundaryVertex n 0)) = const b := by
    rw [homVertexEquiv_symm_app_eq_lift_comp_uncurry, MonoidalClosed.uncurry_curry,
      lift_whiskerRight_assoc, Category.id_comp, ← hz, ← hσ,
      homVertexEquiv_symm_app_eq_lift_comp_uncurry, ← Category.assoc, comp_lift, comp_const,
      Category.comp_id]
  obtain ⟨l, hlD, hl₀⟩ := isInitialOver_evalAt_zero 1 b hz' n σ' τ (by
    rw [comp_evalAt, MonoidalClosed.uncurry_curry, lift_whiskerRight_assoc, ← hστ, const_comp]
    congr 3) rfl
  let B : SSet.{u} := Δ[2] ⊗ Δ[n + 1]
  let rim : B.Subcomplex := D.preimage (snd _ _)
  let last : B.Subcomplex :=
    { obj := fun _ => {x | ∀ i, stdSimplex.asOrderHom x.1 i ≠ 0}
      map := fun φ _ hx i => hx (φ.unop.toOrderHom i) }
  obtain ⟨f, hflast, hfrim⟩ := exists_glue last rim (last ⊔ rim) le_rfl
    (last.ι ≫ (stdSimplex.σ 0 ▷ _) ≫ MonoidalClosed.uncurry l)
    (lift (rim.ι ≫ fst _ _) (Subcomplex.lift (rim.ι ≫ snd _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)) ≫ MonoidalClosed.uncurry σ)
    (fun d x h₀ h₁ => by
      have e := congrArg (fun φ : (D : SSet.{u}) ⟶ (ihom Δ[1]).obj E =>
        (MonoidalClosed.uncurry φ).app d
        ((stdSimplex.σ 0).app d x.1, (⟨x.2, h₁⟩ : (D : SSet.{u}).obj d))) hlD
      rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry] at e
      refine e.trans (congrArg (fun t => (MonoidalClosed.uncurry σ).app d (t, ⟨x.2, h₁⟩)) ?_)
      refine SSet.stdSimplex.ext _ _ fun i => ?_
      have key : ∀ j : Fin 3, j ≠ 0 → (0 : Fin 3).succAbove ((0 : Fin 2).predAbove j) = j := by
        decide
      exact key _ (h₀ i))
  let A : B.Subcomplex := last ⊔ rim
  have hA : ∀ x : B _⦋0⦌, x ∈ A.obj (op ⦋0⦌) := fun x =>
    Or.inr (by simp [rim, D, boundary_obj_eq_univ])
  obtain ⟨F, hF⟩ := hz₀.exists_extension A hA f fun m x _ hx => by
    have h₀ : ∃ i, stdSimplex.asOrderHom x.1 i = 0 := by
      by_contra h
      exact hx (Or.inl fun i hi => h ⟨i, hi⟩)
    have hs : Function.Surjective (stdSimplex.asOrderHom x.2) := by
      by_contra h
      exact hx (Or.inr h)
    obtain ⟨i, hi⟩ := h₀
    obtain ⟨j, hj⟩ := hs 0
    have e₂ : ((B.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op x).2 : (Δ[n + 1] : SSet.{u}) _⦋0⦌) =
        (boundaryVertex.{u} n 0).1 :=
      SSet.stdSimplex.ext _ _ fun _ => le_antisymm
        (((stdSimplex.asOrderHom x.2).monotone (Fin.zero_le j)).trans hj.le) (Fin.zero_le _)
    refine (hfrim _ _ _ (by
      change (B.map _ x).2 ∈ D.obj (op ⦋0⦌)
      rw [e₂]
      exact (boundaryVertex.{u} n 0).2)).trans ?_
    rw [← hσ, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
    refine congrArg ((MonoidalClosed.uncurry σ).app _) (Prod.ext ?_ (Subtype.ext ?_))
    · exact SSet.stdSimplex.ext _ _ fun _ => le_antisymm
        (((stdSimplex.asOrderHom x.1).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)
    · exact e₂
  refine ⟨MonoidalClosed.curry F, MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨x, y⟩
    let t : B.obj d := (x, y.1)
    exact (congrArg (fun φ => φ.app d (⟨t, Or.inr y.2⟩ : (A : SSet.{u}).obj d)) hF).trans
      (hfrim d t _ y.2)
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry, ← hl₀, comp_evalAt]
    ext d y
    let t : B.obj d :=
      ((const (stdSimplex.obj₀Equiv.symm 1) : Δ[n + 1] ⟶ Δ[2]).app d y, y)
    have ht : t ∈ last.obj d := fun i => show (1 : Fin 3) ≠ 0 by decide
    refine ((congrArg (fun φ => φ.app d (⟨t, Or.inl ht⟩ : (A : SSet.{u}).obj d)) hF).trans
      (hflast d t _ ht)).trans ?_
    exact congrArg (fun s => (MonoidalClosed.uncurry l).app d (s, y))
      (SSet.stdSimplex.ext _ _ fun i => rfl)

end InfinityCat
