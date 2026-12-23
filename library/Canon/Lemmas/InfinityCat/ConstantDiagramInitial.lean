import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.FunctorColimit
import Canon.Lemmas.InfinityCat.PrismLifting
import Canon.Lemmas.InfinityCat.RelativelyInitial
import Canon.Lemmas.InfinityCat.SubcomplexGlue
import Canon.Lemmas.SSet.HomotopyEdge

/-!
# Constant diagrams are initial over their first value

A constant diagram on a simplex in a quasicategory is initial over evaluation at the first vertex:
the contraction of the simplex to this vertex moves any family of diagrams to the families of
their first values along edges that are degenerate at the constant one.

## Main results

* `InfinityCat.isInitialOver_evalAt_zero`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {E : SSet.{u}}

/-- **Constant diagrams are initial over their first value.** -/
theorem isInitialOver_evalAt_zero [Quasicategory E] (m : ℕ) {z : ((ihom Δ[m]).obj E) _⦋0⦌}
    (a : E _⦋0⦌) (hz : (homVertexEquiv Δ[m] E).symm z = const a) :
    IsInitialOver (SSet.evalAt E (stdSimplex.obj₀Equiv.symm (0 : Fin (m + 1)))) z := by
  intro n σ τ hστ hσ
  let B : SSet.{u} := Δ[m] ⊗ Δ[n + 1]
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let first : B.Subcomplex :=
    { obj := fun _ => {x | ∀ l, stdSimplex.asOrderHom x.1 l = 0}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  let rim : B.Subcomplex := D.preimage (snd _ _)
  rw [comp_evalAt] at hστ
  obtain ⟨f, hf₀, hf₁⟩ := exists_glue first rim (first ⊔ rim) le_rfl (first.ι ≫ snd _ _ ≫ τ)
    (lift (rim.ι ≫ fst _ _) (Subcomplex.lift (rim.ι ≫ snd _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)) ≫ MonoidalClosed.uncurry σ)
    (fun d x h₀ h₁ => by
      refine Eq.trans (congrArg (fun φ => φ.app d ⟨x.2, h₁⟩) hστ).symm ?_
      exact congrArg (fun t => (MonoidalClosed.uncurry σ).app d (t, ⟨x.2, h₁⟩))
        (SSet.stdSimplex.ext _ _ fun l => (h₀ l).symm))
  let A : B.Subcomplex := first ⊔ rim
  let κ : Δ[1] ⊗ Δ[m] ⟶ (Δ[m] : SSet.{u}) :=
    mapOfPair ⟨fun x => if x.1 = 0 then 0 else x.2, fun x y h => by
      dsimp only
      split_ifs with hx hy hy
      · exact le_rfl
      · exact Fin.zero_le _
      · exact absurd (le_antisymm (h.1.trans hy.le) (Fin.zero_le _)) hx
      · exact h.2⟩
  let c : Δ[1] ⊗ (A : SSet.{u}) ⟶ (A : SSet.{u}) := Subcomplex.lift
    (Δ[1] ◁ A.ι ≫ lift (lift (fst _ _) (snd _ _ ≫ fst _ _) ≫ κ) (snd _ _ ≫ snd _ _)) (by
    rintro d _ ⟨⟨t, x, hx⟩, rfl⟩
    rcases hx with h | h
    · refine Or.inl fun l => ?_
      change (if stdSimplex.asOrderHom t l = 0 then 0 else stdSimplex.asOrderHom x.1 l) = 0
      rw [show stdSimplex.asOrderHom x.1 l = 0 from h l, ite_self]
    · exact Or.inr h)
  have hA : ∀ b : B _⦋0⦌, b ∈ A.obj (op ⦋0⦌) := fun b =>
    Or.inr (by simp [rim, D, boundary_obj_eq_univ])
  have := CatTransfer.innerFibration_from E
  have hq : Quasicategory (Δ[0] : SSet.{u}) :=
    ⟨fun _ _ _ _ _ => ⟨stdSimplex.isTerminalObj₀.from _, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩
  obtain ⟨l, hl, -, -⟩ := exists_lift_homotopy_zero (p := stdSimplex.isTerminalObj₀.from E) A hA
    (c ≫ f) (snd _ _ ≫ τ) (stdSimplex.isTerminalObj₀.from _)
    (by
      ext d ⟨x, hx⟩
      refine (hf₀ d _ (c.app d (_, ⟨x, hx⟩)).2 fun j => ?_).trans rfl
      change (if (0 : Fin 2) = 0 then (0 : Fin (m + 1)) else stdSimplex.asOrderHom x.1 j) = 0
      exact if_pos rfl)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    (fun j b _ hb => by
      have hs : Function.Surjective (stdSimplex.asOrderHom b.2) := by
        by_contra h
        exact hb (Or.inr h)
      obtain ⟨i, hi⟩ := hs 0
      refine (congrArg (fun φ => IsCoCartesianEdge _ (SSet.yonedaEquiv φ))
        (show _ = const a from ?_)).mpr ?_
      · ext d t
        let y := c.app d (t, (const (Y := (A : SSet.{u}))
          ⟨B.map (SimplexCategory.const ⦋0⦌ ⦋j + 1⦌ 0).op b, hA _⟩ : Δ[1] ⟶ _).app d t)
        have h₁ : y.1 ∈ rim.obj d := fun hsurj => by
          obtain ⟨l, hl⟩ := hsurj 1
          exact Fin.zero_ne_one ((le_antisymm
            (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le)
            (Fin.zero_le _)).symm.trans hl)
        refine (hf₁ d y.1 y.2 h₁).trans ?_
        refine Eq.trans ?_ (congrArg (fun φ => φ.app d y.1.1) hz)
        rw [← hσ, homVertexEquiv_symm_app_eq_lift_comp_uncurry]
        refine congrArg ((MonoidalClosed.uncurry σ).app d) (Prod.ext rfl (Subtype.ext ?_))
        exact SSet.stdSimplex.ext _ _ fun l => le_antisymm
          (((stdSimplex.asOrderHom b.2).monotone (Fin.zero_le i)).trans hi.le) (Fin.zero_le _)
      · rw [SSet.yonedaEquiv_const_one]
        exact isCoCartesianEdge_σ inferInstance _)
  let L : B ⟶ E := lift (const (stdSimplex.obj₀Equiv.symm 1)) (𝟙 B) ≫ l
  have hL : ∀ {d} (x : B.obj d) (hx : x ∈ A.obj d),
      L.app d x = f.app d ⟨x, hx⟩ := fun {d} x hx => by
    let t : (Δ[1] : SSet.{u}).obj d :=
      (const (stdSimplex.obj₀Equiv.symm 1) : B ⟶ Δ[1]).app d x
    refine (congrArg (fun φ => φ.app d (t, ⟨x, hx⟩)) hl).trans ?_
    refine congrArg (f.app d) (Subtype.ext (Prod.ext ?_ rfl))
    refine SSet.stdSimplex.ext _ _ fun l => ?_
    change (if (1 : Fin 2) = 0 then (0 : Fin (m + 1)) else stdSimplex.asOrderHom x.1 l) = _
    exact if_neg Fin.zero_ne_one.symm
  refine ⟨MonoidalClosed.curry L, MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨x, y⟩
    let b : B.obj d := (x, y.1)
    have h₁ : b ∈ rim.obj d := y.2
    exact (hL b (Or.inr h₁)).trans (hf₁ d b _ h₁)
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry]
    ext d y
    let b : B.obj d :=
      ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[n + 1] ⟶ Δ[m]).app d y, y)
    have h₀ : b ∈ first.obj d := fun _ => rfl
    exact (hL b (Or.inl h₀)).trans (hf₀ d b _ h₀)

end InfinityCat
