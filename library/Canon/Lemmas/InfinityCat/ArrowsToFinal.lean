import Canon.Lemmas.InfinityCat.ConstantDiagramInitial
import Canon.Lemmas.InfinityCat.PointedObjectsZero

/-!
# Arrows to a final object

An arrow whose target is strongly final is final over its source: a boundary of arrows that ends at
it extends along every simplex of sources, since all the new simplices end at the target.

## Main results

* `InfinityCat.isFinalOver_evalAt_zero`.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {C : SSet.{u}}

/-- **An arrow with strongly final target is final over its source.** -/
theorem isFinalOver_evalAt_zero {z : ((ihom Δ[1]).obj C) _⦋0⦌}
    (hz : IsStronglyFinal ((SSet.evalAt C (stdSimplex.obj₀Equiv.symm (1 : Fin 2))).app _ z)) :
    IsFinalOver (SSet.evalAt C (stdSimplex.obj₀Equiv.symm (0 : Fin 2))) z := by
  intro n σ τ hστ hσ
  let B : SSet.{u} := Δ[1] ⊗ Δ[n + 1]
  let D : (Δ[n + 1] : SSet.{u}).Subcomplex := ∂Δ[n + 1]
  let first : B.Subcomplex :=
    { obj := fun _ => {x | ∀ l, stdSimplex.asOrderHom x.1 l = 0}
      map := fun φ _ hx l => hx (φ.unop.toOrderHom l) }
  let rim : B.Subcomplex := D.preimage (snd _ _)
  let A : B.Subcomplex := first ⊔ rim
  rw [comp_evalAt] at hστ
  obtain ⟨f, hf₀, hf₁⟩ := exists_glue first rim A le_rfl (first.ι ≫ snd _ _ ≫ τ)
    (lift (rim.ι ≫ fst _ _) (Subcomplex.lift (rim.ι ≫ snd _ _)
      (by rintro d _ ⟨x, rfl⟩; exact x.2)) ≫ MonoidalClosed.uncurry σ)
    (fun d x h₀ h₁ => by
      refine Eq.trans (congrArg (fun φ => φ.app d ⟨x.2, h₁⟩) hστ).symm ?_
      exact congrArg (fun t => (MonoidalClosed.uncurry σ).app d (t, ⟨x.2, h₁⟩))
        (SSet.stdSimplex.ext _ _ fun l => (h₀ l).symm))
  have hrim : ∀ b : B _⦋0⦌, b ∈ rim.obj (op ⦋0⦌) := fun b => by
    simp [rim, D, boundary_obj_eq_univ]
  obtain ⟨L, hL⟩ := exists_extension_of_isStronglyFinal A (fun b => Or.inr (hrim b)) f
    fun m b _ hb => by
    obtain ⟨l, hl⟩ := not_forall.1 fun h => hb (Or.inl h)
    refine cast (congrArg IsStronglyFinal (Eq.symm ((hf₁ _ _ _ (hrim _)).trans ?_))) hz
    rw [← hσ]
    refine Eq.trans ?_
      (ConcreteCategory.congr_hom (NatTrans.congr_app (comp_evalAt σ _) (op ⦋0⦌)) _).symm
    refine congrArg ((MonoidalClosed.uncurry σ).app _) (Prod.ext ?_ (Subtype.ext ?_))
    · refine SSet.stdSimplex.ext _ _ fun _ => ?_
      change stdSimplex.asOrderHom b.1 (Fin.last (m + 1)) = (1 : Fin 2)
      exact le_antisymm (Fin.le_last _) (((Fin.eq_one_of_ne_zero _ hl).symm.le).trans
        ((stdSimplex.asOrderHom b.1).monotone (Fin.le_last l)))
    · exact SSet.stdSimplex.ext _ _ fun _ => last_of_notMem_boundary b.2 fun h => hb (Or.inr h)
  have hL {d} (x : B.obj d) (hx : x ∈ A.obj d) : L.app d x = f.app d ⟨x, hx⟩ :=
    congrArg (fun φ => φ.app d ⟨x, hx⟩) hL
  refine ⟨MonoidalClosed.curry L, MonoidalClosed.uncurry_injective ?_, ?_⟩
  · rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry]
    ext d ⟨x, y⟩
    have h₁ : ((x, y.1) : B.obj d) ∈ rim.obj d := y.2
    exact (hL (x, y.1) (Or.inr h₁)).trans (hf₁ d _ _ h₁)
  · rw [comp_evalAt, MonoidalClosed.uncurry_curry]
    ext d y
    let b : B.obj d :=
      ((const (stdSimplex.obj₀Equiv.symm 0) : Δ[n + 1] ⟶ Δ[1]).app d y, y)
    have h₀ : b ∈ first.obj d := fun _ => rfl
    exact (hL b (Or.inl h₀)).trans (hf₀ d b _ h₀)

end InfinityCat
