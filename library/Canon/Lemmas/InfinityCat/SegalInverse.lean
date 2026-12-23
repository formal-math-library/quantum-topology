import Canon.InfinityCat.DeltaMonoidal
import Canon.Lemmas.InfinityCat.BaseChange
import Canon.Lemmas.InfinityCat.CoCartesianTransport
import Canon.Lemmas.InfinityCat.NerveElements

/-!
# An inverse of the Segal equivalence over `[2]`

For a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)` the Segal condition over `[2]` gives
functors associated to the edges of the two cells of `[2]` whose product, from the fibre over
`[2]` to the product of two copies of the underlying infinity-category, is an equivalence, and
the coCartesian fibration `p` gives a functor associated to any edge from `[2]` to `[1]`.
This file chooses these functors together with an inverse of the equivalence.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits

namespace InfinityCat

variable {C : SSet.{u}}

/-- For a monoidal infinity-category there are functors `F₀` and `F₁` associated to the edges
of the two cells of `[2]`, a functor `D` associated to a given edge from `[2]` to `[1]`, and
an inverse `G` of the Segal equivalence `(F₀, F₁)`. -/
theorem IsDeltaMonoidal.exists_segal_inverse {p : C ⟶ NDelta.{u} 1} (h : IsDeltaMonoidal 1 p)
    (f : Edge (NDelta.pt.{u} fun _ : Fin 1 => ⦋2⦌) (NDelta.pt fun _ : Fin 1 => ⦋1⦌)) :
    ∃ (F₀ F₁ D : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶
        (deltaUnderlying 1 p : SSet.{u}))
      (G : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
        (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})),
      IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (0 : Fin 2)) F₀ ∧
        IsAssociatedFunctor p (NDelta.cellEdge (fun _ => ⦋2⦌) fun _ => (1 : Fin 2)) F₁ ∧
        IsAssociatedFunctor p f D ∧
        AreNaturallyEquivalent (𝟙 _) (lift F₀ F₁ ≫ G) ∧
        AreNaturallyEquivalent (G ≫ lift F₀ F₁) (𝟙 _) := by
  obtain ⟨F, hF, -, -, G', h₁, h₂⟩ := h.segal fun _ => ⦋2⦌
  obtain ⟨D, hD⟩ := h.isCoCartesianFibration.exists_isAssociatedFunctor f
  let c₀ : DeltaN.Cell fun _ : Fin 1 => ⦋2⦌ := fun _ => (0 : Fin 2)
  let c₁ : DeltaN.Cell fun _ : Fin 1 => ⦋2⦌ := fun _ => (1 : Fin 2)
  have hc : ∀ c : DeltaN.Cell fun _ : Fin 1 => ⦋2⦌, c = c₀ ∨ c = c₁ := by
    intro c
    have h2 : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
    rcases h2 (c 0) with h0 | h0
    · exact Or.inl (funext fun k => by rw [Subsingleton.elim k 0]; exact h0)
    · exact Or.inr (funext fun k => by rw [Subsingleton.elim k 0]; exact h0)
  let A : SSet.{u} := (deltaUnderlying 1 p : SSet.{u})
  let e : A ⊗ A ⟶ ∏ᶜ fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋2⦌ => A :=
    Pi.lift fun c => if c 0 = (0 : Fin 2) then fst A A else snd A A
  let e' : (∏ᶜ fun _ : DeltaN.Cell fun _ : Fin 1 => ⦋2⦌ => A) ⟶ A ⊗ A :=
    lift (Pi.π _ c₀) (Pi.π _ c₁)
  have he₀ : e ≫ Pi.π _ c₀ = fst A A := by
    refine (Pi.lift_π _ c₀).trans ?_
    rw [if_pos rfl]
  have he₁ : e ≫ Pi.π _ c₁ = snd A A := by
    refine (Pi.lift_π _ c₁).trans ?_
    rw [if_neg (by decide)]
  have hee' : e ≫ e' = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, he₀, Category.id_comp]
    · rw [Category.assoc, lift_snd, he₁, Category.id_comp]
  have he'e : e' ≫ e = 𝟙 _ := by
    refine Pi.hom_ext _ _ fun c => ?_
    rw [Category.assoc, Category.id_comp]
    rcases hc c with rfl | rfl
    · rw [he₀, lift_fst]
    · rw [he₁, lift_snd]
  have hlift : lift (F c₀) (F c₁) = Pi.lift F ≫ e' := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [lift_fst, Category.assoc, lift_fst, Pi.lift_π]
    · rw [lift_snd, Category.assoc, lift_snd, Pi.lift_π]
  refine ⟨F c₀, F c₁, D, e ≫ G', hF c₀, hF c₁, hD, ?_, ?_⟩
  · have : lift (F c₀) (F c₁) ≫ e ≫ G' = Pi.lift F ≫ G' := by
      rw [hlift, Category.assoc, ← Category.assoc e' e G', he'e, Category.id_comp]
    rw [this]
    exact h₁
  · have h₃ := (h₂.comp_left e).comp_right e'
    have e₁ : (e ≫ G' ≫ Pi.lift F) ≫ e' = (e ≫ G') ≫ lift (F c₀) (F c₁) := by
      rw [hlift, Category.assoc, Category.assoc, Category.assoc]
    have e₂ : (e ≫ 𝟙 _) ≫ e' = 𝟙 (A ⊗ A) := by
      rw [Category.comp_id, hee']
    rw [e₁, e₂] at h₃
    exact h₃

end InfinityCat
