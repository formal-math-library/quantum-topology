import Canon.Lemmas.FoundationalLemmas.MonoidalTensorUnique

/-!
# The tensor product is associative

In a monoidal infinity-category `p : C ⟶ N(Δᵒᵖ)` the two ways of bracketing a threefold tensor
product are naturally equivalent: both are the functor of the map `[1] → [3]` with image
`{0, 3}`, read through the Segal equivalence over `[3]`.

## Main results

* `FoundationalLemmas.MonoidalTensor.areNaturallyEquivalent_assoc`
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory Limits
  InfinityCat

namespace FoundationalLemmas.MonoidalTensor

variable {C : SSet.{u}} {p : C ⟶ NDelta.{u} 1}
  {T : (deltaUnderlying 1 p : SSet.{u}) ⊗ (deltaUnderlying 1 p : SSet.{u}) ⟶
    (deltaUnderlying 1 p : SSet.{u})}

/-- The two bracketings of a threefold tensor product are naturally equivalent. -/
theorem areNaturallyEquivalent_assoc (hT : IsMonoidalProduct p T) :
    AreNaturallyEquivalent ((T ▷ (deltaUnderlying 1 p : SSet.{u})) ≫ T)
      ((α_ _ _ _).hom ≫ ((deltaUnderlying 1 p : SSet.{u}) ◁ T) ≫ T) := by
  obtain ⟨hp, F₀, F₁, D, G, hF₀, hF₁, hD, hη, -, hGD⟩ := hT
  have hc := hp.isCoCartesianFibration
  have := hc.1
  replace hF₀ : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfSucc (0 : Fin 2))) F₀ :=
    hF₀
  replace hF₁ : IsAssociatedFunctor p (NDelta.edgeOf (SimplexCategory.mkOfSucc (1 : Fin 2))) F₁ :=
    hF₁
  -- a functor of two variables applied to a family over `[2]` is its active edge
  have key : ∀ {K : SSet.{u}} (t : K ⟶ (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}))
      {a b : K ⟶ (deltaUnderlying 1 p : SSet.{u})}, AreNaturallyEquivalent (t ≫ F₀) a →
        AreNaturallyEquivalent (t ≫ F₁) b → AreNaturallyEquivalent (t ≫ D) (lift a b ≫ T) := by
    intro K t a b ha hb
    have k₁ := (ha.prod_lift hb).comp_right T
    have k₂ := (hη.comp_left t).comp_right D
    have k₃ := hGD.comp_left (t ≫ lift F₀ F₁)
    simp only [Category.assoc, comp_lift, comp_lift_assoc, Category.comp_id] at k₁ k₂ k₃
    exact k₂.trans (k₃.trans k₁)
  obtain ⟨F, hF, -, -, G₃, -, hG₃⟩ := hp.segal fun _ => ⦋3⦌
  let A : SSet.{u} := (deltaUnderlying 1 p : SSet.{u})
  let π : DeltaN.Cell (fun _ : Fin 1 => ⦋3⦌) → ((A ⊗ A) ⊗ A ⟶ A) := fun c =>
    ![fst _ _ ≫ fst _ _, fst _ _ ≫ snd _ _, snd _ _] (c 0)
  let s := Pi.lift π ≫ G₃
  have hs : ∀ c, AreNaturallyEquivalent (s ≫ F c) (π c) := fun c => by
    have h := (hG₃.comp_left (Pi.lift π)).comp_right (Pi.π (fun _ => A) c)
    simpa [s, A] using h
  have hE : ∀ i : Fin 3, IsAssociatedFunctor p
      (NDelta.edgeOf (SimplexCategory.mkOfSucc i)) (F fun _ => i) := fun i => hF _
  obtain ⟨H, hH⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.mkOfLe (0 : Fin 4) 3 (by decide) : ⦋1⦌ ⟶ ⦋3⦌))
  obtain ⟨P, hP⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.δ (1 : Fin 4) : ⦋2⦌ ⟶ ⦋3⦌))
  obtain ⟨Q, hQ⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.δ (3 : Fin 4) : ⦋2⦌ ⟶ ⦋3⦌))
  obtain ⟨P', hP'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.δ (2 : Fin 4) : ⦋2⦌ ⟶ ⦋3⦌))
  obtain ⟨Q', hQ'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.δ (0 : Fin 4) : ⦋2⦌ ⟶ ⦋3⦌))
  obtain ⟨B, hB⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.mkOfLe (0 : Fin 4) 2 (by decide) : ⦋1⦌ ⟶ ⦋3⦌))
  obtain ⟨B', hB'⟩ := IsAssociatedFunctor.exists_of_isCoCartesianFibration hc
    (NDelta.edgeOf.{u} (SimplexCategory.mkOfLe (1 : Fin 4) 3 (by decide) : ⦋1⦌ ⟶ ⦋3⦌))
  have cell : ∀ {W : (fibre p (NDelta.pt fun _ => ⦋3⦌) : SSet.{u}) ⟶
      (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})} {φ : ⦋2⦌ ⟶ ⦋3⦌},
      IsAssociatedFunctor p (NDelta.edgeOf φ) W → ∀ {ψ : ⦋1⦌ ⟶ ⦋2⦌}
      {E : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ A},
      IsAssociatedFunctor p (NDelta.edgeOf ψ) E → ∀ (i : Fin 3),
      ψ ≫ φ = SimplexCategory.mkOfSucc i →
        AreNaturallyEquivalent ((s ≫ W) ≫ E) (π fun _ => i) := by
    intro W φ hW ψ E hE' i h
    have h' := (areNaturallyEquivalent_edgeOf_comp hc hW hE' h (hE i)).comp_left s
    simp only [Category.assoc] at h' ⊢
    exact h'.trans (hs _)
  have pair : ∀ {W : (fibre p (NDelta.pt fun _ => ⦋3⦌) : SSet.{u}) ⟶
      (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u})} {φ : ⦋2⦌ ⟶ ⦋3⦌},
      IsAssociatedFunctor p (NDelta.edgeOf φ) W → ∀ {ψ : ⦋1⦌ ⟶ ⦋2⦌}
      {E : (fibre p (NDelta.pt fun _ => ⦋2⦌) : SSet.{u}) ⟶ A},
      IsAssociatedFunctor p (NDelta.edgeOf ψ) E → ∀ {χ : ⦋1⦌ ⟶ ⦋3⦌}
      {K : (fibre p (NDelta.pt fun _ => ⦋3⦌) : SSet.{u}) ⟶ A},
      IsAssociatedFunctor p (NDelta.edgeOf χ) K → ψ ≫ φ = χ →
        AreNaturallyEquivalent ((s ≫ W) ≫ E) (s ≫ K) := by
    intro W φ hW ψ E hE' χ K hK h
    rw [Category.assoc]
    exact (areNaturallyEquivalent_edgeOf_comp hc hW hE' h hK).comp_left s
  -- the bracketing on the left
  have lhs : AreNaturallyEquivalent (s ≫ H) ((T ▷ A) ≫ T) := by
    have hQD := key (s ≫ Q) (cell hQ hF₀ 0 (by ext i : 3; fin_cases i <;> rfl))
      (cell hQ hF₁ 1 (by ext i : 3; fin_cases i <;> rfl))
    have hPF₀ : AreNaturallyEquivalent ((s ≫ P) ≫ F₀) (fst (A ⊗ A) A ≫ T) := by
      refine (pair hP hF₀ hB (by ext i : 3; fin_cases i <;> rfl)).trans
        ((pair hQ hD hB (by ext i : 3; fin_cases i <;> rfl)).symm.trans ?_)
      have e : lift (π fun _ => 0) (π fun _ => 1) = fst (A ⊗ A) A := by
        apply CartesianMonoidalCategory.hom_ext <;> simp [π]
      rw [e] at hQD
      exact hQD
    have h := key (s ≫ P) hPF₀ (cell hP hF₁ 2 (by ext i : 3; fin_cases i <;> rfl))
    refine (pair hP hD hH (by ext i : 3; fin_cases i <;> rfl)).symm.trans ?_
    have e : lift (fst (A ⊗ A) A ≫ T) (π fun _ => 2) = T ▷ A := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [π, A]
    rwa [e] at h
  -- the bracketing on the right
  have rhs : AreNaturallyEquivalent (s ≫ H) ((α_ A A A).hom ≫ (A ◁ T) ≫ T) := by
    have hQD := key (s ≫ Q') (cell hQ' hF₀ 1 (by ext i : 3; fin_cases i <;> rfl))
      (cell hQ' hF₁ 2 (by ext i : 3; fin_cases i <;> rfl))
    have hPF₁ : AreNaturallyEquivalent ((s ≫ P') ≫ F₁)
        (lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A) ≫ T) :=
      (pair hP' hF₁ hB' (by ext i : 3; fin_cases i <;> rfl)).trans
        ((pair hQ' hD hB' (by ext i : 3; fin_cases i <;> rfl)).symm.trans hQD)
    have h := key (s ≫ P') (cell hP' hF₀ 0 (by ext i : 3; fin_cases i <;> rfl)) hPF₁
    refine (pair hP' hD hH (by ext i : 3; fin_cases i <;> rfl)).symm.trans ?_
    have e₂ : lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A) = (α_ A A A).hom ≫ snd A (A ⊗ A) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp
    have e : lift (π fun _ => 0) (lift (fst (A ⊗ A) A ≫ snd A A) (snd (A ⊗ A) A) ≫ T) =
        (α_ A A A).hom ≫ (A ◁ T) := by
      apply CartesianMonoidalCategory.hom_ext <;> simp [π, A, e₂]
    rw [e, Category.assoc] at h
    exact h
  exact lhs.symm.trans rhs

end FoundationalLemmas.MonoidalTensor
