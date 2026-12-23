import Canon.Lemmas.HigherCat.HoPullbackOfIso
import Canon.Lemmas.HigherCat.HoPullbackPi
import Canon.Lemmas.HigherCat.SegalComposition
import Canon.Lemmas.HigherCat.CospanInvariance

/-!
# Homotopy fibres over pairs of points with chosen paths

Let `v : A ⟶ C` be a map into an object `C` with two projections to `C₀` that identify it with
`C₀ ⊗ C₀`, over two maps `d₀, d₁ : A ⟶ Z` and an isomorphism `v₀ : Z ⟶ C₀`. Replacing `A` by the
homotopy fibre `W` of `v` and `Z` by the contractible homotopy fibre `P` of `v₀` does not change
the homotopy fibre of `A ⟶ Z ⊗ Z`: `W` is the strict pullback of `A` along the fibration
`P ⊗ P ⟶ Z ⊗ Z`.

## Main statements

* `HigherCat.isPullback_hoPullback_fst_tensor`.
* `HigherCat.isWeakEquivalence_hoPullback_map_of_isPullback`.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen

namespace HigherCat

variable {A Z C C₀ : SSet.{u}} {v : A ⟶ C} {v₀ : Z ⟶ C₀} {π₀ π₁ : C ⟶ C₀} {p : Δ[0] ⟶ C}
  {p₀ : Δ[0] ⟶ C₀} {d₀ d₁ : A ⟶ Z} {D₀ D₁ : hoPullback v p ⟶ hoPullback v₀ p₀}

/-- The homotopy fibre of `v` is the strict pullback of `A` along the product of the projections
`P ⟶ Z` of two copies of the homotopy fibre `P` of `v₀`, when `C` is `C₀ ⊗ C₀`. -/
theorem isPullback_hoPullback_fst_tensor [IsIso (lift π₀ π₁)]
    (hv₀ : v ≫ π₀ = d₀ ≫ v₀) (hv₁ : v ≫ π₁ = d₁ ≫ v₀)
    (hp₀ : p ≫ π₀ = p₀) (hp₁ : p ≫ π₁ = p₀)
    (hD₀ : D₀ ≫ hoPullback.fst v₀ p₀ = hoPullback.fst v p ≫ d₀)
    (hD₀' : D₀ ≫ hoPullback.path v₀ p₀ = hoPullback.path v p ≫ (ihom Δ[1]).map π₀)
    (hD₁ : D₁ ≫ hoPullback.fst v₀ p₀ = hoPullback.fst v p ≫ d₁)
    (hD₁' : D₁ ≫ hoPullback.path v₀ p₀ = hoPullback.path v p ≫ (ihom Δ[1]).map π₁) :
    IsPullback (lift D₀ D₁) (hoPullback.fst v p)
      (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) (lift d₀ d₁) := by
  have hw : lift D₀ D₁ ≫ (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) =
      hoPullback.fst v p ≫ lift d₀ d₁ := by
    ext : 1
    · simp [hD₀]
    · simp [hD₁]
  have hterm : ∀ {T : SSet.{u}} (a b : T ⟶ Δ[0]), a = b := fun a b =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext a b
  have pair : ∀ {T : SSet.{u}} (a b : T ⟶ C), a ≫ π₀ = b ≫ π₀ → a ≫ π₁ = b ≫ π₁ → a = b :=
    fun a b h₀ h₁ => (cancel_mono (lift π₀ π₁)).1 (by ext : 1 <;> simp [h₀, h₁])
  refine ⟨⟨hw⟩, ⟨?_⟩⟩
  -- the path in `C` with given components
  let r : ∀ s : PullbackCone (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) (lift d₀ d₁),
      s.pt ⟶ pathSpace C := fun s => MonoidalClosed.curry
    (lift (MonoidalClosed.uncurry (s.fst ≫ fst _ _ ≫ hoPullback.path v₀ p₀))
      (MonoidalClosed.uncurry (s.fst ≫ snd _ _ ≫ hoPullback.path v₀ p₀)) ≫ inv (lift π₀ π₁))
  have hr₀ : ∀ s, r s ≫ (ihom Δ[1]).map π₀ = s.fst ≫ fst _ _ ≫ hoPullback.path v₀ p₀ := by
    intro s
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc]
    have : inv (lift π₀ π₁) ≫ π₀ = fst _ _ := by
      rw [IsIso.inv_comp_eq, lift_fst]
    rw [this, lift_fst]
  have hr₁ : ∀ s, r s ≫ (ihom Δ[1]).map π₁ = s.fst ≫ snd _ _ ≫ hoPullback.path v₀ p₀ := by
    intro s
    apply MonoidalClosed.uncurry_injective
    rw [MonoidalClosed.uncurry_natural_right, MonoidalClosed.uncurry_curry, Category.assoc]
    have : inv (lift π₀ π₁) ≫ π₁ = snd _ _ := by
      rw [IsIso.inv_comp_eq, lift_snd]
    rw [this, lift_snd]
  have hsd₀ : ∀ s : PullbackCone (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) (lift d₀ d₁),
      s.fst ≫ fst _ _ ≫ hoPullback.fst v₀ p₀ = s.snd ≫ d₀ := fun s => by
    simpa using congrArg (· ≫ fst _ _) s.condition
  have hsd₁ : ∀ s : PullbackCone (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) (lift d₀ d₁),
      s.fst ≫ snd _ _ ≫ hoPullback.fst v₀ p₀ = s.snd ≫ d₁ := fun s => by
    simpa using congrArg (· ≫ snd _ _) s.condition
  have e₀ : ∀ s, s.snd ≫ v = r s ≫ pathSpace.ev C 0 := by
    intro s
    refine pair _ _ ?_ ?_
    · rw [Category.assoc, hv₀, Category.assoc, ← pathSpace.map_ev, ← Category.assoc (r s), hr₀]
      simp only [Category.assoc]
      rw [← hoPullback.condition₀, ← reassoc_of% hsd₀]
    · rw [Category.assoc, hv₁, Category.assoc, ← pathSpace.map_ev, ← Category.assoc (r s), hr₁]
      simp only [Category.assoc]
      rw [← hoPullback.condition₀, ← reassoc_of% hsd₁]
  have e₂ : ∀ s, SSet.stdSimplex.isTerminalObj₀.from s.pt ≫ p = r s ≫ pathSpace.ev C 1 := by
    intro s
    refine pair _ _ ?_ ?_
    · rw [Category.assoc, hp₀, Category.assoc, ← pathSpace.map_ev, ← Category.assoc (r s), hr₀]
      simp only [Category.assoc]
      rw [← hoPullback.condition₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ p₀) (hterm _ _)
    · rw [Category.assoc, hp₁, Category.assoc, ← pathSpace.map_ev, ← Category.assoc (r s), hr₁]
      simp only [Category.assoc]
      rw [← hoPullback.condition₁, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ p₀) (hterm _ _)
  refine PullbackCone.IsLimit.mk _ (fun s => hoPullback.mk s.snd _ (r s) (e₀ s) (e₂ s))
    (fun s => ?_) (fun s => hoPullback.mk_fst _ _ _ _ _) (fun s m h₁ h₂ => ?_)
  · ext : 1
    · rw [Category.assoc, lift_fst]
      refine hoPullback.hom_ext ?_ (hterm _ _) ?_
      · simp only [Category.assoc, hD₀, hoPullback.mk_fst_assoc, hsd₀]
      · simp only [Category.assoc, hD₀', hoPullback.mk_path_assoc, hr₀]
    · rw [Category.assoc, lift_snd]
      refine hoPullback.hom_ext ?_ (hterm _ _) ?_
      · simp only [Category.assoc, hD₁, hoPullback.mk_fst_assoc, hsd₁]
      · simp only [Category.assoc, hD₁', hoPullback.mk_path_assoc, hr₁]
  · refine hoPullback.hom_ext (by simpa using h₂) (hterm _ _) ?_
    rw [hoPullback.mk_path]
    apply MonoidalClosed.uncurry_injective
    refine pair _ _ ?_ ?_
    · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hr₀]
      rw [← h₁]
      simp [hD₀']
    · rw [← MonoidalClosed.uncurry_natural_right, ← MonoidalClosed.uncurry_natural_right, hr₁]
      rw [← h₁]
      simp [hD₁']

/-- A strict pullback `W` of `A` along a fibration `ψ : P ⟶ B` from a weakly contractible `P`
has at every point `y` of `P` the homotopy fibre that `A` has at the image `z` of `y`. -/
theorem isWeakEquivalence_hoPullback_map_of_isPullback {A B W P : SSet.{u}} {D : W ⟶ P}
    {a : W ⟶ A} {ψ : P ⟶ B} {d : A ⟶ B} [Fibration ψ] [SSet.KanComplex A] [SSet.KanComplex B]
    [SSet.KanComplex W] [SSet.KanComplex P] (sq : IsPullback D a ψ d) (y : Δ[0] ⟶ P)
    (hy : IsWeakEquivalence y) (z : Δ[0] ⟶ B) (hf : D ≫ ψ = a ≫ d) (hg : y ≫ ψ = 𝟙 _ ≫ z) :
    IsWeakEquivalence
      (hoPullback.map (f := D) (g := y) (f' := d) (g' := z) a (𝟙 _) ψ hf hg) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have hL := isWeakEquivalence_hoPullback_lift_of_isPullback sq
  let u := hoPullback.map (f := D) (g := y) (f' := D) (g' := 𝟙 _)
    (𝟙 _) y (𝟙 _) (by simp) (by simp)
  let χ := hoPullback.map (f := D) (g := 𝟙 _) (f' := d) (g' := ψ)
    a (𝟙 _) ψ hf (by simp)
  let r := hoPullback.map (f := d) (g := z) (f' := d) (g' := ψ)
    (𝟙 _) y (𝟙 _) (by simp) (by simpa using hg.symm)
  have hu : IsWeakEquivalence u :=
    isWeakEquivalence_hoPullback_map (isWeakEquivalence_id _) hy _ _
  have hr : IsWeakEquivalence r :=
    isWeakEquivalence_hoPullback_map (isWeakEquivalence_id _) hy _ _
  have hχ : IsWeakEquivalence χ := by
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_hoPullback_lift_id _) ?_
    rw [hoPullback.lift_map]
    convert hL using 1
    exact hoPullback.lift_congr _ (Category.id_comp _) (Category.comp_id _)
  refine IsWeakEquivalence.of_comp_right hr ?_
  have e : hoPullback.map (f := D) (g := y) (f' := d) (g' := z) a (𝟙 _) ψ hf hg ≫ r = u ≫ χ :=
    hoPullback.hom_ext (by simp [r, u, χ]) (by simp [r, u, χ]) (by simp [r, u, χ])
  rw [e]
  exact hu.comp hχ

/-- The product of two copies of the projection of the homotopy fibre of an isomorphism is a
fibration out of a weakly contractible Kan complex: every point of it is a weak equivalence. -/
theorem isWeakEquivalence_point_tensor_hoPullback (v₀ : Z ⟶ C₀) (p₀ : Δ[0] ⟶ C₀) [IsIso v₀]
    [SSet.KanComplex Z] [SSet.KanComplex C₀]
    (w : Δ[0] ⟶ hoPullback v₀ p₀ ⊗ hoPullback v₀ p₀) :
    IsWeakEquivalence w ∧ Fibration (hoPullback.fst v₀ p₀ ⊗ₘ hoPullback.fst v₀ p₀) ∧
      SSet.KanComplex (hoPullback v₀ p₀ ⊗ hoPullback v₀ p₀) := by
  have : SSet.KanComplex (Δ[0] : SSet.{u}) := kanComplex_stdSimplex_zero
  have := kanComplex_hoPullback v₀ p₀
  have : Fibration (hoPullback.fst v₀ p₀) := fibration_hoPullback_fst _ _
  refine ⟨?_, fibration_tensorHom _ _, kanComplex_tensor _ _⟩
  have hs := isWeakEquivalence_hoPullback_snd_of_isIso v₀ p₀
  have hd : IsIso (fst (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})) :=
    ⟨lift (𝟙 _) (𝟙 _), by ext : 1 <;> exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _,
      lift_fst _ _⟩
  refine IsWeakEquivalence.of_comp_right
    ((isWeakEquivalence_tensorHom_of_kanComplex hs hs).comp (isWeakEquivalence_of_isIso
      (fst (Δ[0] : SSet.{u}) (Δ[0] : SSet.{u})))) ?_
  rw [SSet.stdSimplex.isTerminalObj₀.hom_ext
    (w ≫ (hoPullback.snd v₀ p₀ ⊗ₘ hoPullback.snd v₀ p₀) ≫ fst _ _) (𝟙 _)]
  exact isWeakEquivalence_id _

end HigherCat
