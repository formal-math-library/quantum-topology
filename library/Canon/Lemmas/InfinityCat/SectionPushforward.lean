import Canon.Lemmas.InfinityCat.CartesianHomotopy
import Canon.Lemmas.InfinityCat.InitialExtension
import Canon.Lemmas.InfinityCat.PrismTetrahedron

/-!
# Pushing a section along a transformation of its source

Let `p : X ⟶ Y` be a coCartesian fibration, `s : K ⟶ X` and `ν` a homotopy from a map `D` of `K`
to the identity.  Transport of `D ≫ s` along the image of `ν` in `Y` gives a map `t` over the
image of `s`, with a homotopy `m` to `s` over a constant one through which `ν ≫ s` factors.  If
a homotopy `ι` from the identity to `D` splits `ν`, then `ι ≫ s` followed by the transport is a
homotopy from `s` to `t` that `m` splits (Lurie, *Higher algebra*, 3.2.4: doubling).

## Main results

* `InfinityCat.exists_sectionPushforward_of_lifts`,
  `InfinityCat.IsCoCartesianFibration.exists_sectionPushforward`
* `InfinityCat.exists_sectionPushforward_inclusion`: the homotopies into `t` and their splitting.
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite

namespace InfinityCat

variable {X Y K : SSet.{u}} {p : X ⟶ Y}

/-- The degenerate side of a prism that collapses its last two vertices. -/
theorem whiskerLeft_δ_zero_σ_one (f : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 0 ≫ K ◁ stdSimplex.σ 1 ≫ f = fst K Δ[1] ≫ ι₁ ≫ f := by
  have h : stdSimplex.δ (0 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) =
      stdSimplex.σ.{u} (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) := by
    refine (Functor.map_comp _ _ _).symm.trans (Eq.trans ?_ (Functor.map_comp _ _ _))
    exact congrArg SSet.stdSimplex.{u}.map
      (SimplexCategory.δ_comp_σ_of_le (i := (0 : Fin 2)) (j := (0 : Fin 1)) le_rfl)
  rw [← whiskerLeft_comp_assoc, h, whiskerLeft_comp_assoc,
    whiskerLeft_δ_eq_fst_ι 0 1 (by decide), Category.assoc, whiskerLeft_fst_assoc]
  rfl

/-- The sides of a prism that collapses its last two vertices are the homotopy. -/
theorem whiskerLeft_δ_one_σ_one (f : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 1 ≫ K ◁ stdSimplex.σ 1 ≫ f = f := by
  have h : stdSimplex.δ (1 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_self (i := (1 : Fin 2))))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [← whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- The sides of a prism that collapses its last two vertices are the homotopy. -/
theorem whiskerLeft_δ_two_σ_one (f : K ⊗ Δ[1] ⟶ Y) :
    K ◁ stdSimplex.δ 2 ≫ K ◁ stdSimplex.σ 1 ≫ f = f := by
  have h : stdSimplex.δ (2 : Fin 3) ≫ stdSimplex.σ (1 : Fin 2) = 𝟙 (Δ[1] : SSet.{u}) :=
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_succ (i := (1 : Fin 2))))).trans
      (CategoryTheory.Functor.map_id _ _)
  rw [← whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_id, Category.id_comp]

/-- **Transport of a section along a transformation to the identity of its source.**  The map
`t`, the transport `H`, the homotopy `m` to `s` and the prism by which `m` after `H` is
`ν ≫ s`.  Only the components of `ν` need coCartesian lifts. -/
theorem exists_sectionPushforward_of_lifts [Quasicategory Y] [InnerFibration p] (s : K ⟶ X)
    (ν : K ⊗ Δ[1] ⟶ K) (hν : ι₁ ≫ ν = 𝟙 K)
    (hlift : ∀ k : K _⦋0⦌, ∃ e : X _⦋1⦌, X.δ 1 e = (ι₀ ≫ ν ≫ s).app _ k ∧
      p.app _ e = SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ ν ≫ s ≫ p) ∧
      IsCoCartesianEdge p e) :
    ∃ (t : K ⟶ X) (H m : K ⊗ Δ[1] ⟶ X) (τ : K ⊗ Δ[2] ⟶ X),
      t ≫ p = s ≫ p ∧ ι₀ ≫ H = ι₀ ≫ ν ≫ s ∧ ι₁ ≫ H = t ∧ H ≫ p = ν ≫ s ≫ p ∧
      (∀ k : K _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
      ι₀ ≫ m = t ∧ ι₁ ≫ m = s ∧ m ≫ p = fst _ _ ≫ s ≫ p ∧
      K ◁ stdSimplex.δ 2 ≫ τ = H ∧ K ◁ stdSimplex.δ 1 ≫ τ = ν ≫ s ∧
      K ◁ stdSimplex.δ 0 ≫ τ = m ∧ τ ≫ p = K ◁ stdSimplex.σ 1 ≫ ν ≫ s ≫ p := by
  let g : ((⊥ : K.Subcomplex) : SSet.{u}) ⊗ Δ[1] ⟶ X :=
    { app := fun d => TypeCat.ofHom fun x => x.1.2.elim
      naturality := fun d d' f => by
        ext x
        exact x.1.2.elim }
  obtain ⟨H, -, hH₀, hHp, hHc⟩ := exists_coCartesian_homotopy_extension (p := p) ⊥ g
    (ι₀ ≫ ν ≫ s) (ν ≫ s ≫ p) (by ext d x; exact x.2.elim) (by ext d x; exact x.1.2.elim)
    (by simp only [Category.assoc]) (fun k => k.2.elim) fun k _ => hlift k
  obtain ⟨τ, hτ₂, hτ₁, hτp⟩ := exists_prism_of_coCartesian ‹InnerFibration p› H (ν ≫ s) hH₀ hHc
    (K ◁ stdSimplex.σ 1 ≫ ν ≫ s ≫ p)
    (by rw [whiskerLeft_δ_two_σ_one, hHp])
    (by rw [whiskerLeft_δ_one_σ_one, Category.assoc])
  refine ⟨ι₁ ≫ H, H, K ◁ stdSimplex.δ 0 ≫ τ, τ, ?_, hH₀, rfl, hHp, hHc, ?_, ?_, ?_, hτ₂, hτ₁,
    rfl, hτp⟩
  · rw [Category.assoc, hHp, reassoc_of% hν]
  · rw [← Category.assoc, ι₀_whiskerLeft_δ_zero, Category.assoc, hτ₂]
  · rw [← Category.assoc, ι₁_whiskerLeft_δ_zero, Category.assoc, hτ₁, reassoc_of% hν]
  · rw [Category.assoc, hτp, whiskerLeft_δ_zero_σ_one, reassoc_of% hν]

/-- Transport of a section when every edge of the base has coCartesian lifts. -/
theorem IsCoCartesianFibration.exists_sectionPushforward [Quasicategory Y]
    (hp : IsCoCartesianFibration p) (s : K ⟶ X) (ν : K ⊗ Δ[1] ⟶ K) (hν : ι₁ ≫ ν = 𝟙 K) :
    ∃ (t : K ⟶ X) (H m : K ⊗ Δ[1] ⟶ X) (τ : K ⊗ Δ[2] ⟶ X),
      t ≫ p = s ≫ p ∧ ι₀ ≫ H = ι₀ ≫ ν ≫ s ∧ ι₁ ≫ H = t ∧ H ≫ p = ν ≫ s ≫ p ∧
      (∀ k : K _⦋0⦌,
        IsCoCartesianEdge p (SSet.yonedaEquiv (lift (SSet.const k) (𝟙 Δ[1]) ≫ H))) ∧
      ι₀ ≫ m = t ∧ ι₁ ≫ m = s ∧ m ≫ p = fst _ _ ≫ s ≫ p ∧
      K ◁ stdSimplex.δ 2 ≫ τ = H ∧ K ◁ stdSimplex.δ 1 ≫ τ = ν ≫ s ∧
      K ◁ stdSimplex.δ 0 ≫ τ = m ∧ τ ≫ p = K ◁ stdSimplex.σ 1 ≫ ν ≫ s ≫ p :=
  have := hp.1
  exists_sectionPushforward_of_lifts s ν hν fun k => hp.2 _ _
    ((δ_one_component (ν ≫ s ≫ p) k).trans rfl)

/-- **The inclusion into the transport.**  For a triangle `T` with sides `ι`, `ν` and the
identity, the composite `i` of `ι ≫ s` and the transport `H` with its prism, and the prism by
which `m` splits it. -/
theorem exists_sectionPushforward_inclusion [InnerFibration p] {s t : K ⟶ X}
    {ν : K ⊗ Δ[1] ⟶ K} {H m : K ⊗ Δ[1] ⟶ X} {τ : K ⊗ Δ[2] ⟶ X}
    (hH₀ : ι₀ ≫ H = ι₀ ≫ ν ≫ s) (hH₁ : ι₁ ≫ H = t) (hHp : H ≫ p = ν ≫ s ≫ p)
    (hτ₂ : K ◁ stdSimplex.δ 2 ≫ τ = H) (hτ₁ : K ◁ stdSimplex.δ 1 ≫ τ = ν ≫ s)
    (hτ₀ : K ◁ stdSimplex.δ 0 ≫ τ = m) (hτp : τ ≫ p = K ◁ stdSimplex.σ 1 ≫ ν ≫ s ≫ p)
    {ι : K ⊗ Δ[1] ⟶ K} {T : K ⊗ Δ[2] ⟶ K} (hT₂ : K ◁ stdSimplex.δ 2 ≫ T = ι)
    (hT₀ : K ◁ stdSimplex.δ 0 ≫ T = ν) (hT₁ : K ◁ stdSimplex.δ 1 ≫ T = fst K Δ[1]) :
    ∃ (i : K ⊗ Δ[1] ⟶ X) (ρ σ : K ⊗ Δ[2] ⟶ X),
      ι₀ ≫ i = s ∧ ι₁ ≫ i = t ∧ i ≫ p = fst _ _ ≫ s ≫ p ∧
      K ◁ stdSimplex.δ 2 ≫ ρ = ι ≫ s ∧ K ◁ stdSimplex.δ 0 ≫ ρ = H ∧
      K ◁ stdSimplex.δ 1 ≫ ρ = i ∧ ρ ≫ p = T ≫ s ≫ p ∧
      K ◁ stdSimplex.δ 2 ≫ σ = i ∧ K ◁ stdSimplex.δ 0 ≫ σ = m ∧
      K ◁ stdSimplex.δ 1 ≫ σ = fst _ _ ≫ s ∧ σ ≫ p = fst _ _ ≫ s ≫ p := by
  have hι : ι₁ ≫ ι = ι₀ ≫ ν := by
    rw [← hT₂, ← hT₀, ← Category.assoc, ← ι₀_whiskerLeft_δ_zero, Category.assoc]
  obtain ⟨ρ, hρ₂, hρ₀, hρp⟩ := exists_prism_over (q := p) (ι ≫ s) H
    (by rw [reassoc_of% hι, hH₀]) (T ≫ s ≫ p)
    (by rw [reassoc_of% hT₂, Category.assoc]) (by rw [reassoc_of% hT₀, hHp])
  have h₀ : stdSimplex.δ (0 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) =
      stdSimplex.σ.{u} (1 : Fin 2) ≫ stdSimplex.δ (0 : Fin 3) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg SSet.stdSimplex.{u}.map
      (SimplexCategory.δ_comp_σ_of_le (i := (0 : Fin 3)) (j := (1 : Fin 2)) (by decide))).trans
      (Functor.map_comp _ _ _))
  have h₁ : stdSimplex.δ (1 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) =
      stdSimplex.σ.{u} (1 : Fin 2) ≫ stdSimplex.δ (1 : Fin 3) :=
    (Functor.map_comp _ _ _).symm.trans ((congrArg SSet.stdSimplex.{u}.map
      (SimplexCategory.δ_comp_σ_of_le (i := (1 : Fin 3)) (j := (1 : Fin 2)) (by decide))).trans
      (Functor.map_comp _ _ _))
  have h₂ : stdSimplex.δ (2 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) = 𝟙 (Δ[2] : SSet.{u}) :=
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_self (i := (2 : Fin 3))))).trans
      (CategoryTheory.Functor.map_id _ _)
  have h₃ : stdSimplex.δ (3 : Fin 4) ≫ stdSimplex.σ (2 : Fin 3) = 𝟙 (Δ[2] : SSet.{u}) :=
    ((Functor.map_comp _ _ _).symm.trans
      (congrArg SSet.stdSimplex.{u}.map (SimplexCategory.δ_comp_σ_succ (i := (2 : Fin 3))))).trans
      (CategoryTheory.Functor.map_id _ _)
  obtain ⟨σ, hσ₀, hσ₁, hσ₂, hσp⟩ := exists_face_one_over (q := p) τ (T ≫ s) ρ
    (K ◁ stdSimplex.σ 2 ≫ T ≫ s ≫ p)
    (by rw [hτ₂, hρ₀]) (by rw [hτ₁, reassoc_of% hT₀]) (by rw [reassoc_of% hT₂, hρ₂])
    (by rw [← whiskerLeft_comp_assoc, h₀, whiskerLeft_comp_assoc, reassoc_of% hT₀, hτp])
    (by rw [← whiskerLeft_comp_assoc, h₂, MonoidalCategory.whiskerLeft_id, Category.id_comp,
      Category.assoc])
    (by rw [← whiskerLeft_comp_assoc, h₃, MonoidalCategory.whiskerLeft_id, Category.id_comp, hρp])
  refine ⟨K ◁ stdSimplex.δ 1 ≫ ρ, ρ, σ, ?_, ?_, ?_, hρ₂, hρ₀, rfl, hρp, hσ₂, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ← ι₀_whiskerLeft_δ_two, Category.assoc, hρ₂, ← reassoc_of% hT₂,
      ← Category.assoc, ι₀_whiskerLeft_δ_two, Category.assoc, reassoc_of% hT₁, ι₀_fst_assoc]
  · rw [← Category.assoc, ← ι₁_whiskerLeft_δ_zero, Category.assoc, hρ₀, hH₁]
  · rw [Category.assoc, hρp, reassoc_of% hT₁]
  · rw [hσ₀, hτ₀]
  · rw [hσ₁, reassoc_of% hT₁]
  · rw [hσp, ← whiskerLeft_comp_assoc, h₁, whiskerLeft_comp_assoc, reassoc_of% hT₁,
      whiskerLeft_fst_assoc]

end InfinityCat
