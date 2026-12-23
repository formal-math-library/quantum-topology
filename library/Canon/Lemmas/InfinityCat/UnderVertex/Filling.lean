import Canon.Lemmas.InfinityCat.UnderVertex.Paths

/-!
# Filling families of paths after transport

The lifting problems for the ends of paths, and their solutions after transport along the base,
in terms of maps into the total space.  When there are differences over the base, subtracting a
family of paths that is filled where it stands does not affect whether a problem can be filled
after transport.

## Main definitions and results

* `InfinityCat.Fills`: the predicate, with `InfinityCat.Fills.base`, `InfinityCat.Fills.step`.
* `InfinityCat.Fills.sub`: invariance under subtraction.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Limits SSet

namespace InfinityCat

variable {U X K M N : SSet.{u}} {π : U ⟶ X} {h : K ⊗ Δ[1] ⟶ X} {y : X _⦋0⦌}
  (hy : ι₁ ≫ h = const y)

variable (π) in
/-- The family of paths `Φ` over `k`, ending in `σ` on `M`, has a filler on `N` ending in `σ`
after transport along finitely many edges of the base. -/
def Fills (i : M ⟶ N) (σ : N ⟶ U) (k : K _⦋0⦌) (Φ : M ⊗ Δ[1] ⟶ U) : Prop :=
  ∃ (hσ : σ ≫ π = const y) (hΦ : IsPath π h (const k) Φ),
    Eventual.Solvable (endMap hy) i (toEndFibre σ hσ) k (mkPath (const k) Φ hΦ)

variable {hy} {i : M ⟶ N} {σ : N ⟶ U} {k k' : K _⦋0⦌}

/-- A problem with a filler is filled. -/
theorem Fills.base (Ψ : N ⊗ Δ[1] ⟶ U) (hΨ : IsPath π h (const k) Ψ) (hΨσ : ι₁ ≫ Ψ = σ) :
    Fills π hy i σ k (i ▷ Δ[1] ≫ Ψ) := by
  subst hΨσ
  refine ⟨hΨ.end_comp hy, by simpa using hΨ.restrict i, ?_⟩
  have e : i ≫ mkPath (const k) Ψ hΨ =
      mkPath (const k) (i ▷ Δ[1] ≫ Ψ) (by simpa using hΨ.restrict i) := by
    rw [comp_mkPath]
    exact mkPath_congr (comp_const _ _) rfl _
  rw [← e]
  exact .base _ (endMap_eq hy (by rw [legPathMap_mkPath, pullback.lift_fst]) (pathShape_mkPath hΨ))

/-- A problem is filled if its transport along an edge is. -/
theorem Fills.step (e : SSet.Edge k k') (H : (M ⊗ Δ[1]) ⊗ Δ[1] ⟶ U)
    (hH : IsPath π h (snd _ _ ≫ e.toMap) H) (hHσ : ι₁ ≫ H = fst _ _ ≫ i ≫ σ)
    (hs : Fills π hy i σ k' ((ι₁ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ H)) :
    Fills π hy i σ k ((ι₀ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ H) := by
  obtain ⟨hσ, hΦ', hs⟩ := hs
  have h₀ : IsPath π h (const k) ((ι₀ : M ⟶ M ⊗ Δ[1]) ▷ Δ[1] ≫ H) := by
    have := hH.restrict (ι₀ : M ⟶ M ⊗ Δ[1])
    rwa [Edge.ι₀_snd_toMap] at this
  refine ⟨hσ, h₀, .step e (mkPath _ H hH) ?_ ?_ ?_⟩
  · exact endMap_eq hy (by rw [legPathMap_mkPath, hHσ, Category.assoc, Category.assoc,
      pullback.lift_fst]) (pathShape_mkPath hH)
  · rw [comp_mkPath]
    exact mkPath_congr (Edge.ι₀_snd_toMap e M) rfl _
  · rw [comp_mkPath, mkPath_congr (Edge.ι₁_snd_toMap e M) rfl]
    exact hs

/-- A transport of a family of paths along an edge, with constant end. -/
theorem exists_transport_path (hy : ι₁ ≫ h = const y) (hπ : leftFibrations π) {A : SSet.{u}}
    (e : SSet.Edge k k') (Φ : A ⊗ Δ[1] ⟶ U) (hΦ : IsPath π h (const k) Φ) :
    ∃ H : (A ⊗ Δ[1]) ⊗ Δ[1] ⟶ U, IsPath π h (snd _ _ ≫ e.toMap) H ∧
      (ι₀ : A ⟶ A ⊗ Δ[1]) ▷ Δ[1] ≫ H = Φ ∧ ι₁ ≫ H = fst _ _ ≫ ι₁ ≫ Φ := by
  have hz := leftFibrations_legPullback π h hπ
  obtain ⟨H, hH, h₀⟩ := Eventual.exists_transport
    (Eventual.leftFibrations_pathEnd (isPullback_legEndIncl (π := π) hy) hz) (mkPath _ Φ hΦ)
    (endMap_eq hy (σ := toEndFibre (ι₁ ≫ Φ) (hΦ.end_comp hy))
      (by rw [legPathMap_mkPath, pullback.lift_fst]) (pathShape_mkPath hΦ)) e
  obtain ⟨he, hs⟩ := ι₁_legPathMap_of_endMap hy hH
  refine ⟨legPathMap H, by have := isPath_legPathMap (π := π) H; rwa [IsPath, hs] at this, ?_,
    by rw [he, Category.assoc, pullback.lift_fst]⟩
  rw [legPathMap, Eventual.pathEval_naturality_assoc, h₀]
  exact legPathMap_mkPath hΦ

/-- Subtracting a filled family does not affect whether a problem is filled. -/
theorem Fills.sub (G : SubtractionOver π) (hπ : leftFibrations π) {Φ : M ⊗ Δ[1] ⟶ U}
    (hs : Fills π hy i σ k Φ) (Ψ : N ⊗ Δ[1] ⟶ U) (hΨ : IsPath π h (const k) Ψ) :
    ∃ h₁ h₂, Fills π hy i (G.subHom σ (ι₁ ≫ Ψ) h₁) k (G.subHom Φ (i ▷ Δ[1] ≫ Ψ) h₂) := by
  obtain ⟨hσ, hΦ, hs⟩ := hs
  have key : ∀ (k : K _⦋0⦌) (u : M ⟶ Eventual.pathSpace (legPullback π h)),
      Eventual.Solvable (endMap hy) i (toEndFibre σ hσ) k u →
      ∀ (Ψ : N ⊗ Δ[1] ⟶ U), IsPath π h (const k) Ψ → ∀ (τ : N ⟶ U), ι₁ ≫ Ψ = τ →
        ∃ h₁ h₂, Fills π hy i (G.subHom σ τ h₁) k (G.subHom (legPathMap u) (i ▷ Δ[1] ≫ Ψ) h₂) := by
    intro k u hu
    induction hu with
    | @base k w hw =>
      intro Ψ hΨ τ hτ
      obtain ⟨he, hs⟩ := ι₁_legPathMap_of_endMap hy hw
      have hw' : IsPath π h (const k) (legPathMap w) := by
        have := isPath_legPathMap (π := π) w; rwa [IsPath, hs] at this
      have hov : legPathMap w ≫ π = Ψ ≫ π := by rw [hw', hΨ]
      have hp : legPathMap (i ≫ w) = i ▷ Δ[1] ≫ legPathMap w := by
        simp only [legPathMap, ← Eventual.pathEval_naturality, Category.assoc]
      refine ⟨by rw [hσ, ← hτ, hΨ.end_comp hy],
        by rw [hp, Category.assoc, hov, Category.assoc], ?_⟩
      have := Fills.base (hy := hy) (i := i) (k := k) (G.subHom (legPathMap w) Ψ hov)
        (by rw [IsPath, G.subHom_comp]; exact hw') rfl
      rw [G.comp_subHom, G.comp_subHom, G.subHom_congr (he.trans (pullback.lift_fst _ _ _)) hτ]
        at this
      simpa only [G.subHom_congr hp rfl] using this
    | @step k k' u e H hH h₀ _ ih =>
      intro Ψ hΨ τ hτ
      obtain ⟨hHe, hHs⟩ := ι₁_legPathMap_of_endMap hy hH
      have hH' : IsPath π h (snd _ _ ≫ e.toMap) (legPathMap H) := by
        have := isPath_legPathMap (π := π) H; rwa [IsPath, hHs] at this
      obtain ⟨T, hT, hT₀, hT₁⟩ := exists_transport_path hy hπ e Ψ hΨ
      have hT' := hT.restrict (i ▷ Δ[1])
      rw [whiskerRight_snd_assoc] at hT'
      have hov : legPathMap H ≫ π = ((i ▷ Δ[1]) ▷ Δ[1] ≫ T) ≫ π := by rw [hH', hT']
      have hT₁' : IsPath π h (const k') ((ι₁ : N ⟶ N ⊗ Δ[1]) ▷ Δ[1] ≫ T) := by
        have := hT.restrict (ι₁ : N ⟶ N ⊗ Δ[1])
        rwa [Edge.ι₁_snd_toMap] at this
      obtain ⟨h₁, h₂, ih⟩ := ih _ hT₁' τ
        (by rw [← Category.assoc, ι₁_comp, Category.assoc, hT₁, ι₁_fst_assoc, hτ])
      have hp : ∀ j : M ⟶ M ⊗ Δ[1], legPathMap (j ≫ H) = j ▷ Δ[1] ≫ legPathMap H := fun j ↦ by
        simp only [legPathMap, ← Eventual.pathEval_naturality, Category.assoc]
      have hW : IsPath π h (snd _ _ ≫ e.toMap)
          (G.subHom (legPathMap H) ((i ▷ Δ[1]) ▷ Δ[1] ≫ T) hov) := by
        rw [IsPath, G.subHom_comp]; exact hH'
      have := Fills.step (hy := hy) (i := i) (σ := G.subHom σ τ h₁) e _ hW (by
          rw [G.comp_subHom, G.comp_subHom, G.comp_subHom]
          refine G.subHom_congr ?_ ?_ _
          · rw [hHe, Category.assoc, Category.assoc, pullback.lift_fst]
          · rw [← Category.assoc, ι₁_comp, Category.assoc, hT₁, whiskerRight_fst_assoc, hτ]) (by
          rw [G.comp_subHom]
          convert ih using 2
          · exact (hp ι₁).symm
          · rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ι₁_comp])
      refine ⟨h₁, ?_, ?_⟩
      · rw [← h₀, hp, Category.assoc, hH', Category.assoc, hΨ, ← comp_whiskerRight_assoc,
          ← comp_whiskerRight_assoc, Edge.ι₀_snd_toMap, comp_const]
      rw [G.comp_subHom] at this
      convert this using 2
      · rw [← h₀, hp]
      · rw [← comp_whiskerRight_assoc, ι₀_comp, comp_whiskerRight_assoc, hT₀]
  obtain ⟨h₁, h₂, h'⟩ := key k _ hs Ψ hΨ _ rfl
  exact ⟨h₁, by rw [hΦ, Category.assoc, hΨ, ← comp_whiskerRight_assoc, comp_const],
    by simpa only [legPathMap_mkPath] using h'⟩

end InfinityCat
