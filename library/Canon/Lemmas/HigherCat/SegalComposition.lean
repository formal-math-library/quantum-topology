import Canon.Lemmas.HigherCat.KanFibration

/-!
# Composition in a Segal space

Lemmas on homotopy fibre products of Kan complexes leading to the fact that composition in a
Segal space is well defined on homotopy classes of arrows: over every triple of objects, a
composition witness is determined up to homotopy by its two short edges.

The route is the following. Homotopy fibre products are invariant under weak homotopy
equivalences of Kan complexes in both variables, and a strict pullback along a Kan fibration is
a homotopy pullback. A weak homotopy equivalence between Kan fibrations over the same base
induces weak homotopy equivalences on all base changes, in particular on fibres. Replacing the
end-point maps of the space of arrows by path fibrations, the Segal condition at level `2` says
that the space of triangles is weakly equivalent to a base change of a product of two such
fibrations, and taking fibres over a triple of objects gives the result.

## Main statements

* `HigherCat.isWeakEquivalence_hoPullback_map`: invariance of homotopy fibre products.
* `HigherCat.isWeakEquivalence_hoPullback_lift_of_isPullback`: strict pullbacks along Kan
  fibrations are homotopy pullbacks.
* `HigherCat.isWeakEquivalence_lift_hoPullback_map_δ`: triangles over three objects of a Segal
  space are determined up to homotopy by their two short edges.
* `HigherCat.existsUnique_exists_π₀_mk_app_eq`: the resulting operation on path components.
* `HigherCat.exists_app_hoPullback_map_eq_of_σ_zero`,
  `HigherCat.exists_app_hoPullback_map_eq_of_σ_one`: the degenerate triangles on an arrow are
  composition witnesses with an identity arrow, when level `0` is a Kan complex.
* `HigherCat.isWeakEquivalence_hoPullback_lift_of_isWeakEquivalence`: a commuting square of Kan
  complexes with two parallel weak homotopy equivalences is a homotopy pullback square.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory MonoidalClosed Limits
  HomotopicalAlgebra SSet.modelCategoryQuillen Opposite

namespace HigherCat

variable {E E' B F F' X X' Y Y' Z : SSet.{u}}

/-! ### Homotopy fibre products and strict pullbacks along Kan fibrations -/

/-- The homotopy fibre product of `f` and `g'` is the pullback along `b` of the homotopy fibre
product of `f` and `g`, when `g'` is the composite of `b` and `g`. -/
theorem isPullback_hoPullback_map_snd_of_eq (b : Y' ⟶ Y) (f : X ⟶ Z) (g : Y ⟶ Z) {g' : Y' ⟶ Z}
    (hg : g' ≫ 𝟙 Z = b ≫ g) :
    IsPullback (hoPullback.map (f := f) (g := g') (f' := f) (g' := g) (𝟙 X) b (𝟙 Z) (by simp) hg)
      (hoPullback.snd f g') (hoPullback.snd f g) b := by
  obtain rfl : g' = b ≫ g := by rw [← hg, Category.comp_id]
  exact isPullback_hoPullback_map_snd b f g

/-- Invariance of the homotopy fibre product in its second variable. Let `b : Y' ⟶ Y` be a weak
homotopy equivalence between Kan complexes, and let `f : X ⟶ Z` and `g : Y ⟶ Z` be maps with
`X` and `Z` Kan complexes. Then the induced map from the homotopy fibre product of `f` and
`b ≫ g` to that of `f` and `g` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_map_snd {b : Y' ⟶ Y} (hb : IsWeakEquivalence b)
    (f : X ⟶ Z) (g : Y ⟶ Z) [SSet.KanComplex X] [SSet.KanComplex Y'] [SSet.KanComplex Y]
    [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.map (f := f) (g := b ≫ g) (f' := f) (g' := g) (𝟙 X) b (𝟙 Z)
      (by simp) (by simp)) := by
  obtain ⟨c, hbc, hcb⟩ := hb.exists_homotopyInverse
  have := fibration_hoPullback_snd f g
  exact isWeakEquivalence_of_isPullback_of_homotopyInverse c hbc hcb
    (isPullback_hoPullback_map_snd b f g)

/-- Invariance of the homotopy fibre product in both variables: weak homotopy equivalences
`α : X' ⟶ X` and `β : Y' ⟶ Y` of Kan complexes over a Kan complex `Z` induce a weak homotopy
equivalence of homotopy fibre products. -/
theorem isWeakEquivalence_hoPullback_map {α : X' ⟶ X} {β : Y' ⟶ Y} (hα : IsWeakEquivalence α)
    (hβ : IsWeakEquivalence β) {f' : X' ⟶ Z} {g' : Y' ⟶ Z} {f : X ⟶ Z} {g : Y ⟶ Z}
    (hf : f' ≫ 𝟙 Z = α ≫ f) (hg : g' ≫ 𝟙 Z = β ≫ g) [SSet.KanComplex X'] [SSet.KanComplex X]
    [SSet.KanComplex Y'] [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.map α β (𝟙 Z) hf hg) := by
  obtain rfl : f' = α ≫ f := by rw [← hf, Category.comp_id]
  obtain rfl : g' = β ≫ g := by rw [← hg, Category.comp_id]
  have h₁ := isWeakEquivalence_hoPullback_map_fst hα f (β ≫ g)
  have h₂ := isWeakEquivalence_hoPullback_map_snd hβ f g
  have e : hoPullback.map α β (𝟙 Z) hf hg =
      hoPullback.map (f := α ≫ f) (g := β ≫ g) (f' := f) (g' := β ≫ g) α (𝟙 Y') (𝟙 Z)
          (by simp) (by simp) ≫
        hoPullback.map (f := f) (g := β ≫ g) (f' := f) (g' := g) (𝟙 X) β (𝟙 Z)
          (by simp) (by simp) :=
    hoPullback.hom_ext (by simp) (by simp) (by simp)
  rw [e]
  exact h₁.comp h₂

/-- A strict pullback along a Kan fibration is a homotopy pullback: if `p : E ⟶ B` is a Kan
fibration and `F` is the pullback of `p` along `g : Y ⟶ B`, the comparison map from `F` to the
homotopy fibre product of `g` and `p` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_lift_of_isPullback {p : E ⟶ B} [Fibration p] {g : Y ⟶ B}
    {k : F ⟶ E} {q : F ⟶ Y} (sq : IsPullback k q p g) :
    IsWeakEquivalence (hoPullback.lift (a := q) (b := k) (f := g) (g := p) sq.w.symm) := by
  have key : ∀ (p' : E ⟶ B) (hp : p' = p ≫ 𝟙 B) (w : q ≫ g = k ≫ p'),
      IsWeakEquivalence (hoPullback.lift (a := q) (b := k) (f := g) (g := p') w) := by
    intro p' hp w
    subst hp
    have sqP := isPullback_hoPullback_map_snd p g (𝟙 B)
    have : Fibration (hoPullback.map (f := g) (g := p ≫ 𝟙 B) (f' := g) (g' := 𝟙 B) (𝟙 Y) p (𝟙 B)
        (by simp) (by simp)) := fibration_of_isPullback sqP.flip
    have hcomm : hoPullback.lift (a := q) (b := k) (f := g) (g := p ≫ 𝟙 B) w ≫
          hoPullback.map (f := g) (g := p ≫ 𝟙 B) (f' := g) (g' := 𝟙 B) (𝟙 Y) p (𝟙 B)
            (by simp) (by simp) =
        q ≫ hoPullback.lift (a := 𝟙 Y) (b := g) (f := g) (g := 𝟙 B) (by simp) := by
      rw [hoPullback.lift_map, hoPullback.comp_lift]
      exact hoPullback.lift_congr _ rfl sq.w
    have sqL : IsPullback (hoPullback.lift (a := q) (b := k) (f := g) (g := p ≫ 𝟙 B) w) q
        (hoPullback.map (f := g) (g := p ≫ 𝟙 B) (f' := g) (g' := 𝟙 B) (𝟙 Y) p (𝟙 B)
          (by simp) (by simp))
        (hoPullback.lift (a := 𝟙 Y) (b := g) (f := g) (g := 𝟙 B) (by simp)) := by
      refine IsPullback.of_right ?_ hcomm sqP.flip
      rw [hoPullback.lift_snd, hoPullback.lift_snd]
      exact sq
    refine isWeakEquivalence_of_isPullback_of_homotopyInverse (hoPullback.fst g (𝟙 B)) ?_ ?_ sqL
    · rw [hoPullback.lift_fst]
    · refine HomotopyClass.mk_eq_of_homotopy
        { h := hoPullback.deformation g
          h₀ := hoPullback.ι₀_deformation g
          h₁ := hoPullback.ι₁_deformation g
          rel := ?_ }
      ext _ ⟨⟨_, hx⟩, _⟩
      simp at hx
  exact key p (Category.comp_id p).symm _

/-- A weak homotopy equivalence between Kan fibrations over the same base induces weak homotopy
equivalences between their base changes. Let `p : E ⟶ B` and `p' : E' ⟶ B` be Kan fibrations
of Kan complexes and `φ : E' ⟶ E` a weak homotopy equivalence over `B`. For a map `g : Y ⟶ B`
from a Kan complex, any map from the pullback of `p'` along `g` to the pullback of `p` along `g`
that is compatible with `φ` and with the projections to `Y` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isPullback_of_isPullback {p : E ⟶ B} {p' : E' ⟶ B} [Fibration p]
    [Fibration p'] {φ : E' ⟶ E} (hφ : IsWeakEquivalence φ) (hp : φ ≫ p = p') {g : Y ⟶ B}
    {k : F ⟶ E} {q : F ⟶ Y} {k' : F' ⟶ E'} {q' : F' ⟶ Y} (sq : IsPullback k q p g)
    (sq' : IsPullback k' q' p' g) {ψ : F' ⟶ F} (hk : ψ ≫ k = k' ≫ φ) (hq : ψ ≫ q = q')
    [SSet.KanComplex E] [SSet.KanComplex E'] [SSet.KanComplex Y] [SSet.KanComplex B] :
    IsWeakEquivalence ψ := by
  subst hp
  have h := isWeakEquivalence_hoPullback_lift_of_isPullback sq
  have h' := isWeakEquivalence_hoPullback_lift_of_isPullback sq'
  have hμ := isWeakEquivalence_hoPullback_map_snd hφ g p
  have e : ψ ≫ hoPullback.lift (a := q) (b := k) (f := g) (g := p) sq.w.symm =
      hoPullback.lift (a := q') (b := k') (f := g) (g := φ ≫ p) sq'.w.symm ≫
        hoPullback.map (f := g) (g := φ ≫ p) (f' := g) (g' := p) (𝟙 Y) φ (𝟙 B)
          (by simp) (by simp) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    exact hoPullback.lift_congr _ (by rw [hq, Category.comp_id]) hk
  exact h.of_comp_right (e ▸ h'.comp hμ)

/-! ### Products -/

/-- The product of a Kan fibration with an identity map is a Kan fibration. -/
theorem fibration_whiskerRight (p : E ⟶ B) [Fibration p] (Y : SSet.{u}) : Fibration (p ▷ Y) := by
  have sq : IsPullback (fst E Y) (p ▷ Y) p (fst B Y) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift s.fst (s.snd ≫ snd B Y))
      ?_ ?_ ?_⟩⟩
    · intro s
      simp
    · intro s
      ext : 1
      · simpa using s.condition
      · simp
    · intro s m h₁ h₂
      ext : 1
      · simpa using h₁
      · have := congrArg (· ≫ snd B Y) h₂
        simpa using this
  exact fibration_of_isPullback sq

/-- The product of an identity map with a Kan fibration is a Kan fibration. -/
theorem fibration_whiskerLeft (X : SSet.{u}) (p : E ⟶ B) [Fibration p] : Fibration (X ◁ p) := by
  have sq : IsPullback (snd X E) (X ◁ p) p (snd X B) := by
    refine ⟨⟨by simp⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => lift (s.snd ≫ fst X B) s.fst)
      ?_ ?_ ?_⟩⟩
    · intro s
      simp
    · intro s
      ext : 1
      · simp
      · simpa using s.condition
    · intro s m h₁ h₂
      ext : 1
      · have := congrArg (· ≫ fst X B) h₂
        simpa using this
      · simpa using h₁
  exact fibration_of_isPullback sq

/-- The product of two Kan fibrations is a Kan fibration. -/
theorem fibration_tensorHom {E₁ B₁ E₂ B₂ : SSet.{u}} (p₁ : E₁ ⟶ B₁) (p₂ : E₂ ⟶ B₂) [Fibration p₁]
    [Fibration p₂] : Fibration (p₁ ⊗ₘ p₂) := by
  have := fibration_whiskerRight p₁ E₂
  have := fibration_whiskerLeft B₁ p₂
  rw [tensorHom_def]
  infer_instance

/-- The point is a Kan complex. -/
theorem kanComplex_stdSimplex_zero : SSet.KanComplex (Δ[0] : SSet.{u}) :=
  (isFibrant_iff_of_isTerminal (𝟙 _) SSet.stdSimplex.isTerminalObj₀).2 inferInstance

/-- Two vertices of a product of simplicial sets lie in the same path component as soon as
their components do. -/
theorem π₀_mk_prod_eq {A B : SSet.{u}} {a a' : A _⦋0⦌} {b b' : B _⦋0⦌}
    (ha : SSet.π₀.mk a = SSet.π₀.mk a') (hb : SSet.π₀.mk b = SSet.π₀.mk b') :
    SSet.π₀.mk (X := A ⊗ B) (a, b) = SSet.π₀.mk (X := A ⊗ B) (a', b') := by
  have h₁ : ∀ c : A _⦋0⦌, (lift (𝟙 A) (SSet.const b) : A ⟶ A ⊗ B).app (op ⦋0⦌) c = (c, b) := by
    intro c
    have : (SSet.const b : A ⟶ B).app (op ⦋0⦌) c = b := by simp
    exact Prod.ext rfl this
  have h₂ : ∀ c : B _⦋0⦌, (lift (SSet.const a') (𝟙 B) : B ⟶ A ⊗ B).app (op ⦋0⦌) c = (a', c) := by
    intro c
    have : (SSet.const a' : B ⟶ A).app (op ⦋0⦌) c = a' := by simp
    exact Prod.ext this rfl
  have e₁ := congrArg (SSet.mapπ₀ (lift (𝟙 A) (SSet.const b) : A ⟶ A ⊗ B)) ha
  have e₂ := congrArg (SSet.mapπ₀ (lift (SSet.const a') (𝟙 B) : B ⟶ A ⊗ B)) hb
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, h₁, h₁] at e₁
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, h₂, h₂] at e₂
  exact e₁.trans e₂

/-- The product of two fibres is the fibre of the product: if `F₁` is the fibre of
`p₁ : E₁ ⟶ B₁` over a point `g₁` and `F₂` the fibre of `p₂ : E₂ ⟶ B₂` over a point `g₂`, then
`F₁ ⊗ F₂` is the fibre of `p₁ ⊗ₘ p₂` over the point `(g₁, g₂)`. -/
theorem isPullback_tensorHom_of_isPullback {E₁ B₁ E₂ B₂ F₁ F₂ : SSet.{u}} {p₁ : E₁ ⟶ B₁}
    {p₂ : E₂ ⟶ B₂} {g₁ : Δ[0] ⟶ B₁} {g₂ : Δ[0] ⟶ B₂} {j₁ : F₁ ⟶ E₁} {j₂ : F₂ ⟶ E₂}
    {q₁ : F₁ ⟶ Δ[0]} {q₂ : F₂ ⟶ Δ[0]} (sq₁ : IsPullback j₁ q₁ p₁ g₁)
    (sq₂ : IsPullback j₂ q₂ p₂ g₂) (q : F₁ ⊗ F₂ ⟶ Δ[0]) :
    IsPullback (j₁ ⊗ₘ j₂) q (p₁ ⊗ₘ p₂) (lift g₁ g₂) := by
  have hpt : ∀ {K : SSet.{u}} (a b : K ⟶ Δ[0]), a = b := fun a b =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext a b
  have w : (j₁ ⊗ₘ j₂) ≫ (p₁ ⊗ₘ p₂) = q ≫ lift g₁ g₂ := by
    ext : 1
    · rw [Category.assoc, tensorHom_fst, tensorHom_fst_assoc, sq₁.w, Category.assoc, lift_fst,
        ← Category.assoc, hpt (fst F₁ F₂ ≫ q₁) q]
    · rw [Category.assoc, tensorHom_snd, tensorHom_snd_assoc, sq₂.w, Category.assoc, lift_snd,
        ← Category.assoc, hpt (snd F₁ F₂ ≫ q₂) q]
  refine ⟨⟨w⟩, ⟨PullbackCone.IsLimit.mk _
    (fun s => lift
      (sq₁.lift (s.fst ≫ fst E₁ E₂) s.snd (by
        have := congrArg (· ≫ fst B₁ B₂) s.condition
        simpa using this))
      (sq₂.lift (s.fst ≫ snd E₁ E₂) s.snd (by
        have := congrArg (· ≫ snd B₁ B₂) s.condition
        simpa using this))) ?_ ?_ ?_⟩⟩
  · intro s
    ext : 1 <;> simp
  · intro s
    exact hpt _ _
  · intro s m h₁ h₂
    ext : 1
    · rw [lift_fst]
      refine sq₁.hom_ext ?_ (hpt _ _)
      rw [IsPullback.lift_fst, ← h₁]
      simp
    · rw [lift_snd]
      refine sq₂.hom_ext ?_ (hpt _ _)
      rw [IsPullback.lift_fst, ← h₁]
      simp

/-! ### Homotopy fibres of a map into a product of path fibrations -/

section fibrewise

variable {W X₁ X₂ B₁ B₂ : SSet.{u}} [SSet.KanComplex W] [SSet.KanComplex X₁]
  [SSet.KanComplex X₂] [SSet.KanComplex B] [SSet.KanComplex B₁] [SSet.KanComplex B₂]

/-- Homotopy fibres of a map that is, up to weak homotopy equivalence, a base change of a
product. Let `e₁ : X₁ ⟶ B₁`, `e₂ : X₂ ⟶ B₂` and `v : W ⟶ B` be maps of Kan complexes, with maps
`d₁ : W ⟶ X₁`, `d₂ : W ⟶ X₂` covering maps `β₁ : B ⟶ B₁`, `β₂ : B ⟶ B₂`. Replace `e₁` and `e₂`
by their path fibrations, and suppose that the induced map `σ` from `W` to the base change of
the product of these two fibrations along `(β₁, β₂)` is a weak homotopy equivalence. Then, for
every point `b` of `B`, the map from the homotopy fibre of `v` over `b` to the product of the
homotopy fibres of `e₁` over `β₁ b` and of `e₂` over `β₂ b` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_lift_hoPullback_map_of_isWeakEquivalence {e₁ : X₁ ⟶ B₁} {e₂ : X₂ ⟶ B₂}
    {v : W ⟶ B} {β₁ : B ⟶ B₁} {β₂ : B ⟶ B₂} {d₁ : W ⟶ X₁} {d₂ : W ⟶ X₂}
    (h₁ : v ≫ β₁ = d₁ ≫ e₁) (h₂ : v ≫ β₂ = d₂ ≫ e₂)
    (σ : W ⟶ pullback (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂)) (lift β₁ β₂))
    (hσ₁ : σ ≫ pullback.fst _ _ =
      lift (d₁ ≫ hoPullback.lift (a := 𝟙 X₁) (b := e₁) (f := e₁) (g := 𝟙 B₁) (by simp))
        (d₂ ≫ hoPullback.lift (a := 𝟙 X₂) (b := e₂) (f := e₂) (g := 𝟙 B₂) (by simp)))
    (hσ₂ : σ ≫ pullback.snd _ _ = v) (hσ : IsWeakEquivalence σ)
    {b : Δ[0] ⟶ B} {b₁ : Δ[0] ⟶ B₁} {b₂ : Δ[0] ⟶ B₂} (hb₁ : b ≫ β₁ = 𝟙 Δ[0] ≫ b₁)
    (hb₂ : b ≫ β₂ = 𝟙 Δ[0] ≫ b₂) :
    IsWeakEquivalence (lift (hoPullback.map d₁ (𝟙 Δ[0]) β₁ h₁ hb₁)
      (hoPullback.map d₂ (𝟙 Δ[0]) β₂ h₂ hb₂) :
        hoPullback v b ⟶ hoPullback e₁ b₁ ⊗ hoPullback e₂ b₂) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := kanComplex_tensor B₁ B₂
  have := fibration_hoPullback_snd e₁ (𝟙 B₁)
  have := fibration_hoPullback_snd e₂ (𝟙 B₂)
  have := fibration_hoPullback_snd v (𝟙 B)
  have := fibration_tensorHom (hoPullback.snd e₁ (𝟙 B₁)) (hoPullback.snd e₂ (𝟙 B₂))
  have sqE := IsPullback.of_hasPullback
    (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂)) (lift β₁ β₂)
  have : Fibration (pullback.snd (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂))
      (lift β₁ β₂)) := fibration_of_isPullback sqE
  have : SSet.KanComplex (pullback (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂))
      (lift β₁ β₂)) := isFibrant_of_fibration (pullback.snd _ _)
  have : SSet.KanComplex (hoPullback v (𝟙 B)) := kanComplex_hoPullback _ _
  -- the map of path fibrations over `B`
  have w : lift (hoPullback.map (f := v) (g := 𝟙 B) (f' := e₁) (g' := 𝟙 B₁) d₁ β₁ β₁ h₁ (by simp))
        (hoPullback.map (f := v) (g := 𝟙 B) (f' := e₂) (g' := 𝟙 B₂) d₂ β₂ β₂ h₂ (by simp)) ≫
        (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂)) =
      hoPullback.snd v (𝟙 B) ≫ lift β₁ β₂ := by
    ext : 1 <;> simp
  have hΨ : IsWeakEquivalence (pullback.lift _ _ w) := by
    refine (isWeakEquivalence_hoPullback_lift_id v).of_comp_left ?_
    have e : hoPullback.lift (a := 𝟙 W) (b := v) (f := v) (g := 𝟙 B) (by simp) ≫
        pullback.lift _ _ w = σ := by
      apply pullback.hom_ext
      · rw [Category.assoc, pullback.lift_fst, hσ₁]
        ext : 1
        · rw [Category.assoc, lift_fst, lift_fst, hoPullback.lift_map, hoPullback.comp_lift]
          exact hoPullback.lift_congr _ (by simp) h₁
        · rw [Category.assoc, lift_snd, lift_snd, hoPullback.lift_map, hoPullback.comp_lift]
          exact hoPullback.lift_congr _ (by simp) h₂
      · rw [Category.assoc, pullback.lift_snd, hoPullback.lift_snd, hσ₂]
    rw [e]
    exact hσ
  -- the fibres over `b`
  have hpt : ∀ {K : SSet.{u}} (a c : K ⟶ Δ[0]), a = c := fun a c =>
    SSet.stdSimplex.isTerminalObj₀.hom_ext a c
  have hb : b ≫ lift β₁ β₂ = lift b₁ b₂ := by
    rw [comp_lift, hb₁, hb₂, Category.id_comp, Category.id_comp]
  have sq' := isPullback_hoPullback_map_snd_of_eq b v (𝟙 B) (g' := b) (by simp)
  have sq₁ := isPullback_hoPullback_map_snd_of_eq b₁ e₁ (𝟙 B₁) (g' := b₁) (by simp)
  have sq₂ := isPullback_hoPullback_map_snd_of_eq b₂ e₂ (𝟙 B₂) (g' := b₂) (by simp)
  have sqT := isPullback_tensorHom_of_isPullback sq₁ sq₂
    (fst (hoPullback e₁ b₁) (hoPullback e₂ b₂) ≫ hoPullback.snd e₁ b₁)
  have wk : (hoPullback.map (f := e₁) (g := b₁) (f' := e₁) (g' := 𝟙 B₁) (𝟙 X₁) b₁ (𝟙 B₁)
          (by simp) (by simp) ⊗ₘ
        hoPullback.map (f := e₂) (g := b₂) (f' := e₂) (g' := 𝟙 B₂) (𝟙 X₂) b₂ (𝟙 B₂)
          (by simp) (by simp)) ≫
        (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂)) =
      ((fst (hoPullback e₁ b₁) (hoPullback e₂ b₂) ≫ hoPullback.snd e₁ b₁) ≫ b) ≫
        lift β₁ β₂ := by
    rw [Category.assoc, hb]
    exact sqT.w
  have sq : IsPullback (pullback.lift _ _ wk)
      (fst (hoPullback e₁ b₁) (hoPullback e₂ b₂) ≫ hoPullback.snd e₁ b₁)
      (pullback.snd (hoPullback.snd e₁ (𝟙 B₁) ⊗ₘ hoPullback.snd e₂ (𝟙 B₂)) (lift β₁ β₂)) b := by
    refine IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sqE
    rw [pullback.lift_fst, hb]
    exact sqT
  refine isWeakEquivalence_of_isPullback_of_isPullback hΨ (pullback.lift_snd _ _ _) sq sq'
    ?_ (hpt _ _)
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst]
    ext : 1
    · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc, lift_fst]
      exact hoPullback.hom_ext (by simp) (by simp [hb₁]) (by simp)
    · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc, lift_snd]
      exact hoPullback.hom_ext (by simp) (by simp [hb₂]) (by simp)
  · simp only [Category.assoc, pullback.lift_snd, hoPullback.map_snd]
    simp only [← Category.assoc]
    exact congrArg (· ≫ b) (hpt _ _)

end fibrewise

/-! ### Gluing along a middle object -/

section spine

variable {W X₁ X₂ A M C : SSet.{u}} [SSet.KanComplex X₁] [SSet.KanComplex X₂]
  [SSet.KanComplex A] [SSet.KanComplex M] [SSet.KanComplex C]

/-- The strict fibre product of two path fibrations over a middle object is a homotopy fibre
product. Let `e₁ : X₁ ⟶ A ⊗ M` and `e₂ : X₂ ⟶ M ⊗ C` be maps of Kan complexes, and let
`d₁ : W ⟶ X₁` and `d₂ : W ⟶ X₂` be maps that agree in `M`, such that the comparison map from
`W` to the homotopy fibre product of `X₁` and `X₂` over `M` is a weak homotopy equivalence.
Replace `e₁` and `e₂` by their path fibrations. Then any map `σ` from `W` to the base change of
the product of these two fibrations along the map `A ⊗ (M ⊗ C) ⟶ (A ⊗ M) ⊗ (M ⊗ C)` repeating
the middle entry, with components induced by `d₁` and `d₂`, is a weak homotopy equivalence. -/
theorem isWeakEquivalence_of_isWeakEquivalence_hoPullback_lift {e₁ : X₁ ⟶ A ⊗ M}
    {e₂ : X₂ ⟶ M ⊗ C} {d₁ : W ⟶ X₁} {d₂ : W ⟶ X₂}
    {w : d₁ ≫ e₁ ≫ snd A M = d₂ ≫ e₂ ≫ fst M C} (hw : IsWeakEquivalence (hoPullback.lift w))
    (σ : W ⟶ pullback (hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
      (lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))))
    (hσ : σ ≫ pullback.fst _ _ =
      lift (d₁ ≫ hoPullback.lift (a := 𝟙 X₁) (b := e₁) (f := e₁) (g := 𝟙 (A ⊗ M)) (by simp))
        (d₂ ≫ hoPullback.lift (a := 𝟙 X₂) (b := e₂) (f := e₂) (g := 𝟙 (M ⊗ C)) (by simp))) :
    IsWeakEquivalence σ := by
  have := kanComplex_tensor A M
  have := kanComplex_tensor M C
  have : SSet.KanComplex (hoPullback e₁ (𝟙 (A ⊗ M))) := kanComplex_hoPullback _ _
  have : SSet.KanComplex (hoPullback e₂ (𝟙 (M ⊗ C))) := kanComplex_hoPullback _ _
  have := fibration_hoPullback_snd e₂ (𝟙 (M ⊗ C))
  have := fibration_fst M C
  have : Fibration (hoPullback.snd e₂ (𝟙 (M ⊗ C)) ≫ fst M C) := inferInstance
  -- the comparison map into the homotopy fibre product of the two path fibrations
  have hA := hw.comp (isWeakEquivalence_hoPullback_map (isWeakEquivalence_hoPullback_lift_id e₁)
    (isWeakEquivalence_hoPullback_lift_id e₂)
    (f' := e₁ ≫ snd A M) (g' := e₂ ≫ fst M C)
    (f := hoPullback.snd e₁ (𝟙 (A ⊗ M)) ≫ snd A M)
    (g := hoPullback.snd e₂ (𝟙 (M ⊗ C)) ≫ fst M C)
    (by rw [Category.comp_id, hoPullback.lift_snd_assoc])
    (by rw [Category.comp_id, hoPullback.lift_snd_assoc]))
  -- the base change is the strict fibre product of the two path fibrations
  have hP₁ : pullback.fst (hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
        (lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))) ≫
        fst _ _ ≫ hoPullback.snd e₁ (𝟙 (A ⊗ M)) =
      pullback.snd _ _ ≫ lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C) := by
    have := congrArg (· ≫ fst (A ⊗ M) (M ⊗ C)) (pullback.condition
      (f := hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
      (g := lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))))
    simpa using this
  have hP₂ : pullback.fst (hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
        (lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))) ≫
        snd _ _ ≫ hoPullback.snd e₂ (𝟙 (M ⊗ C)) =
      pullback.snd _ _ ≫ snd A (M ⊗ C) := by
    have := congrArg (· ≫ snd (A ⊗ M) (M ⊗ C)) (pullback.condition
      (f := hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
      (g := lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))))
    simpa using this
  have wB : (pullback.fst (hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
        (lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))) ≫ fst _ _) ≫
        hoPullback.snd e₁ (𝟙 (A ⊗ M)) ≫ snd A M =
      (pullback.fst _ _ ≫ snd _ _) ≫ hoPullback.snd e₂ (𝟙 (M ⊗ C)) ≫ fst M C := by
    rw [Category.assoc, reassoc_of% hP₁, Category.assoc, reassoc_of% hP₂, lift_snd]
  have sqB : IsPullback
      (pullback.fst (hoPullback.snd e₁ (𝟙 (A ⊗ M)) ⊗ₘ hoPullback.snd e₂ (𝟙 (M ⊗ C)))
        (lift (lift (fst A (M ⊗ C)) (snd A (M ⊗ C) ≫ fst M C)) (snd A (M ⊗ C))) ≫ fst _ _)
      (pullback.fst _ _ ≫ snd _ _) (hoPullback.snd e₁ (𝟙 (A ⊗ M)) ≫ snd A M)
      (hoPullback.snd e₂ (𝟙 (M ⊗ C)) ≫ fst M C) := by
    refine ⟨⟨wB⟩, ⟨PullbackCone.IsLimit.mk _ (fun s => pullback.lift (lift s.fst s.snd)
      (lift (s.fst ≫ hoPullback.snd e₁ (𝟙 (A ⊗ M)) ≫ fst A M)
        (s.snd ≫ hoPullback.snd e₂ (𝟙 (M ⊗ C)))) ?_) ?_ ?_ ?_⟩⟩
    · ext : 1
      · ext : 1
        · simp
        · simpa using s.condition
      · simp
    · intro s
      rw [pullback.lift_fst_assoc, lift_fst]
    · intro s
      rw [pullback.lift_fst_assoc, lift_snd]
    · intro s m h₁ h₂
      apply pullback.hom_ext
      · rw [pullback.lift_fst]
        ext : 1
        · rw [lift_fst, ← h₁, Category.assoc]
        · rw [lift_snd, ← h₂, Category.assoc]
      · rw [pullback.lift_snd]
        ext : 1
        · rw [lift_fst, ← h₁]
          have := congrArg (fun k => m ≫ k ≫ fst A M) hP₁
          simpa using this.symm
        · rw [lift_snd, ← h₂]
          have := congrArg (fun k => m ≫ k) hP₂
          simpa using this.symm
  have hκ := isWeakEquivalence_hoPullback_lift_of_isPullback sqB.flip
  refine hκ.of_comp_right ?_
  have e : σ ≫ hoPullback.lift sqB.flip.w.symm =
      hoPullback.lift w ≫ hoPullback.map
        (hoPullback.lift (a := 𝟙 X₁) (b := e₁) (f := e₁) (g := 𝟙 (A ⊗ M)) (by simp))
        (hoPullback.lift (a := 𝟙 X₂) (b := e₂) (f := e₂) (g := 𝟙 (M ⊗ C)) (by simp)) (𝟙 M)
        (by rw [Category.comp_id, hoPullback.lift_snd_assoc])
        (by rw [Category.comp_id, hoPullback.lift_snd_assoc]) := by
    rw [hoPullback.comp_lift, hoPullback.lift_map]
    refine hoPullback.lift_congr _ ?_ ?_
    · rw [reassoc_of% hσ, lift_fst]
    · rw [reassoc_of% hσ, lift_snd]
  rw [e]
  exact hA

end spine

/-! ### Composition in a Segal space -/

/-- Three maps `m₁`, `m₂`, `m₃` out of a simplicial set `K`, of which the first two together
induce a bijection from the path components of `K` to those of the product of their targets,
define an operation on path components: for all classes `u` and `v` there is exactly one class
`w` such that some vertex of `K` is sent into `u`, `v` and `w` by the three maps. -/
theorem existsUnique_exists_π₀_mk_app_eq {K M₁ M₂ M₃ : SSet.{u}} (m₁ : K ⟶ M₁) (m₂ : K ⟶ M₂)
    (m₃ : K ⟶ M₃) (h : Function.Bijective (SSet.mapπ₀ (lift m₁ m₂))) (u : SSet.π₀ M₁)
    (v : SSet.π₀ M₂) :
    ∃! w : SSet.π₀ M₃, ∃ t : K _⦋0⦌, SSet.π₀.mk (m₁.app (op ⦋0⦌) t) = u ∧
      SSet.π₀.mk (m₂.app (op ⦋0⦌) t) = v ∧ SSet.π₀.mk (m₃.app (op ⦋0⦌) t) = w := by
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective u
  obtain ⟨c, rfl⟩ := SSet.π₀.mk_surjective v
  obtain ⟨τ, hτ⟩ := h.2 (SSet.π₀.mk (X := M₁ ⊗ M₂) (a, c))
  obtain ⟨t, rfl⟩ := SSet.π₀.mk_surjective τ
  have e₁ : SSet.π₀.mk (m₁.app (op ⦋0⦌) t) = SSet.π₀.mk a := by
    have := congrArg (SSet.mapπ₀ (fst M₁ M₂)) hτ
    rw [← SSet.mapπ₀_comp_apply, lift_fst, SSet.mapπ₀_mk] at this
    exact this
  have e₂ : SSet.π₀.mk (m₂.app (op ⦋0⦌) t) = SSet.π₀.mk c := by
    have := congrArg (SSet.mapπ₀ (snd M₁ M₂)) hτ
    rw [← SSet.mapπ₀_comp_apply, lift_snd, SSet.mapπ₀_mk] at this
    exact this
  refine ⟨SSet.π₀.mk (m₃.app (op ⦋0⦌) t), ⟨t, e₁, e₂, rfl⟩, ?_⟩
  rintro w' ⟨t', h₁, h₂, rfl⟩
  have ht : SSet.π₀.mk t' = SSet.π₀.mk t := by
    apply h.1
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    exact π₀_mk_prod_eq (h₁.trans e₁.symm) (h₂.trans e₂.symm)
  have := congrArg (SSet.mapπ₀ m₃) ht
  rwa [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this

section segal

variable (S : SimplicialObject SSet.{u}) [SSet.KanComplex (S _⦋0⦌)] [SSet.KanComplex (S _⦋1⦌)]
  [SSet.KanComplex (S _⦋2⦌)]

/-- Composition witnesses of a Segal space are determined, up to homotopy, by their two short
edges. Let `S` be a simplicial space whose levels `0`, `1` and `2` are Kan complexes and whose
level `2` is the homotopy fibre product of two copies of level `1` over level `0`. Then, over
every triple of points of `S_0`, the map from the homotopy fibre of the space of triangles to
the product of the homotopy fibres of the space of arrows over the first two and over the last
two points, sending a triangle to its edges `d₂` and `d₀`, is a weak homotopy equivalence. -/
theorem isWeakEquivalence_lift_hoPullback_map_δ
    {w : S.δ (2 : Fin 3) ≫ S.δ (0 : Fin 2) = S.δ (0 : Fin 3) ≫ S.δ (1 : Fin 2)}
    (hS : IsWeakEquivalence (hoPullback.lift w))
    {b : Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)} {b₁ b₂ : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌}
    (h₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫
        lift (fst _ _) (snd _ _ ≫ fst _ _) =
      S.δ 2 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₂ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ snd _ _ =
      S.δ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (hb₁ : b ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) = 𝟙 Δ[0] ≫ b₁)
    (hb₂ : b ≫ snd _ _ = 𝟙 Δ[0] ≫ b₂) :
    IsWeakEquivalence (lift (hoPullback.map (S.δ 2) (𝟙 Δ[0]) _ h₁ hb₁)
      (hoPullback.map (S.δ 0) (𝟙 Δ[0]) _ h₂ hb₂)) := by
  have := kanComplex_tensor (S _⦋0⦌) (S _⦋0⦌)
  have := kanComplex_tensor (S _⦋0⦌) (S _⦋0⦌ ⊗ S _⦋0⦌)
  have hδ₀ : S.δ (0 : Fin 2) = lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ snd _ _ := by
    have e : SimplexCategory.δ (0 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext i; fin_cases i; rfl
    rw [lift_snd, SimplicialObject.δ, e]
  have hδ₁ : S.δ (1 : Fin 2) = lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
      (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ fst _ _ := by
    have e : SimplexCategory.δ (1 : Fin 2) = SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
      ext i; fin_cases i; rfl
    rw [lift_fst, SimplicialObject.δ, e]
  have key : ∀ (f g : S _⦋1⦌ ⟶ S _⦋0⦌) (_ : S.δ (0 : Fin 2) = f) (_ : S.δ (1 : Fin 2) = g)
      (w' : S.δ (2 : Fin 3) ≫ f = S.δ (0 : Fin 3) ≫ g),
      IsWeakEquivalence (hoPullback.lift w') := by
    intro f g hf hg w'
    subst hf hg
    exact hS
  have hw := key _ _ hδ₀ hδ₁ (by rw [← hδ₀, ← hδ₁]; exact w)
  have hσ := isWeakEquivalence_of_isWeakEquivalence_hoPullback_lift hw
    (pullback.lift
      (lift (S.δ 2 ≫ hoPullback.lift (a := 𝟙 (S _⦋1⦌)) (f := lift
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (g := 𝟙 _) (by simp))
        (S.δ 0 ≫ hoPullback.lift (a := 𝟙 (S _⦋1⦌)) (f := lift
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)) (g := 𝟙 _) (by simp)))
      (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
      (by
        ext : 1
        · rw [Category.assoc, tensorHom_fst, lift_fst_assoc, Category.assoc,
            hoPullback.lift_snd, Category.assoc, lift_fst, h₁]
        · rw [Category.assoc, tensorHom_snd, lift_snd_assoc, Category.assoc,
            hoPullback.lift_snd, Category.assoc, lift_snd, h₂]))
    (pullback.lift_fst _ _ _)
  exact isWeakEquivalence_lift_hoPullback_map_of_isWeakEquivalence h₁ h₂ _
    (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _) hσ hb₁ hb₂

end segal

/-! ### Identity arrows -/

/-- The space of paths in a Kan complex `Z` that end at a value of a map `g : Y ⟶ Z` is weakly
equivalent to `Y`: the projection from the homotopy fibre product of the identity of `Z` and
`g` to `Y` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_snd_id (g : Y ⟶ Z) [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.snd (𝟙 Z) g) := by
  have : SSet.KanComplex (hoPullback (𝟙 Z) (𝟙 Z)) := kanComplex_hoPullback _ _
  have := fibration_hoPullback_snd (𝟙 Z) (𝟙 Z)
  have hφ : IsWeakEquivalence (hoPullback.snd (𝟙 Z) (𝟙 Z)) :=
    (isWeakEquivalence_hoPullback_lift_id (𝟙 Z)).of_comp_left
      (by rw [hoPullback.lift_snd]; exact isWeakEquivalence_id Z)
  have sq' := isPullback_hoPullback_map_snd_of_eq g (𝟙 Z) (𝟙 Z) (g' := g) rfl
  exact isWeakEquivalence_of_isPullback_of_isPullback hφ (Category.comp_id _)
    (IsPullback.id_vert g) sq' sq'.w.symm (Category.comp_id _)

/-- The point has only one path component. -/
theorem subsingleton_π₀_stdSimplex_zero : Subsingleton (SSet.π₀ (Δ[0] : SSet.{u})) := by
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨b, rfl⟩ := SSet.π₀.mk_surjective b
  have h := SSet.stdSimplex.isTerminalObj₀.{u}.hom_ext (SSet.yonedaEquiv.symm a)
    (SSet.yonedaEquiv.symm b)
  rw [SSet.yonedaEquiv.symm.injective h]

section units

variable (S : SimplicialObject SSet.{u}) [SSet.KanComplex (S _⦋0⦌)]

/-- In a simplicial space whose level `0` is a Kan complex, the degenerate arrow on any point
with a path to `x` is homotopic to the identity arrow of `x`: the map from the space of paths of
`S_0` ending at `x` to the homotopy fibre of the space of arrows over `(x, x)`, induced by the
degeneracy, sends every vertex into the path component of the degenerate arrow on `x` with
constant paths. -/
theorem π₀_mk_app_hoPullback_map_σ_zero_eq {x : (S _⦋0⦌) _⦋0⦌}
    (hJ : 𝟙 (S _⦋0⦌) ≫ lift (𝟙 _) (𝟙 _) =
      S.σ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (hJ' : (SSet.const x : Δ[0] ⟶ S _⦋0⦌) ≫ lift (𝟙 _) (𝟙 _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const x))
    (wid : (SSet.const ((S.σ 0).app (op ⦋0⦌) x) : Δ[0] ⟶ S _⦋1⦌) ≫
        lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const x))
    (q : (hoPullback (𝟙 (S _⦋0⦌)) (SSet.const x : Δ[0] ⟶ S _⦋0⦌)) _⦋0⦌) :
    SSet.π₀.mk ((hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hJ hJ').app (op ⦋0⦌) q) =
      SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift wid)) := by
  have := kanComplex_stdSimplex_zero.{u}
  have := subsingleton_π₀_stdSimplex_zero.{u}
  have hq : SSet.π₀.mk q = SSet.π₀.mk (SSet.yonedaEquiv
      (hoPullback.lift (a := SSet.const x) (b := 𝟙 Δ[0]) (f := 𝟙 (S _⦋0⦌))
        (g := (SSet.const x : Δ[0] ⟶ S _⦋0⦌)) (by simp))) :=
    (isWeakEquivalence_hoPullback_snd_id _).bijective_mapπ₀.1 (Subsingleton.elim _ _)
  have := congrArg (SSet.mapπ₀ (hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hJ hJ')) hq
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at this
  rw [this, ← SSet.yonedaEquiv_comp, hoPullback.lift_map]
  exact congrArg (fun φ => SSet.π₀.mk (SSet.yonedaEquiv φ))
    (hoPullback.lift_congr _ (by rw [SSet.const_comp]) (Category.comp_id _))

/-- Left unit law for composition witnesses. In a simplicial space `S` whose level `0` is a Kan
complex, every vertex `p` of the homotopy fibre of the space of arrows over `(x, y)` is the
second edge and the long edge of a vertex of the homotopy fibre of the space of triangles over
`(x, x, y)`, the degenerate triangle `s₀` on `p`, whose first edge lies in the path component
of the degenerate arrow on `x`. -/
theorem exists_app_hoPullback_map_eq_of_σ_zero {x y : (S _⦋0⦌) _⦋0⦌}
    (h₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫
        lift (fst _ _) (snd _ _ ≫ fst _ _) =
      S.δ 2 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₂ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ snd _ _ =
      S.δ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₃ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫
        lift (fst _ _) (snd _ _ ≫ snd _ _) =
      S.δ 1 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (hb₁ : (lift (SSet.const x) (lift (SSet.const x) (SSet.const y)) :
          Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const x))
    (hb₂ : (lift (SSet.const x) (lift (SSet.const x) (SSet.const y)) :
          Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) ≫ snd _ _ =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y))
    (hb₃ : (lift (SSet.const x) (lift (SSet.const x) (SSet.const y)) :
          Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y))
    (wid : (SSet.const ((S.σ 0).app (op ⦋0⦌) x) : Δ[0] ⟶ S _⦋1⦌) ≫
        lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const x))
    (p : (hoPullback (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌)) _⦋0⦌) :
    ∃ t : (hoPullback (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
      (lift (SSet.const x) (lift (SSet.const x) (SSet.const y)) :
        Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌))) _⦋0⦌,
      SSet.π₀.mk ((hoPullback.map (S.δ 2) (𝟙 Δ[0]) _ h₁ hb₁).app (op ⦋0⦌) t) =
          SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift wid)) ∧
        (hoPullback.map (S.δ 0) (𝟙 Δ[0]) _ h₂ hb₂).app (op ⦋0⦌) t = p ∧
        (hoPullback.map (S.δ 1) (𝟙 Δ[0]) _ h₃ hb₃).app (op ⦋0⦌) t = p := by
  have hc : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
    fun j => Subsingleton.elim _ _
  have hD₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        lift (fst _ _) (lift (fst _ _) (snd _ _)) =
      S.σ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) := by
    ext : 1
    · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
      rfl
    · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl
  have hD₂ : (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) ≫
        lift (fst _ _) (lift (fst _ _) (snd _ _)) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (lift (SSet.const x) (SSet.const y)) := by
    ext : 1
    · simp
    · ext : 1 <;> simp
  have hK₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ fst _ _ =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ 𝟙 (S _⦋0⦌) := by simp
  have hK₂ : (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) ≫ fst _ _ =
      𝟙 Δ[0] ≫ SSet.const x := by simp
  have hJ₁ : 𝟙 (S _⦋0⦌) ≫ lift (𝟙 _) (𝟙 _) =
      S.σ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, hc]
  have hJ₂ : (SSet.const x : Δ[0] ⟶ S _⦋0⦌) ≫ lift (𝟙 _) (𝟙 _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const x) := by
    ext : 1 <;> simp
  have hσδ : S.σ (0 : Fin 2) ≫ S.δ (2 : Fin 3) =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op ≫ S.σ (0 : Fin 1) := by
    have e : SimplexCategory.δ (2 : Fin 3) ≫ SimplexCategory.σ (0 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 := by
      ext i; fin_cases i <;> rfl
    simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp, e]
  refine ⟨(hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hD₁ hD₂).app (op ⦋0⦌) p, ?_, ?_, ?_⟩
  · have e : hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hD₁ hD₂ ≫
          hoPullback.map (S.δ 2) (𝟙 Δ[0]) _ h₁ hb₁ =
        hoPullback.map (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op) (𝟙 Δ[0]) _ hK₁ hK₂ ≫
          hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hJ₁ hJ₂ := by
      rw [hoPullback.map_comp, hoPullback.map_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [hoPullback.map_fst, hoPullback.map_fst, hσδ]
      · rw [hoPullback.map_snd, hoPullback.map_snd]
      · have hγ : lift (fst (S _⦋0⦌) (S _⦋0⦌)) (lift (fst _ _) (snd _ _)) ≫
            lift (fst _ _) (snd _ _ ≫ fst _ _) = fst _ _ ≫ lift (𝟙 _) (𝟙 _) := by
          ext : 1 <;> simp
        rw [hoPullback.map_path, hoPullback.map_path, hγ]
    have e' := congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) p)) e
    exact e'.trans (π₀_mk_app_hoPullback_map_σ_zero_eq S hJ₁ hJ₂ wid _)
  · have e : hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hD₁ hD₂ ≫
          hoPullback.map (S.δ 0) (𝟙 Δ[0]) _ h₂ hb₂ = 𝟙 _ := by
      rw [hoPullback.map_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · have hσδ₀ : S.σ (0 : Fin 2) ≫ S.δ (0 : Fin 3) = 𝟙 _ := S.δ_comp_σ_self (i := 0)
        rw [hoPullback.map_fst, hσδ₀, Category.comp_id, Category.id_comp]
      · rw [hoPullback.map_snd, Category.comp_id, Category.comp_id, Category.id_comp]
      · have hγ : lift (fst (S _⦋0⦌) (S _⦋0⦌)) (lift (fst _ _) (snd _ _)) ≫ snd _ _ = 𝟙 _ := by
          ext : 1 <;> simp
        rw [hoPullback.map_path, hγ, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) p) e
  · have e : hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hD₁ hD₂ ≫
          hoPullback.map (S.δ 1) (𝟙 Δ[0]) _ h₃ hb₃ = 𝟙 _ := by
      rw [hoPullback.map_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · have hσδ₁ : S.σ (0 : Fin 2) ≫ S.δ (1 : Fin 3) = 𝟙 _ := S.δ_comp_σ_succ (i := 0)
        rw [hoPullback.map_fst, hσδ₁, Category.comp_id, Category.id_comp]
      · rw [hoPullback.map_snd, Category.comp_id, Category.comp_id, Category.id_comp]
      · have hγ : lift (fst (S _⦋0⦌) (S _⦋0⦌)) (lift (fst _ _) (snd _ _)) ≫
            lift (fst _ _) (snd _ _ ≫ snd _ _) = 𝟙 _ := by
          ext : 1 <;> simp
        rw [hoPullback.map_path, hγ, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) p) e

/-- Right unit law for composition witnesses. In a simplicial space `S` whose level `0` is a
Kan complex, every vertex `p` of the homotopy fibre of the space of arrows over `(x, y)` is the
first edge and the long edge of a vertex of the homotopy fibre of the space of triangles over
`(x, y, y)`, the degenerate triangle `s₁` on `p`, whose second edge lies in the path component
of the degenerate arrow on `y`. -/
theorem exists_app_hoPullback_map_eq_of_σ_one {x y : (S _⦋0⦌) _⦋0⦌}
    (h₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫
        lift (fst _ _) (snd _ _ ≫ fst _ _) =
      S.δ 2 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₂ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫ snd _ _ =
      S.δ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (h₃ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) ≫
        lift (fst _ _) (snd _ _ ≫ snd _ _) =
      S.δ 1 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
    (hb₁ : (lift (SSet.const x) (lift (SSet.const y) (SSet.const y)) :
          Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) ≫ lift (fst _ _) (snd _ _ ≫ fst _ _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y))
    (hb₂ : (lift (SSet.const x) (lift (SSet.const y) (SSet.const y)) :
          Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) ≫ snd _ _ =
      𝟙 Δ[0] ≫ lift (SSet.const y) (SSet.const y))
    (hb₃ : (lift (SSet.const x) (lift (SSet.const y) (SSet.const y)) :
          Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌)) ≫ lift (fst _ _) (snd _ _ ≫ snd _ _) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (SSet.const y))
    (wid : (SSet.const ((S.σ 0).app (op ⦋0⦌) y) : Δ[0] ⟶ S _⦋1⦌) ≫
        lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      𝟙 Δ[0] ≫ lift (SSet.const y) (SSet.const y))
    (p : (hoPullback (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op))
      (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌)) _⦋0⦌) :
    ∃ t : (hoPullback (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)))
      (lift (SSet.const x) (lift (SSet.const y) (SSet.const y)) :
        Δ[0] ⟶ S _⦋0⦌ ⊗ (S _⦋0⦌ ⊗ S _⦋0⦌))) _⦋0⦌,
      (hoPullback.map (S.δ 2) (𝟙 Δ[0]) _ h₁ hb₁).app (op ⦋0⦌) t = p ∧
        SSet.π₀.mk ((hoPullback.map (S.δ 0) (𝟙 Δ[0]) _ h₂ hb₂).app (op ⦋0⦌) t) =
          SSet.π₀.mk (SSet.yonedaEquiv (hoPullback.lift wid)) ∧
        (hoPullback.map (S.δ 1) (𝟙 Δ[0]) _ h₃ hb₃).app (op ⦋0⦌) t = p := by
  have hc : ∀ j : Fin 2, SimplexCategory.const ⦋0⦌ ⦋1⦌ j ≫ SimplexCategory.σ 0 = 𝟙 ⦋0⦌ :=
    fun j => Subsingleton.elim _ _
  have hD₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫
        lift (fst _ _) (lift (snd _ _) (snd _ _)) =
      S.σ 1 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
        (lift (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
          (S.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op)) := by
    ext : 1
    · simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, SimplexCategory.const_comp]
      rfl
    · ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp,
        SimplexCategory.const_comp] <;> rfl
  have hD₂ : (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) ≫
        lift (fst _ _) (lift (snd _ _) (snd _ _)) =
      𝟙 Δ[0] ≫ lift (SSet.const x) (lift (SSet.const y) (SSet.const y)) := by
    ext : 1
    · simp
    · ext : 1 <;> simp
  have hK₁ : lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) ≫ snd _ _ =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ≫ 𝟙 (S _⦋0⦌) := by simp
  have hK₂ : (lift (SSet.const x) (SSet.const y) : Δ[0] ⟶ S _⦋0⦌ ⊗ S _⦋0⦌) ≫ snd _ _ =
      𝟙 Δ[0] ≫ SSet.const y := by simp
  have hJ₁ : 𝟙 (S _⦋0⦌) ≫ lift (𝟙 _) (𝟙 _) =
      S.σ 0 ≫ lift (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
        (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) := by
    ext : 1 <;> simp [SimplicialObject.σ, ← Functor.map_comp, ← op_comp, hc]
  have hJ₂ : (SSet.const y : Δ[0] ⟶ S _⦋0⦌) ≫ lift (𝟙 _) (𝟙 _) =
      𝟙 Δ[0] ≫ lift (SSet.const y) (SSet.const y) := by
    ext : 1 <;> simp
  have hσδ : S.σ (1 : Fin 2) ≫ S.δ (0 : Fin 3) =
      S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op ≫ S.σ (0 : Fin 1) := by
    have e : SimplexCategory.δ (0 : Fin 3) ≫ SimplexCategory.σ (1 : Fin 2) =
        SimplexCategory.σ (0 : Fin 1) ≫ SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 := by
      ext i; fin_cases i <;> rfl
    simp only [SimplicialObject.σ, SimplicialObject.δ, ← Functor.map_comp, ← op_comp, e]
  refine ⟨(hoPullback.map (S.σ 1) (𝟙 Δ[0]) _ hD₁ hD₂).app (op ⦋0⦌) p, ?_, ?_, ?_⟩
  · have e : hoPullback.map (S.σ 1) (𝟙 Δ[0]) _ hD₁ hD₂ ≫
          hoPullback.map (S.δ 2) (𝟙 Δ[0]) _ h₁ hb₁ = 𝟙 _ := by
      rw [hoPullback.map_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · have hσδ₂ : S.σ (1 : Fin 2) ≫ S.δ (2 : Fin 3) = 𝟙 _ := S.δ_comp_σ_succ (i := 1)
        rw [hoPullback.map_fst, hσδ₂, Category.comp_id, Category.id_comp]
      · rw [hoPullback.map_snd, Category.comp_id, Category.comp_id, Category.id_comp]
      · have hγ : lift (fst (S _⦋0⦌) (S _⦋0⦌)) (lift (snd _ _) (snd _ _)) ≫
            lift (fst _ _) (snd _ _ ≫ fst _ _) = 𝟙 _ := by
          ext : 1 <;> simp
        rw [hoPullback.map_path, hγ, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) p) e
  · have e : hoPullback.map (S.σ 1) (𝟙 Δ[0]) _ hD₁ hD₂ ≫
          hoPullback.map (S.δ 0) (𝟙 Δ[0]) _ h₂ hb₂ =
        hoPullback.map (S.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) (𝟙 Δ[0]) _ hK₁ hK₂ ≫
          hoPullback.map (S.σ 0) (𝟙 Δ[0]) _ hJ₁ hJ₂ := by
      rw [hoPullback.map_comp, hoPullback.map_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · rw [hoPullback.map_fst, hoPullback.map_fst, hσδ]
      · rw [hoPullback.map_snd, hoPullback.map_snd]
      · have hγ : lift (fst (S _⦋0⦌) (S _⦋0⦌)) (lift (snd _ _) (snd _ _)) ≫ snd _ _ =
            snd _ _ ≫ lift (𝟙 _) (𝟙 _) := by
          ext : 1 <;> simp
        rw [hoPullback.map_path, hoPullback.map_path, hγ]
    have e' := congrArg (fun φ => SSet.π₀.mk (φ.app (op ⦋0⦌) p)) e
    exact e'.trans (π₀_mk_app_hoPullback_map_σ_zero_eq S hJ₁ hJ₂ wid _)
  · have e : hoPullback.map (S.σ 1) (𝟙 Δ[0]) _ hD₁ hD₂ ≫
          hoPullback.map (S.δ 1) (𝟙 Δ[0]) _ h₃ hb₃ = 𝟙 _ := by
      rw [hoPullback.map_comp]
      refine hoPullback.hom_ext ?_ ?_ ?_
      · have hσδ₁ : S.σ (1 : Fin 2) ≫ S.δ (1 : Fin 3) = 𝟙 _ := S.δ_comp_σ_self (i := 1)
        rw [hoPullback.map_fst, hσδ₁, Category.comp_id, Category.id_comp]
      · rw [hoPullback.map_snd, Category.comp_id, Category.comp_id, Category.id_comp]
      · have hγ : lift (fst (S _⦋0⦌) (S _⦋0⦌)) (lift (snd _ _) (snd _ _)) ≫
            lift (fst _ _) (snd _ _ ≫ snd _ _) = 𝟙 _ := by
          ext : 1 <;> simp
        rw [hoPullback.map_path, hγ, (ihom (Δ[1] : SSet.{u})).map_id, Category.comp_id,
          Category.id_comp]
    exact congrArg (fun φ => φ.app (op ⦋0⦌) p) e

end units

section squares

variable {W X Y Z : SSet.{u}}

/-! ### Squares of weak homotopy equivalences -/

/-- The homotopy base change of a weak homotopy equivalence is a weak homotopy equivalence: for
a weak homotopy equivalence `f : X ⟶ Z` and a map `g : Y ⟶ Z` of Kan complexes, the projection
from the homotopy fibre product of `f` and `g` to `Y` is a weak homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence {f : X ⟶ Z}
    (hf : IsWeakEquivalence f) (g : Y ⟶ Z) [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] : IsWeakEquivalence (hoPullback.snd f g) := by
  have key : ∀ (f' : X ⟶ Z) (_ : f' = f ≫ 𝟙 Z), IsWeakEquivalence (hoPullback.snd f' g) := by
    intro f' hf'
    subst hf'
    have h := (isWeakEquivalence_hoPullback_map_fst hf (𝟙 Z) g).comp
      (isWeakEquivalence_hoPullback_snd_id g)
    rwa [hoPullback.map_snd, Category.comp_id] at h
  exact key f (Category.comp_id f).symm

/-- A commuting square of Kan complexes in which two parallel sides are weak homotopy
equivalences is a homotopy pullback square: if `f : X ⟶ Z` and `b : W ⟶ Y` are weak homotopy
equivalences, the comparison map from `W` to the homotopy fibre product of `f` and `g` is a weak
homotopy equivalence. -/
theorem isWeakEquivalence_hoPullback_lift_of_isWeakEquivalence {a : W ⟶ X} {b : W ⟶ Y}
    {f : X ⟶ Z} {g : Y ⟶ Z} (w : a ≫ f = b ≫ g) (hf : IsWeakEquivalence f)
    (hb : IsWeakEquivalence b) [SSet.KanComplex X] [SSet.KanComplex Y] [SSet.KanComplex Z] :
    IsWeakEquivalence (hoPullback.lift w) :=
  (isWeakEquivalence_hoPullback_snd_of_isWeakEquivalence hf g).of_comp_right
    (by rw [hoPullback.lift_snd]; exact hb)

end squares

end HigherCat
