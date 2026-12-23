import Canon.Lemmas.GeometricCanonicalBasis.Fourier.Coordinates
import Mathlib.Data.Fintype.Option

/-!
# Twists in several coordinates

The twists of the single coordinates of an affine space compose to a twist of several coordinates.

## Main definitions

* `twistPoint`: the twist of several coordinates in terms of points.

## Main results

* `exists_functor_twistPoint`: if functors follow the twists of single coordinates, then
  compositions of them follow the twists of several coordinates.
-/

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {J P : Type u} {S T T' : Scheme.{u}}

/-- Let `(x, t)` be a point of the line over an affine space. The point with the coordinates `x_j`,
`j = ι q`, replaced by the `ξ q` and with `c` times the sum of the `ξ q x_(ι q)` added to `t`. -/
def twistPoint [Fintype P] (ι : P → J) (c : ℤ) (g : T ⟶ AffineLine 𝔸(J; S)) (ξ : P → Γ(T, ⊤)) :
    T ⟶ AffineLine 𝔸(J; S) :=
  let x : T ⟶ 𝔸(J; S) := g ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S)
  affinePoint (AffineSpace.homOfVector (x ≫ 𝔸(J; S) ↘ S)
    (Function.extend ι ξ fun i => x.appTop (AffineSpace.coord S i)))
    (g.appTop (AffineSpace.coord _ PUnit.unit) +
      c * ∑ q, ξ q * x.appTop (AffineSpace.coord S (ι q)))

/-- Without new coordinates the point does not change. -/
theorem twistPoint_of_isEmpty [Fintype P] [IsEmpty P] (ι : P → J) (c : ℤ)
    (g : T ⟶ AffineLine 𝔸(J; S)) (ξ : P → Γ(T, ⊤)) : twistPoint ι c g ξ = g := by
  refine Eq.trans ?_ (eq_affinePoint g).symm
  rw [twistPoint]
  congr 1
  · refine AffineSpace.hom_ext (AffineSpace.homOfVector_over _ _) fun i => ?_
    rw [AffineSpace.homOfVector_appTop_coord, Function.extend_apply' _ _ _ (by simp)]
  · simp

/-- The order of the new coordinates does not matter. -/
theorem twistPoint_comp_equiv {P' : Type u} [Fintype P] [Fintype P'] (e : P' ≃ P) {ι : P → J}
    (hι : ι.Injective) (c : ℤ) (g : T ⟶ AffineLine 𝔸(J; S)) (ξ : P → Γ(T, ⊤)) :
    twistPoint (ι ∘ e) c g (ξ ∘ e) = twistPoint ι c g ξ := by
  have h (f : J → Γ(T, ⊤)) : Function.extend (ι ∘ e) (ξ ∘ e) f = Function.extend ι ξ f := by
    ext i
    by_cases hi : ∃ q, ι q = i
    · obtain ⟨q, rfl⟩ := hi
      rw [hι.extend_apply, ← e.apply_symm_apply q]
      exact (hι.comp e.injective).extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ hi, Function.extend_apply']
      exact fun ⟨q, hq⟩ => hi ⟨_, hq⟩
  rw [twistPoint, h, twistPoint]
  congr 3
  exact e.sum_comp fun q => ξ q * (g ≫ AffineLine 𝔸(J; S) ↘ 𝔸(J; S)).appTop
    (AffineSpace.coord S (ι q))

/-- Coordinates of an affine space in a different order. -/
theorem isIso_homOfVector_comp {P' : Type u} (e : P' ≃ P) {p : T' ⟶ T} {ξ : P → Γ(T', ⊤)}
    (h : IsIso (AffineSpace.homOfVector p ξ)) : IsIso (AffineSpace.homOfVector p (ξ ∘ e)) := by
  have h₀ : AffineSpace.homOfVector p (ξ ∘ e) =
      AffineSpace.homOfVector p ξ ≫ AffineSpace.reindex e T := by
    rw [AffineSpace.reindex, AffineSpace.comp_homOfVector, AffineSpace.homOfVector_over]
    exact congrArg _ (funext fun q => (AffineSpace.homOfVector_appTop_coord p ξ (e q)).symm)
  have h₁ {A B : Type u} (e : A ≃ B) :
      AffineSpace.reindex e T ≫ AffineSpace.reindex e.symm T = 𝟙 _ := by
    refine AffineSpace.hom_ext (by simp) fun q => ?_
    rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.reindex_appTop_coord,
      AffineSpace.reindex_appTop_coord, e.apply_symm_apply]
    simp
  have : IsIso (AffineSpace.reindex e T) := ⟨AffineSpace.reindex e.symm T, h₁ e, h₁ e.symm⟩
  rw [h₀]
  infer_instance

/-- Coordinates of an affine space over an affine line. -/
theorem isIso_homOfVector_option {p : T' ⟶ T} {ξ : Option P → Γ(T', ⊤)}
    (h : IsIso (AffineSpace.homOfVector p ξ)) :
    IsIso (AffineSpace.homOfVector (affinePoint p (ξ none)) (ξ ∘ some)) := by
  let a : 𝔸(Option P; T) ⟶ 𝔸(P; AffineLine T) := AffineSpace.homOfVector
    (affinePoint (𝔸(Option P; T) ↘ T) (AffineSpace.coord T none)) (AffineSpace.coord T ∘ some)
  let b : 𝔸(P; AffineLine T) ⟶ 𝔸(Option P; T) := AffineSpace.homOfVector
    ((𝔸(P; AffineLine T) ↘ AffineLine T) ≫ AffineLine T ↘ T) fun o => o.elim
      ((𝔸(P; AffineLine T) ↘ AffineLine T).appTop (AffineSpace.coord T PUnit.unit))
      (AffineSpace.coord (AffineLine T))
  have : IsIso a := by
    have ha : a ≫ (𝔸(P; AffineLine T) ↘ AffineLine T) = _ := AffineSpace.homOfVector_over _ _
    have hb : b ≫ (𝔸(Option P; T) ↘ T) = _ := AffineSpace.homOfVector_over _ _
    have ha' (v) : a.appTop ((𝔸(P; AffineLine T) ↘ AffineLine T).appTop v) = (affinePoint
        (𝔸(Option P; T) ↘ T) (AffineSpace.coord T none)).appTop v := by
      rw [← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, ha]
    refine ⟨b, AffineSpace.hom_ext ?_ ?_, AffineSpace.hom_ext ?_ fun q => ?_⟩
    · rw [Category.assoc, hb, reassoc_of% ha, AffineSpace.homOfVector_over, Category.id_comp]
    · rintro (_ | q) <;>
        rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
      · exact (ha' _).trans ((affinePoint_appTop _ _).trans (by simp))
      · exact (AffineSpace.homOfVector_appTop_coord _ _ _).trans (by simp)
    · rw [Category.assoc, ha, comp_affinePoint, hb, AffineSpace.homOfVector_appTop_coord,
        Category.id_comp]
      exact (eq_affinePoint _).symm
    · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord]
      exact (AffineSpace.homOfVector_appTop_coord _ _ _).trans (by simp)
  have e : AffineSpace.homOfVector (affinePoint p (ξ none)) (ξ ∘ some) =
      AffineSpace.homOfVector p ξ ≫ a := by
    rw [AffineSpace.comp_homOfVector, comp_affinePoint, AffineSpace.homOfVector_over,
      AffineSpace.homOfVector_appTop_coord]
    congr 1
    exact funext fun q => (AffineSpace.homOfVector_appTop_coord p ξ (some q)).symm
  rw [e]
  infer_instance

variable [DecidableEq J]

/-- A twist in several coordinates is a twist in the first coordinate followed by a twist in the
other coordinates. -/
theorem twistPoint_option [Fintype P] {ι : Option P → J} (hι : ι.Injective) (c : ℤ)
    (g : T ⟶ AffineLine 𝔸(J; S)) (ξ : Option P → Γ(T, ⊤)) :
    twistPoint (ι ∘ some) c (affinePoint g (ξ none) ≫ twist (ι none) c ≫
      AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S)) (ξ ∘ some) = twistPoint ι c g ξ := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, g = affinePoint x t := ⟨_, _, eq_affinePoint g⟩
  have hx (i : J) (hi : i ≠ ι none) : (replaceCoord (ι none) x (ξ none)).appTop
      (AffineSpace.coord S i) = x.appTop (AffineSpace.coord S i) := by
    rw [replaceCoord, AffineSpace.homOfVector_appTop_coord, Function.update_of_ne hi]
  rw [← Category.assoc, comp_twist, AffineSpace.homOfVector_over, twistPoint, twistPoint]
  simp only [AffineSpace.homOfVector_over, affinePoint_appTop, Fintype.sum_option]
  congr 1
  · refine AffineSpace.hom_ext ?_ fun i => ?_
    · simp only [AffineSpace.homOfVector_over, replaceCoord]
    · simp only [AffineSpace.homOfVector_appTop_coord]
      by_cases h : ∃ q, ι (some q) = i
      · obtain ⟨q, rfl⟩ := h
        exact ((hι.comp (Option.some_injective P)).extend_apply _ _ q).trans
          (hι.extend_apply _ _ (some q)).symm
      · rw [Function.extend_apply' (f := ι ∘ some) _ _ _ h]
        by_cases h' : i = ι none
        · rw [h', replaceCoord_appTop_self, hι.extend_apply]
        · rw [hx i h', Function.extend_apply']
          rintro ⟨_ | q, hq⟩
          · exact h' hq.symm
          · exact h ⟨q, hq⟩
  · simp only [Function.comp_apply, hx _ (hι.ne (Option.some_ne_none _))]
    ring

/-- Let `R g K` be a relation between morphisms `g` to the line over an affine space and objects `K`
of a category, for example that `K` is the direct image with compact supports of a constant sheaf
along `g`. If the functors `F j` twist the coordinate `j`, then compositions of `n` of them twist
`n` coordinates. Here `Q n G` is a property of these compositions `G`. -/
theorem exists_functor_twistPoint {D : Type*} [Category* D] {c : ℤ}
    {R : ∀ {T : Scheme.{u}}, (T ⟶ AffineLine 𝔸(J; S)) → D → Prop}
    (hR : ∀ {T T' : Scheme.{u}} (e : T' ⟶ T) [IsIso e] {g : T ⟶ AffineLine 𝔸(J; S)} {K : D},
      R g K → R (e ≫ g) K) {F : J → D ⥤ D}
    (hF : ∀ {T : Scheme.{u}} (j : J) {g : T ⟶ AffineLine 𝔸(J; S)} {K : D}, R g K →
      R (AffineSpace.map _ g ≫ twist j c ≫ AffineLine (AffineLine 𝔸(J; S)) ↘ AffineLine 𝔸(J; S))
        ((F j).obj K))
    {Q : ℕ → (D ⥤ D) → Prop} (h₀ : Q 0 (𝟭 D)) (h₁ : ∀ n j G, Q n G → Q (n + 1) (F j ⋙ G))
    (P : Type u) [Fintype P] {ι : P → J} (hι : ι.Injective) :
    ∃ G, Q (Fintype.card P) G ∧
      ∀ {T T' : Scheme.{u}} (g : T ⟶ AffineLine 𝔸(J; S)) (p : T' ⟶ T) (ξ : P → Γ(T', ⊤)),
        IsIso (AffineSpace.homOfVector p ξ) → ∀ K, R g K →
          R (twistPoint ι c (p ≫ g) ξ) (G.obj K) := by
  revert ι
  refine Fintype.induction_empty_option (P := fun P _ => ∀ {ι : P → J}, ι.Injective → ∃ G,
    Q (Fintype.card P) G ∧
    ∀ {T T' : Scheme.{u}} (g : T ⟶ AffineLine 𝔸(J; S)) (p : T' ⟶ T) (ξ : P → Γ(T', ⊤)),
      IsIso (AffineSpace.homOfVector p ξ) → ∀ K, R g K → R (twistPoint ι c (p ≫ g) ξ) (G.obj K))
    (fun P P' _ e ih ι hι => ?_) (fun {ι} hι => ?_) (fun P _ ih ι hι => ?_) P
  · let : Fintype P := .ofEquiv P' e.symm
    obtain ⟨G, hG, h⟩ := ih (hι.comp e.injective)
    refine ⟨G, Fintype.card_congr e ▸ hG, fun g p ξ hp K hK => ?_⟩
    have := h g p (ξ ∘ e) (isIso_homOfVector_comp e hp) K hK
    rwa [twistPoint_comp_equiv e hι] at this
  · refine ⟨𝟭 D, h₀, fun g p ξ h K hK => ?_⟩
    have : IsIso p := by
      rw [← AffineSpace.homOfVector_over p ξ]
      infer_instance
    rw [twistPoint_of_isEmpty]
    exact hR p hK
  · obtain ⟨G, hG, h⟩ := ih (hι.comp (Option.some_injective P))
    refine ⟨F (ι none) ⋙ G, (Fintype.card_option (α := P)).symm ▸ h₁ _ _ G hG,
      fun g p ξ hp K hK => ?_⟩
    have := h _ _ _ (isIso_homOfVector_option hp) _ (hF (ι none) hK)
    rwa [affinePoint_map_assoc, twistPoint_option hι] at this

end ComparisonTheorems.GeometricCanonicalBasis
