/-
Combination along a tree preserves geometric finiteness.
-/
import Canon.Lemmas.Kleinian.CombinationConical
import Canon.Lemmas.Kleinian.GeometricallyFinite.Walls

/-!
# Geometric finiteness of a combination along a tree

In a combination along a tree let the frontier of the set of every edge be a translate of one of
finitely many, on each of which some subgroup is geometrically finite with cusps that have full
rank in the combined group.  Then every point of the sphere is radial or bounded parabolic on the
whole sphere for the combined group, provided that this holds of the points left over at each
vertex.

## Main results

* `Kleinian.radial_or_boundedParabolic_of_geometricallyFinite_edges`: the theorem.
-/

open Filter Topology Matrix Complex KleinMaskitCombination
open scoped MatrixGroups

noncomputable section

namespace Kleinian

open Hyperbolic Hyperbolic.UpperHalfSpace

/-- **Combination along a tree preserves geometric finiteness.**  Let finitely many edges `E`
represent, up to the discrete group `Γ`, the frontiers of the sets of all edges, each frontier
belonging to finitely many edges, and let a subgroup `H e` be geometrically finite on the frontier
of the edge `e` with cusps `X e` that are bounded parabolic for `Γ` on the whole sphere.  If every
point left over at a vertex is radial or bounded parabolic on the whole sphere, so is every point
of the sphere. -/
theorem radial_or_boundedParabolic_of_geometricallyFinite_edges {V W G : Type*} [Group W]
    [MulAction W V] [Group G] [MulAction G (OnePoint ℂ)] {T : SimpleGraph V}
    {ρ : W →* G} {D : V → V → Set (OnePoint ℂ)} (hP : IsTreePairing T ρ D)
    {Γ : Subgroup SL(2, ℂ)} [DiscreteTopology Γ]
    (hcore : ∀ v a, (∀ y, T.Adj v y → a ∉ D v y) → IsRadialPoint Γ a ∨
      IsBoundedParabolicPoint Γ Set.univ a)
    {E : Set (V × V)} (hE : E.Finite)
    (hedge : ∀ x y, T.Adj x y → ∃ e ∈ E, ∃ γ ∈ Γ,
      frontier (D x y) = moebiusAtInfinity γ '' frontier (D e.1 e.2))
    (hmult : ∀ J, {e : V × V | T.Adj e.1 e.2 ∧ frontier (D e.1 e.2) = J}.Finite)
    {H : V × V → Subgroup SL(2, ℂ)} (hle : ∀ e ∈ E, H e ≤ Γ)
    (hinv : ∀ e ∈ E, ∀ h ∈ H e, ∀ x ∈ frontier (D e.1 e.2),
      moebiusAtInfinity h x ∈ frontier (D e.1 e.2))
    {X : V × V → Set (OnePoint ℂ)}
    (hGF : ∀ e ∈ E, IsGeometricallyFiniteOn (H e) (frontier (D e.1 e.2)) (X e))
    (hcusp : ∀ e ∈ E, ∀ x ∈ X e, IsBoundedParabolicPoint Γ Set.univ x) (a : OnePoint ℂ) :
    IsRadialPoint Γ a ∨ IsBoundedParabolicPoint Γ Set.univ a := by
  classical
  by_cases hnest : ∀ v, ∃ y, T.Adj v y ∧ a ∈ D v y
  swap
  · push Not at hnest
    obtain ⟨v, hv⟩ := hnest
    exact hcore v a hv
  have hdisc : ∀ e ∈ E, DiscreteTopology (H e) := fun e he =>
    DiscreteTopology.of_subset ‹DiscreteTopology Γ› (hle e he)
  set J : V × V → Set (OnePoint ℂ) := fun e => frontier (D e.1 e.2)
  choose σ hσmem hσpar hσfix using fun (e : V × V) (he : e ∈ E) (x : OnePoint ℂ) (hx : x ∈ X e) =>
    ((hGF e he).isBoundedParabolicPoint x hx).1
  set τ : V × V → OnePoint ℂ → SL(2, ℂ) := fun e x =>
    if h : e ∈ E ∧ x ∈ X e then σ e h.1 x h.2 else 1
  have hτ : ∀ e ∈ E, ∀ x ∈ X e, τ e x ∈ H e ∧
      (τ e x : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic ∧ moebiusAtInfinity (τ e x) x = x := by
    intro e he x hx
    simp only [τ, dif_pos (And.intro he hx)]
    exact ⟨hσmem e he x hx, hσpar e he x hx, hσfix e he x hx⟩
  set 𝔅 : Set (Set UpperHalfSpace) :=
    {β | ∃ e ∈ E, ∃ x ∈ X e, ∃ γ ∈ Γ, β = {p | dist p ((γ * τ e x * γ⁻¹) • p) < 1}}
  -- one constant
  have hwall : ∀ e ∈ E, ∃ C, ∀ p ∈ chords (J e), (∃ δ ∈ H e, dist (δ • basePoint) p ≤ C) ∨
      ∃ x ∈ X e, ∃ h ∈ H e, dist p ((h * τ e x * h⁻¹) • p) < 1 := fun e he => by
    have := hdisc e he
    exact (hGF e he).exists_dist_le_or_dist_smul_lt isClosed_frontier (hinv e he) (hτ e he) one_pos
  choose C₁ hC₁ using hwall
  have hhoro : ∀ e ∈ E, ∀ x ∈ X e, ∃ C, ∀ p, dist p (τ e x • p) = 1 →
      ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C := fun e he x hx =>
    (hcusp e he x hx).exists_dist_le_of_dist_smul_eq (hle e he (hτ e he x hx).1)
      (hτ e he x hx).2.1 (hτ e he x hx).2.2 one_pos
  choose C₂ hC₂ using hhoro
  obtain ⟨C, hCe, hCx⟩ : ∃ C, (∀ e he, C₁ e he ≤ C) ∧ ∀ e he x hx, C₂ e he x hx ≤ C := by
    have := hE.to_subtype
    have := fun e : E => (hGF e e.2).finite.to_subtype
    obtain ⟨B₁, hB₁⟩ := (Set.finite_range fun e : E => C₁ e e.2).bddAbove
    obtain ⟨B₂, hB₂⟩ := (Set.finite_range fun q : (e : E) × X e =>
      C₂ q.1 q.1.2 q.2 q.2.2).bddAbove
    exact ⟨max B₁ B₂, fun e he => (hB₁ ⟨⟨e, he⟩, rfl⟩).trans (le_max_left _ _),
      fun e he x hx => (hB₂ ⟨⟨⟨e, he⟩, ⟨x, hx⟩⟩, rfl⟩).trans (le_max_right _ _)⟩
  have hpull : ∀ x y, T.Adj x y → ∀ p ∈ chords (frontier (D x y)), ∀ (e : V × V) (γ : SL(2, ℂ)),
      frontier (D x y) = moebiusAtInfinity γ '' J e → γ⁻¹ • p ∈ chords (J e) := by
    intro x y _ p hp e γ he
    refine smul_mem_chords hp fun w hw => ?_
    rw [he] at hw
    obtain ⟨v, hv, rfl⟩ := hw
    show moebiusAtInfinity γ⁻¹ (moebiusAtInfinity γ v) ∈ _
    rwa [moebiusAtInfinity_inv_apply]
  have hW : ∀ x y, T.Adj x y → ∀ p ∈ chords (frontier (D x y)),
      (∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C) ∨ ∃ β ∈ 𝔅, p ∈ β := fun x y hxy p hp => by
    obtain ⟨e, he, γ, hγ, hfr⟩ := hedge x y hxy
    rcases hC₁ e he _ (hpull x y hxy p hp e γ hfr) with ⟨δ, hδ, hd⟩ | ⟨v, hv, h, hh, hlt⟩
    · refine Or.inl ⟨γ * δ, mul_mem hγ (hle e he hδ), ?_⟩
      rw [mul_smul, ← dist_smul γ⁻¹, inv_smul_smul]
      exact hd.trans (hCe e he)
    · refine Or.inr ⟨_, ⟨e, he, v, hv, γ * h, mul_mem hγ (hle e he hh), rfl⟩, ?_⟩
      show dist p _ < 1
      rw [← dist_smul γ⁻¹]
      simpa [mul_smul] using hlt
  have hfin : ∀ R, {e : V × V | T.Adj e.1 e.2 ∧
      ∃ p ∈ chords (frontier (D e.1 e.2)), dist basePoint p ≤ R}.Finite := fun R => by
    have hF : ∀ e ∈ E, ∃ F : Set SL(2, ℂ), F.Finite ∧ ∀ γ ∈ Γ, ∀ p ∈ chords (J e),
        dist basePoint (γ • p) ≤ R → ∃ f ∈ F, f⁻¹ * γ ∈ H e := fun e he => by
      have := hdisc e he
      exact (hGF e he).exists_finite_cosets (hle e he) isClosed_frontier (hinv e he) R
    choose F hFfin hF using hF
    refine (hE.biUnion' fun e he => (hFfin e he).biUnion fun f _ =>
      hmult (moebiusAtInfinity f '' J e)).subset ?_
    rintro ⟨x, y⟩ ⟨hxy, p, hp, hd⟩
    obtain ⟨e, he, γ, hγ, hfr⟩ := hedge x y hxy
    obtain ⟨f, hf, hfγ⟩ := hF e he γ hγ _ (hpull x y hxy p hp e γ hfr) (by rwa [smul_inv_smul])
    simp only [Set.mem_iUnion]
    refine ⟨e, he, f, hf, hxy, ?_⟩
    rw [hfr]
    ext w
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨_, hinv e he _ hfγ v hv, by rw [← moebiusAtInfinity_mul, mul_inv_cancel_left]⟩
    · rintro ⟨v, hv, rfl⟩
      refine ⟨_, hinv e he _ (inv_mem hfγ) v hv, ?_⟩
      rw [← moebiusAtInfinity_mul, _root_.mul_inv_rev, inv_inv, mul_inv_cancel_left]
  have hexit : ∀ β ∈ 𝔅, ∀ p ∈ frontier β, ∃ δ ∈ Γ, dist (δ • basePoint) p ≤ C := by
    rintro _ ⟨e, he, x, hx, γ, hγ, rfl⟩ p hp
    have h1 : dist p ((γ * τ e x * γ⁻¹) • p) = 1 :=
      frontier_lt_subset_eq (continuous_id.dist (isometry_smul UpperHalfSpace _).continuous)
        continuous_const hp
    obtain ⟨δ, hδ, hd⟩ := hC₂ e he x hx (γ⁻¹ • p) (by
      rw [← h1, ← dist_smul γ]
      simp [mul_smul])
    refine ⟨γ * δ, mul_mem hγ hδ, ?_⟩
    rw [mul_smul, ← dist_smul γ⁻¹, inv_smul_smul]
    exact hd.trans (hCx e he x hx)
  obtain ⟨g, rfl, hg | ⟨_, ⟨e, he, x, hx, γ, hγ, rfl⟩, t₀, ht₀, hray⟩⟩ :=
    exists_axis_of_isTreePairing hP hW hfin hexit hnest
  · exact Or.inl (isRadialPoint_of_dist_axis hg)
  · have hpar : ((γ * τ e x * γ⁻¹ : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ).IsParabolic := by
      have := (isParabolic_conj_iff' γ⁻¹ (τ e x)).2 (hτ e he x hx).2.1
      rwa [inv_inv] at this
    have hfix : moebiusAtInfinity (γ * τ e x * γ⁻¹) (moebiusAtInfinity γ x) =
        moebiusAtInfinity γ x := by
      rw [moebiusAtInfinity_mul, moebiusAtInfinity_mul, moebiusAtInfinity_inv_apply,
        (hτ e he x hx).2.2]
    rw [eq_of_forall_dist_smul_lt hpar hfix ht₀ hray]
    exact Or.inr ((hcusp e he x hx).translate hγ)

end Kleinian
