import Canon.Lemmas.FareySet.CornerMap
import Canon.Lemmas.QuantumTrace.FareyHiatt.Transfer

/-!
# Hiatt's coordinate change of the proofs and the official one

The library characterises Hiatt's coordinate change for a diagonal exchange by its values on the
balanced monomials (`Skein.ChekhovFock.IsHiattFlip`). Two proofs construct it: for tables of sides
as the isomorphism `Skein.ChekhovFock.hiattFlipEquiv`, and for ideal triangulations on a Farey set
as the homomorphism `FareySet.IdealTriangulation.hiattFlipHom`. This file proves that both are the
official coordinate change, and that it is nothing else.

## Main results

* `Published2.Links.QuantumTrace.isHiattFlip_iff_eq_hiattFlipEquiv`: an isomorphism is Hiatt's
  coordinate change if and only if it is the constructed one.
* `Published2.Links.QuantumTrace.isHiattFlip_iff_hiattFlipHom`: the same for the homomorphism on a
  Farey set, read on any table of sides of the surface.
* `Published2.Links.QuantumTrace.exists_table_isHiattFlip_iff_hiattFlipHom`: every diagonal exchange
  on a Farey set comes with such tables, those of two ideal triangulations of the surface.
-/

namespace Published2.Links.QuantumTrace

open Skein Skein.QuantumTorus FareySet FareySet.IdealTriangulation

section Table

variable {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] [Finite E] {R : Type*}
  [CommRing R] [IsDomain R]

/-- For a diagonal exchange in an edge that is the side of two different faces and of no other
place, the isomorphism `Skein.ChekhovFock.hiattFlipEquiv` constructed in the proofs is Hiatt's
coordinate change `Skein.ChekhovFock.IsHiattFlip`, and every isomorphism that is Hiatt's coordinate
change for this exchange is equal to it. -/
theorem isHiattFlip_iff_eq_hiattFlipEquiv (ω : Rˣ) (side : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
    (f₂ : F) (k₂ : Fin 3) (hf : f₁ ≠ f₂) (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂))
    (θ : ChekhovFock.balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R]
      ChekhovFock.balancedFraction ω side) :
    ChekhovFock.IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ θ ↔
      θ = ChekhovFock.hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi := by
  have h : ChekhovFock.IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂
      (ChekhovFock.hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi) :=
    ⟨hf, h₁₂, rfl, fun k hk x hx =>
      (ChekhovFock.coe_hiattFlipEquiv_monomial ω side f₁ k₁ f₂ k₂ hf h₁₂ hi k hk x hx).trans
        (congrArg (· * _) (dilogRatio_eq_prod _ _ _))⟩
  constructor
  · intro hθ
    have key : (θ : ChekhovFock.balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) →ₐ[R]
        ChekhovFock.balancedFraction ω side) =
        ChekhovFock.hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi :=
      ChekhovFock.algHom_ext_balancedFraction ω _ fun k hk x hx =>
        Subtype.ext ((hθ.2.2.2 k hk x hx).trans (h.2.2.2 k hk x hx).symm)
    exact AlgEquiv.ext fun x => DFunLike.congr_fun key x
  · rintro rfl
    exact h

end Table

section Farey

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} [IsFareyAction G C] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {R : Type*} [CommRing R] [IsDomain R]

/-- Let the ideal triangulation `T` on a Farey set be a lift of a table of sides in which every
edge is a side, at most twice, and let `T'` be obtained from `T` by the diagonal exchange in the
common edge of two different faces. Identify the square root fraction algebras of `T` and `T'` with
those of the tables before and after the exchange. An isomorphism between the latter is Hiatt's
coordinate change `Skein.ChekhovFock.IsHiattFlip` if and only if it is the homomorphism
`FareySet.IdealTriangulation.hiattFlipHom` of the proofs. -/
theorem isHiattFlip_iff_hiattFlipHom {F : Type*} [Fintype F] [DecidableEq F] (ω : Rˣ)
    {T T' : IdealTriangulation G p cusp ι} {side : F → Fin 3 → ι} (hT : T.IsLiftOfSide side)
    (hle : Surface.SideLeTwo side) {f₁ f₂ : F} {k₁ k₂ : Fin 3} (hf : f₁ ≠ f₂)
    (h₁₂ : side f₁ k₁ = side f₂ k₂)
    (hT' : T'.IsLiftOfSide (Surface.flipSide side f₁ k₁ f₂ k₂)) (hF : T.IsFlip T' (side f₁ k₁))
    (θ : ChekhovFock.balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R]
      ChekhovFock.balancedFraction ω side) :
    ChekhovFock.IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ θ ↔
      ∀ y, θ (toBalancedFraction ω T' _ hT'.edgeForm_eq hT'.balancedExponents_eq y) =
        toBalancedFraction ω T side hT.edgeForm_eq hT.balancedExponents_eq
          (hiattFlipHom ω hF y) := by
  have hi : ∀ f k, side f k = side f₁ k₁ → (f = f₁ ∧ k = k₁) ∨ (f = f₂ ∧ k = k₂) := by
    intro f k hfk
    rcases hle (f, k) (f₁, k₁) (f₂, k₂) hfk h₁₂ with h | h | h
    · exact Or.inl ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
    · exact absurd (congrArg Prod.fst h) hf
    · exact Or.inr ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  have key : ∀ θ' : ChekhovFock.balancedFraction ω (Surface.flipSide side f₁ k₁ f₂ k₂) ≃ₐ[R]
      ChekhovFock.balancedFraction ω side,
      ChekhovFock.IsHiattFlip ω side (Surface.flipSide side f₁ k₁ f₂ k₂) f₁ k₁ f₂ k₂ θ' →
      ∀ y, θ' (toBalancedFraction ω T' _ hT'.edgeForm_eq hT'.balancedExponents_eq y) =
        toBalancedFraction ω T side hT.edgeForm_eq hT.balancedExponents_eq
          (hiattFlipHom ω hF y) := fun θ' h =>
    toBalancedFraction_hiattFlipHom ω _ _ _ _ hi
      (T.flipMap_eq_flipExponent_of_cornerCount side hT.cornerCount_eq hf h₁₂ hi) hF h
  refine ⟨key θ, fun h => ?_⟩
  have h₀ := (isHiattFlip_iff_eq_hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi _).2 rfl
  have he : θ = ChekhovFock.hiattFlipEquiv ω side f₁ k₁ f₂ k₂ hf h₁₂ hi := AlgEquiv.ext fun z => by
    obtain ⟨y, rfl⟩ := (toBalancedFraction ω T' _ hT'.edgeForm_eq
      hT'.balancedExponents_eq).surjective z
    rw [h, key _ h₀]
  rw [he]
  exact h₀

/-- Every diagonal exchange of ideal triangulations on a Farey set is a lift of a diagonal exchange
of two ideal triangulations of the surface, and on the tables of sides of these the homomorphism
`FareySet.IdealTriangulation.hiattFlipHom` of the proofs is Hiatt's coordinate change
`Skein.ChekhovFock.IsHiattFlip`, and the only one. -/
theorem exists_table_isHiattFlip_iff_hiattFlipHom (ω : Rˣ) {T T' : IdealTriangulation G p cusp ι}
    {i : ι} (hF : T.IsFlip T' i) :
    ∃ (n : ℕ) (T₀ T₀' : Surface.IdealTriangulation S (Fin n) ι) (f₁ f₂ : Fin n) (k₁ k₂ : Fin 3)
      (hT : T.IsLiftOfSide T₀.side) (hT' : T'.IsLiftOfSide T₀'.side),
      T₀.side f₁ k₁ = i ∧ T₀.IsDiagonalExchange T₀' f₁ k₁ f₂ k₂ ∧
        ∀ θ : ChekhovFock.balancedFraction ω T₀'.side ≃ₐ[R] ChekhovFock.balancedFraction ω T₀.side,
          ChekhovFock.IsHiattFlip ω T₀.side T₀'.side f₁ k₁ f₂ k₂ θ ↔
            ∀ y, θ (toBalancedFraction ω T' T₀'.side hT'.edgeForm_eq
                hT'.balancedExponents_eq y) =
              toBalancedFraction ω T T₀.side hT.edgeForm_eq hT.balancedExponents_eq
                (hiattFlipHom ω hF y) := by
  obtain ⟨n, T₀, π, h1, h2, h3, h4⟩ := T.hasCornerMap
  obtain ⟨T₀', π', f₁, f₂, k₁, k₂, hf, rfl, hex, c1, c2, c3, c4⟩ :=
    hF.exists_corner_map T₀ π h1 h2 h3 h4
  have hT : T.IsLiftOfSide T₀.side := ⟨π, h1, h2, h3, h4⟩
  have hT' : T'.IsLiftOfSide T₀'.side := ⟨π', c1, c2, c3, c4⟩
  refine ⟨n, T₀, T₀', f₁, f₂, k₁, k₂, hT, hT', rfl, hex, ?_⟩
  have hs : T₀'.side = Surface.flipSide T₀.side f₁ k₁ f₂ k₂ := hex.2.2.1
  have main : ∀ (s : Fin n → Fin 3 → ι), s = Surface.flipSide T₀.side f₁ k₁ f₂ k₂ →
      ∀ (hs' : T'.IsLiftOfSide s)
        (θ : ChekhovFock.balancedFraction ω s ≃ₐ[R] ChekhovFock.balancedFraction ω T₀.side),
        ChekhovFock.IsHiattFlip ω T₀.side s f₁ k₁ f₂ k₂ θ ↔
          ∀ y, θ (toBalancedFraction ω T' s hs'.edgeForm_eq hs'.balancedExponents_eq y) =
            toBalancedFraction ω T T₀.side hT.edgeForm_eq hT.balancedExponents_eq
              (hiattFlipHom ω hF y) := by
    rintro s rfl hs' θ
    exact isHiattFlip_iff_hiattFlipHom ω hT T₀.side_le_two hf hex.2.1 hs' hF θ
  exact main _ hs hT'

end Farey

end Published2.Links.QuantumTrace
