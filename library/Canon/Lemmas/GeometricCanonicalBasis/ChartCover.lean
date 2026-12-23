import Canon.Lemmas.GeometricCanonicalBasis.CellularCover
import Canon.Lemmas.GeometricCanonicalBasis.ChartOrder
import Canon.Lemmas.GeometricCanonicalBasis.ChartProduct
import Canon.Lemmas.GeometricCanonicalBasis.FlagDimension

/-!
# The charts of the scheme of stable subspaces as a cellular cover

The scheme of the representations `V` with a stable subrepresentation `W` has a cellular cover by
affine spaces over the product of the spaces of representations on `V / W` and on `W`. Over these
charts there are exact sequences `0 → W → V → T → 0` of representations.

## Main results

* `exists_isCellularCover`: the charts.
* `card_chartIndex_compl`: their relative dimension.
* `IsCellularCover.restrict`: the restriction of a cellular cover.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The points of a base change of a morphism. -/
theorem range_of_isPullback {P X Y S : Scheme.{u}} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S}
    (sq : IsPullback a b f g) : Set.range a = f ⁻¹' Set.range g := by
  rw [← Scheme.Pullback.range_fst f g, ← sq.isoPullback_hom_fst, Scheme.Hom.comp_base,
    TopCat.coe_comp, Set.range_comp, sq.isoPullback.hom.surjective.range_eq, Set.image_univ]

/-- The restriction of a cellular cover by affine spaces over `S` to the part over an open
subscheme of `S`. -/
theorem IsCellularCover.restrict {S S₀ X X₀ : Scheme.{u}} {J : Type u} {κ : Type*}
    {φ : κ → (𝔸(J; S) ⟶ X)} [∀ σ, IsOpenImmersion (φ σ)] {b : κ} (h : IsCellularCover φ b)
    {i : S₀ ⟶ S} {j : X₀ ⟶ X} [IsOpenImmersion j] {φ₀ : κ → (𝔸(J; S₀) ⟶ X₀)}
    [∀ σ, IsOpenImmersion (φ₀ σ)]
    (sq : ∀ σ, IsPullback (φ₀ σ) (AffineSpace.map J i) j (φ σ)) : IsCellularCover φ₀ b := by
  have hr (σ) : (φ₀ σ).opensRange = j ⁻¹ᵁ (φ σ).opensRange :=
    TopologicalSpace.Opens.ext (range_of_isPullback (sq σ))
  intro P hP hP'
  refine h (fun O => P (j ⁻¹ᵁ O)) (hr b ▸ hP) fun O σ A hA hO hA' h => ?_
  have := hP' (j ⁻¹ᵁ O) σ A hA (hr b ▸ fun x hx => hO hx) (fun x => ?_) h
  · rw [hr] at this
    exact this
  · have h₁ : φ₀ σ x ∈ j ⁻¹ᵁ O ↔ φ σ (AffineSpace.map J i x) ∈ O := by
      rw [← Scheme.Hom.comp_apply, ← (sq σ).w]
      rfl
    simp only [h₁, hA', ← AffineSpace.map_appTop_coord i, ← Scheme.preimage_basicOpen_top]
    rfl

variable {I Ω : Type u} [Finite I] {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ}

/-- The scheme of the representations with a stable subrepresentation has a cellular cover by affine
spaces over the product `Z` of the spaces of representations on the quotient and on the
subrepresentation. Over these charts the stable subrepresentation belongs to an exact sequence. -/
theorem exists_isCellularCover [Infinite k] {Z : Scheme.{u}} {p : Z ⟶ repSpace out inn k t}
    {q : Z ⟶ repSpace out inn k w} (h : IsPullback p q (repSpace out inn k t ↘ Spec (.of k))
      (repSpace out inn k w ↘ Spec (.of k))) :
    ∃ (φ : (∀ i, (Σ r, Fin (![t, w] r i)) ≃ Fin ((t + w) i)) →
        (𝔸({a : ChartIndex out inn ![t, w] //
          a ∉ Set.range quotIndex ∧ a ∉ Set.range subIndex}; Z) ⟶
            flagScheme out inn k (t + w) ![t, w]))
      (_ : ∀ σ, IsOpenImmersion (φ σ)), (∃ b, IsCellularCover φ b) ∧
      ∀ σ, ∃ s : 𝔸(_; Z) ⟶ sequenceScheme out inn k t w, s ≫ imageMap out inn k t w = φ σ ∧
        s ≫ quotMap out inn k t w = (𝔸(_; Z) ↘ Z) ≫ p ∧
        s ≫ subMap out inn k t w = (𝔸(_; Z) ↘ Z) ≫ q := by
  obtain ⟨s, hs, hs'⟩ := exists_section_imageMap out inn k t w
  obtain ⟨e, he, he', he''⟩ := exists_iso_chart h
  have := fun σ => (hs σ).1
  refine ⟨fun σ => e.hom ≫ s σ ≫ imageMap out inn k t w, inferInstance, ?_, fun σ =>
    ⟨e.hom ≫ s σ, Category.assoc _ _ _, ?_, ?_⟩⟩
  · have hk (σ) : (s σ ≫ imageMap out inn k t w) ≫ flagMap out inn k (t + w) ![t, w] ≫
        (repSpace out inn k (t + w) ↘ Spec (.of k)) = (𝔸(_; Spec (.of k)) ↘ Spec (.of k)) := by
      have h₁ : (subMap out inn k t w ≫ repSpace out inn k w ↘ Spec (.of k)) = _ :=
        (universalSequence out inn k t w).sub_over
      rw [← imageMap_comp_flagMap] at h₁
      rw [Category.assoc, ← Category.assoc (imageMap out inn k t w), ← h₁, ← Category.assoc,
        (hs σ).2.2.2.1, AffineSpace.reindex_over]
    obtain ⟨b, hb⟩ := exists_chart_induction (out := out) (inn := inn) (k := k) (d := t + w)
      (l := ![t, w]) (φ := fun σ => s σ ≫ imageMap out inn k t w) (fun i => by simp)
      (fun σ => (hs σ).2.1) hk
    have hr (σ) : (e.hom ≫ s σ ≫ imageMap out inn k t w).opensRange =
        (s σ ≫ imageMap out inn k t w).opensRange :=
      Scheme.Hom.opensRange_comp_of_isIso _ _
    have hJ (a) : (.inl a : ChartIndex out inn ![t, w]) ∉ Set.range quotIndex ∧
        (.inl a : ChartIndex out inn ![t, w]) ∉ Set.range subIndex :=
      ⟨fun ⟨_, h⟩ => Sum.inr_ne_inl h, fun ⟨_, h⟩ => Sum.inr_ne_inl h⟩
    refine ⟨b, fun P hP hP' => hb P (hr b ▸ hP) fun O σ A hA hO hA' h => ?_⟩
    rw [← hr]
    refine hP' O σ {j | ∃ a ∈ A, j.1 = .inl a} ?_ (hr b ▸ hO) (fun x => ?_) h
    · obtain ⟨a, ha⟩ := hA
      exact ⟨⟨.inl a, hJ a⟩, a, ha, rfl⟩
    · have key (a) : e.hom x ∈ (𝔸(_; Spec (.of k))).basicOpen (AffineSpace.coord _ (.inl a)) ↔
          x ∈ 𝔸(_; Z).basicOpen (AffineSpace.coord Z ⟨.inl a, hJ a⟩) := by
        rw [← he'', ← Scheme.preimage_basicOpen_top]
        rfl
      refine (hA' (e.hom x)).trans ⟨fun ⟨a, ha, hx⟩ => ⟨_, ⟨a, ha, rfl⟩, (key a).1 hx⟩, ?_⟩
      rintro ⟨⟨_, h₁⟩, ⟨a, ha, rfl⟩, hx⟩
      exact ⟨a, ha, (key a).2 hx⟩
  · rw [Category.assoc, (hs σ).2.2.1, he]
  · rw [Category.assoc, (hs σ).2.2.2.1, he']

variable [Finite Ω] (out inn t w) in
/-- The charts of the scheme of the representations with a stable subrepresentation of dimension
vector `w` are affine spaces over the scheme of pairs of representations. Their relative dimension
is the number `inductionShift`. -/
theorem card_chartIndex_compl : Nat.card {a : ChartIndex out inn ![t, w] //
    a ∉ Set.range quotIndex ∧ a ∉ Set.range subIndex} = inductionShift out inn t w := by
  have := Fintype.ofFinite I
  have := Fintype.ofFinite Ω
  have h := card_chartIndex_append out inn (ν := ![t]) (ν' := ![w]) (Fin.sum_univ_one _)
    (Fin.sum_univ_one _)
  have e : Fin.append ![t] ![w] = ![t, w] := by
    ext r
    fin_cases r <;> rfl
  have key (t : I → ℕ) : Nat.card (ChartIndex out inn ![t]) =
      Nat.card (Σ h : Ω, Fin (t (inn h)) × Fin (t (out h))) := by
    rw [card_chartIndex]
    simp
  have h' := Set.ncard_add_ncard_compl (Set.range quotIndex ∪ Set.range subIndex :
    Set (ChartIndex out inn ![t, w]))
  rw [Set.ncard_union_eq (Set.disjoint_range_iff.2 quotIndex_ne_subIndex),
    Set.ncard_range_of_injective quotIndex_injective,
    Set.ncard_range_of_injective subIndex_injective] at h'
  rw [e, key, key] at h
  exact (Nat.card_congr (Equiv.subtypeEquivRight fun a => not_or.symm)).trans
    (Nat.add_left_cancel (h'.trans h))

end ComparisonTheorems.GeometricCanonicalBasis
