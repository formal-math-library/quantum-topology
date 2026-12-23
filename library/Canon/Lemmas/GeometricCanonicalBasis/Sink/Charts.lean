import Canon.Lemmas.GeometricCanonicalBasis.ChartCover
import Canon.Lemmas.GeometricCanonicalBasis.Sink.OpenStratum

/-!
# Charts of the stratum of maximal rank at a sink

Let `i` be a sink of a quiver and let `U` be the scheme of the representations `V` whose image at
`i` has at least the dimension `w i`. The representations where it has this dimension form a closed
subscheme `P` of `U`. It has a cellular cover by affine spaces over the scheme of the
representations on `W` whose image at `i` is everything.

## Main results

* `exists_isCellularCover_of_sink`: the charts of `P`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {I Ω : Type u} [Finite I] [Finite Ω] {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ}
  {i : I} {κ : Fin 2 → I → ℕ}

/-- The representations whose rank at a sink `i` is `w i` have a cellular cover by affine spaces
over the scheme of the representations on `W` that are onto at `i`. Over these charts, `W` is the
image in an exact sequence of representations. -/
theorem exists_isCellularCover_of_sink [Infinite k] (hi : ∀ h, out h ≠ i) (ht : ∀ l ≠ i, t l = 0)
    (hκ₀ : κ 0 i = t i + 1) (hκ₁ : κ 1 i = w i - 1) (hκ : ∀ l ≠ i, κ 0 l = 0 ∧ κ 1 l = w l)
    {U : Scheme.{u}} (j : U ⟶ repSpace out inn k (t + w)) [IsOpenImmersion j]
    (hj : Set.range j = (Set.range (flagMap out inn k (t + w) κ))ᶜ) :
    ∃ (S₀ P : Scheme.{u}) (ι : S₀ ⟶ repSpace out inn k w)
      (j' : P ⟶ flagScheme out inn k (t + w) ![t, w]) (κ' : P ⟶ U)
      (ψ : (∀ i, (Σ r, Fin (![t, w] r i)) ≃ Fin ((t + w) i)) →
        (𝔸({a : ChartIndex out inn ![t, w] //
          a ∉ Set.range quotIndex ∧ a ∉ Set.range subIndex}; S₀) ⟶ P))
      (_ : ∀ σ, IsOpenImmersion (ψ σ)), IsOpenImmersion ι ∧
        IsPullback j' κ' (flagMap out inn k (t + w) ![t, w]) j ∧ IsClosedImmersion κ' ∧
        (∃ b, IsCellularCover ψ b) ∧ ∀ σ, ∃ s : 𝔸(_; S₀) ⟶ sequenceScheme out inn k t w,
          s ≫ imageMap out inn k t w = ψ σ ≫ j' ∧
          s ≫ subMap out inn k t w = (𝔸(_; S₀) ↘ S₀) ≫ ι := by
  classical
  -- the open part of the space of representations on `W`
  let μ : Fin 2 → I → ℕ := ![Pi.single i 1, w - Pi.single i 1]
  have hμ₀ : μ 0 i = 1 := by simp [μ]
  have hμ₁ : μ 1 i = w i - 1 := by simp [μ]
  have hμ (l : I) (hl : l ≠ i) : μ 0 l = 0 ∧ μ 1 l = w l := by simp [μ, hl]
  have := isProper_flagMap out inn k w μ
  let S₀ : (repSpace out inn k w).Opens :=
    ⟨(Set.range (flagMap out inn k w μ))ᶜ,
      (flagMap out inn k w μ).isClosedMap.isClosed_range.isOpen_compl⟩
  -- the flags over the open part of the space of representations on `V`
  let φ := flagMap out inn k (t + w) ![t, w]
  let j' : pullback φ j ⟶ flagScheme out inn k (t + w) ![t, w] := pullback.fst φ j
  have sq : IsPullback j' (pullback.snd φ j) φ j := .of_hasPullback φ j
  have hj' (y : flagScheme out inn k (t + w) ![t, w]) : y ∈ Set.range j' ↔
      φ y ∉ Set.range (flagMap out inn k (t + w) κ) := by
    rw [range_of_isPullback sq, hj]
    rfl
  -- the charts
  have : IsIso (repSpace out inn k t ↘ Spec (.of k)) := by
    have : IsEmpty (Σ h : Ω, Fin (t (inn h)) × Fin (t (out h))) :=
      ⟨fun ⟨h, _, a⟩ => (ht _ (hi h) ▸ a).elim0⟩
    infer_instance
  obtain ⟨ψ, hψ, ⟨b, hb⟩, hs⟩ := exists_isCellularCover (out := out) (inn := inn) (k := k) (t := t)
    (w := w) (Z := repSpace out inn k w) (p := (repSpace out inn k w ↘ Spec (.of k)) ≫
      inv (repSpace out inn k t ↘ Spec (.of k))) (q := 𝟙 _) (.of_vert_isIso ⟨by simp⟩)
  choose s hs₁ _ hs₃ using hs
  let J := {a : ChartIndex out inn ![t, w] // a ∉ Set.range quotIndex ∧ a ∉ Set.range subIndex}
  have : IsOpenImmersion (AffineSpace.map J S₀.ι) :=
    MorphismProperty.of_isPullback (AffineSpace.isPullback_map S₀.ι).flip inferInstance
  have hmap (σ) (y : 𝔸(J; repSpace out inn k w)) : y ∈ Set.range (AffineSpace.map J S₀.ι) ↔
      ψ σ y ∈ Set.range j' := by
    rw [range_of_isPullback (AffineSpace.isPullback_map S₀.ι), hj', ← hs₁, Scheme.Hom.comp_apply,
      mem_range_flagMap_iff hi ht hκ₀ hκ₁ hκ hμ₀ hμ₁ hμ, ← Scheme.Hom.comp_apply, hs₃,
      Category.comp_id, Scheme.Opens.range_ι]
    rfl
  let ψ₀ (σ) : 𝔸(J; S₀) ⟶ pullback φ j :=
    IsOpenImmersion.lift j' (AffineSpace.map J S₀.ι ≫ ψ σ) (by
      rintro _ ⟨x, rfl⟩
      exact (hmap σ _).1 ⟨x, rfl⟩)
  have hψ₀ (σ) : ψ₀ σ ≫ j' = AffineSpace.map J S₀.ι ≫ ψ σ := IsOpenImmersion.lift_fac _ _ _
  have sq' (σ) : IsPullback (ψ₀ σ) (AffineSpace.map J S₀.ι) j' (ψ σ) :=
    IsOpenImmersion.isPullback _ _ _ _ (hψ₀ σ).symm (Opens.ext (Set.ext fun y => (hmap σ y).symm))
  have hψ₀' (σ) : IsOpenImmersion (ψ₀ σ) :=
    MorphismProperty.of_isPullback (sq' σ).flip inferInstance
  exact ⟨S₀, pullback φ j, S₀.ι, j', pullback.snd φ j, ψ₀, hψ₀', inferInstance, sq,
    isClosedImmersion_of_isPullback hi ht hκ₀ hκ₁ hκ sq fun x => hj.le (Set.mem_range_self x),
    ⟨b, hb.restrict sq'⟩, fun σ => ⟨AffineSpace.map J S₀.ι ≫ s σ, by
      rw [Category.assoc, hs₁, hψ₀], by rw [Category.assoc, hs₃, Category.comp_id,
        AffineSpace.map_over]⟩⟩

end ComparisonTheorems.GeometricCanonicalBasis
