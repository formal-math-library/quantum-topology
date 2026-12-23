import Canon.Lemmas.GeometricCanonicalBasis.ImageMapSmooth

/-!
# Charts as affine spaces over a product

An affine space is an affine space over the product of two affine spaces, in each way to choose two
disjoint sets of coordinates. `exists_iso_chart` is the case of a chart of the scheme of
representations `V` with a stable subrepresentation `W`: two sets of coordinates are the matrix
entries of `W` and of `V / W`.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits

namespace ComparisonTheorems.GeometricCanonicalBasis

/-- The affine space with coordinates `A` over `S` is an affine space over the product `Z` of the
affine spaces with coordinates `B` and `C`, when `B` and `C` are disjoint subsets of `A`. -/
theorem exists_iso_affineSpace {S Z : Scheme.{u}} {A B C : Type u} {b : B → A} {c : C → A}
    (hb : b.Injective) (hc : c.Injective) (hbc : ∀ i j, b i ≠ c j) {p : Z ⟶ 𝔸(B; S)}
    {q : Z ⟶ 𝔸(C; S)} (h : IsPullback p q (𝔸(B; S) ↘ S) (𝔸(C; S) ↘ S)) :
    ∃ e : 𝔸({a // a ∉ Set.range b ∧ a ∉ Set.range c}; Z) ≅ 𝔸(A; S),
      e.hom ≫ AffineSpace.reindex b S = (𝔸(_; Z) ↘ Z) ≫ p ∧
      e.hom ≫ AffineSpace.reindex c S = (𝔸(_; Z) ↘ Z) ≫ q ∧
      ∀ j : {a // a ∉ Set.range b ∧ a ∉ Set.range c},
        e.hom.appTop (AffineSpace.coord S j.1) = AffineSpace.coord Z j := by
  let J := {a // a ∉ Set.range b ∧ a ∉ Set.range c}
  let f : 𝔸(A; S) ⟶ 𝔸(J; Z) := AffineSpace.homOfVector
    (h.lift (AffineSpace.reindex b S) (AffineSpace.reindex c S) (by simp))
    fun j => AffineSpace.coord S j.1
  let v : A → Γ(𝔸(J; Z), ⊤) := Function.extend b
    (fun i => ((𝔸(J; Z) ↘ Z) ≫ p).appTop (AffineSpace.coord S i)) (Function.extend c
      (fun i => ((𝔸(J; Z) ↘ Z) ≫ q).appTop (AffineSpace.coord S i))
      (Function.extend Subtype.val (AffineSpace.coord Z) 0))
  have h₁ (i : B) : v (b i) = ((𝔸(J; Z) ↘ Z) ≫ p).appTop (AffineSpace.coord S i) :=
    hb.extend_apply _ _ _
  have h₂ (i : C) : v (c i) = ((𝔸(J; Z) ↘ Z) ≫ q).appTop (AffineSpace.coord S i) :=
    (Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => hbc _ _ hj).trans (hc.extend_apply _ _ _)
  have h₃ (j : J) : v j.1 = AffineSpace.coord Z j :=
    (Function.extend_apply' _ _ _ j.2.1).trans ((Function.extend_apply' _ _ _ j.2.2).trans
      (Subtype.val_injective.extend_apply _ _ _))
  let g : 𝔸(J; Z) ⟶ 𝔸(A; S) := AffineSpace.homOfVector ((𝔸(J; Z) ↘ Z) ≫ p ≫ 𝔸(B; S) ↘ S) v
  have hg₁ : g ≫ AffineSpace.reindex b S = (𝔸(J; Z) ↘ Z) ≫ p := by
    refine AffineSpace.hom_ext (by simp [g]) fun i => ?_
    rw [← h₁, Scheme.Hom.comp_appTop]
    simp [g]
  have hg₂ : g ≫ AffineSpace.reindex c S = (𝔸(J; Z) ↘ Z) ≫ q := by
    refine AffineSpace.hom_ext (by simp [g, h.w]) fun i => ?_
    rw [← h₂, Scheme.Hom.comp_appTop]
    simp [g]
  have hg₃ (j : J) : g.appTop (AffineSpace.coord S j.1) = AffineSpace.coord Z j :=
    (AffineSpace.homOfVector_appTop_coord _ _ _).trans (h₃ j)
  have hf₁ : f ≫ (𝔸(J; Z) ↘ Z) ≫ p = AffineSpace.reindex b S := by
    rw [AffineSpace.homOfVector_over_assoc, h.lift_fst]
  have hf₂ : f ≫ (𝔸(J; Z) ↘ Z) ≫ q = AffineSpace.reindex c S := by
    rw [AffineSpace.homOfVector_over_assoc, h.lift_snd]
  refine ⟨⟨g, f, AffineSpace.hom_ext (h.hom_ext ?_ ?_) fun j => ?_,
    AffineSpace.hom_ext ?_ fun a => ?_⟩, hg₁, hg₂, hg₃⟩
  · simp only [Category.assoc, Category.id_comp]
    exact (congrArg (g ≫ ·) hf₁).trans hg₁
  · simp only [Category.assoc, Category.id_comp]
    exact (congrArg (g ≫ ·) hf₂).trans hg₂
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop]
    exact (congrArg g.appTop (AffineSpace.homOfVector_appTop_coord _ _ j)).trans (hg₃ j)
  · rw [Category.assoc, AffineSpace.homOfVector_over, ← Category.assoc (_ ↘ _), ← Category.assoc,
      hf₁, AffineSpace.reindex_over, Category.id_comp]
  · rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop]
    refine (congrArg f.appTop (AffineSpace.homOfVector_appTop_coord _ v a)).trans ?_
    by_cases hab : a ∈ Set.range b
    · obtain ⟨i, rfl⟩ := hab
      rw [h₁]
      exact (congrArg (fun m : 𝔸(A; S) ⟶ _ => m.appTop (AffineSpace.coord S i)) hf₁).trans
        (AffineSpace.reindex_appTop_coord _ _ _)
    by_cases hac : a ∈ Set.range c
    · obtain ⟨i, rfl⟩ := hac
      rw [h₂]
      exact (congrArg (fun m : 𝔸(A; S) ⟶ _ => m.appTop (AffineSpace.coord S i)) hf₂).trans
        (AffineSpace.reindex_appTop_coord _ _ _)
    · rw [h₃ ⟨a, hab, hac⟩]
      exact AffineSpace.homOfVector_appTop_coord _ _ _

variable {I Ω : Type u} {out inn : Ω → I} {k : Type u} [Field k] {t w : I → ℕ}

/-- Different entries of the quotient are different coordinates of the chart. -/
theorem quotIndex_injective : (quotIndex : _ → ChartIndex out inn ![t, w]).Injective := by
  rintro ⟨a, p, q⟩ ⟨a', p', q'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
  have h := Prod.mk.inj (congrArg Subtype.val (eq_of_heq h))
  obtain rfl := eq_of_heq (Sigma.mk.inj h.1).2
  obtain rfl := eq_of_heq (Sigma.mk.inj h.2).2
  rfl

/-- Different entries of the subrepresentation are different coordinates of the chart. -/
theorem subIndex_injective : (subIndex : _ → ChartIndex out inn ![t, w]).Injective := by
  rintro ⟨a, p, q⟩ ⟨a', p', q'⟩ h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
  have h := Prod.mk.inj (congrArg Subtype.val (eq_of_heq h))
  obtain rfl := eq_of_heq (Sigma.mk.inj h.1).2
  obtain rfl := eq_of_heq (Sigma.mk.inj h.2).2
  rfl

/-- No coordinate of the chart belongs both to the quotient and to the subrepresentation. -/
theorem quotIndex_ne_subIndex (i j) : (quotIndex i : ChartIndex out inn ![t, w]) ≠ subIndex j := by
  obtain ⟨a, p, q⟩ := i
  obtain ⟨a', p', q'⟩ := j
  intro h
  obtain ⟨rfl, h⟩ := Sigma.mk.inj (Sum.inr.inj h)
  exact absurd (congrArg (·.1.1.1) (eq_of_heq h)) Fin.zero_ne_one

/-- A chart of the scheme of the representations `V` with a stable subrepresentation `W` is an
affine space over the product of the schemes of the representations `V / W` and `W`. -/
theorem exists_iso_chart {Z : Scheme.{u}} {p : Z ⟶ repSpace out inn k t}
    {q : Z ⟶ repSpace out inn k w} (h : IsPullback p q (repSpace out inn k t ↘ Spec (.of k))
      (repSpace out inn k w ↘ Spec (.of k))) :
    ∃ e : 𝔸({a : ChartIndex out inn ![t, w] //
        a ∉ Set.range quotIndex ∧ a ∉ Set.range subIndex}; Z) ≅
          𝔸(ChartIndex out inn ![t, w]; Spec (.of k)),
      e.hom ≫ AffineSpace.reindex quotIndex _ = (𝔸(_; Z) ↘ Z) ≫ p ∧
      e.hom ≫ AffineSpace.reindex subIndex _ = (𝔸(_; Z) ↘ Z) ≫ q ∧
      ∀ j, e.hom.appTop (AffineSpace.coord _ j.1) = AffineSpace.coord Z j :=
  exists_iso_affineSpace quotIndex_injective subIndex_injective quotIndex_ne_subIndex h

end ComparisonTheorems.GeometricCanonicalBasis
