/-
The direct image of the constant sheaf of a scheme with a paving.
-/
import Canon.Lemmas.GeometricCanonicalBasis.AdicAbelian
import Canon.Lemmas.GeometricCanonicalBasis.ClosedFiltration
import Canon.Lemmas.GeometricCanonicalBasis.ConstantSheaf
import Canon.Lemmas.GeometricCanonicalBasis.EvenPieces
import Canon.Lemmas.GeometricCanonicalBasis.Linear
import Canon.Lemmas.GeometricCanonicalBasis.Recollement.Complex

/-!
# Direct images of constant sheaves and pavings

Let `π : Z ⟶ H` be a morphism and let `Z` be paved by pieces. The direct image of the constant sheaf
of `Z` is put together from the direct images of the constant sheaves of the pieces, extended by
zero to their closures. If each of these has morphisms to a single shift of a complex `B`, in an
even degree, then the dimensions of the spaces of morphisms to the shifts of `B` count the pieces.

## Main results

* `exists_triangle_constant`: the triangle of an open piece.
* `IsPaving.finrank_hom_eq_card`: the dimensions.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

section Triangle

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The objects of an exact triangle may be replaced by isomorphic ones. -/
theorem exists_distTriang_of_isos {T : Triangle C} (hT : T ∈ distTriang C) {X Y Z : C}
    (e₁ : X ≅ T.obj₁) (e₂ : Y ≅ T.obj₂) (e₃ : Z ≅ T.obj₃) :
    ∃ (f : X ⟶ Y) (g : Y ⟶ Z) (h : Z ⟶ X⟦(1 : ℤ)⟧), Triangle.mk f g h ∈ distTriang C :=
  have h₁ : (e₁.hom ≫ T.mor₁ ≫ e₂.inv) ≫ e₂.hom = e₁.hom ≫ T.mor₁ := by simp
  have h₂ : (e₂.hom ≫ T.mor₂ ≫ e₃.inv) ≫ e₃.hom = e₂.hom ≫ T.mor₂ := by simp
  have h₃ : (e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧' ) ≫ e₁.hom⟦(1 : ℤ)⟧' = e₃.hom ≫ T.mor₃ := by
    simp [← Functor.map_comp]
  ⟨_, _, _, isomorphic_distinguished _ hT (Triangle.mk _ _ _)
    (Triangle.isoMk _ _ e₁ e₂ e₃ h₁ h₂ h₃)⟩

end Triangle

variable {ℓ : ℕ} [Fact ℓ.Prime] {X Z T U H : Scheme.{u}}

/-- The constant sheaf of the empty scheme is zero. -/
theorem isZero_constant_of_isEmpty [IsEmpty X] : IsZero (AdicComplex.constant ℓ X) :=
  (DerivedCategory.Plus.singleFunctor _ 0).map_isZero
    (support_eq_empty_iff.1 (Set.eq_empty_of_isEmpty _))

/-- The direct image of the constant sheaf along a surjective closed immersion is the constant
sheaf. -/
theorem nonempty_pushforward_constant_iso_of_surjective (t : T ⟶ Z) [IsClosedImmersion t]
    (ht : Function.Surjective t) :
    Nonempty ((AdicComplex.pushforward ℓ t).obj (AdicComplex.constant ℓ T) ≅
      AdicComplex.constant ℓ Z) := by
  have h := isRecollement (ℓ := ℓ) (i := t) (j := Scheme.emptyTo Z) (by
    rw [ht.range_eq, Set.range_eq_empty]
    exact isCompl_top_bot)
  have := h.isIso_unit_app (K := AdicComplex.constant ℓ Z)
    (isZero_constant_of_isEmpty.of_iso (AdicComplex.pullbackConstantIso ℓ _))
  exact ⟨((AdicComplex.pushforward ℓ t).mapIso (AdicComplex.pullbackConstantIso ℓ t)).symm ≪≫
    (asIso ((AdicComplex.pullbackPushforwardAdjunction ℓ t).unit.app _)).symm⟩

/-- The constant sheaf of a scheme is an extension of the constant sheaf of a closed subscheme by
the constant sheaf of its complement, extended by zero. So are the direct images. -/
theorem exists_triangle_constant (i : Z ⟶ X) (j : U ⟶ X) [IsClosedImmersion i] [IsOpenImmersion j]
    [QuasiCompact j] (h : IsCompl (Set.range i) (Set.range j)) (π : X ⟶ H) :
    ∃ (f : (AdicComplex.pushforward ℓ π).obj ((AdicComplex.extendByZero ℓ j).obj
        (AdicComplex.constant ℓ U)) ⟶ (AdicComplex.pushforward ℓ π).obj (AdicComplex.constant ℓ X))
      (g : _ ⟶ (AdicComplex.pushforward ℓ (i ≫ π)).obj (AdicComplex.constant ℓ Z)) (δ : _),
      Triangle.mk f g δ ∈ distTriang (AdicComplex ℓ H) := by
  obtain ⟨δ, hδ⟩ := AdicComplex.exists_triangle_extendByZero h (AdicComplex.constant ℓ X)
  exact exists_distTriang_of_isos ((AdicComplex.pushforward ℓ π).map_distinguished _ hδ)
    ((AdicComplex.pushforward ℓ π).mapIso ((AdicComplex.extendByZero ℓ j).mapIso
      (AdicComplex.pullbackConstantIso ℓ j).symm)) (Iso.refl _)
    ((AdicComplex.pushforwardComp ℓ i π).symm.app _ ≪≫ (AdicComplex.pushforward ℓ π).mapIso
      ((AdicComplex.pushforward ℓ i).mapIso (AdicComplex.pullbackConstantIso ℓ i).symm))

/-- **Direct images of constant sheaves and pavings.** Let `Z` be paved by `ψ i : C i ⟶ Z`. For
each piece, and each closed subscheme `t : T ⟶ Z` in which it is open, suppose that the direct image
of the constant sheaf of `C i`, extended by zero to `T`, has morphisms to a single shift of `B`, the
one by `2 (c i)`, and that they form a space of dimension one. Then the number of pieces with
`2 (c i) = n` is the dimension of the space of morphisms from the direct image of the constant sheaf
of `Z` to `B⟦n⟧`. -/
theorem IsPaving.finrank_hom_eq_card {ι : Type*} {C : ι → Scheme.{u}} {ψ : ∀ i, C i ⟶ Z}
    (hψ : IsPaving ψ) [∀ i, IsReduced (C i)] [∀ i, QuasiCompact (ψ i)] (π : Z ⟶ H)
    (B : AdicComplex ℓ H) (c : ι → ℤ)
    (hcell : ∀ (i : ι) (T : Scheme.{u}) (t : T ⟶ Z) (j : C i ⟶ T) [IsClosedImmersion t]
      [IsOpenImmersion j] [QuasiCompact j], j ≫ t = ψ i →
        (∀ n ≠ 2 * c i, ∀ f : (AdicComplex.pushforward ℓ (t ≫ π)).obj
          ((AdicComplex.extendByZero ℓ j).obj (AdicComplex.constant ℓ (C i))) ⟶ B⟦n⟧, f = 0) ∧
        Module.finrank (PadicAlgCl ℓ) ((AdicComplex.pushforward ℓ (t ≫ π)).obj
          ((AdicComplex.extendByZero ℓ j).obj (AdicComplex.constant ℓ (C i))) ⟶ B⟦2 * c i⟧) = 1)
    (n : ℤ) : FiniteDimensional (PadicAlgCl ℓ)
        ((AdicComplex.pushforward ℓ π).obj (AdicComplex.constant ℓ Z) ⟶ B⟦n⟧) ∧
      Module.finrank (PadicAlgCl ℓ)
        ((AdicComplex.pushforward ℓ π).obj (AdicComplex.constant ℓ Z) ⟶ B⟦n⟧) =
        Nat.card {i // 2 * c i = n} := by
  obtain ⟨r, e, T, t, s, j, hts, ht, hT, hj⟩ := hψ.exists_closed_filtration
  let Q (n : ℕ) := (AdicComplex.pushforward ℓ (t n ≫ π)).obj (AdicComplex.constant ℓ (T n))
  have hG (n : ℕ) : ∃ (G : AdicComplex ℓ H) (a : ℤ), ∀ hn : n < r, a = c (e ⟨n, hn⟩) ∧
      (∃ (f : G ⟶ Q n) (g : Q n ⟶ Q (n + 1)) (δ : Q (n + 1) ⟶ G⟦(1 : ℤ)⟧),
        Triangle.mk f g δ ∈ distTriang (AdicComplex ℓ H)) ∧
      (∀ m ≠ 2 * a, ∀ f : G ⟶ B⟦m⟧, f = 0) ∧
      Module.finrank (PadicAlgCl ℓ) (G ⟶ B⟦2 * a⟧) = 1 := by
    by_cases hn : n < r
    · obtain ⟨h₁, h₂, h₃⟩ := hj ⟨n, hn⟩
      have := (hts n).1
      have := (hts n).2.1
      have : QuasiCompact (j ⟨n, hn⟩ ≫ t n) := h₂ ▸ inferInstance
      have : QuasiCompact (j ⟨n, hn⟩) := .of_comp _ (t n)
      refine ⟨_, c (e ⟨n, hn⟩), fun _ => ⟨rfl, ?_, hcell _ _ (t n) (j ⟨n, hn⟩) h₂⟩⟩
      have h := exists_triangle_constant (ℓ := ℓ) (s n) (j ⟨n, hn⟩) (h₃ ▸ isCompl_compl.symm)
        (t n ≫ π)
      rwa [← Category.assoc, (hts n).2.2] at h
    · exact ⟨B, 0, fun h => absurd h hn⟩
  choose G a hG using hG
  obtain ⟨-, h⟩ := ComparisonTheorems.GeometricCanonicalBasis.finrank_hom_eq_card (PadicAlgCl ℓ) (B := B)
    r Q G a ((AdicComplex.pushforward ℓ _).map_isZero isZero_constant_of_isEmpty)
    (fun i hi => (hG i hi).2.1) (fun i hi => (hG i hi).2.2.1) fun i hi => (hG i hi).2.2.2
  have := (hts 0).1
  obtain ⟨e₀⟩ := nonempty_pushforward_constant_iso_of_surjective (ℓ := ℓ) (t 0) ht
  let e' : Q 0 ≅ (AdicComplex.pushforward ℓ π).obj (AdicComplex.constant ℓ Z) :=
    (AdicComplex.pushforwardComp ℓ (t 0) π).symm.app _ ≪≫ (AdicComplex.pushforward ℓ π).mapIso e₀
  let l := Linear.homCongr (PadicAlgCl ℓ) e' (Iso.refl (B⟦n⟧))
  obtain ⟨h₁, h₂⟩ := h n
  refine ⟨Module.Finite.equiv l, l.finrank_eq.symm.trans (h₂.trans ?_)⟩
  rw [← Nat.card_congr (e.subtypeEquiv fun i => Iff.rfl : {i // 2 * c (e i) = n} ≃ _),
    Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine (Finset.card_bij (fun i _ => i.1) (fun i hi => ?_) (fun i _ i' _ => Fin.ext)
    fun i hi => ?_).symm
  · exact Finset.mem_filter.2 ⟨Finset.mem_range.2 i.2, by
      rw [(hG i i.2).1, (Finset.mem_filter.1 hi).2]⟩
  · obtain ⟨hi, h⟩ := Finset.mem_filter.1 hi
    have hi := Finset.mem_range.1 hi
    exact ⟨⟨i, hi⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← (hG i hi).1, h]⟩, rfl⟩

end ComparisonTheorems.GeometricCanonicalBasis
