import Canon.Lemmas.GeometricCanonicalBasis.CellularCover
import Canon.Lemmas.GeometricCanonicalBasis.PointStout
import Canon.Lemmas.GeometricCanonicalBasis.StoutOpen

/-!
# Stout perverse sheaves and cellular covers

Let a scheme have a cellular cover by affine spaces over `S`, and let `K` be a complex whose
restrictions to the members of the cover are inverse images of complexes on `S`. If these
restrictions are stout or zero, then `K` is stout or zero.

## Main results

* `IsCellularCover.isStout_or_isZero`: the criterion.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S X Y V : Scheme.{u}} {J : Type u}

/-- The complement of a proper coordinate subspace has a section. -/
theorem exists_section_of_nonempty (i : V ⟶ 𝔸(J; S)) [IsOpenImmersion i] {A : Set J}
    (hA : A.Nonempty)
    (h : ∀ x, x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a)) :
    ∃ s : S ⟶ V, s ≫ i ≫ (𝔸(J; S) ↘ S) = 𝟙 S := by
  obtain ⟨a, ha⟩ := hA
  let s : S ⟶ 𝔸(J; S) := AffineSpace.homOfVector (𝟙 S) 1
  have hs : Set.range s ⊆ Set.range i := by
    rintro _ ⟨x, rfl⟩
    refine (h _).2 ⟨a, ha, ?_⟩
    have : s ⁻¹ᵁ 𝔸(J; S).basicOpen (AffineSpace.coord S a) = ⊤ := by
      rw [Scheme.preimage_basicOpen_top, AffineSpace.homOfVector_appTop_coord, Pi.one_apply,
        Scheme.basicOpen_one]
    exact this.ge (x := x) trivial
  exact ⟨IsOpenImmersion.lift i s hs, by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, AffineSpace.homOfVector_over]⟩

/-- The inverse image of a complex on an affine space is zero if it is zero outside a coordinate
subspace. -/
theorem isZero_of_isZero_pullback_compl (i : V ⟶ 𝔸(J; S)) [IsOpenImmersion i] {A : Set J}
    (hA : A.Nonempty)
    (h : ∀ x, x ∈ Set.range i ↔ ∃ a ∈ A, x ∈ 𝔸(J; S).basicOpen (AffineSpace.coord S a))
    {N : AdicComplex ℓ S} {K : AdicComplex ℓ 𝔸(J; S)}
    (e : K ≅ (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj N)
    (h₀ : IsZero ((AdicComplex.pullback ℓ i).obj K)) : IsZero K := by
  obtain ⟨s, hs⟩ := exists_section_of_nonempty i hA h
  refine (Functor.map_isZero _ (((AdicComplex.pullback ℓ s).map_isZero h₀).of_iso ?_)).of_iso e
  exact (AdicComplex.pullbackId ℓ).symm.app N ≪≫ (eqToIso (congrArg _ hs.symm)).app N ≪≫
    (AdicComplex.pullbackComp ℓ s _).symm.app N ≪≫ (AdicComplex.pullback ℓ s).mapIso
      ((AdicComplex.pullbackComp ℓ i _).symm.app N ≪≫ (AdicComplex.pullback ℓ i).mapIso e.symm)

variable {κ : Type*} {φ : κ → (𝔸(J; S) ⟶ X)} [∀ σ, IsOpenImmersion (φ σ)] {b : κ} {k : Type u}
  [Field k]

/-- Let `X` have a cellular cover by affine spaces over `S`, and let `K` be a complex that is the
inverse image of a complex on `S` on each of them. If the restrictions of `K` to these affine spaces
are stout or zero, then `K` is stout or zero. -/
theorem IsCellularCover.isStout_or_isZero (h : IsCellularCover φ b) [NoetherianSpace X]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] {K : AdicComplex ℓ X}
    (h₁ : ∀ σ, ((AdicComplex.pullback ℓ (φ σ)).obj K).IsStout ∨
      IsZero ((AdicComplex.pullback ℓ (φ σ)).obj K))
    (h₂ : ∀ σ, ∃ N, Nonempty ((AdicComplex.pullback ℓ (φ σ)).obj K ≅
      (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj N)) : K.IsStout ∨ IsZero K := by
  refine h.induction (P := fun {Y} j v => ∀ {L : AdicComplex ℓ Y},
    Nonempty (L ≅ (AdicComplex.pullback ℓ j).obj K) → L.IsStout ∨ IsZero L) ?_ ?_
    ⟨((AdicComplex.pullbackId ℓ).app K).symm⟩
  · intro Y j v _ hv L e
    obtain ⟨f⟩ := nonempty_pullback_iso v j hv e
    let u := asIso ((AdicComplex.pullbackPushforwardAdjunction ℓ v).unit.app L)
    exact (h₁ b).imp
      (fun h => isStout_of_iso u.symm (isStout_pushforward v (isStout_of_iso f.symm h)))
      fun h => ((AdicComplex.pushforward ℓ v).map_isZero (h.of_iso f)).of_iso u
  · intro U V Y j i v σ w i' w' _ _ _ _ A hw sq hY hA hA' h L e
    have := j.isOpenEmbedding.isInducing.noetherianSpace
    have := i.isOpenEmbedding.isInducing.noetherianSpace
    have := w.isOpenEmbedding.isInducing.noetherianSpace
    obtain ⟨f⟩ := nonempty_pullback_iso w j hw e
    obtain ⟨N, ⟨g⟩⟩ := h₂ σ
    have hW : ((AdicComplex.pullback ℓ w).obj L).IsStout ∨
        IsZero ((AdicComplex.pullback ℓ w).obj L) :=
      (h₁ σ).imp (isStout_of_iso f.symm) fun h => h.of_iso f
    have hV := isZero_of_isZero_pullback_compl i' hA hA' (f ≪≫ g)
    obtain hU | hU := h (nonempty_pullback_iso i j rfl e)
    · exact .inl (isStout_of_openUnion sq hY (j ≫ a) hU hW hV)
    · have hW' := hV (((AdicComplex.pullback ℓ w').map_isZero hU).of_iso
        ((AdicComplex.pullbackComp ℓ i' w).app L ≪≫ (eqToIso (congrArg _ sq.w.symm)).app L ≪≫
          (AdicComplex.pullbackComp ℓ w' i).symm.app L))
      exact .inr ((IsZero.iff_id_eq_zero _).2 ((isOpenUnion sq hY).eq_zero_of_isZero _ hU
        (hW'.eq_of_src _ _)))

end ComparisonTheorems.GeometricCanonicalBasis
