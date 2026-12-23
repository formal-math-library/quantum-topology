import Canon.Lemmas.GeometricCanonicalBasis.CellularComplex

/-!
# Cellular complexes and stout perverse sheaves

Let `Q` be a cellular complex on a scheme with a cellular cover. If its restrictions to the members
of the cover are direct sums of shifts of stout perverse sheaves, then so is `Q`.

## Main results

* `AdicComplex.IsCellular.isStout`: a criterion for a cellular complex to be stout.
* `exists_isStout_biproduct`: the decomposition of `Q`.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace

namespace ComparisonTheorems.GeometricCanonicalBasis

attribute [local instance] HasDerivedCategory.standard

variable {ℓ : ℕ} [Fact ℓ.Prime] {S V X : Scheme.{u}} {J : Type u} [Finite J] {κ : Type*}
  {φ : κ → (𝔸(J; S) ⟶ X)} {K : AdicComplex ℓ X}

variable {k : Type u} [Field k] (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] [NoetherianSpace X]

include a in
/-- A direct summand of a direct sum of shifts of stout perverse sheaves is stout if its restriction
to an open subscheme is stout and determines its endomorphisms. -/
theorem isStout_of_retract_biproduct {j : V ⟶ X} [IsOpenImmersion j] [QuasiCompact j] {m : ℕ}
    {E : Fin m → AdicComplex ℓ X} {n : Fin m → ℤ} (hE : ∀ c, (E c).IsStout)
    (r : Retract K (⨁ fun c => (E c)⟦n c⟧)) (hK : ((AdicComplex.pullback ℓ j).obj K).IsStout)
    (hj : Function.Injective ((AdicComplex.pullback ℓ j).map : (K ⟶ K) → _)) : K.IsStout := by
  have : NoetherianSpace V := j.isOpenEmbedding.isInducing.noetherianSpace
  obtain ⟨c, ⟨e⟩⟩ := exists_iso_of_retract_biproduct_of_injective (AdicComplex.pullback ℓ j) r
    (fun c g => by
      obtain ⟨g, rfl⟩ := (shiftFunctor (AdicComplex ℓ X) (n c)).map_surjective g
      by_cases hg : g = 0
      · exact Or.inl (hg ▸ Functor.map_zero _ _ _)
      · have := (hE c).isIso (hE c) hg
        exact Or.inr inferInstance)
    (fun g => or_iff_not_imp_left.2 (hK.isIso hK)) hK.not_isZero hj
  have e' : (AdicComplex.pullback ℓ j).obj K ≅ ((AdicComplex.pullback ℓ j).obj (E c))⟦n c⟧ :=
    (AdicComplex.pullback ℓ j).mapIso e ≪≫ ((AdicComplex.pullback ℓ j).commShiftIso (n c)).app _
  have h₀ : n c = 0 := eq_of_isPerverse_shift
    (fun h => hK.not_isZero (((shiftFunctor _ (n c)).map_isZero h).of_iso e'))
    (isPerverse_of_iso e' hK.isPerverse)
    (isPerverse_of_iso ((shiftFunctorZero _ ℤ).symm.app _)
      ((hE c).isPerverse.pullback_of_isOpenImmersion a j))
  rw [h₀] at e
  exact isStout_of_iso ((shiftFunctorZero _ ℤ).symm.app _ ≪≫ e.symm) (hE c)

variable [IsAlgClosed k] [NeZero (ℓ : k)] (s : S ⟶ Spec (.of k)) [IsNoetherian S]
  [IsLocallyNoetherian X] [∀ σ, IsOpenImmersion (φ σ)] {b : κ} (hφ : IsCellularCover φ b)

include a s hφ

/-- Let the restrictions of a cellular complex to the members of a cellular cover be direct summands
of direct sums of shifts of stout perverse sheaves. If its restriction to the first member is stout,
then the complex is stout. -/
theorem AdicComplex.IsCellular.isStout (hK : K.IsCellular φ)
    (h : ∀ σ, ∃ (m : ℕ) (E : Fin m → AdicComplex ℓ 𝔸(J; S)) (n : Fin m → ℤ), (∀ c, (E c).IsStout) ∧
      Nonempty (Retract ((AdicComplex.pullback ℓ (φ σ)).obj K) (⨁ fun c => (E c)⟦n c⟧)))
    (hb : ((AdicComplex.pullback ℓ (φ b)).obj K).IsStout) : K.IsStout := by
  suffices h : ((AdicComplex.pullback ℓ (𝟙 X)).obj K).IsStout from
    isStout_of_iso ((AdicComplex.pullbackId ℓ).app K) h
  refine hφ.induction (P := fun {Y} j v => ((AdicComplex.pullback ℓ j).obj K).IsStout) ?_ ?_
  · intro Y j v _ hv
    obtain ⟨e⟩ := nonempty_pullback_iso (inv v) (φ b) ((IsIso.inv_comp_eq v).2 hv.symm)
      ⟨Iso.refl ((AdicComplex.pullback ℓ (φ b)).obj K)⟩
    have : NoetherianSpace 𝔸(J; S) := (φ b).isOpenEmbedding.isInducing.noetherianSpace
    exact isStout_of_iso e (hb.pullback_of_isIso (φ b ≫ a) (inv v))
  · intro U V Y j i v σ w i' w' _ _ _ _ A hw sq hY hA hA' h₁
    have : NoetherianSpace Y := j.isOpenEmbedding.isInducing.noetherianSpace
    have : NoetherianSpace U := i.isOpenEmbedding.isInducing.noetherianSpace
    have : NoetherianSpace 𝔸(J; S) := (φ b).isOpenEmbedding.isInducing.noetherianSpace
    have := isLocallyNoetherian_of_isOpenImmersion j
    have := isLocallyNoetherian_of_isOpenImmersion i
    have := isLocallyNoetherian_of_isOpenImmersion (φ b)
    have : IsOpenImmersion w' := MorphismProperty.of_isPullback sq.flip inferInstance
    obtain ⟨e₁⟩ := nonempty_pullback_iso i j rfl ⟨Iso.refl ((AdicComplex.pullback ℓ j).obj K)⟩
    obtain ⟨e₂⟩ := nonempty_pullback_iso w j hw ⟨Iso.refl ((AdicComplex.pullback ℓ j).obj K)⟩
    have h₁ := isStout_of_iso e₁.symm h₁
    have e : (AdicComplex.pullback ℓ i').obj ((AdicComplex.pullback ℓ (φ σ)).obj K) ≅
        (AdicComplex.pullback ℓ w').obj ((AdicComplex.pullback ℓ i).obj
          ((AdicComplex.pullback ℓ j).obj K)) :=
      (AdicComplex.pullback ℓ i').mapIso e₂.symm ≪≫ (AdicComplex.pullbackComp ℓ i' w).app _ ≪≫
        (eqToIso (congrArg _ sq.w.symm)).app _ ≪≫ (AdicComplex.pullbackComp ℓ w' i).symm.app _
    have hi := hK.injective_map s hK σ hA hA'
    have h₀ (h : IsZero ((AdicComplex.pullback ℓ i').obj ((AdicComplex.pullback ℓ (φ σ)).obj K))) :
        IsZero ((AdicComplex.pullback ℓ (φ σ)).obj K) :=
      (IsZero.iff_id_eq_zero _).2 (hi (h.eq_of_src _ _))
    refine isStout_of_openUnion sq hY (j ≫ a) h₁ ?_ fun h => (h₀ (h.of_iso
      ((AdicComplex.pullback ℓ i').mapIso e₂.symm))).of_iso e₂
    by_cases h₂ : IsZero ((AdicComplex.pullback ℓ i').obj ((AdicComplex.pullback ℓ (φ σ)).obj K))
    · exact Or.inr ((h₀ h₂).of_iso e₂)
    · obtain ⟨m, E, n, hE, ⟨r⟩⟩ := h σ
      refine Or.inl (isStout_of_iso e₂.symm (isStout_of_retract_biproduct (φ σ ≫ a) hE r
        (isStout_of_iso e.symm ?_) hi))
      exact h₁.pullback_of_isOpenImmersion (i ≫ j ≫ a) w' fun h => h₂ (h.of_iso e)

/-- Let the restrictions of a complex `Q` to the members of a cellular cover be the inverse image of
a constructible complex on `S` that is a direct sum of shifts of stout perverse sheaves and has no
endomorphisms of the degrees `-1`, `-3` and so on. Then `Q` is a direct sum of shifts of stout
perverse sheaves as well. -/
theorem exists_isStout_biproduct {Q : AdicComplex ℓ X} {L : AdicComplex ℓ S}
    (hL : L.IsConstructible)
    (hQ : ∀ σ, Nonempty ((AdicComplex.pullback ℓ (φ σ)).obj Q ≅
      (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L))
    (hL' : ∀ (c : ℕ) (f : (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L ⟶
      ((AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L)⟦(1 - 2 * c : ℤ)⟧), 0 < c → f = 0)
    {m : ℕ} {E : Fin m → AdicComplex ℓ 𝔸(J; S)} {n : Fin m → ℤ} (hE : ∀ c, (E c).IsStout)
    (e : (AdicComplex.pullback ℓ (𝔸(J; S) ↘ S)).obj L ≅ ⨁ fun c => (E c)⟦n c⟧) :
    ∃ N : Fin m → AdicComplex ℓ X, (∀ c, (N c).IsStout ∧
      Nonempty ((AdicComplex.pullback ℓ (φ b)).obj (N c) ≅ E c)) ∧
        Nonempty (Q ≅ ⨁ fun c => (N c)⟦n c⟧) := by
  have hQ' : Q.IsCellular φ := fun σ => ⟨L, hL, hQ σ⟩
  obtain ⟨f⟩ := hQ b
  obtain ⟨N, ⟨g⟩, hN⟩ := exists_iso_biproduct_of_isNilpotent (F := AdicComplex.pullback ℓ (φ b))
    (f ≪≫ e)
    (fun g hg => hφ.isNilpotent (fun σ V i _ C hC hi => hQ'.injective_map s hQ' σ hC hi) hg)
    (hφ.surjective_map fun σ V i _ C hC hi => by
      have := isLocallyNoetherian_of_isOpenImmersion (φ σ)
      obtain ⟨f⟩ := hQ σ
      refine hQ'.surjective_map s hQ' σ hi fun g => ?_
      rw [← cancel_epi f.inv, ← cancel_mono ((shiftFunctor _ (1 - 2 * C.ncard : ℤ)).map f.hom),
        comp_zero, zero_comp]
      exact hL' _ _ ((Set.ncard_pos (Set.toFinite C)).2 hC))
  refine ⟨fun c => (N c)⟦-n c⟧, fun c => ?_,
    ⟨g ≪≫ biproduct.mapIso fun c => (shiftNegShift _ _).symm⟩⟩
  obtain ⟨h⟩ := hN c
  have h₁ : (AdicComplex.pullback ℓ (φ b)).obj ((N c)⟦-n c⟧) ≅ E c :=
    ((AdicComplex.pullback ℓ (φ b)).commShiftIso (-n c)).app _ ≪≫
      (shiftFunctor _ (-n c)).mapIso h ≪≫ shiftShiftNeg _ _
  refine ⟨?_, ⟨h₁⟩⟩
  have r : Retract (N c) Q := .trans ⟨biproduct.ι N c, biproduct.π N c, biproduct.ι_π_self N c⟩
    (.ofIso g.symm)
  refine ((hQ'.of_retract s r).shift (-n c)).isStout a s hφ
    (fun σ => ⟨m, E, fun c' => n c' + -n c, hE, ?_⟩) (isStout_of_iso h₁.symm (hE c))
  obtain ⟨f⟩ := hQ σ
  exact ⟨(r.map (shiftFunctor _ (-n c) ⋙ AdicComplex.pullback ℓ (φ σ))).trans
    (.ofIso (((AdicComplex.pullback ℓ (φ σ)).commShiftIso (-n c)).app _ ≪≫
      (shiftFunctor _ (-n c)).mapIso (f ≪≫ e) ≪≫ (shiftFunctor _ (-n c)).mapBiproduct _ ≪≫
        biproduct.mapIso fun c' => ((shiftFunctorAdd _ (n c') (-n c)).app (E c')).symm))⟩

end ComparisonTheorems.GeometricCanonicalBasis
