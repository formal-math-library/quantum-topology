import Canon.FoamCategories.Webster.Functors
import Canon.Lemmas.FloerLinks.Webster.BelowBounded
import Canon.Lemmas.FloerLinks.Webster.EmptyRowCohomology

/-!
# Objects bounded below along the functors of diagrams

If every row between the slices of a diagram has blocks of finite global dimension, the functor
of the diagram keeps the families of objects bounded below: positive crossings, cups and caps are
derived tensor products, and a negative crossing, being right adjoint to a positive one, is seen
by the maps from the shifts of the regular modules. An object bounded below has cohomology in
finitely many bidegrees, so the homology of a link with such rows lives in finitely many.

## Main results

* `FloerLinks.Webster.isBelowBounded_isNegativeCrossing`
* `FloerLinks.Webster.isBelowBounded_isDiagramFunctor`
* `FloerLinks.Webster.finite_linkHomology_bidegrees`
-/

universe u v

open CategoryTheory Limits

noncomputable section

namespace FloerLinks.Webster

open KLR KLR.CupCap QuantumGroup FoamCat.Webster

variable {I : Type u} {C : CartanDatum I} {k : Type v} [Field k]
  {Q : I → I → MvPolynomial (Fin 2) k} {D : ℕ} [Fact (IsParameterPolynomials C Q)]

/-- An object bounded below has cohomology in finitely many bidegrees. -/
theorem IsBelowBounded.finite_bidegrees {l : ℕ} {ls : Fin l → I → ℕ} {ν : Multiset I}
    {X : ScaledDerivedCategory C Q D ls ν} (h : IsBelowBounded X) (s : StendhalTriple ls ν) :
    {p : ℤ × ℤ | ¬Subsingleton ((cohomology C Q D ls s p.1 p.2).obj X)}.Finite := by
  obtain ⟨K, a, hK, ⟨e⟩⟩ := h
  obtain ⟨N, hN⟩ := exists_forall_isZero_of_le K
  refine ((Set.finite_Ico a N).biUnion fun i _ => (finite_setOf_internalDegree C Q D ls s i X).image
    fun j => (i, j)).subset fun p hp => ?_
  by_cases hi : a ≤ p.1 ∧ p.1 < N
  · exact Set.mem_biUnion (Set.mem_Ico.2 hi) ⟨p.2, hp, rfl⟩
  · refine absurd ?_ hp
    have hz : IsZero (K.obj.X p.1) := by
      by_cases h1 : p.1 < a
      · exact hK _ h1
      · exact hN _ (by omega)
    have := subsingleton_cohomology_of_piece C Q D ls s p.1 p.2 K
      (subsingleton_piece_of_deg s p.2 _ (deg_eq_bot_of_isZero C Q D ls ν hz p.2))
    exact ((cohomology C Q D ls s p.1 p.2).mapIso e).toLinearEquiv.symm.toEquiv.subsingleton

/-- The object of the ground field is bounded below. -/
theorem isBelowBounded_unitObject (ls : Fin 0 → I → ℕ) (ν : Multiset I) :
    IsBelowBounded (unitObject C Q D ls ν) :=
  ⟨_, 0, fun i hi => HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0 _ i hi.ne,
    ⟨Iso.refl _⟩⟩

variable [Fintype I] [DecidableEq I]

section Crossings

variable [NeZero D] {l : ℕ} {lam : Fin l → I → ℕ} {i : Fin (l - 1)}

/-- A positive crossing out of blocks of finite global dimension keeps boundedness below. -/
theorem isBelowBounded_isPositiveCrossing
    (hgd : ∀ ν, HasFiniteGlobalDimension (TensorProductAlgebra Q lam ν))
    {Φ : Cat C Q D lam ⥤ Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (hΦ : IsPositiveCrossing C D Q lam i Φ) {X : Cat C Q D lam} (hX : ∀ ν, IsBelowBounded (X ν))
    (ν : Multiset I) : IsBelowBounded ((Φ.obj X) ν) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hΦ ν
  exact ((hX ν).obj_of_isDerivedTensor (hgd ν) hK).of_iso (e.app X).symm

/-- A negative crossing between blocks with resolutions in `C↑` keeps boundedness below. -/
theorem isBelowBounded_isNegativeCrossing
    (hres : ∀ ν, HasUpperResolutions C Q D lam ν)
    (hres' : ∀ ν, HasUpperResolutions C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ν)
    {Ψ : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) ⥤ Cat C Q D lam}
    (hΨ : IsNegativeCrossing C D Q lam i Ψ) {Y : Cat C Q D (lam ∘ ⇑(crossingPerm i)⁻¹)}
    (hY : ∀ ν, IsBelowBounded (Y ν)) (ν : Multiset I) : IsBelowBounded ((Ψ.obj Y) ν) := by
  obtain ⟨Φ, hΦ, ⟨adj⟩⟩ := hΨ
  obtain ⟨K', a, hK', ⟨eY⟩⟩ := hY ν
  refine isBelowBounded_of_forall_map_eq _ a fun i' hi' j f g => ?_
  let T₀ := (scaledQuasiIso C Q D lam ν).Q.obj (regularAt C Q D lam ν i' j)
  -- the shift of the regular module in one block and zero in the others
  let T : Cat C Q D lam := Function.update (zeroObj C Q D lam) ν T₀
  have hT : T ν = T₀ := Function.update_self ν T₀ (zeroObj C Q D lam)
  have hz : ∀ μ, μ ≠ ν → IsZero (T μ) := fun μ hμ => by
    rw [show T μ = zeroObj C Q D lam μ from Function.update_of_ne hμ _ _]
    exact isZero_zeroObj C Q D lam μ
  have hmap : ∀ p q : Φ.obj T ⟶ Y, p = q := fun p q => funext fun μ => by
    obtain ⟨K, hK, ⟨e⟩⟩ := hΦ μ
    by_cases hμ : μ = ν
    · subst hμ
      obtain ⟨hfin, α, hα⟩ := hK
      have := isIso_counit_app (hres μ) α (regularAt C Q D lam μ i' j)
        (isProjectiveCplx_regularAt i' j)
      let eT : (Φ.obj T) μ ≅ (scaledQuasiIso C Q D (lam ∘ ⇑(crossingPerm i)⁻¹) μ).Q.obj
          ((termwise _ (isDegreeBounded_tensorWith C Q D (crossingBimodule C D Q lam i μ))).obj
            (regularAt C Q D lam μ i' j)) :=
        e.app T ≪≫ K.mapIso (eqToIso hT) ≪≫ asIso (α.app (regularAt C Q D lam μ i' j))
      rw [← cancel_epi eT.inv, ← cancel_mono eY.inv]
      exact map_eq_of_isZero (hres' μ) i'
        (fun m hm => (tensorWith (crossingBimodule C D Q lam i μ)).map_isZero
          (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) i' _ m (by omega)))
        (fun m hm => hK' m (by omega)) _ _
    · exact ((isZero_of_isDerivedTensor hK (hz μ hμ)).of_iso (e.app T)).eq_of_src _ _
  let ext : (T₀ ⟶ (Ψ.obj Y) ν) → (T ⟶ Ψ.obj Y) := fun p μ =>
    if h : μ = ν then h.symm ▸ (eqToHom hT ≫ p : T ν ⟶ (Ψ.obj Y) ν)
    else (hz μ h).to_ _
  have hext : ∀ p, p = eqToHom hT.symm ≫ ext p ν := fun p => by
    show p = eqToHom hT.symm ≫ dite _ _ _
    rw [dif_pos rfl]
    simp
  have heq : ext f = ext g := (adj.homEquiv T Y).symm.injective (hmap _ _)
  rw [hext f, hext g, heq]

end Crossings

section CupsCaps

variable {w : List I} {l : ℕ} {lamPlus : Fin (l + 2) → I → ℕ} {j : Fin (l + 1)}

omit [Fintype I] in
/-- A cup out of blocks of finite global dimension keeps boundedness below. -/
theorem isBelowBounded_isCup
    (hgd : ∀ ν, HasFiniteGlobalDimension (TensorProductAlgebra Q (lamPlus ∘ gapSkip j) ν))
    {Φ : Cat C Q D (lamPlus ∘ gapSkip j) ⥤ Cat C Q D lamPlus}
    (hΦ : IsCup C D Q w lamPlus j Φ) {X : Cat C Q D (lamPlus ∘ gapSkip j)}
    (hX : ∀ ν, IsBelowBounded (X ν)) (μ : Multiset I) : IsBelowBounded ((Φ.obj X) μ) := by
  by_cases hμ : capContent C w lamPlus j ≤ μ
  · obtain ⟨ν, rfl⟩ : ∃ ν, μ = ν + capContent C w lamPlus j :=
      ⟨μ - capContent C w lamPlus j, (tsub_add_cancel_of_le hμ).symm⟩
    obtain ⟨K, hK, ⟨e⟩⟩ := hΦ.1 ν
    exact (((hX ν).obj_of_isDerivedTensor (hgd ν) hK).shift _ _).of_iso (e.app X).symm
  · exact isBelowBounded_of_isZero (hΦ.2 μ hμ X)

omit [Fintype I] in
/-- A cap out of blocks of finite global dimension keeps boundedness below. -/
theorem isBelowBounded_isCap
    (hgd : ∀ ν, HasFiniteGlobalDimension (TensorProductAlgebra Q lamPlus ν))
    {Φ : Cat C Q D lamPlus ⥤ Cat C Q D (lamPlus ∘ gapSkip j)}
    (hΦ : IsCap C D Q w lamPlus j Φ) {X : Cat C Q D lamPlus}
    (hX : ∀ ν, IsBelowBounded (X ν)) (ν : Multiset I) : IsBelowBounded ((Φ.obj X) ν) := by
  obtain ⟨K, hK, ⟨e⟩⟩ := hΦ ν
  exact ((hX _).obj_of_isDerivedTensor (hgd _) hK).of_iso (e.app X).symm

end CupsCaps

section Diagrams

variable [NeZero D] {w : List I} {S : Set (I → ℕ)}

/-- **The functor of a diagram with colours in a set whose rows have blocks of finite global
dimension keeps boundedness below.** -/
theorem isBelowBounded_isDiagramFunctor
    (hgd : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool), (∀ a, (r a).1 ∈ S) →
      ∀ ν, HasFiniteGlobalDimension (TensorProductAlgebra Q (labels C w r) ν))
    {n m : ℕ} {r : Fin n → (I → ℕ) × Bool} {s : Fin m → (I → ℕ) × Bool} {T : Diagram r s}
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (hΦ : IsDiagramFunctor C D Q w T Φ) (hT : T.IsColouredBy S)
    {X : Cat C Q D (labels C w r)} (hX : ∀ ν, IsBelowBounded (X ν)) :
    ∀ ν, IsBelowBounded ((Φ.obj X) ν) := by
  induction hΦ with
  | nil r Φ e => exact fun ν => (hX ν).of_iso (Pi.isoApp (e.app X) ν).symm
  | @positive _ _ r _ i T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact fun ν => (ih hT.2 (isBelowBounded_isPositiveCrossing (hgd r hT.1) h₁ hX) ν).of_iso
      (Pi.isoApp (e.app X) ν).symm
  | @negative _ _ r _ i T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact fun ν => (ih hT.2 (isBelowBounded_isNegativeCrossing
      (fun μ => hasUpperResolutions_of_hasFiniteGlobalDimension (hgd r hT.1 μ))
      (fun μ => hasUpperResolutions_of_hasFiniteGlobalDimension
        (hgd (r ∘ ⇑(crossingPerm i)⁻¹) (fun a => hT.1 _) μ)) h₁ hX) ν).of_iso
      (Pi.isoApp (e.app X) ν).symm
  | @cup _ _ r _ j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact fun ν => (ih hT.2 (isBelowBounded_isCup
      (hgd (r ∘ gapSkip j) fun a => hT.1 _) h₁ hX) ν).of_iso (Pi.isoApp (e.app X) ν).symm
  | @cap _ _ r _ j hj T Φ₁ Φ₂ Φ h₁ _ e ih =>
    exact fun ν => (ih hT.2 (isBelowBounded_isCap (hgd r hT.1) h₁ hX) ν).of_iso
      (Pi.isoApp (e.app X) ν).symm

/-- The homology of a link with colours in such a set lives in finitely many bidegrees. -/
theorem finite_linkHomology_bidegrees
    (hgd : ∀ {n : ℕ} (r : Fin n → (I → ℕ) × Bool), (∀ a, (r a).1 ∈ S) →
      ∀ ν, HasFiniteGlobalDimension (TensorProductAlgebra Q (labels C w r) ν))
    {r s : Fin 0 → (I → ℕ) × Bool} (L : Diagram r s)
    {Φ : Cat C Q D (labels C w r) ⥤ Cat C Q D (labels C w s)}
    (hΦ : IsDiagramFunctor C D Q w L Φ) (hL : L.IsColouredBy S) :
    {p : ℤ × ℤ | ¬Subsingleton (linkHomology C w Q D L hΦ p.1 p.2)}.Finite := by
  have he (p : ℤ × ℤ) := (nonempty_linkHomology_iso C w Q D L hΦ p.1
    p.2).some.toLinearEquiv.toEquiv.subsingleton_congr
  simp only [he]
  exact (isBelowBounded_isDiagramFunctor hgd hΦ hL
    (isBelowBounded_unitObject _) 0).finite_bidegrees _

end Diagrams

end FloerLinks.Webster

end
