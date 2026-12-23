/-
The augmentation variety of the conormal of a closed braid.
-/
import Canon.Lemmas.Braid.ClosedBraid.Stabilisation
import Canon.Lemmas.Braid.ClosedBraid.WellDefined
import Canon.Lemmas.Braid.GammaGroup.KnotClosure
import Canon.Lemmas.Braid.TwistGrid
import Canon.Lemmas.FurtherTheory.AugmentationSlice.Variety
import Canon.Lemmas.FurtherTheory.LinkAugmentation.Trefoil
import Canon.Lemmas.KnotContact.RegularStructure
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.Coefficients
import Canon.Lemmas.FurtherTheorems.ConormalAugmentation.Reversal
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.Invariant
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.FamilyDifferentials
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.LocalStrips
import Canon.Lemmas.FurtherProofs.KnotContact.Thin.ThinAlgebra
import Canon.Lemmas.FurtherProofs.KnotContact.Top.CoefficientUnits
import Canon.Lemmas.KnotContact.BoundaryOrder.Invariance

/-!
# Augmentations of the conormal of a closed braid

The Legendrian algebra of the conormal torus of a knot counts holomorphic discs.  Its augmentations
to `ℂ` form a variety in the coordinates `λ`, `μ`, `Q`.  If the knot is the closure of a braid word,
the variety is that of Ng's algebra of the word.

## Main results

* `FurtherTheorems.ConormalAugmentation.exists_conormal`: some knot isotopic to it has an algebra.
* `FurtherTheorems.ConormalAugmentation.isStableTameIsomorphic_of_isClosure`: all these algebras are
  stable tame isomorphic to that of the word.
* `FurtherTheorems.ConormalAugmentation.conormalVariety_eq_of_isClosure`: their variety.
* `FurtherTheorems.ConormalAugmentation.isAugmentationPolynomial_iff_conormal`: its polynomial.
-/

noncomputable section

namespace FurtherTheorems.ConormalAugmentation

open Braid KnotContact NgDGA Windows

section Closure

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {K : SpaceKnot}

/-- A closed braid is the closure of a word on an even number of strands, at least four. -/
theorem exists_even_word (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) :
    ∃ (m : ℕ) (v : List (Fin (m - 1) × Bool)), Even m ∧ 4 ≤ m ∧
      IsClosure (BraidGroup.mk m (FreeGroup.mk v)) K := by
  have h0 : 0 < n := by
    obtain ⟨-, -, -, ⟨f, -⟩, -⟩ := hw
    exact (f 0).pos
  have h1 (j : ℕ) : ∃ γ : BraidGroup (n + j), IsClosure γ K := by
    induction j with
    | zero => exact ⟨_, hw⟩
    | succ j ih =>
      obtain ⟨γ, hγ⟩ := ih
      exact ⟨_, hγ.stabilise ⟨n + j - 1, by omega⟩ (by simp only; omega) true⟩
  obtain ⟨γ, hγ⟩ := h1 (n + 4)
  obtain ⟨v, rfl⟩ := BraidGroup.exists_word γ
  exact ⟨_, v, ⟨n + 2, by omega⟩, by omega, hγ⟩

/-- **The conormal of a closed braid**: some knot isotopic to it has generic data, and its algebra
is that of the word, read backwards. -/
theorem exists_conormal (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) :
    ∃ (K' : SpaceKnot) (J : Phase → Phase →L[ℝ] Phase)
      (d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')), K'.IsotopicB K ∧
      IsConormalDifferential K' J d ∧
      IsStableTameIsomorphic ReebChord.degree d Generator.degree
        (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
          w.reverse) := by
  obtain ⟨m, v, hm, hm4, hv⟩ := exists_even_word hw
  obtain ⟨K', J, d₀, hK', hd₀, h⟩ := Thin.exists_isFramedDifferential_differentialGen
    (fun _ _ hn hM _ hδ => Thin.KnotFamily.exists_hasLocalStrips hn hM hδ) hm hm4
    ⟨by omega, hv.sameCycle_toPerm⟩
  obtain ⟨d, hd⟩ := hd₀.1.exists_isConormalDifferential
  exact ⟨K', J, d, Knot.Link.equivalent_iff_isotopic.1 (hK'.equivalent hv), hd,
    Supplements.isStableTameIsomorphic_differentialGen_of_turnWords hd
      (isKnotWord_reverse ⟨hw.one_le, hw.sameCycle_toPerm⟩) (isStableTameIsomorphic_trans
        (isStableTameIsomorphic_of_relations (.refl K') (hd.isFramedDifferential hd₀.1) hd₀)
        (isStableTameIsomorphic_trans h (stableEquiv_differentialGen_reverse _ _ _ 1 v w hv hw
          (Knot.Link.Equivalent.refl K)).isStableTameIsomorphic))⟩

/-- **The Legendrian algebra of the conormal of a closed braid** is that of the word, read
backwards. -/
theorem isStableTameIsomorphic_of_isClosure {K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
    {d : ReebChord K' → FreeAlgebra Coefficient (ReebChord K')} (hK : K'.IsotopicB K)
    (hd : IsConormalDifferential K' J d) (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K) :
    IsStableTameIsomorphic ReebChord.degree d Generator.degree
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1
        w.reverse) := by
  obtain ⟨K₀, J₀, d₀, hK₀, hd₀, h⟩ := exists_conormal hw
  exact isStableTameIsomorphic_trans
    (Supplements.isStableTameIsomorphic_of_isotopicB (hK.trans hK₀.symm) hd hd₀) h

end Closure

section Variety

variable {K K' : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} {n : ℕ} {w : List (Fin (n - 1) × Bool)}

/-- The augmentation variety of the Legendrian algebra with the differential `d`: the points
`(λ, μ, Q)` at which it has an augmentation to `ℂ`.  The signs of the algebra are those of the Lie
group spin structure, for which Ng's formula holds at `-λ` and `-μ`: hence the signs of the first
two coordinates. -/
def conormalVariety (d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)) :
    Set (Fin 3 → ℂ) :=
  {p | ∃ ε : FreeAlgebra Coefficient (ReebChord K) →+* ℂ,
    (∀ i, ε (algebraMap Coefficient _ (coefficientUnit i)) = ![-p 0, -p 1, p 2] i) ∧
      (∀ c : ReebChord K, c.degree ≠ 0 → ε (FreeAlgebra.ι Coefficient c) = 0) ∧
        ∀ x, ε (signedDer ReebChord.degree d x) = 0}

/-- If the algebra of the conormal is that of a word, its variety is that of the word. -/
theorem conormalVariety_eq (hd : IsConormalDifferential K J d) (hw : IsKnotWord n w)
    (h : IsStableTameIsomorphic ReebChord.degree d Generator.degree
      (differentialGen n (-coefficientUnit 0) (-coefficientUnit 1) (coefficientUnit 2) 1 w)) :
    conormalVariety d = FurtherTheory.sliceAtOne n w := by
  have hs := isSemifree_differentialGen (-coefficientUnit 0) (-coefficientUnit 1)
    (coefficientUnit 2) 1 w
  have hs' := Supplements.isSemifree_conormalDifferential hd
  have key (φ : Coefficient →+* ℂ) (l m Q : ℂˣ)
      (hφ : ∀ i, φ (coefficientUnit i) = ![-(l : ℂ), -(m : ℂ), (Q : ℂ)] i) :
      let := φ.toAlgebra
      (∃ g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ℂ,
        IsAugmentation ReebChord.degree d g) ↔
          ![(l : ℂ), m, Q, 1] ∈ augmentationSet n w := by
    intro
    have h0 : (∃ g : FreeAlgebra Coefficient (ReebChord K) →ₐ[Coefficient] ℂ,
        IsAugmentation ReebChord.degree d g) ↔
        ∃ g : FreeAlgebra Coefficient (Generator (Fin n)) →ₐ[Coefficient] ℂ,
          IsAugmentation Generator.degree (differentialGen n (-coefficientUnit 0)
            (-coefficientUnit 1) (coefficientUnit 2) 1 w) g :=
      ⟨fun ⟨_, hg⟩ => hg.exists hs' hs h, fun ⟨_, hg⟩ =>
        hg.exists hs hs' (isStableTameIsomorphic_symm h)⟩
    refine h0.trans ((exists_isAugmentation_iff _ _ _ _ w).trans ?_)
    have h1 := FurtherTheory.LinkAugmentation.coe_mem_augmentationSet_iff hw l m Q 1
    rw [Units.val_one] at h1
    rw [h1]
    have e (u : Coefficientˣ) (v : ℂˣ) (huv : φ u = v) :
        Units.map (algebraMap Coefficient ℂ : Coefficient →* ℂ) u = v := Units.ext huv
    rw [e _ l (by simp [hφ]), e _ m (by simp [hφ]), e _ Q (by simp [hφ]), map_one]
  refine Set.ext fun p => ⟨?_, fun hp => ?_⟩
  · rintro ⟨ε, h1, h2, h3⟩
    let φ : Coefficient →+* ℂ := ε.comp (algebraMap Coefficient _)
    let := φ.toAlgebra
    have hu (i : Fin 3) : IsUnit (![-p 0, -p 1, p 2] i) := by
      rw [← h1 i]
      exact ((coefficientUnit i).isUnit.map φ)
    obtain ⟨l, hl⟩ := (IsUnit.neg_iff _).1 (hu 0)
    obtain ⟨m, hm⟩ := (IsUnit.neg_iff _).1 (hu 1)
    obtain ⟨Q, hQ⟩ := hu 2
    simp at hl hm hQ
    have := (key φ l m Q fun i => by rw [hl, hm, hQ]; exact h1 i).1
      ⟨{ ε with commutes' := fun r => rfl }, h2, fun x => by simpa using h3 (FreeAlgebra.ι _ x)⟩
    rwa [hl, hm, hQ] at this
  · change ![p 0, p 1, p 2, 1] ∈ augmentationSet n w at hp
    obtain ⟨-, l, m, Q, V, he, -⟩ := id hp
    have e0 : p 0 = l := congrFun he 0
    have e1 : p 1 = m := congrFun he 1
    have e2 : p 2 = Q := congrFun he 2
    obtain ⟨φ, hφ⟩ := exists_ringHom_coefficientUnit ![-l, -m, Q]
    have hφ' (i : Fin 3) : φ (coefficientUnit i) = ![-(l : ℂ), -(m : ℂ), (Q : ℂ)] i := by
      rw [hφ]
      fin_cases i <;> simp
    let := φ.toAlgebra
    rw [e0, e1, e2] at hp
    obtain ⟨g, hg⟩ := (key φ l m Q hφ').2 hp
    refine ⟨g, fun i => ?_, hg.map_ι, hg.map_signedDer⟩
    rw [e0, e1, e2, ← hφ']
    exact g.commutes _

/-- **The augmentation variety of the conormal of a closed braid** is the slice `V = 1` of that of
the word. -/
theorem conormalVariety_eq_of_isClosure (hK : K.IsotopicB K')
    (hd : IsConormalDifferential K J d) (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K') :
    conormalVariety d = FurtherTheory.sliceAtOne n w := by
  have h : IsKnotWord n w := ⟨hw.one_le, hw.sameCycle_toPerm⟩
  rw [conormalVariety_eq hd (isKnotWord_reverse h) (isStableTameIsomorphic_of_isClosure hK hd hw),
    FurtherTheory.sliceAtOne, augmentationSet_reverse h]
  rfl

/-- **The augmentation polynomial of a knot** cuts out the augmentation variety of the conormal, in
the coordinates `λ V`, `μ V`, `U V`. -/
theorem isAugmentationPolynomial_iff_conormal (hK : K.IsotopicB K')
    (hd : IsConormalDifferential K J d) (hw : IsClosure (BraidGroup.mk n (FreeGroup.mk w)) K')
    (A : MvPolynomial (Fin 4) ℤ) : IsAugmentationPolynomial n w A ↔ CutsOut A 3
      {p | (∀ i, p i ≠ 0) ∧ ![p 0 * p 3, p 1 * p 3, p 2 * p 3] ∈ conormalVariety d} := by
  have h : IsKnotWord n w := ⟨hw.one_le, hw.sameCycle_toPerm⟩
  have e : {p : Fin 4 → ℂ | (∀ i, p i ≠ 0) ∧
      ![p 0 * p 3, p 1 * p 3, p 2 * p 3] ∈ conormalVariety d} = augmentationSet n w := by
    ext p
    rw [conormalVariety_eq_of_isClosure hK hd hw,
      FurtherTheory.mem_augmentationSet_iff_sliceAtOne h]
    rfl
  rw [e]
  exact and_iff_right h

end Variety

end FurtherTheorems.ConormalAugmentation
