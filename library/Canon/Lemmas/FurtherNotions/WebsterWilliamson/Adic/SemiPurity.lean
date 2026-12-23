import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.Codimension
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Adic.OpenFunctions
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Uniform.PerverseSupport

/-!
# Semi-purity for the closures of the strata

The constant sheaf on the closure of a stratum of a closed braid has no derived sections with
support in a closed substack in the degrees below twice its codimension. By purity this is true on
an open part of the closed substack. The rest of the closed substack is smaller, so one can use
induction.

## Main results

* `FurtherNotions.WebsterWilliamson.isGE_of_closedPart_of_extension`: the degrees of a complex are those
  on an open substack and with support in the complement.
* `FurtherNotions.WebsterWilliamson.isGE_closedPart`: semi-purity.
-/

open CategoryTheory DerivedCategory Limits Triangulated PrimeSpectrum WebsterWilliamson Charts
open QuotientStack braidStack StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson

noncomputable section

namespace FurtherNotions.WebsterWilliamson

section

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {R : Type} [CommRing R]

/-- There are no sections with support in the empty substack. -/
theorem isZero_closedPart_top {U : OpenPart S} (hU : U.1 = ⊤)
    (X : Plus (Charts.WeilSheaf S F R)) : IsZero ((closedPart F R U true).obj X) := by
  obtain ⟨τ, η, h⟩ := exists_isLocalisation_closedPart (F := F) (R := R) U
  refine (isZero_iff_homology _).2 fun n ↦ (IsZero.iff_id_eq_zero _).2 ?_
  have h₁ := (isZero_restriction_iff_subsingleton _).1 ((isZero_extension_true_iff _).1 (h.2.2 X) n)
  ext p x
  exact (h₁ p.unop (hU.ge _ _ _ trivial)).elim _ _

/-- If the complement of `U'` is given in the complement of `U` by one more function `f`, then the
sections with support in it are the sections with support in the complement of `U` and in the zeros
of `f`. -/
theorem nonempty_closedPart_comp_iso {U U' : OpenPart S} {l : List (SemiInvariant S)}
    {f : SemiInvariant S} (hl : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U.1 A ↔ Ideal.span ((fun c ↦ c.value x) '' {c | c ∈ l}) = ⊤)
    (hl' : ∀ (A : Type) [CommRing A] [Algebra k A] (x : S.Points A),
      x ∈ U'.1 A ↔ Ideal.span ((fun c ↦ c.value x) '' {c | c ∈ f :: l}) = ⊤)
    (X : Plus (Charts.WeilSheaf S F R)) :
    Nonempty ((closedPart F R U' true).obj X ≅
      (closedPart F R f.openPart true).obj ((closedPart F R U true).obj X)) := by
  obtain ⟨e⟩ := nonempty_closedPart_iso_foldr (F := F) (R := R) (fun p ↦ hl p.ring p.point) X
  obtain ⟨e'⟩ := nonempty_closedPart_iso_foldr (F := F) (R := R) (fun p ↦ hl' p.ring p.point) X
  exact ⟨e' ≪≫ (closedPart F R f.openPart true).mapIso e.symm⟩

/-- A complex vanishes below the degree `m` if its restriction to an open substack and its sections
with support in the complement do. -/
theorem isGE_of_closedPart_of_extension (V : OpenPart S) {Y : Plus (Charts.WeilSheaf S F R)} {m : ℤ}
    (h : ((closedPart F R V true).obj Y).IsGE m) (h' : ((extension F R V false).obj Y).IsGE m) :
    Y.IsGE m := by
  obtain ⟨τ, η, hV⟩ := exists_isLocalisation_closedPart (F := F) (R := R) V
  obtain ⟨δ, hδ⟩ := hV.1 Y
  obtain ⟨-, ⟨e⟩, -, -⟩ := nonempty_openExtension_comp_iso (extensionByZeroAdjunction F R V)
    (restrictionAdjunction F R V)
  have h₁ : (((restriction F R V ⋙ extensionByZero F R V).rightDerivedFunctorPlus ⋙
      (restriction F R V ⋙ directImage F R V).rightDerivedFunctorPlus).obj Y).IsGE m :=
    isGE_rightDerivedFunctorPlus _ h'
  exact Plus.TStructure.t.isGE₂ _ hδ m h (Plus.TStructure.t.isGE_of_iso (e.app Y) m)

end

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k]

/-- An open substack contains another one if all functions that vanish on its complement vanish on
the complement of the other one after taking powers. -/
theorem le_radical_iff {U U' : OpenPart (braidStack w k)} {I I' : Ideal (CoordinateRing w k)}
    (hI : ∀ (B : Type) [CommRing B] [Algebra k B] (g : CoordinateRing w k →ₐ[k] B),
      mapPoint g (universalPoint w k) ∈ U.1 B ↔ I.map g = ⊤)
    (hI' : ∀ (B : Type) [CommRing B] [Algebra k B] (g : CoordinateRing w k →ₐ[k] B),
      mapPoint g (universalPoint w k) ∈ U'.1 B ↔ I'.map g = ⊤) : I ≤ I'.radical ↔ U.1 ≤ U'.1 := by
  refine ⟨fun h A _ _ x hx ↦ ?_, fun h ↦ (Ideal.radical_eq_sInf _).ge.trans' (le_sInf ?_)⟩
  · obtain ⟨g, rfl, -⟩ := existsUnique_mapPoint x
    exact (hI' _ _).2 (Ideal.radical_eq_top.1 (top_le_iff.1 (((hI _ _).1 hx).ge.trans
      ((Ideal.map_mono h).trans (Ideal.map_radical_le _)))))
  · rintro P ⟨hP, _⟩
    obtain ⟨L, _, _, g, rfl⟩ := exists_ker_eq k P
    by_contra hg
    exact (map_eq_top_iff_not_le_ker g.toRingHom I').1 ((hI' L g).1 (h _ _ _ ((hI L g).2
      ((map_eq_top_iff_not_le_ker g.toRingHom I).2 hg)))) hP

variable [Fintype k] {F : Type}
  [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] [IsAlgClosed F] {ℓ : ℕ} [Fact ℓ.Prime]
  [NeZero (ℓ : k)] {O : Type} [CommRing O] [Algebra ℤ_[ℓ] O] [Module.Finite ℤ_[ℓ] O]
  [Module.Projective ℤ_[ℓ] O] [HasFrobeniusForm ℤ_[ℓ] O] {q : Oˣ}

/-- **Semi-purity.**  The derived sections of the constant sheaf on the closure of a stratum with
support in a closed substack of dimension at most `e` vanish in the degrees below twice the
codimension. -/
theorem isGE_closedPart (hq : (q : O) = Nat.card k) (S : Finset (Fin w.length)) (u : Oˣ) {e : ℕ}
    {U : OpenPart (braidStack w k)} {I : Ideal (CoordinateRing w k)}
    (hI : ∀ (B : Type) [CommRing B] [Algebra k B] (g : CoordinateRing w k →ₐ[k] B),
      mapPoint g (universalPoint w k) ∈ U.1 B ↔ I.map g = ⊤)
    (he : topologicalKrullDim (zeroLocus (I : Set (CoordinateRing w k))) ≤ e) :
    ((closedPart F O U true).obj ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F
      (adicQuotients ℓ O) (scalarAut _ u) (letter w k '' S)))).IsGE
        (2 * ((w.length * (n + 2) + n - S.card : ℤ) - e)) := by
  induction hR : I.radical using WellFoundedGT.induction generalizing U I with
  | ind R ih =>
    subst hR
    by_cases hU : U.1 = ⊤
    · exact Plus.TStructure.t.isGE_of_isZero (isZero_closedPart_top hU _) _
    obtain ⟨J, f, r, c, hf, hfJ, hfU, hc⟩ := braidStack.exists_stratum_isSmoothCoordinate F hU
    obtain ⟨l, hl⟩ := exists_list_semiInvariant U
    obtain ⟨U', hl'⟩ := exists_openPart {b | b ∈ f :: l}
    obtain ⟨I', hI'⟩ := U'.2 _ (universalPoint w k)
    have h₁ : U.1 ≤ U'.1 := fun A _ _ x hx ↦ (hl' A x).2 (top_le_iff.1 (((hl A x).1 hx).ge.trans
      (Ideal.span_mono (Set.image_mono fun b ↦ List.mem_cons_of_mem f))))
    have h₂ : f.openPart.1 ≤ U'.1 := fun A _ _ x hx ↦ (hl' A x).2 (Ideal.eq_top_of_isUnit_mem _
      (Ideal.subset_span (Set.mem_image_of_mem _ List.mem_cons_self)) hx)
    have h₃ := (le_radical_iff hI hI').2 h₁
    have h₄ := ih I'.radical (lt_of_le_not_ge (Ideal.radical_le_radical_iff.2 h₃) fun h ↦
      hf (h₂.trans ((le_radical_iff hI' hI).1 (Ideal.le_radical.trans h)))) hI' ?_ rfl
    · obtain ⟨e₁⟩ := nonempty_closedPart_comp_iso (F := F) (R := O) hl hl'
        ((Plus.singleFunctor _ 0).obj (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u)
          (letter w k '' S)))
      refine isGE_of_closedPart_of_extension f.openPart (Plus.TStructure.t.isGE_of_iso e₁ _) ?_
      let Φ := closedPart F O U true ⋙ extension F O f.openPart false
      let e₂ := Φ.mapIso ((shiftFunctorZero _ ℤ).app ((Plus.singleFunctor _ 0).obj
        (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ u) (letter w k '' S))))
      obtain ⟨h₅, h₆⟩ :=
        braidStack.nonempty_extension_closedPart_iso (F := F) (ℓ := ℓ) hq hfU hfJ hc S u 0
      by_cases hS : S ⊆ J
      · obtain ⟨e₃⟩ := h₆ hS
        have h₇ := (le_topologicalKrullDim_add hf hfU hI).trans (add_le_add_left he _)
        have h₈ : w.length * (n + 2) + n ≤ e + (J.card + r) := by exact_mod_cast h₇
        have h₉ := Finset.card_sdiff_add_card_eq_card hS
        have h₁₀ : ((extension F O f.openPart false).obj (((Plus.singleFunctor _ 0).obj
            (locallyConstantSheaf F (adicQuotients ℓ O) (scalarAut _ (q ^ ((J \ S).card + r) * u))
              (letter w k '' J ∪ Set.range c)))⟦(0 - 2 * ((J \ S).card + r : ℕ) : ℤ)⟧)).IsGE
                (2 * ((J \ S).card + r : ℕ)) :=
          isGE_rightDerivedFunctorPlus _ (Plus.TStructure.t.isGE_shift _ 0 _ _)
        have h₁₁ : 2 * ((w.length * (n + 2) + n - S.card : ℤ) - e) ≤
            2 * ((J \ S).card + r : ℕ) := by
          push_cast
          lia
        exact @TStructure.isGE_of_ge _ _ _ _ _ _ _ _ _ _ _ h₁₁
          (Plus.TStructure.t.isGE_of_iso (e₃.symm ≪≫ e₂) _)
      · exact Plus.TStructure.t.isGE_of_isZero ((h₅ hS).of_iso e₂.symm) _
    · have h₄ : zeroLocus (I' : Set (CoordinateRing w k)) ⊆ zeroLocus I :=
        fun P hP ↦ h₃.trans ((Ideal.IsPrime.radical_le_iff P.2).2 hP)
      exact (Topology.IsEmbedding.inclusion h₄).isInducing.topologicalKrullDim_le.trans he

end FurtherNotions.WebsterWilliamson
