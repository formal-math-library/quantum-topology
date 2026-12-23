import Canon.Lemmas.Algebra.Homology.DerivedCategory.KInjectiveTruncated
import Canon.Lemmas.InfinityCat.DerivedCategory.Reindex
import Canon.Lemmas.InfinityCat.DifferentialGradedNerve.FinalHorn

/-!
# Covers lift morphisms out of connective complexes

Let `φ : F ⟶ G` be a map of K-injective cochain complexes that is an isomorphism on cohomology in
degrees at most `a`, and let `F` have no cohomology above `a`.  Then the cone of `φ` has no
cohomology up to `a`, so composition with `φ` is bijective on the cohomology of cochains of degree
at most `0` out of a complex without cohomology above `a`.  Read in the differential graded
category of chain complexes, the edge of `φ` is a lifting edge.

## Main results

* `CochainComplex.isGE_mappingCone`, `CochainComplex.isKInjective_mappingCone`
* `InfinityCat.RightCompleteness.isLiftingEdge`
-/

universe w v u

open CategoryTheory Limits CochainComplex.HomComplex

noncomputable section

namespace CochainComplex

variable {A : Type u} [Category.{v} A] [Abelian A] {K F G : CochainComplex A ℤ} (φ : F ⟶ G)

attribute [local instance] HasDerivedCategory.standard

/-- The cone of a map between K-injective complexes is K-injective. -/
theorem isKInjective_mappingCone [F.IsKInjective] [G.IsKInjective] :
    (mappingCone φ).IsKInjective := by
  rw [isKInjective_iff_rightOrthogonal]
  exact ObjectProperty.ext_of_isTriangulatedClosed₃ _ _
    (HomotopyCategory.mappingCone_triangleh_distinguished φ)
    (IsKInjective.rightOrthogonal F) (IsKInjective.rightOrthogonal G)

/-- A map that is an isomorphism on cohomology in degrees at most `a`, out of a complex without
cohomology above `a`, has a cone without cohomology up to `a`. -/
theorem isGE_mappingCone (a b : ℤ) (hab : a + 1 = b) [F.IsLE a]
    (h : ∀ i ≤ a, IsIso (HomologicalComplex.homologyMap φ i)) :
    (mappingCone φ).IsGE b := by
  refine (isGE_iff _ _).2 fun i hi => ?_
  rw [HomologicalComplex.exactAt_iff_isZero_homology]
  have hT := DerivedCategory.mappingCone_triangle_distinguished φ
  refine (homologyMap_exact₃_of_distTriang _ hT i (i + 1)).isZero_X₂ ?_ ?_
  · have := h i (by omega)
    exact (cancel_epi (HomologicalComplex.homologyMap φ i)).1
      ((homologyMap_comp_eq_zero_of_distTriang _ hT i).trans comp_zero.symm)
  · by_cases hi' : i + 1 ≤ a
    · have := h (i + 1) hi'
      exact (cancel_mono (HomologicalComplex.homologyMap φ (i + 1))).1
        ((homologyδOfTriangle_homologyMap _ hT i (i + 1)).trans zero_comp.symm)
    · exact IsZero.eq_zero_of_tgt ((HomologicalComplex.exactAt_iff_isZero_homology _ _).1
        (exactAt_of_isLE F a (i + 1))) _

variable {φ} [F.IsKInjective] [G.IsKInjective] (a b : ℤ) [K.IsLE a] [(mappingCone φ).IsGE b]

/-- Out of a complex without cohomology above `a` every cocycle into `G` of degree `n` is
cohomologous to one that factors through `φ`, when `a + n < b` for the bound `b` of the cone. -/
theorem exists_cocycle_δ_eq_add_comp {n m : ℤ} (hn : a + n < b) (hm : m + 1 = n)
    (y : Cochain K G n) (n' : ℤ) (hn' : n + 1 = n') (hy : δ n n' y = 0) :
    ∃ z : Cochain K F n, δ n n' z = 0 ∧
      ∃ h : Cochain K G m, δ m n h = y + z.comp (Cochain.ofHom φ) (add_zero n) := by
  have := isKInjective_mappingCone φ
  obtain ⟨w, hw⟩ := IsKInjective.exists_δ_eq_of_isLE_of_isGE a b hn
    (Cocycle.mk (mappingCone.liftCochain φ (0 : Cochain K F n') y hn') n' hn' (by
      rw [mappingCone.δ_liftCochain φ _ _ _ (n' + 1) rfl, hy]
      simp)) m hm
  let α : Cochain K F n := w.comp (mappingCone.fst φ).1 hm
  let β : Cochain K G m := w.comp (mappingCone.snd φ) (add_zero m)
  have hwe : w = mappingCone.liftCochain φ α β hm :=
    (mappingCone.ext_cochain_to_iff φ m n hm).2
      ⟨(mappingCone.liftCochain_fst φ α β hm).symm, (mappingCone.liftCochain_snd φ α β hm).symm⟩
  rw [hwe, mappingCone.δ_liftCochain φ α β hm n' hn'] at hw
  have h₁ : δ n n' α = 0 := by
    simpa using congrArg (fun c => Cochain.comp c (mappingCone.fst φ).1 hn') hw
  have h₂ : δ m n β + α.comp (Cochain.ofHom φ) (add_zero n) = y := by
    simpa using congrArg (fun c => Cochain.comp c (mappingCone.snd φ) (add_zero n)) hw
  refine ⟨-α, by rw [δ_neg, h₁, neg_zero], β, ?_⟩
  rw [Cochain.neg_comp, ← h₂]
  abel

/-- A cocycle into `F` of degree `n` whose composite with `φ` is a coboundary is one, when
`a + n ≤ b` for the bound `b` of the cone. -/
theorem exists_δ_eq_of_δ_eq_comp {n m : ℤ} (hn : a + m < b) (hm : m + 1 = n)
    (z : Cochain K F n) (n' : ℤ) (hn' : n + 1 = n') (hz : δ n n' z = 0) (h : Cochain K G m)
    (hh : δ m n h = z.comp (Cochain.ofHom φ) (add_zero n)) :
    ∃ x : Cochain K F m, δ m n x = z := by
  have := isKInjective_mappingCone φ
  obtain ⟨w, hw⟩ := IsKInjective.exists_δ_eq_of_isLE_of_isGE a b hn
    (Cocycle.mk (mappingCone.liftCochain φ z (-h) hm) n hm (by
      rw [mappingCone.δ_liftCochain φ _ _ _ n' hn', hz, δ_neg, hh]
      simp)) (m - 1) (by omega)
  let α : Cochain K F m := w.comp (mappingCone.fst φ).1 (by omega)
  let β : Cochain K G (m - 1) := w.comp (mappingCone.snd φ) (add_zero _)
  have hwe : w = mappingCone.liftCochain φ α β (by omega) :=
    (mappingCone.ext_cochain_to_iff φ (m - 1) m (by omega)).2
      ⟨(mappingCone.liftCochain_fst φ α β _).symm, (mappingCone.liftCochain_snd φ α β _).symm⟩
  rw [hwe, mappingCone.δ_liftCochain φ α β (by omega) n hm] at hw
  have h₁ : -δ m n α = z := by
    simpa using congrArg (fun c => Cochain.comp c (mappingCone.fst φ).1 hm) hw
  exact ⟨-α, by rw [δ_neg, h₁]⟩

end CochainComplex

namespace InfinityCat.RightCompleteness

open EnrichedDGCategory

variable {A : Type u} [Category.{v} A] [Abelian A] {V X₁ X₂ : ChainComplex A ℤ}

/-- A chain map between fibrant complexes, seen in the reindexed complexes, that is an isomorphism
on cohomology in degrees at most `a`, out of a complex without cohomology above `a`, is a lifting
edge for every complex without cohomology above `a`. -/
theorem isLiftingEdge (φ : reindexUp A X₁ ⟶ reindexUp A X₂) [(reindexUp A X₁).IsKInjective]
    [(reindexUp A X₂).IsKInjective] (a : ℤ) [(reindexUp A V).IsLE a] [(reindexUp A X₁).IsLE a]
    (h : ∀ i ≤ a, IsIso (HomologicalComplex.homologyMap φ i)) :
    DGNerve.IsLiftingEdge (k := ℤ) (C := ChainComplex A ℤ) (X₁ := X₁) (X₂ := X₂)
      (Cochain.ofHom φ : Cochain (reindexUp A X₁) (reindexUp A X₂) 0) V := by
  have := CochainComplex.isGE_mappingCone φ a (a + 1) rfl h
  refine ⟨fun m y hy => ?_, fun m z g hz hg => ?_⟩
  · exact CochainComplex.exists_cocycle_δ_eq_add_comp (φ := φ) (K := reindexUp A V) a (a + 1)
      (n := -(m : ℤ)) (m := -((m + 1 : ℕ) : ℤ)) (by omega) (by omega) y (-((m : ℤ) - 1))
      (by omega) hy
  · exact CochainComplex.exists_δ_eq_of_δ_eq_comp (φ := φ) (K := reindexUp A V) a (a + 1)
      (n := -(m : ℤ)) (m := -((m + 1 : ℕ) : ℤ)) (by omega) (by omega) z (-((m : ℤ) - 1))
      (by omega) hz g hg

end InfinityCat.RightCompleteness
