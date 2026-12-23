/-
The triangles of a multi-diagram on the conjugate surface.
-/
import Canon.Lemmas.FurtherProofs.FloerNaturality.ConjugateCounts.Proofs.ConjugateTriple
import Canon.Lemmas.FurtherProofs.FloerNaturality.MirroredSystems.Proofs.ConjugateCurves
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopMaps.Proofs.Naturality

/-!
# Triangles on the conjugate surface

Conjugation carries the triangles of three families of circles to triangles of the conjugate
families in the opposite order.  The conjugate of a regular family over the triangle has the
conjugate paths at the vertices only in the limit.  Up to each bound on the multiplicity its
triangles are nevertheless those of regular families with exactly these paths.

## Main definitions

* `FurtherProofs.FloerNaturality.conjCorner`: the generators on the conjugate surface.

## Main results

* `FurtherProofs.FloerNaturality.isTriangleCount_conj`: the counts.
-/

open Function Metric Set HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FurtherTheory.FloerNaturality
open FurtherTheory.FloerNaturality.Associativity (triangles)
open FurtherTheory.TriangleLevels (HasTriangleAntichain)
open FloerAnalysis.FlavourLevels (IsClassClosed)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.FloerNaturality

variable {N : ℕ}

/-- The generators of a pair of families on the conjugate surface, in the other order. -/
abbrev conjCorner (M : MultiDiagram N) (i j : Fin N) :
    M.Generator i j ≃ (conjMulti M).Generator j i :=
  conjPoint (M.curve i) (M.curve j)

variable {M : MultiDiagram N} {i j l : Fin N}

variable (M i j l) in
/-- Three families and their conjugates in the opposite order. -/
theorem isConjugateTriangleCurves_conjMulti :
    IsConjugateTriangleCurves (toConj M.Surface) (range ∘ M.curve i) (range ∘ M.curve j)
      (range ∘ M.curve l) (range ∘ (conjMulti M).curve l) (range ∘ (conjMulti M).curve j)
      (range ∘ (conjMulti M).curve i) where
  anti := isAntiBiholomorphic_toConj
  first := ⟨Equiv.refl _, fun k => range_comp (toConj M.Surface) (M.curve l k)⟩
  second := ⟨Equiv.refl _, fun k => range_comp (toConj M.Surface) (M.curve j k)⟩
  third := ⟨Equiv.refl _, fun k => range_comp (toConj M.Surface) (M.curve i k)⟩
  isClosed_first k := (M.isCurveFamily_curve i).isClosed_range k
  isClosed_second k := (M.isCurveFamily_curve j).isClosed_range k
  isClosed_third k := (M.isCurveFamily_curve l).isClosed_range k
  disjoint_first := (M.isCurveFamily_curve i).disjoint
  disjoint_second := (M.isCurveFamily_curve j).disjoint
  disjoint_third := (M.isCurveFamily_curve l).disjoint

variable {Δ : MultiAnalyticData M} {p : ℝ≥0∞} [Fact (1 ≤ p)] {m : Fin M.k}
  {J : Fin N → Fin N → M.PathOn} {J' : Fin N → Fin N → (conjMulti M).PathOn}
  {G₁ : Set (M.Generator i j)} {G₂ : Set (M.Generator j l)} {G₃ : Set (M.Generator i l)}
  {c : M.Generator i j → M.Generator j l → M.Generator i l → ℤ → ZMod 2}

/-- **The conjugates of the triangles** of regular families are, up to each multiplicity, those of
regular families for the conjugate families with the conjugate paths at the vertices. -/
theorem isTriangleCount_conj (hc : IsTriangleCount Δ p m J G₁ G₂ G₃ c) (hp : 2 < p) (hp' : p ≠ ⊤)
    (hk : M.k = 1) (hij : i ≠ j) (hjl : j ≠ l) (hil : i ≠ l)
    (hJij : Δ.IsRegularPath p i j hij (J i j)) (hJjl : Δ.IsRegularPath p j l hjl (J j l))
    (hJil : Δ.IsRegularPath p i l hil (J i l)) (e₁ : J' l j = conjStructures (J j l))
    (e₂ : J' j i = conjStructures (J i j)) (e₃ : J' l i = conjStructures (J i l))
    (hanti : ∀ x ∈ G₁, ∀ y ∈ G₂, ∀ v ∈ G₃, HasTriangleAntichain ∅ x y v)
    (h₁ : IsClassClosed (M.pair i j hij) G₁) (h₂ : IsClassClosed (M.pair j l hjl) G₂)
    (h₃ : IsClassClosed (M.pair i l hil) G₃) :
    IsTriangleCount (conjMultiData Δ) p m J' (conjCorner M j l '' G₂) (conjCorner M i j '' G₁)
      (conjCorner M i l '' G₃) fun y x v => c ((conjCorner M i j).symm x)
        ((conjCorner M j l).symm y) ((conjCorner M i l).symm v) := by
  intro b
  obtain ⟨K, hK, hcK⟩ := hc b
  have hh := isAntiBiholomorphic_toConj (S := M.Surface)
  have H := isConjugateTriple_conj (M.curve i) (M.curve j) Δ.marked Δ.nearDiagonal Δ.metric
  have hpath : ∀ {P : M.PathOn}, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal
      Δ.metric P → IsNearlySymmetricPathFor SymmetricProductSpace.mk (conjMultiData Δ).nearDiagonal
        (conjMultiData Δ).metric (conjStructures P :) := fun hP =>
    H.isNearlySymmetricPathFor_conjPath hP
  have hreg : HoldsForGenericTriangleFamily (range ∘ (conjMulti M).curve l)
      (range ∘ (conjMulti M).curve j) (range ∘ (conjMulti M).curve i) (conjMultiData Δ).marked
      (conjMultiData Δ).nearDiagonal (conjMultiData Δ).metric (J' l j) (J' j i) (J' l i)
      ((conjMultiData Δ).IsRegularFamily p J' l j i) :=
    holdsForGeneric_isRegularFamily _ hp hp' hjl.symm hij.symm hil.symm (e₁ ▸ hpath hJjl.path)
      (e₂ ▸ hpath hJij.path) (e₃ ▸ hpath hJil.path)
  obtain ⟨F, hF⟩ := Δ.exists_isNearlySymmetric
  obtain ⟨F', hF'⟩ := (conjMultiData Δ).exists_isNearlySymmetric
  have hrefl := holdsForGenericTriangleFamily_reflectFamily H.symm
    (a' := range ∘ M.curve l) (b' := range ∘ M.curve j) (c' := range ∘ M.curve i)
    ⟨F, hF l i⟩ ⟨F, hF i j⟩ ⟨F', hF' l j⟩ ⟨F', hF' j i⟩
    (P' := fun L => (conjMultiData Δ).IsRegularFamily p J' l j i (reflectFamily hh L))
    (fun K' hK' => (reflectFamily_symm_reflectFamily hh.symm K').symm ▸ hK') hreg
  rw [e₁, e₂, e₃] at hrefl
  have hsymm : ∀ P : M.PathOn, conjPath H.symm.anti (conjStructures P) = P := fun P =>
    conjPath_symm_conjPath hh P
  rw [hsymm, hsymm, hsymm] at hrefl
  obtain ⟨L, hL, hLK⟩ := exists_turnedFamily Δ hk m hij hjl hil hanti hp hp' hJij hJjl hJil h₁ h₂ h₃
    hK b hrefl
  refine ⟨_, hL, ?_⟩
  rintro _ ⟨y, hy, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨v, hv, rfl⟩ n hn
  have hLsq : ∀ z ∈ ball (0 : ℂ) 1, ∀ q w, L z q (L z q w) = -w := fun z hz => by
    obtain ⟨-, T, -, hfam⟩ := hL
    rw [← reflectFamily_symm_reflectFamily hh L]
    exact conjField_sq hh.symm (sq_eq_neg_of_isTriangleFamily hfam _ (by simpa using hz))
  have r := triangleLevelCount_reflectFamily (isConjugateTriangleCurves_conjMulti M l i j)
    ((conjMulti M).isCurveFamily_curve l) ((conjMulti M).isCurveFamily_curve i)
    ((conjMulti M).isCurveFamily_curve j) ((conjMulti M).transverse j i hij.symm)
    ((conjMulti M).transverse j l hjl) ((conjMulti M).transverse i l hil) (M.w m) hLsq v.1 x.1 y.1 n
  refine (r.trans ((hLK x hx y hy v hv n hn).trans (hcK x hx y hy v hv n hn))).trans ?_
  dsimp only
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]

end FurtherProofs.FloerNaturality
