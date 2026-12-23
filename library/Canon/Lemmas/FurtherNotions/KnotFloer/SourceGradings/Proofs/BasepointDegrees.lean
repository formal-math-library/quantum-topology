/-
Lemmas only: the gradings of the knot of a link are absolute degrees for its two basepoints.
-/
import Canon.Lemmas.FurtherNotions.KnotFloer.SourceGradings.Proofs.TorsionPart

/-!
# The gradings of the knot of a link as absolute degrees

A link with `m + 1` components in the three-sphere becomes a knot in the connected sum of `m` copies
of `S² × S¹`.  On an admissible diagram of this knot with basepoints `w` and `z` the Maslov grading
`M`, counted from the top, is `m / 2` less than the absolute degree of the diagram with basepoint
`w`, and `M - 2 A` is `m / 2` less than that of the diagram with basepoint `z`.

## Main results

* `FurtherNotions.KnotFloer.holdsForGenericPath_isGrading_iff_degree`: the gradings are these degrees.
-/

open Set Function HeegaardFloer FloerAnalysis FloerTheory.AbsoluteGrading FurtherNotions.LinkKnotFloer
open ComparisonTheorems.HatHomology (isFiltered_pointed)
open FloerAnalysis.AnalyticBridge (pointed)
open FloerAnalysis.FlavourLevels (PlusPath)
open Finsupp (single supportedHomology)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KnotFloer

/-- **Top degree zero.**  Let the function `M` have the relative degrees of the generators, and let
the greatest absolute degree of the hat homology be `r`.  The homology has top degree zero for `M`
exactly when the absolute degree is `M + r`. -/
theorem hasTopDegreeZero_iff {δ : PointedDegree} (hδ : IsMoveDegree δ) {P : PointedDiagram}
    (hk : P.k = 1) (hg : IsGradedSet P univ) {M : P.Generator → ℤ}
    (hM : ∀ x y k, P.HasDegreeDifference x y k → M x - M y = k) {J : PlusPath P} {r : ℚ}
    (hr : IsGreatest {e | Nontrivial (supportedHomology (P.hatDifferential J) {x | δ P x = e}
      {x | δ P x = e + 1})} r) :
    IsLinkHatHomology.HasTopDegreeZero (P.hatDifferential J) M ↔ ∀ x, δ P x = M x + r := by
  have h : ∀ x y, δ P x - δ P y = (M x - M y : ℤ) := fun x y => by
    obtain ⟨k, hk', -⟩ := hg x trivial y trivial
    rw [hδ.classes P hk x y k (hg.isTorsionAt trivial) hk', hM x y k hk']
  obtain ⟨q, hq⟩ := @exists_ne _ hr.1 0
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  obtain ⟨x₀, hx₀⟩ := Finsupp.support_nonempty_iff.2 fun h0 : z.1 = 0 =>
    hq ((congrArg _ (Subtype.ext h0)).trans (map_zero (Submodule.mkQ _)))
  have hx₀ : δ P x₀ = r := z.2.2 hx₀
  have key : ∀ e : ℤ, e ∈ classDegrees (P.hatDifferential J) M ↔
      Nontrivial (supportedHomology (P.hatDifferential J) {x | δ P x = r + (e - M x₀ : ℤ)}
        {x | δ P x = r + (e - M x₀ : ℤ) + 1}) := fun e => by
    have hset : ∀ k : ℤ, {x | M x = k} = {x | δ P x = r + (k - M x₀ : ℤ)} := fun k =>
      Set.ext fun x => by
        have := h x x₀
        rw [mem_ofPred_eq, mem_ofPred_eq, ← sub_eq_iff_eq_add', ← hx₀, this, Int.cast_inj,
          sub_left_inj]
    rw [mem_classDegrees_iff fun x y hy => by
        have := hM x y 1 (PointedDiagram.hasDegreeDifference_of_mem_support hy)
        omega, hset, hset,
      show r + ((e + 1 - M x₀ : ℤ) : ℚ) = r + (e - M x₀ : ℤ) + 1 by push_cast; ring]
  constructor
  · intro h0 x
    have h1 : (((0 : ℤ) - M x₀ : ℤ) : ℚ) ≤ 0 := by linarith [hr.2 ((key 0).1 h0.1)]
    have h2 : M x₀ ≤ 0 := h0.2 ((key (M x₀)).2 (by simpa using hr.1))
    have h3 : M x₀ = 0 := by
      have : (0 : ℤ) - M x₀ ≤ 0 := by exact_mod_cast h1
      omega
    have := h x x₀
    rw [h3, sub_zero] at this
    linarith
  · intro hN
    have h3 : M x₀ = 0 := by
      have := hN x₀
      rw [hx₀] at this
      exact_mod_cast (by linarith : (M x₀ : ℚ) = 0)
    refine ⟨(key 0).2 (by simpa [h3] using hr.1), fun e he => ?_⟩
    have := hr.2 ((key e).1 he)
    rw [h3, sub_zero] at this
    exact_mod_cast (by linarith : (e : ℚ) ≤ 0)

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o}
  (hd : 0 < D.genus + 1 - 1) {z : D.Surface}

/-- **Gradings up to constants** are functions with the relative degrees for the two basepoints. -/
theorem isRelativeGrading_iff_hasDegreeDifference
    (hz : z ∈ offCurves (range ∘ D.lower) (range ∘ D.upper)) {M A : D.Generator → ℤ} :
    IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A ↔
      (∀ x y k, (pointed D hd).HasDegreeDifference x y k → M x - M y = k) ∧
        ∀ x y k, ((pointed D hd).atPoint rfl hz).HasDegreeDifference x y k →
          M x - 2 * A x - (M y - 2 * A y) = k := by
  have hw : D.basepoint ∈ offCurves (range ∘ D.lower) (range ∘ D.upper) :=
    (pointed D hd).w_notMem (0 : Fin 1)
  have hsum : ∀ n : Fin 1 → ℤ, ∑ i, n i = n 0 := fun n => Fin.sum_univ_one n
  constructor
  · rintro ⟨hM, hA⟩
    refine ⟨fun x y k ⟨φ, μ, n, hμ, hn, hk⟩ => ?_, fun x y k ⟨φ, μ, n, hμ, hn, hk⟩ => ?_⟩
    · exact hk ▸ (hM x y φ μ _ hμ (hn 0)).trans (congrArg (fun s => μ - 2 * s) (hsum n).symm)
    · obtain ⟨f, hf⟩ := exists_isDomain φ
      have h₁ := hM x y φ μ _ hμ ((hf _ hw _).2 rfl)
      have h₂ := hA x y φ _ _ ((hf _ hw _).2 rfl) (hn 0)
      have h₃ : k = μ - 2 * n 0 := hk.trans (congrArg (fun s => μ - 2 * s) (hsum n))
      linarith
  · rintro ⟨hM, hA⟩
    have hM' : ∀ (x y : D.Generator) (φ : WhitneyClass (torus (range ∘ D.lower))
        (torus (range ∘ D.upper)) (x : D.SymProduct) (y : D.SymProduct)) (μ n : ℤ),
        IsMaslovIndex (range ∘ D.lower) (range ∘ D.upper) φ μ →
        IsClassMultiplicity (range ∘ D.lower) (range ∘ D.upper) D.basepoint φ n →
          M x - M y = μ - 2 * n := fun x y φ μ n hμ hn =>
      (hM x y _ ⟨φ, μ, fun _ => n, hμ, fun _ => hn, rfl⟩).trans
        (congrArg (fun s => μ - 2 * s) (hsum fun _ => n))
    refine ⟨hM', fun x y φ n n' hn hn' => ?_⟩
    obtain ⟨μ, hμ, -⟩ := TR.existsUnique_isMaslovIndex (D := pointed D hd) φ
    have h₁ := hM' x y φ μ n hμ hn
    have h₂ := (hA x y _ ⟨φ, μ, fun _ => n', hμ, fun _ => hn', rfl⟩).trans
      (congrArg (fun s => μ - 2 * s) (hsum fun _ => n'))
    linarith

variable [CompactSpace Y] {m : ℕ} {K : Knot.Link (𝓡 3) Y 1}
  {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + 1)}
  {δ : PointedDegree}

/-- **The gradings of the knot of a link are absolute degrees.**  On an admissible diagram of the
knot of a link with `m + 1` components, with the basepoints `w` and `z`, the functions `M` and `A`
are the Maslov and Alexander gradings, counted from the top, exactly when all generators have
torsion structures, `M + m / 2` is their absolute degree for the basepoint `w`, and
`M - 2 A + m / 2` is that for `z`. -/
theorem holdsForGenericPath_isGrading_iff_degree (hδ : IsMoveDegree δ)
    (hK : IsKnotification o K (Manifold.sphereOrientation 3) L) (hA : D.IsAdmissible)
    (hD : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
      (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
      (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsLinkHatHomology.IsGrading SymmetricProductSpace.mk (range ∘ D.lower) (range ∘ D.upper)
          D.basepoint z J M A ↔
        ∀ x, IsTorsionAt (pointed D hd) x ∧ δ (pointed D hd) x = M x + m / 2 ∧
          δ ((pointed D hd).atPoint rfl (mem_offCurves_of_isKnotDiagram hD)) x =
            M x - 2 * A x + m / 2 := by
  have hz := mem_offCurves_of_isKnotDiagram hD
  obtain ⟨t, ht, -⟩ := exists_isGreatest_hasHat hδ hK
  have htor := (ht t).2 rfl
  -- torsion generators are joined
  have huniv : (∀ x, IsTorsionAt (pointed D hd) x) → D.spinGenerators t = univ := fun h =>
    eq_univ_of_forall fun x => by
      have := D.isDiagram.isPointed.isHeegaardSplitting.connectedSpace
      obtain ⟨s, hs, -⟩ := SpinClass.existsUnique_mem_spinGenerators D x
      exact (ht s).1
        (Checks.TorsionGenerator.hasTorsionChernClass_of_isTorsionAt D hd hs (h x)) ▸ hs
  refine AnalyticDiagram.holdsForGenericPath_mono
    (holdsForGenericPath_isGreatest_torsion hd hδ hK hA hD htor) fun J htop M A => ?_
  let P := pointed D hd
  let E := P.atPoint rfl hz
  have hF := isFiltered_pointed hd hD hK (AnalyticBridge.isAdmissible_pointed D hd hA)
  -- both gradings, when all generators are torsion
  have key : (∀ x, IsTorsionAt P x) → IsGradedSet E univ ∧
      ((∀ x y k, P.HasDegreeDifference x y k → M x - M y = k) →
        (IsLinkHatHomology.HasTopDegreeZero (hatAt D J D.basepoint) M ↔
          ∀ x, δ P x = M x + m / 2)) ∧
      ((∀ x y k, E.HasDegreeDifference x y k → M x - 2 * A x - (M y - 2 * A y) = k) →
        (IsLinkHatHomology.HasTopDegreeZero (hatAt D J z) (fun x => M x - 2 * A x) ↔
          ∀ x, δ E x = M x - 2 * A x + m / 2)) := fun hx => by
    have hg : IsGradedSet P univ := huniv hx ▸ isGradedSet_spinGenerators htor D hd
    have hgE : IsGradedSet E univ := isGradedSet_atPoint rfl hz hF hg
    simp only [huniv hx, univ_inter] at htop
    rw [← hatDifferential_pointed hd, ← hatDifferential_atPoint D hd hz] at htop ⊢
    refine ⟨hgE, fun hM => hasTopDegreeZero_iff hδ rfl hg hM htop.1, fun hM => ?_⟩
    have := hasTopDegreeZero_iff hδ rfl hgE hM htop.2
    exact_mod_cast this
  refine (and_congr (isRelativeGrading_iff_hasDegreeDifference hd hz) Iff.rfl).trans ⟨?_, ?_⟩
  · rintro ⟨⟨hM, hMA⟩, h₁, h₂⟩
    have hx : ∀ x, IsTorsionAt P x := fun x k hk => (hM x x k hk).symm.trans (sub_self _)
    obtain ⟨-, k₁, k₂⟩ := key hx
    exact fun x => ⟨hx x, (k₁ hM).1 h₁ x, (k₂ hMA).1 h₂ x⟩
  · intro h
    obtain ⟨hgE, k₁, k₂⟩ := key fun x => (h x).1
    have hM : ∀ x y k, P.HasDegreeDifference x y k → M x - M y = k := fun x y k hk => by
      have := hδ.classes P rfl x y k (h x).1 hk
      rw [(h x).2.1, (h y).2.1, add_sub_add_right_eq_sub] at this
      exact_mod_cast this
    have hMA : ∀ x y k, E.HasDegreeDifference x y k → M x - 2 * A x - (M y - 2 * A y) = k :=
      fun x y k hk => by
        have := hδ.classes E rfl x y k (hgE.isTorsionAt trivial) hk
        rw [(h x).2.2, (h y).2.2, add_sub_add_right_eq_sub] at this
        exact_mod_cast this
    exact ⟨⟨hM, hMA⟩, (k₁ hM).2 fun x => (h x).2.1, (k₂ hMA).2 fun x => (h x).2.2⟩

end FurtherNotions.KnotFloer

end
