/-
Lemmas only: the Euler sum of the generators of a diagram of a knot.
-/
import Canon.Lemmas.FloerAnalysis.CONT.Transport.Diagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.BigradedDiagram
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.BothBasepoints
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.Proofs.HatAtBasepoints
import Canon.Lemmas.FurtherNotions.LinkKnotFloer.SymmetricRanks

/-!
# The Euler sum of a diagram of a knot

Take as a reference a diagram all of whose generators are joined by classes of disks, and which
moves join to the diagrams of a knot `K`.  On every admissible diagram of `K`, with the gradings
counted from the top, the signed count of the generators is that of the reference diagram, up to
sign and a power of the variable, and it is symmetric.

## Main results

* `FurtherNotions.LinkKnotFloer.holdsForGenericPath_eulerSum`.
-/

open Set Finsupp HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.LinkKnotFloer

/-- Two endomorphisms with the same entries correspond. -/
theorem map_domLCongr_of_entries {G G' : Type*} {e : G ≃ G'}
    {d : (G →₀ ZMod 2) →ₗ[ZMod 2] (G →₀ ZMod 2)} {d' : (G' →₀ ZMod 2) →ₗ[ZMod 2] (G' →₀ ZMod 2)}
    (h : ∀ x y, d' (single (e x) 1) (e y) = d (single x 1) y) (v : G' →₀ ZMod 2) :
    d (Finsupp.domLCongr (R := ZMod 2) e.symm v) =
      Finsupp.domLCongr (R := ZMod 2) e.symm (d' v) := by
  induction v using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add u v hu hv => rw [map_add, map_add, map_add, map_add, hu, hv]
  | single x r =>
    obtain ⟨x, rfl⟩ := e.surjective x
    rw [← smul_single_one, map_smul, map_smul, map_smul, map_smul, domLCongr_single,
      Equiv.symm_apply_apply]
    refine congrArg (r • ·) (Finsupp.ext fun y => (h x y).symm.trans ?_)
    rw [domLCongr_apply, domCongr_apply, equivMapDomain_apply, Equiv.symm_symm]

variable {Y : Type} [TopologicalSpace Y] [T2Space Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {o : Manifold.Orientation (𝓡 3) Y} {D : AnalyticDiagram o} {z : D.Surface}
  {K : Knot.Link (𝓡 3) Y 1} {J : D.StructurePath}
  (hK : Manifold3.IsKnotDiagram D.genus 1 D.lowerBody D.upperBody
    (fun i => D.inclusion ∘ D.lower i) (fun i => D.inclusion ∘ D.upper i)
    (fun _ => D.inclusion D.basepoint) (fun _ => D.inclusion z) K)
  {P : PointedDiagram} {p : P.Surface} {A₀ : P.Generator → ℤ}
  {J₀ : ℝ → ∀ x : SymmetricProductSpace P.Surface P.d,
    TangentSpace 𝓘(ℝ, Fin P.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin P.d → ℂ) x}
  {M A : D.Generator → ℤ}

include hK in
/-- The hat complex at the first basepoint, with its gradings. -/
theorem exists_equivalent_at_first (hd : 0 < D.genus + 1 - 1) (hF : P.VanishesOnPeriodic {p})
    (hA₀ : P.IsLevel {p} A₀) (e : AreHatEquivalent P J₀ {p} (AnalyticBridge.pointed D hd) J {z})
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) :
    ∃ deg B, AreFilteredHomotopyEquivalent (P.hatDifferential J₀) P.HasDegreeDifference A₀
        (hatAt D J D.basepoint) deg B ∧
      (∀ x y m, deg x y m → M x - M y = m) ∧
      ∀ x y m, deg x y m → A x - A y = B x - B y := by
  obtain ⟨-, -, hall⟩ := e.2.1 hF
  obtain ⟨B, hB, he⟩ := hall A₀ hA₀
  rw [hatDifferential_pointed] at he
  have hz := notMem_of_isKnotDiagram hK
  refine ⟨_, B, he, fun x y m hm => ?_, fun x y m hm => ?_⟩
  · obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := hm
    rw [maslovDifference, Fin.sum_univ_one]
    exact h.1 x y φ μ (n 0) hμ (hn 0)
  · obtain ⟨φ, μ, n, hμ, hn, rfl⟩ := hm
    obtain ⟨n', hn'⟩ := CLS.exists_hasClassMultiplicity (fun k => (hz k).1) (fun k => (hz k).2) φ
    rw [h.2 x y φ (n 0) n' (hn 0) hn']
    have := hB x y φ (n 0) (fun _ => n') (fun i => Subsingleton.elim 0 i ▸ hn 0) fun q hq => by
      rw [Finset.mem_singleton.1 hq]
      exact hn'
    rw [this, Finset.sum_singleton, Int.cast_id]

/-- The hat complex at the second basepoint, with its gradings. -/
theorem exists_equivalent_at_second (hd : 0 < D.genus + 1 - 1) (hF : P.VanishesOnPeriodic {p})
    (hA₀ : P.IsLevel {p} A₀) (hJ : IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J)
    (e : AreHatEquivalent P J₀ {p} (exchanged hK hd)
      (conjPath (isAntiBiholomorphic_conjugateHomeomorph D) J) {toConj D.Surface D.basepoint})
    (h : IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
      (range ∘ D.upper) D.basepoint z M A) :
    ∃ deg B, AreFilteredHomotopyEquivalent (P.hatDifferential J₀) P.HasDegreeDifference A₀
        (hatAt D J z) deg B ∧
      (∀ x y m, deg x y m → M x - 2 * A x - (M y - 2 * A y) = m) ∧
      ∀ x y m, deg x y m → -A x - -A y = B x - B y := by
  obtain ⟨-, -, hall⟩ := e.2.1 hF
  obtain ⟨B, hB, he⟩ := hall A₀ hA₀
  have H := isConjugateCurves_conjugateDiagram D
  have hw := DiagramClasses.basepoint_notMem D.isDiagram (a := D.lower) (b := D.upper)
    (fun _ _ => ⟨rfl, rfl⟩) (w' := fun _ => D.basepoint) (fun _ => rfl) 0
  refine ⟨fun x y m => (exchanged hK hd).HasDegreeDifference (conjugateGenerator D x)
      (conjugateGenerator D y) m, fun x => B (conjugateGenerator D x),
    Transport.areFilteredHomotopyEquivalent_of_equiv (conjugateGenerator D).symm (fun v => ?_)
      (fun x y m => ?_) (fun x => ?_) he, fun x y m hm => ?_, fun x y m hm => ?_⟩
  · exact map_domLCongr_of_entries (hatDifferential_exchanged hK hd hJ) v
  · rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  · rw [Equiv.apply_symm_apply]
  · obtain ⟨ψ, μ, n, hμ, hn, rfl⟩ := hm
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 y.1).surjective ψ
    have hμ' := (hasClassMaslovIndex_classEquiv_iff H φ μ).1 hμ
    have hn' := (hasClassMultiplicity_classEquiv_iff H z φ (n 0)).1 (hn 0)
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity (fun j => (hw j).1) (fun j => (hw j).2) φ
    have h₁ := h.1 x y φ μ k hμ' hk
    have h₂ := h.2 x y φ k (n 0) hk hn'
    rw [maslovDifference, Fin.sum_univ_one]
    omega
  · obtain ⟨ψ, μ, n, hμ, hn, rfl⟩ := hm
    obtain ⟨φ, rfl⟩ := (H.classEquiv x.1 y.1).surjective ψ
    have hn' := (hasClassMultiplicity_classEquiv_iff H z φ (n 0)).1 (hn 0)
    obtain ⟨k, hk⟩ := CLS.exists_hasClassMultiplicity (fun j => (hw j).1) (fun j => (hw j).2) φ
    have h₂ := h.2 x y φ k (n 0) hk hn'
    have h₃ := hB (conjugateGenerator D x) (conjugateGenerator D y) (H.classEquiv x.1 y.1 φ) (n 0)
      (fun _ => k) (fun i => Subsingleton.elim 0 i ▸ hn 0) fun q hq => by
        rw [Finset.mem_singleton.1 hq]
        exact (hasClassMultiplicity_classEquiv_iff H D.basepoint φ k).2 hk
    rw [Finset.sum_singleton, Int.cast_id] at h₃
    change -A x - -A y = B (conjugateGenerator D x) - B (conjugateGenerator D y)
    omega

/-- A generic path is a smooth path of almost complex structures. -/
theorem holdsForGenericPath_isAlmostComplexPath (D : AnalyticDiagram o) :
    D.HoldsForGenericPath fun J => IsAlmostComplexPath 𝓘(ℝ, Fin (D.genus + 1 - 1) → ℂ) J :=
  ⟨univ, isOpen_univ, mem_univ _, univ, .univ, dense_univ, fun J _ => J.2.1.1⟩

include hK in
/-- **The Euler sum of a diagram of a knot.**  On every admissible diagram of positive genus, for a
generic path and gradings counted from the top, the signed count of the generators is the Euler sum
of a reference diagram, up to a power of the variable, and it is symmetric. -/
theorem holdsForGenericPath_eulerSum (hP : IsReference o K P p) (hk : P.k = 1)
    (hp : p ∈ offCurves (range ∘ P.lower) (range ∘ P.upper)) {χ : LaurentPolynomial ℤ}
    (hχ : HasEulerSum P {p} χ) (hd : 0 < D.genus + 1 - 1) (hD : D.IsAdmissible) :
    D.HoldsForGenericPath fun J => ∀ M A : D.Generator → ℤ,
      IsKnotFilteredComplex.IsRelativeGrading SymmetricProductSpace.mk (range ∘ D.lower)
        (range ∘ D.upper) D.basepoint z M A →
      IsGreatest (classDegrees (hatAt D J D.basepoint) M) 0 →
      IsGreatest (classDegrees (hatAt D J z) fun x => M x - 2 * A x) 0 →
      (∃ k, IsKnotFilteredComplex.eulerSum M A = LaurentPolynomial.T k * χ) ∧
      LaurentPolynomial.invert (IsKnotFilteredComplex.eulerSum M A) =
        IsKnotFilteredComplex.eulerSum M A := by
  have hF := hP.isFiltered.2
  have : Finite D.Generator := AnalyticBridge.finite_generator D
  have : Finite P.Generator := P.finite_generator
  obtain ⟨𝒟, hgen⟩ := hχ
  refine AnalyticDiagram.holdsForGenericPath_mono (AnalyticDiagram.holdsForGenericPath_and
    (holdsForGenericPath_isAlmostComplexPath D)
    (holdsForGenericPath_areHatEquivalent_both hK hP hd hD 𝒟 hgen)) ?_
  rintro J ⟨hJ, J₀, ⟨M₀, A₀, h₀, hc, k₀, rfl⟩, e₁, e₂⟩ M A h hw hz
  have hA₀ := isLevel_of_isBigraded h₀ hk hp
  obtain ⟨deg, B, he, hM, hA⟩ := exists_equivalent_at_first hK hd hF hA₀ e₁ h
  obtain ⟨deg', B', he', hM', hA'⟩ := exists_equivalent_at_second hK hd hF hA₀ hJ e₂ h
  obtain ⟨⟨k, hk⟩, hinv⟩ := eulerSum_of_areFilteredHomotopyEquivalent he he'
    (exists_hasDegreeDifference h₀) (fun x y m => sub_eq_of_isBigraded h₀) hM hA hM' hA'
    (levelPart_hatAt hK h) hc hw hz
  refine ⟨⟨k - k₀, ?_⟩, hinv⟩
  rw [hk, Int.negOnePow_zero, Units.val_one, one_smul, ← mul_assoc, ← LaurentPolynomial.T_add,
    sub_add_cancel]

end FurtherNotions.LinkKnotFloer

end
