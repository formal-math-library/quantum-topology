/-
Lemmas only: signed counts of triangles reduce to numbers of triangles modulo two.
-/
import Canon.Lemmas.FloerApplications.Signs.Translate.OrientedIso
import Canon.Lemmas.FloerApplications.Signs.Triangle.Proofs.SignedEndsAssembly.Basic
import Canon.Lemmas.FurtherProofs.ContactClass.Integral.Proofs.SignedCounts
import Canon.Lemmas.FurtherProofs.FloerNaturality.TopConstant.Proofs.ChangedPaths

/-!
# Signed counts of triangles modulo two

A regular family of an admissible diagram has finitely many triangles of index zero and of a given
multiplicity between three generators, and each of them has a sign.  So the signed count of those in
any classes is odd exactly when their number is.

## Main results

* `FurtherProofs.ContactClass.cast_signedCount`
-/

open Set HeegaardFloer FloerAnalysis
open FarFloer.ContactIndependence (TriangleOrientation)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace FurtherProofs.ContactClass

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D) {i j l : Fin N} (hij : i ≠ j)
  (hjl : j ≠ l) (hil : i ≠ l) {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : 2 < p) (hp' : p ≠ ⊤) (hk : D.k = 1)
  (m : Fin D.k) (hadm : D.IsAdmissible)

include hp hp' hk hadm

/-- **The signed number of triangles is their number modulo two**, for a regular family of an
admissible diagram with one basepoint.  The triangles counted are those in the classes that satisfy
`P`; these classes have Maslov index zero and the multiplicity `n` at the basepoint, like those of a
`Spin^c` structure in the coefficient of a triangle map. -/
theorem cast_signedCount {J : Fin N → Fin N → D.PathOn} (hJij : Δ.IsRegularPath p i j hij (J i j))
    (hJjl : Δ.IsRegularPath p j l hjl (J j l)) (hJil : Δ.IsRegularPath p i l hil (J i l))
    {K : D.FamilyOn} (hK : Δ.IsRegularFamily p J i j l K)
    {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {oab : CoherentOrientation 𝒥ab (torus (range ∘ D.curve i)) (torus (range ∘ D.curve j))}
    {obc : CoherentOrientation 𝒥bc (torus (range ∘ D.curve j)) (torus (range ∘ D.curve l))}
    {oac : CoherentOrientation 𝒥ac (torus (range ∘ D.curve i)) (torus (range ∘ D.curve l))}
    {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin D.d → ℂ) (SymmetricProductSpace D.Surface D.d))}
    {G : Set (D.Generator i j)}
    (τ : TriangleOrientation oab obc oac (J i j) (J j l) (J i l) 𝒦 G) (hmem : K ∈ 𝒦)
    {x : D.Generator i j} {y : D.Generator j l} {v : D.Generator i l} {n : ℤ}
    {P : D.TriClass x y v → Prop}
    (hP : ∀ ψ, P ψ → IsTriangleIndex (range ∘ D.curve i) (range ∘ D.curve j) (range ∘ D.curve l) ψ
      0 ∧ IsTriangleMultiplicity (D.w m) ψ n) :
    (τ.signedCount K x y v P : ZMod 2) =
      Nat.card (Σ ψ : {ψ // P ψ}, triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ.1) := by
  classical
  have := FloerTheory.TriangleLevels.finite_levelTriangle_of_antichain Δ hij hjl hil hp hp' hJij hJjl
    hJil hK hk m (FloerNaturality.hasTriangleAntichain_of_isAdmissible hadm hij hjl hil x y v) n
  let A := Σ ψ : {ψ // P ψ}, triangleModuli 𝓘(ℝ, Fin D.d → ℂ) K ψ.1
  let f : A → MinusTriangle.LevelTriangle (D.curve i) (D.curve j) (D.curve l) (D.w m) K x y v n :=
    fun a => ⟨⟨⟨a.1.1, (hP _ a.1.2).1⟩, a.2⟩, (hP _ a.1.2).2⟩
  have : Finite A := Finite.of_injective f fun a b h => by
    obtain ⟨⟨ψ, hψ⟩, u⟩ := a
    obtain ⟨⟨ψ', hψ'⟩, u'⟩ := b
    simp only [f, Subtype.mk.injEq, Sigma.mk.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  have h1 : τ.signedCount K x y v P = ∑ᶠ a : A, τ.triangleSign K a.1.1 a.2.1 := by
    refine Eq.trans (finsum_congr fun ψ => ?_)
      (finsum_eq_finsum_finsum_mem_preimage (fun a : A => a.1.1) _).symm
    split_ifs with hψ
    · refine (finsum_mem_eq_of_bijOn (fun a : A => a.2.1) ⟨?_, ?_, ?_⟩ ?_).symm
      · rintro a rfl
        exact a.2.2
      · rintro ⟨⟨ψ, h⟩, u, hu⟩ rfl ⟨⟨ψ', h'⟩, u', hu'⟩ e e'
        obtain rfl : ψ' = ψ := e
        obtain rfl : u = u' := e'
        rfl
      · exact fun u hu => ⟨⟨⟨ψ, hψ⟩, u, hu⟩, rfl, rfl⟩
      · rintro a rfl
        rfl
    · refine (finsum_mem_eq_zero_of_forall_eq_zero fun a ha => (hψ ?_).elim).symm
      exact (show a.1.1 = ψ from ha) ▸ a.1.2
  have := Fintype.ofFinite A
  rw [h1, finsum_eq_sum_of_fintype, Int.cast_sum]
  refine (Finset.sum_congr rfl fun a _ => ?_ : _ = ∑ _ : A, (1 : ZMod 2)).trans ?_
  · rcases FarFloer.Signs.triangleSign_eq_one_or τ
      (FarFloer.Signs.exists_hasTriangleSign_of_isRegularFamily Δ hij hjl hil hp hp' hJij hJjl hJil
        hK τ hmem (hP _ a.1.2).1 a.2.2) with h | h <;> rw [h] <;> decide
  · rw [Finset.sum_const, Finset.card_univ, nsmul_one, ← Nat.card_eq_fintype_card]

end FurtherProofs.ContactClass

end
