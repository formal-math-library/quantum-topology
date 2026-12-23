/-
Realisation of values on the surface by exteriors of plats.
-/
import Canon.Lemmas.Braid.PlatExterior.Connected
import Canon.Lemmas.Braid.PlatExterior.Exterior
import Canon.Lemmas.HomologyCylinder.BoundaryData
import Canon.Lemmas.HomologyCylinder.JohnsonSurjective
import Canon.Lemmas.HomologyCylinder.RealisationData
import Canon.Lemmas.HomologyCylinder.SymplecticBoundaryBasis

/-!
# The Johnson homomorphisms are onto, by exteriors of plats

The exteriors of plats with prescribed longitudes, glued in along the two halves of the boundary
of the product of the surface and an interval, realise all values.  What is used about their
homology is that it vanishes above degree one and that the first homology needs at most `m`
generators, `m` the number of free ends.

## Main results

* `HomologyCylinder.exists_realisation_of_plat_homology`: all values are realised.
* `HomologyCylinder.exists_isLieClassEquiv_onto_of_plat_homology`: the Johnson homomorphisms land
  in `D_k(H)` and are onto it.
-/

noncomputable section

open CategoryTheory AlgebraicTopology TopManifold Set Braid Braid.PlatExterior
open scoped commutatorElement

namespace HomologyCylinder

variable {g k : ℕ} {S : Surface.OneBoundary g} {X : Type}

/-- The homology of the exteriors of plats without closed components makes all values realised. -/
theorem exists_realisation_of_plat_homology (hg : 1 ≤ g)
    (hhom : ∀ (m r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool))
      (z : ℕ → Multiplicative (ℕ →₀ ℤ)), 1 ≤ m → IsPlatLabelling m r (wordPerm w) z →
      (∀ p < m + 2 * r, IsOnOpen m (wordPerm w) p) →
      (∀ n, 2 ≤ n → Subsingleton ((singularChainsOver ℤ ↥(PlatExterior.carrier m r w)).homology n)) ∧
      ∀ x₀ : ↥(PlatExterior.carrier m r w), ∃ f : (Fin m → ℤ) →+
        Additive (Abelianization (FundamentalGroup ↥(PlatExterior.carrier m r w) x₀)), Function.Surjective f)
    (b : FreeGroupBasis X (FundamentalGroup S.carrier S.basepoint)) (e : Fin g ⊕ Fin g ≃ X)
    (γ : Path S.basepoint S.basepoint) (hγ : ∀ t, γ t ∈ S.boundary)
    (hγw : FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) =
      (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod)
    (hk : 1 ≤ k)
    (z : X → (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries k)
    (hz : (List.ofFn fun i => ⁅b (e (.inl i)), b (e (.inr i))⁆).prod⁻¹ *
        (List.ofFn fun i => ⁅(z (e (.inl i))).1 * b (e (.inl i)),
          (z (e (.inr i))).1 * b (e (.inr i))⁆).prod ∈
      (⊤ : Subgroup (FundamentalGroup S.carrier S.basepoint)).lowerCentralSeries (k + 2)) :
    ∃ M : HomologyCylinder S, ∀ x, (QuotientGroup.mk (M.piMinus (b x)) :
        _ ⧸ (⊤ : Subgroup
          (FundamentalGroup M.carrier (M.plus S.basepoint))).lowerCentralSeries (k + 1)) =
      QuotientGroup.mk (M.piPlus ((z x).1 * b x)) := by
  have hm : 1 ≤ 2 * g := by omega
  obtain ⟨E, hE⟩ := exists_mulEquiv_slice hm
  obtain ⟨jp, jm, he, p, J, hjp, hjm, hcover, hinter, hIp, hIm, hsurj, hgen⟩ :=
    exists_boundaryData hg S hm E
  let α := FundamentalGroup.fundamentalGroupMulEquivOfPath p
  let I : FundamentalGroup ↥(frontier (solid (2 * g))) (jp S.basepoint) →*
      FreeGroup (Fin (2 * g)) :=
    (E.toMonoidHom.comp (FundamentalGroup.map (projSlice (2 * g)) _)).comp α.toMonoidHom
  let χ : FundamentalGroup ↥(frontier (solid (2 * g))) (jp S.basepoint) →*
      Multiplicative (Fin (2 * g) → ℤ) := (windingHom hm).comp α.toMonoidHom
  refine exists_realisation_of_exteriors b e γ hγ hγw jp jm hjp hjm hcover hinter he I J hIp hIm χ
    (fun d => ?_) hgen hk (fun l hl => ?_) z hz
  · obtain ⟨c, hc1, hc2⟩ := hsurj d
    refine ⟨c, ?_, hc2⟩
    rw [show I c = 1 from hc1]
    exact one_mem _
  obtain ⟨r, w, Θ, ψ, hopen, hΘ, hrange, hval, hsur, z', hlab⟩ :=
    exists_monoidHom_frontier hm E hE l hl
  obtain ⟨hH, hgenH⟩ := hhom _ r w z' hm hlab hopen
  have := isPathConnected_iff_pathConnectedSpace.1
    (isPathConnected_carrier (m := 2 * g) (r := r) (le_add_right hm) w)
  let q := p.map Θ.continuous
  refine ⟨↥(PlatExterior.carrier (2 * g) r w), inferInstance, this, Θ,
    ψ.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath q).toMonoidHom,
    isTopologicalManifold_carrier w, isCompact_iff_compactSpace.1 (isCompact_carrier w), hΘ,
    hrange, hH, fun c => ?_, ?_⟩
  · show ψ (FundamentalGroup.fundamentalGroupMulEquivOfPath q
      (FundamentalGroup.map Θ (jp S.basepoint) c)) = _
    rw [← FundamentalGroup.map_fundamentalGroupMulEquivOfPath]
    exact hval _
  · obtain ⟨f, hf⟩ := hgenH (Θ (jp S.basepoint))
    exact injective_abelianization_map (by omega) _
      (hsur.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath q).surjective) f hf

/-- The homology of the exteriors of plats makes the Johnson homomorphisms onto `D_k(H)`. -/
theorem exists_isLieClassEquiv_onto_of_plat_homology (hg : 1 ≤ g)
    (hhom : ∀ (m r : ℕ) (w : List (Fin (m + 2 * r - 1) × Bool))
      (z : ℕ → Multiplicative (ℕ →₀ ℤ)), 1 ≤ m → IsPlatLabelling m r (wordPerm w) z →
      (∀ p < m + 2 * r, IsOnOpen m (wordPerm w) p) →
      (∀ n, 2 ≤ n →
        Subsingleton ((singularChainsOver ℤ ↥(PlatExterior.carrier m r w)).homology n)) ∧
      ∀ x₀ : ↥(PlatExterior.carrier m r w), ∃ f : (Fin m → ℤ) →+
        Additive (Abelianization (FundamentalGroup ↥(PlatExterior.carrier m r w) x₀)),
        Function.Surjective f) (S : Surface.OneBoundary g) :
    ∃ ω : LinearMap.BilinForm ℤ ((singularHomologyB ℤ 1).obj (TopCat.of S.carrier)),
      S.IsIntersectionForm ω ∧
      ∀ b : FreeGroupBasis (Fin (2 * g)) (FundamentalGroup S.carrier S.basepoint), ∀ k, 1 ≤ k →
        ∃ Φ : Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k) ≃+
            FreeLieAlgebra.gradedPart ℤ (Fin (2 * g)) (k + 1),
          b.IsLieClassEquiv k Φ ∧
          (∀ M : HomologyCylinder S, M.InJohnsonTerm (k + 1) → ∃ τ t,
            S.IsJohnsonPair M.piPlus M.piMinus k τ ∧ S.IsJohnsonPairTensor b ω Φ τ t ∧
            t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1) ∧
            (∀ τ', S.IsJohnsonPair M.piPlus M.piMinus k τ' → τ' = τ) ∧
            ∀ t', S.IsJohnsonPairTensor b ω Φ τ t' → t' = t) ∧
          ∀ t ∈ FreeLieAlgebra.bracketKernelB ℤ (Fin (2 * g)) (k + 1),
            ∃ (M : HomologyCylinder S)
              (τ : (singularHomologyB ℤ 1).obj (TopCat.of S.carrier) →+
                Additive (Group.lowerCentralPiece (FundamentalGroup S.carrier S.basepoint) k)),
              M.InJohnsonTerm (k + 1) ∧ S.IsJohnsonPair M.piPlus M.piMinus k τ ∧
              S.IsJohnsonPairTensor b ω Φ τ t := by
  obtain ⟨ω, b₀, σ, ε, γ, hω, hb₀, hγ, hγw⟩ := S.exists_isSymplecticBasis
  exact ⟨ω, hω, fun b k hk => exists_isLieClassEquiv_onto_bracketKernelB
    S.subsingleton_homology_two hω hb₀ γ hγ hγw hk
    (exists_realisation_of_plat_homology hg hhom b₀ σ γ hγ hγw hk) b⟩

end HomologyCylinder

end
