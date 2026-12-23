/-
Rationality of the Kontsevich integral: from a family of isotopic links with a limit.
-/
import Canon.Lemmas.Kontsevich.Rationality.Assembly
import Canon.Lemmas.Kontsevich.HumpUnique
import Canon.Lemmas.Kontsevich.Link.Picture
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Rationality of the Kontsevich integral: the chain

The proof of rationality compares a link with a family of Morse links `L' ε`, `0 < ε < ε₀`, all
isotopic to it, whose Kontsevich integrals have a limit `c` as `ε` tends to zero. The space of
unframed chord diagrams carries no topology, so the limit is taken degree by degree and tested
against linear functionals.

* `Kontsevich.integral_eq_of_tendsto`: if the members of the family are pairwise isotopic, have
  the same numbers of critical points on each component, and the final integral is invariant
  under isotopies of Morse links, then the Kontsevich integral of every member is the limit `c`:
  the integral is constant along the family.
* `Kontsevich.exists_isotopicB_integral_eq_of_tendsto`: hence a link with such a family is
  isotopic to a Morse link whose Kontsevich integral is `c`.
* `Kontsevich.integral_hump_eq_of_tendsto`, `Kontsevich.isRational_integral_hump_of_tendsto`:
  for such a family of unknots with four critical points, the integral of the hump is the limit;
  it is rational if the limit is. Only the invariance for knots is used.
* `Kontsevich.isRational_of_tendsto`: if the final integral is invariant under isotopies of Morse
  links, the unknot has such a family with four critical points and rational limit, and every
  Morse link with at least one component has such a family with rational limit, then the
  Kontsevich integral, the final integral, the normalised integral and the final framed integrals
  of every Morse link are rational.

The hypotheses on the families are stated through an arbitrary function `T ε m` that the part of
degree `m` of the integral of the member at `ε` equals; in the application `T ε m` is the term of
degree `m` of a picture of a plat, and `c` is the closure of the braid representation of an
associator.
-/

open scoped Manifold Topology

noncomputable section

namespace Kontsevich

open ChordDiagram Filter Set

variable {k : ℕ}

/-- Two links whose quotients by the powers of the integral of the hump agree and whose
components have the same numbers of critical points have the same Kontsevich integral: the
connected sum with a power of the integral of the hump is injective. -/
theorem integral_eq_of_ofMorse_eq {L₁ L₂ : Link3 k}
    (h : finalIntegral.ofMorse L₁ = finalIntegral.ofMorse L₂)
    (hc : ∀ i, numCritical L₁ i = numCritical L₂ i) : integral L₁ = integral L₂ := by
  rw [integral_eq_foldr_ofMorse L₁, integral_eq_foldr_ofMorse L₂, h]
  simp only [finalIntegral.numMaxima, hc]

/-- **The integral is constant along a family with a limit.** Let `L' ε`, `0 < ε < ε₀`, be Morse
links that are pairwise isotopic and have the same numbers of critical points on each component,
and suppose that the final Kontsevich integral takes the same value on isotopic Morse links. If
the part of each degree of the Kontsevich integral of `L' ε` tends to that of `c` as `ε` tends to
zero, tested against every linear functional, then the Kontsevich integral of every `L' ε` is
`c`. -/
theorem integral_eq_of_tendsto {ε₀ : ℝ} (hε₀ : 0 < ε₀) (L' : ℝ → Link3 k) (c : Completed ℂ k)
    (hMorse : ∀ ε ∈ Ioo 0 ε₀, (L' ε).IsMorse)
    (hiso : ∀ ε ∈ Ioo 0 ε₀, ∀ ε' ∈ Ioo 0 ε₀, (L' ε).IsotopicB (L' ε'))
    (hcrit : ∀ ε ∈ Ioo 0 ε₀, ∀ ε' ∈ Ioo 0 ε₀, ∀ i, numCritical (L' ε) i = numCritical (L' ε') i)
    (hlim : ∀ (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ),
      Tendsto (fun ε => ℓ (integral.term (L' ε) m)) (𝓝[>] 0) (𝓝 (ℓ (c m))))
    (hinv : ∀ L₁ L₂ : Link3 k, L₁.IsMorse → L₂.IsMorse → L₁.IsotopicB L₂ →
      finalIntegral L₁ = finalIntegral L₂) :
    ∀ ε ∈ Ioo 0 ε₀, integral (L' ε) = c := by
  intro ε hε
  have hconst : ∀ ε' ∈ Ioo 0 ε₀, integral (L' ε') = integral (L' ε) := by
    intro ε' hε'
    have h := hinv _ _ (hMorse ε' hε') (hMorse ε hε) (hiso ε' hε' ε hε)
    rw [finalIntegral_of_isMorse (hMorse ε' hε'), finalIntegral_of_isMorse (hMorse ε hε)] at h
    exact integral_eq_of_ofMorse_eq h (hcrit ε' hε' ε hε)
  funext m
  refine Subtype.ext ?_
  show integral.term (L' ε) m = (c m : ReducedSpace ℂ k)
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  rw [map_sub, sub_eq_zero]
  refine tendsto_nhds_unique (tendsto_const_nhds.congr' ?_) (hlim m ℓ)
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε' hε'
  have h := congrFun (hconst ε' hε') m
  exact congrArg (fun x : ReducedSpace.degree ℂ k m => ℓ (x : ReducedSpace ℂ k)) h.symm

/-- **A link with a family of isotopic Morse links with a limit.** Suppose that the final
Kontsevich integral takes the same value on isotopic Morse links with `k` components. Let `L` be
a link such that for every `ε` between `0` and `ε₀` there is a Morse link isotopic to `L`, with
`N i` critical points on its `i`-th component, whose Kontsevich integral has the part `T ε m` in
each degree `m`. If `T ε m` tends to the part of degree `m` of `c` as `ε` tends to zero, tested
against every linear functional, then `L` is isotopic to a Morse link with `N i` critical points
on its `i`-th component whose Kontsevich integral is `c`. -/
theorem exists_isotopicB_integral_eq_of_tendsto
    (hinv : ∀ L₁ L₂ : Link3 k, L₁.IsMorse → L₂.IsMorse → L₁.IsotopicB L₂ →
      finalIntegral L₁ = finalIntegral L₂)
    {L : Link3 k} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (T : ℝ → ℕ → ReducedSpace ℂ k) (N : Fin k → ℕ)
    (c : Completed ℂ k)
    (hex : ∀ ε ∈ Ioo 0 ε₀, ∃ L' : Link3 k, L.IsotopicB L' ∧ L'.IsMorse ∧
      (∀ i, numCritical L' i = N i) ∧ ∀ m, integral.term L' m = T ε m)
    (hlim : ∀ (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ),
      Tendsto (fun ε => ℓ (T ε m)) (𝓝[>] 0) (𝓝 (ℓ (c m)))) :
    ∃ L' : Link3 k, L.IsotopicB L' ∧ L'.IsMorse ∧ (∀ i, numCritical L' i = N i) ∧
      integral L' = c := by
  have : Nonempty (Link3 k) := ⟨L⟩
  have hmid : ε₀ / 2 ∈ Ioo 0 ε₀ := ⟨by positivity, by linarith⟩
  choose! F hF using hex
  refine ⟨F (ε₀ / 2), (hF _ hmid).1, (hF _ hmid).2.1, (hF _ hmid).2.2.1, ?_⟩
  refine integral_eq_of_tendsto hε₀ F c (fun ε hε => (hF ε hε).2.1)
    (fun ε hε ε' hε' => (hF ε hε).1.symm.trans (hF ε' hε').1)
    (fun ε hε ε' hε' i => ((hF ε hε).2.2.1 i).trans ((hF ε' hε').2.2.1 i).symm)
    (fun m ℓ => ?_) hinv _ hmid
  refine (hlim m ℓ).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT hε₀] with ε hε
  rw [(hF ε hε).2.2.2 m]

/-- **The integral of the hump is the limit** of the Kontsevich integrals of a family of Morse
knots with four critical points that are isotopic to the unknot. Only the invariance of the final
integral of knots is used. -/
theorem integral_hump_eq_of_tendsto {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (T : ℝ → ℕ → ReducedSpace ℂ 1) (c : Completed ℂ 1)
    (hex : ∀ ε ∈ Ioo 0 ε₀, ∃ U : Link3 1, Knot.unknot.IsotopicB U ∧ U.IsMorse ∧
      numCritical U 0 = 4 ∧ ∀ m, integral.term U m = T ε m)
    (hlim : ∀ (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ),
      Tendsto (fun ε => ℓ (T ε m)) (𝓝[>] 0) (𝓝 (ℓ (c m)))) :
    integral hump = c := by
  obtain ⟨U, hiso, hUm, hUc, hU⟩ := exists_isotopicB_integral_eq_of_tendsto
    (fun _ _ h₁ h₂ h => Invariance.finalIntegral_eq_of_isotopic h₁ h₂ h) hε₀ T (fun _ => 4) c
    (fun ε hε => by
      obtain ⟨U, h1, h2, h3, h4⟩ := hex ε hε
      exact ⟨U, h1, h2, fun i => by rwa [Subsingleton.elim i 0], h4⟩) hlim
  rw [← hU]
  exact (integral_eq_integral_hump hUm (hiso.symm.trans Invariance.unknot_isotopic_hump)
    (hUc 0)).symm

/-- **The integral of the hump is rational**, given a family of Morse knots with four critical
points, isotopic to the unknot, whose Kontsevich integrals tend degree by degree to a rational
series. Only the invariance of the final integral of knots is used. -/
theorem isRational_integral_hump_of_tendsto {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (T : ℝ → ℕ → ReducedSpace ℂ 1) (c : Completed ℂ 1) (hc : c.IsRational)
    (hex : ∀ ε ∈ Ioo 0 ε₀, ∃ U : Link3 1, Knot.unknot.IsotopicB U ∧ U.IsMorse ∧
      numCritical U 0 = 4 ∧ ∀ m, integral.term U m = T ε m)
    (hlim : ∀ (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ),
      Tendsto (fun ε => ℓ (T ε m)) (𝓝[>] 0) (𝓝 (ℓ (c m)))) :
    (integral hump).IsRational := by
  rw [integral_hump_eq_of_tendsto hε₀ T c hex hlim]
  exact hc

/-- **Rationality from families with rational limits.** Suppose that the final Kontsevich
integral takes the same value on isotopic Morse links; that there is a family of Morse knots with
four critical points, isotopic to the unknot, whose Kontsevich integrals tend degree by degree to
a rational series; and that every Morse link with at least one component has a family of Morse
links isotopic to it, with numbers of critical points that do not depend on the member, whose
Kontsevich integrals tend degree by degree to a rational series. Then for every Morse link the
Kontsevich integral, the final integral, the normalised integral and, for every framing, the
final framed integral are rational. The integral of the link without components is the diagram
without chords. -/
theorem isRational_of_tendsto
    (hinv : ∀ (k : ℕ) (L₁ L₂ : Link3 k), L₁.IsMorse → L₂.IsMorse → L₁.IsotopicB L₂ →
      finalIntegral L₁ = finalIntegral L₂)
    (hunknot : ∃ (ε₀ : ℝ) (T : ℝ → ℕ → ReducedSpace ℂ 1) (c : Completed ℂ 1), 0 < ε₀ ∧
      c.IsRational ∧
      (∀ ε ∈ Ioo 0 ε₀, ∃ U : Link3 1, Knot.unknot.IsotopicB U ∧ U.IsMorse ∧
        numCritical U 0 = 4 ∧ ∀ m, integral.term U m = T ε m) ∧
      ∀ (m : ℕ) (ℓ : ReducedSpace ℂ 1 →ₗ[ℂ] ℂ),
        Tendsto (fun ε => ℓ (T ε m)) (𝓝[>] 0) (𝓝 (ℓ (c m))))
    (hplat : ∀ (k : ℕ), 0 < k → ∀ L : Link3 k, L.IsMorse →
      ∃ (ε₀ : ℝ) (T : ℝ → ℕ → ReducedSpace ℂ k) (N : Fin k → ℕ) (c : Completed ℂ k), 0 < ε₀ ∧
        c.IsRational ∧
        (∀ ε ∈ Ioo 0 ε₀, ∃ L' : Link3 k, L.IsotopicB L' ∧ L'.IsMorse ∧
          (∀ i, numCritical L' i = N i) ∧ ∀ m, integral.term L' m = T ε m) ∧
        ∀ (m : ℕ) (ℓ : ReducedSpace ℂ k →ₗ[ℂ] ℂ),
          Tendsto (fun ε => ℓ (T ε m)) (𝓝[>] 0) (𝓝 (ℓ (c m))))
    (L : Link3 k) (hL : L.IsMorse) :
    (integral L).IsRational ∧ (finalIntegral L).IsRational ∧ (normalizedIntegral L).IsRational ∧
      ∀ w : Fin k → ℤ, (finalFramedIntegral L w).IsRational := by
  obtain ⟨ε₀, T, c, hε₀, hc, hex, hlim⟩ := hunknot
  have hH : (integral hump).IsRational := isRational_integral_hump_of_tendsto hε₀ T c hc hex hlim
  refine isRational_of_forall_isRational_ofMorse (fun k L hL => ?_) L hL
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact isRational_ofMorse hH (isRational_integral_link_zero L)
  obtain ⟨ε₁, T₁, N, c₁, hε₁, hc₁, hex₁, hlim₁⟩ := hplat k hk L hL
  obtain ⟨L', hiso, hL', -, hint⟩ :=
    exists_isotopicB_integral_eq_of_tendsto (hinv k) hε₁ T₁ N c₁ hex₁ hlim₁
  have he := hinv k L L' hL hL' hiso
  rw [finalIntegral_of_isMorse hL, finalIntegral_of_isMorse hL'] at he
  exact isRational_ofMorse_of_eq hH he (by rw [hint]; exact hc₁)

end Kontsevich

end
