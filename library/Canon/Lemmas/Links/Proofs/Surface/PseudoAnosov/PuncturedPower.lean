import Canon.Bridge.Proofs.Surface.HomeoComparison
import Canon.Lemmas.Checks.Surface.Proofs.NielsenThurston
import Canon.Lemmas.Links.Proofs.Surface.PseudoAnosov.Reduction

/-!
# Reducible powers on a punctured surface

A mapping class of a punctured surface with a reducible positive power is not pseudo-Anosov. By
the trichotomy it is reducible or periodic. In the first case an isotopy with compact support
reduces it.

## Main result

* `Published.Links.PseudoAnosov.exists_reduction_or_isPeriodic`
-/

noncomputable section

open Set Function Topology TopologicalSpace Surface
open scoped Manifold ContDiff

namespace Published.Links.PseudoAnosov

variable {N : Type} [TopologicalSpace N] [T2Space N] [CompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N] [IsManifold (𝓡 2) ∞ N] {U : Opens N}

omit [CompactSpace N] in
/-- A power of a reducible class of diffeomorphisms is reducible as a class of homeomorphisms. -/
theorem exists_isReducibleClass_pow {oU : Manifold.Orientation (𝓡 2) U} {φ : Mod oU (∅ : Set U)}
    (h : Mod.IsReducible φ) : ∃ m, 0 < m ∧ IsReducibleClass (toHomeoMod oU φ ^ m) := by
  obtain ⟨f, rfl, C, hC, hfC⟩ := h
  obtain ⟨m, hm, c, hc, hnc, hnp, hmc⟩ :=
    QuantumRep.exists_iterate_image_eq_of_isEssentialCurveSystem hC (f : U ≃ₜ U) hfC
  let e : ↥((𝓡 2).interior U \ (∅ : Set U)) ≃ₜ U :=
    (Homeomorph.setCongr (by rw [ModelWithCorners.interior_eq_univ, sdiff_empty])).trans
      (Homeomorph.Set.univ U)
  have he : e '' c = Subtype.val '' c := rfl
  have hess : IsEssentialCurve (e '' c) :=
    ⟨(isSimpleClosedCurve_image_homeomorph e c).2 hc, fun hb => hnc
      ((CurveSystem.isContractibleCurve_image_homeomorph_iff e c).1 hb.isContractibleCurve),
      fun hp => hnp ((EssentialCurve.isPeripheralLoop_image_homeomorph_iff e c).1 hp)⟩
  refine ⟨m, hm, ⟨f, diffeoGroup_le_homeoGroup ∅ f.2⟩ ^ m, rfl, {e '' c},
    ⟨singleton_nonempty _, finite_singleton _, by simpa using hess, pairwise_singleton _ _⟩, ?_⟩
  have hpow (k : ℕ) : (((f : U ≃ₜ U) ^ k : U ≃ₜ U) : U → U) = (⇑(f : U ≃ₜ U))^[k] := by
    induction k with
    | zero => rfl
    | succ k ih => rw [pow_succ, Function.iterate_succ, ← ih]; rfl
  have : (((f : U ≃ₜ U) ^ m : U ≃ₜ U) : U → U) '' (e '' c) = e '' c := by rw [hpow, he, hmc]
  rw [sUnion_singleton]
  exact (congrArg (IsotopicB · _) this).mpr (IsotopicB.refl _)

/-- **Reducible powers on a punctured surface.** A diffeomorphism of a punctured surface with a
reducible positive power is periodic up to isotopy, or an isotopy with compact support carries it to
one that maps a system of essential curves onto itself. -/
theorem exists_reduction_or_isPeriodic {g n : ℕ}
    (hU : IsPuncturedSurface (Subtype.val : U → N) g n) (hgn : 2 < 2 * g + n ∨ 1 ≤ g ∧ n = 0)
    {oU : Manifold.Orientation (𝓡 2) U} (ψ : diffeoGroup oU (∅ : Set U)) {m : ℕ} (hm : 0 < m)
    (h : Mod.IsReducible (QuotientGroup.mk ψ ^ m : Mod oU (∅ : Set U))) :
    (∃ (C : Set U) (k : U → U), IsEssentialCurveSystem (𝓡 2) (∅ : Set U) C ∧
      Canon.IsIsotopicToIdIn (𝓡 2) univ k ∧ k '' ((ψ : U ≃ₜ U) '' C) = C) ∨
      Mod.IsPeriodic (QuotientGroup.mk ψ : Mod oU (∅ : Set U)) := by
  rcases isPeriodicClass_or_isReducibleClass_or_isPseudoAnosovClass_proved oU _ g n hU
    (toHomeoMod oU (QuotientGroup.mk ψ)) with h' | h' | h'
  · right
    obtain hgn | ⟨hg, rfl⟩ := hgn
    · exact hU.isPeriodic_of_isPeriodicClass hgn ψ h'
    · obtain ⟨f, hf, k, hk, hfk⟩ := h'
      let Sg : ClosedOriented U g := ⟨oU, hU.isOfType⟩
      refine Mod.isPeriodic_of_isOfFinOrder (isOfFinOrder_iff_pow_eq_one.2
        ⟨k, hk, (Sg.bijective_toHomeoMod hg).1 ?_⟩)
      rw [map_pow, map_one]
      show toHomeoMod oU (QuotientGroup.mk ψ) ^ k = 1
      rw [← hf, ← QuotientGroup.mk_pow, hfk, QuotientGroup.mk_one]
  · exact .inl (exists_isIsotopicToIdIn_image_eq oU ψ h')
  · exfalso
    obtain ⟨k, hk, hred⟩ := exists_isReducibleClass_pow h
    rw [map_pow, ← pow_mul] at hred
    refine not_isReducibleClass_of_isPseudoAnosovClass_proved oU _ g n hU _ ?_ hred
    obtain ⟨hS, φ, hφ, hS', c, F, hc, hst⟩ := h'
    exact ⟨hS, φ ^ (m * k), by rw [QuotientGroup.mk_pow, hφ], hS', c ^ (m * k), F,
      one_lt_pow₀ hc (Nat.mul_pos hm hk).ne', hst.pow (Nat.mul_pos hm hk)⟩

end Published.Links.PseudoAnosov
