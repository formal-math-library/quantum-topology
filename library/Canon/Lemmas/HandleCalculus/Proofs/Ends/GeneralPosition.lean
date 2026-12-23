/-
General position of standard pseudo-gradients.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Flow
import Canon.Lemmas.HandleCalculus.Proofs.Morse.GeneralPosition.Basic

/-!
# General position on a manifold with standard ends

The changes which bring a standard pseudo-gradient into general position have compact support, so
the changed field is standard and has a flow.  Likewise for a family which is, near each
parameter, standard off one compact set.

## Main results

* `HandleCalculus.Ends.exists_familyFlow`: flows of a family, smooth in all variables;
* `HandleCalculus.Ends.IsMorse.exists_add_forall_not_connected`: the field added to a family;
* `HandleCalculus.Ends.IsGradient.exists_generic`: general position of one field.
-/

noncomputable section

open Set Filter Function Module Canon
open scoped Manifold ContDiff Topology

namespace HandleCalculus

open GeneralPosition

namespace Ends

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] [T2Space M] [SigmaCompactSpace M] {E : Ends n M} {f : M → ℝ}
  {X : M → EuclideanSpace ℝ (Fin n)} {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {V : P → M → EuclideanSpace ℝ (Fin n)}

/-- A smooth family which, near each parameter, is standard off one compact set has flows, smooth
in parameter, time and point together. -/
theorem exists_familyFlow (hV : IsSmoothFieldFamily V)
    (hVs : ∀ u₀, ∃ K, IsCompact K ∧ ∀ᶠ u in 𝓝 u₀, ∀ x ∉ K, V u x = E.field x) :
    ∃ Φ : P → ℝ → M → M,
      ContMDiff (𝓘(ℝ, P).prod (𝓘(ℝ, ℝ).prod (𝓡 n))) (𝓡 n) ∞
        (fun q : P × ℝ × M => Φ q.1 q.2.1 q.2.2) ∧ ∀ u, IsFlowOf (Φ u) (V u) := by
  choose Φ hΦ using fun u => IsStdField.exists_isFlowOf (E := E) (show E.IsStdField (V u) by
    obtain ⟨K, hK, hKV⟩ := hVs u
    exact mem_of_superset hK.compl_mem_cocompact hKV.self_of_nhds) (hV.contMDiff_field u)
  exact ⟨Φ, contMDiff_familyFlow hV hVs hΦ, hΦ⟩

omit [T2Space M] [SigmaCompactSpace M] in
/-- Adding a field with compact support keeps a field standard. -/
theorem IsStdField.add (hX : E.IsStdField X) {R : M → EuclideanSpace ℝ (Fin n)} {K : Set M}
    (hK : IsCompact K) (hR : ∀ x ∉ K, R x = 0) : E.IsStdField fun x => X x + R x := by
  filter_upwards [hX, hK.compl_mem_cocompact] with x h₁ h₂
  rw [h₁, hR x h₂, add_zero]

omit [T2Space M] [SigmaCompactSpace M] in
/-- The critical points of a tame Morse function lie inside a compact set. -/
theorem IsMorse.exists_compact_mem_interior (hf : E.IsMorse f) :
    ∃ K, IsCompact K ∧ ∀ p, IsCriticalPoint (𝓡 n) f p → p ∈ interior K := by
  have := Manifold.locallyCompact_of_finiteDimensional (I := 𝓡 n) (M := M)
  obtain ⟨K, hK, hKi⟩ := exists_compact_superset hf.finite_setOf_isCriticalPoint.isCompact
  exact ⟨K, hK, fun p hp => hKi hp⟩

/-- One field of compact support in the charts, added to all members of a family after which no
orbit of a member joins critical points whose indices leave too little room for it, the charts
lying in a compact set. -/
theorem IsMorse.exists_add_forall_not_connected (hf : E.IsMorse f)
    {κ : Type*} [Finite κ] {G : κ → M → ℝ} (hG : ∀ l, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (G l))
    {i : {p // IsCriticalPoint (𝓡 n) f p} → ℕ}
    {e : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    {U₀ : Set P} (hV : IsSmoothFieldFamily V)
    (hVs : ∀ u₀, ∃ K, IsCompact K ∧ ∀ᶠ u in 𝓝 u₀, ∀ x ∉ K, V u x = E.field x)
    (hne : U₀.Nonempty) (hpg : ∀ u ∈ U₀, IsPseudoGradient f (V u))
    (hc : ∀ u ∈ U₀, ∀ q, IsLinearChart (V u) q.1 (i q) (e q))
    (hdis : ∀ q q', q ≠ q' → Disjoint (e q).source (e q').source)
    {K₀ : Set M} (hK₀ : IsCompact K₀) (he : ∀ q, (e q).source ⊆ K₀) :
    ∃ (R : M → EuclideanSpace ℝ (Fin n))
      (e' : {p // IsCriticalPoint (𝓡 n) f p} → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))),
      ContMDiff (𝓡 n) (𝓡 n).tangent ∞ (fun x => (⟨x, R x⟩ : TangentBundle (𝓡 n) M)) ∧
      (∀ x, (∀ q, x ∉ (e q).source) → R x = 0) ∧ (∀ q, (e' q).source ⊆ (e q).source) ∧
      (∀ q : {p // IsCriticalPoint (𝓡 n) f p}, ∀ᶠ x in 𝓝 q.1, R x = 0) ∧
      (∀ u ∈ U₀, IsPseudoGradient f fun x => V u x + R x) ∧
      (∀ l, ∀ u ∈ U₀, IsPseudoGradient (G l) (V u) →
        IsPseudoGradient (G l) fun x => V u x + R x) ∧
      (∀ u ∈ U₀, ∀ q, IsLinearChart (fun x => V u x + R x) q.1 (i q) (e' q)) ∧
      ∀ u ∈ U₀, ∀ φ : ℝ → M → M, IsFlowOf φ (fun x => V u x + R x) →
        ∀ x (a b : {p // IsCriticalPoint (𝓡 n) f p}),
          finrank ℝ P + (n - i a) ≤ n - i b → Tendsto (fun t => φ t x) atBot (𝓝 a.1) →
          Tendsto (fun t => φ t x) atTop (𝓝 b.1) → x = b.1 := by
  refine exists_add_forall_not_connected_of_flows hf.isMorse hf.finite_setOf_isCriticalPoint hG hV
    hne hpg hc hdis fun R hR hR0 => ?_
  obtain ⟨Φ, hs, hΦ⟩ := exists_familyFlow (E := E) (hV.add_const hR) fun u₀ => by
    obtain ⟨K, hK, hKV⟩ := hVs u₀
    refine ⟨K ∪ K₀, hK.union hK₀, hKV.mono fun u hu x hx => ?_⟩
    rw [hu x fun h => hx (.inl h), hR0 x fun q h => hx (.inr (he q h)), add_zero]
  exact ⟨Φ, hs, fun u _ => hΦ u⟩

/-- **General position with the field kept near the zeros and near the ends.**  A standard
pseudo-gradient with linear zeros is changed, away from its zeros and from a closed set, to a
standard one none of whose orbits goes from a zero to another one of equal or smaller index. -/
theorem IsGradient.exists_generic (hX : E.IsGradient f X) (hf : E.IsMorse f)
    (hlin : ∀ p, IsCriticalPoint (𝓡 n) f p → ∃ k, IsLinearZero X p k)
    {L : Set M} (hLc : IsClosed L) (hL : ∀ p, IsCriticalPoint (𝓡 n) f p → p ∉ L) :
    ∃ X' : M → EuclideanSpace ℝ (Fin n), E.IsGradient f X' ∧ EqOn X' X L ∧
      (∀ p, IsCriticalPoint (𝓡 n) f p → ∀ᶠ x in 𝓝 p, X' x = X x) ∧
      (∀ p, X' p = 0 → ∃ k, IsLinearZero X' p k) ∧
      ∀ φ : ℝ → M → M, IsFlowOf φ X' → ∀ x p q i j, IsLinearZero X' p i → IsLinearZero X' q j →
        j ≤ i → Tendsto (fun t => φ t x) atBot (𝓝 p) → Tendsto (fun t => φ t x) atTop (𝓝 q) →
        x = q := by
  obtain ⟨K, hK, hKc⟩ := hf.exists_compact_mem_interior
  obtain ⟨X', hX', heq, hnear, hlin', hno⟩ :=
    exists_isPseudoGradient_generic_of_flows hf.isMorse hf.finite_setOf_isCriticalPoint hX.pseudo
      hlin (L := L ∪ (interior K)ᶜ) (hLc.union isOpen_interior.isClosed_compl)
      (fun p hp h => h.elim (hL p hp) fun h => h (hKc p hp))
      fun R hR hR0 => (hX.std.add hK fun x hx =>
        hR0 x (.inr fun h => hx (interior_subset h))).exists_isFlowOf
          (hX.pseudo.contMDiff_field.add_section hR)
  refine ⟨X', ⟨hX', ?_⟩, fun x hx => heq (.inl hx), hnear, hlin', hno⟩
  filter_upwards [hX.std, hK.compl_mem_cocompact] with x h₁ h₂
  rw [heq (.inr fun h => h₂ (interior_subset h)), h₁]

end Ends

end HandleCalculus

end
