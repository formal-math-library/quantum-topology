import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Bridge
import Canon.Lemmas.FurtherTheorems.PointedHopf.Presentation

/-!
# Finite dimension

* `FurtherTheorems.PointedHopf.IsPresentation.finiteDimensional`: an algebra given by generators and
  relations that make powers of root vectors combinations of group elements is finite-dimensional,
  when the components of the linking have bases of ordered monomials in the root vectors.
-/

noncomputable section

universe u

open FreeAlgebra GarsideBaxter.FiniteGeneration.Pointed

namespace FurtherTheorems.PointedHopf

/-- An algebra given by generators and relations that make the powers `v r ^ N r` combinations of
elements of a finite group is finite-dimensional, when the ordered monomials in the `v r` give bases
of the components of the linking. -/
theorem IsPresentation.finiteDimensional {k : Type u} [Field k] {ι : Type} [Fintype ι]
    [DecidableEq ι] {Γ : Type*} [CommGroup Γ] [Finite Γ] {D : Datum k Γ ι} {S : Linking D} {n : ℕ}
    {m : ℕ} (P : S.ComponentBases (Fin m)) {v : Fin m → FreeAlgebra k ι} {N : Fin m → ℕ}
    (hN : ∀ r, 0 < N r) (hmono : ∀ α, P.mono α = (List.ofFn fun r => v r ^ α r).prod)
    {u : Fin m → Γ →₀ k} {H : Type u} [Ring H] [Algebra k H] {K : Γ →* H} {x : ι → H}
    (hH : IsPresentation S n (fun r => v r ^ N r) u K x) : FiniteDimensional k H := by
  have hz : ∀ r, lift k x (v r) ^ N r ∈ Submodule.span k (Set.range K) := fun r => by
    rw [← map_pow, hH.lift_eq r]
    exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  refine Module.finite_def.2 (Submodule.fg_def.2 ⟨_, Set.finite_range
    fun p : ((r : Fin m) → Fin (N r)) × Γ => lift k x (P.word n fun r => p.1 r) * K p.2,
    eq_top_iff.2 fun y _ => ?_⟩)
  obtain ⟨a, rfl⟩ := hH.surjective y
  exact P.toHom_mem_span_restricted hH.isRealisation hN hmono hz a

end FurtherTheorems.PointedHopf

end
