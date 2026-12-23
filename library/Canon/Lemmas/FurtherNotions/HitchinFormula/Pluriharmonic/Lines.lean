/-
Pluriharmonic functions on projective space off a hypersurface.
-/
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.Basic
import Canon.Lemmas.FurtherNotions.HitchinFormula.Pluriharmonic.BoundedAbove
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Pluriharmonic functions on projective space off a hypersurface

A pluriharmonic function on the complement of a hypersurface in a projective space of dimension at
least two is constant if it is bounded above near all but finitely many points of the hypersurface:
general lines through a point avoid the finitely many ones.

## Main results

* `FurtherNotions.HitchinFormula.eq_of_isPluriharmonicAt`
-/

open Filter Set Topology

noncomputable section

namespace FurtherNotions.HitchinFormula

variable {n : ℕ} {P : MvPolynomial (Fin n) ℂ} {f : (Fin n → ℂ) → ℝ} {z y : Fin n → ℂ}

/-- A polynomial that does not vanish at a point has finitely many zeros on each line through it. -/
theorem finite_zeros_on_line (hz : MvPolynomial.eval z P ≠ 0) :
    {t : ℂ | MvPolynomial.eval (z + t • y) P = 0}.Finite := by
  set q : Polynomial ℂ :=
    MvPolynomial.aeval (fun i => Polynomial.C (z i) + Polynomial.C (y i) * Polynomial.X) P
  have hq : ∀ t : ℂ, q.eval t = MvPolynomial.eval (z + t • y) P := fun t => by
    have h : (Polynomial.aeval t).comp (MvPolynomial.aeval fun i =>
        Polynomial.C (z i) + Polynomial.C (y i) * Polynomial.X) = MvPolynomial.aeval (z + t • y) :=
      MvPolynomial.algHom_ext fun i => by simp [mul_comm t]
    have h1 := DFunLike.congr_fun h P
    rwa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval, MvPolynomial.aeval_eq_eval] at h1
  have hq0 : q ≠ 0 := fun h => hz (by simpa [h] using (hq 0).symm)
  exact (q.roots.toFinset.finite_toSet).subset fun t ht => by
    simpa [hq0, Polynomial.IsRoot.def, hq t] using ht

/-- A pluriharmonic function takes the same value at two points if the line through them avoids the
points near which it is not bounded above. -/
theorem eq_of_line (hsmul : ∀ (a : ℂ) z, a ≠ 0 → f (a • z) = f z)
    (hf : ∀ z, MvPolynomial.eval z P ≠ 0 → IsPluriharmonicAt f z)
    (hb : ∀ t : ℂ, MvPolynomial.eval (z + t • y) P = 0 →
      ∃ M, ∀ᶠ w in 𝓝 (z + t • y), MvPolynomial.eval w P ≠ 0 → f w ≤ M)
    (hz : MvPolynomial.eval z P ≠ 0) (hy : MvPolynomial.eval y P ≠ 0) : f z = f y := by
  have hopen : IsOpen {x | MvPolynomial.eval x P ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval P) continuous_const
  have hfin := finite_zeros_on_line (y := y) hz
  have hl : Tendsto (fun t : ℂ => f (z + t • y)) (cocompact ℂ) (𝓝 (f y)) := by
    have h1 : Tendsto (fun t : ℂ => t⁻¹ • z + y) (cocompact ℂ) (𝓝 y) := by
      rw [← Metric.cobounded_eq_cocompact]
      simpa using ((tendsto_inv₀_cobounded (α := ℂ)).smul_const z).add_const y
    refine ((hf y hy).1.continuousAt.tendsto.comp h1).congr' ?_
    filter_upwards [(isCompact_singleton (x := (0 : ℂ))).compl_mem_cocompact] with t ht
    have ht0 : t ≠ 0 := ht
    rw [Function.comp_apply, ← hsmul t _ ht0, smul_add, smul_inv_smul₀ ht0]
  have h := eq_of_harmonicOnNhd_compl_finite hfin
    (fun t ht => harmonicAt_line (eventually_of_mem (hopen.mem_nhds ht) hf)) (fun t ht => ?_) hl
    0 (by simpa using hz)
  · simpa using h
  · obtain ⟨M, hM⟩ := hb t ht
    have hc : ContinuousAt (fun t : ℂ => z + t • y) t := by fun_prop
    refine ⟨M, ?_⟩
    filter_upwards [mem_nhdsWithin_of_mem_nhds (hc.eventually hM), mem_nhdsWithin_of_mem_nhds
      ((hfin.sdiff (t := {t})).isClosed.isOpen_compl.mem_nhds (by simp)), self_mem_nhdsWithin]
      with t' h1 h2 h3
    exact h1 fun h => h2 ⟨h, h3⟩

/-- **A pluriharmonic function on projective space off a hypersurface is constant**, if it is
bounded above near all but finitely many points of the hypersurface. -/
theorem eq_of_isPluriharmonicAt (hn : 2 < n) (hsmul : ∀ (a : ℂ) z, a ≠ 0 → f (a • z) = f z)
    (hf : ∀ z, MvPolynomial.eval z P ≠ 0 → IsPluriharmonicAt f z) {S : Set (Fin n → ℂ)}
    (hS : S.Finite) (hb : ∀ z, z ≠ 0 → MvPolynomial.eval z P = 0 →
      (∀ (a : ℂ), ∀ s ∈ S, z ≠ a • s) → ∃ M, ∀ᶠ w in 𝓝 z, MvPolynomial.eval w P ≠ 0 → f w ≤ M)
    {z z' : Fin n → ℂ} (hz : MvPolynomial.eval z P ≠ 0) (hz' : MvPolynomial.eval z' P ≠ 0) :
    f z = f z' := by
  set T : Set (Submodule ℂ (Fin n → ℂ)) :=
    (fun p : (Fin n → ℂ) × (Fin n → ℂ) => Submodule.span ℂ {p.1, p.2}) '' ({z, z'} ×ˢ insert 0 S)
  have hT : T.Finite := ((Set.toFinite {z, z'}).prod (hS.insert 0)).image _
  have hd : Dense (⋂ W ∈ T, (W : Set (Fin n → ℂ))ᶜ) := by
    refine dense_biInter_of_isOpen (fun W _ => W.closed_of_finiteDimensional.isOpen_compl)
      hT.countable ?_
    rintro _ ⟨p, -, rfl⟩
    rw [← interior_eq_empty_iff_dense_compl, ← not_nonempty_iff_eq_empty]
    intro (h : (interior (Submodule.span ℂ {p.1, p.2} : Set (Fin n → ℂ))).Nonempty)
    have h1 := finrank_span_finset_le_card (R := ℂ) {p.1, p.2}
    rw [Set.finrank, Finset.coe_pair, Submodule.eq_top_of_nonempty_interior' _ h, finrank_top,
      Module.finrank_fin_fun] at h1
    exact hn.not_ge (h1.trans Finset.card_le_two)
  obtain ⟨y, hy, hyT⟩ := hd.inter_open_nonempty _ (isOpen_ne_fun (MvPolynomial.continuous_eval P)
    continuous_const) ⟨z, hz⟩
  have key : ∀ x ∈ ({z, z'} : Set (Fin n → ℂ)), MvPolynomial.eval x P ≠ 0 → f x = f y := by
    intro x hx hxP
    refine eq_of_line hsmul hf (fun t ht => ?_) hxP hy
    have hyx : ∀ s ∈ insert 0 S, y ∉ Submodule.span ℂ {x, s} := fun s hs =>
      mem_iInter₂.1 hyT _ ⟨(x, s), ⟨hx, hs⟩, rfl⟩
    have ht0 : t ≠ 0 := by
      rintro rfl
      exact hxP (by simpa using ht)
    have hne : ∀ (a : ℂ), ∀ s ∈ insert 0 S, x + t • y ≠ a • s := fun a s hs h =>
      hyx s hs (Submodule.mem_span_pair.2 ⟨-t⁻¹, t⁻¹ * a, by
        rw [mul_smul, ← h, smul_add, inv_smul_smul₀ ht0, neg_smul, neg_add_cancel_left]⟩)
    exact hb _ (by simpa using hne 0 0 (mem_insert 0 S)) ht
      fun a s hs => hne a s (mem_insert_of_mem 0 hs)
  rw [key z (by simp) hz, key z' (by simp) hz']

end FurtherNotions.HitchinFormula
