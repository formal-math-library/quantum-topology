/-
The fixed stable maps with boundary on the brane of a torus knot.
-/
import Canon.Lemmas.GromovWitten.FixedMaps.DegreeZero
import Canon.Lemmas.GromovWitten.FixedMaps.DiscsUnique
import Canon.Lemmas.GromovWitten.FixedMaps.FixedSpace

/-!
# The fixed maps with boundary

The stable maps with boundary that the circle fixes are the closed ones, with discs joined to them
at marked points over `0`, and one or two discs without a closed part.

## Main definitions

* `GromovWitten.FixedMaps.joinFixed`: the fixed maps with discs.
* `GromovWitten.FixedMaps.BorderedMap.card`: the number of automorphisms of a class.

## Main results

* `GromovWitten.FixedMaps.joinFixed_injective`
* `GromovWitten.FixedMaps.joinFixed_surjective`
* `GromovWitten.FixedMaps.fixedLocus_eq_discs`
* `GromovWitten.FixedMaps.card_joinFixed`
-/

open BorderedRiemannSurface Canon.Models Filter FloerTheory.BorderedNice Set
open SkeinsOnBranes StableMappingClass.Moduli Topology
open scoped ContDiff Manifold

attribute [local instance] RiemannSphereOnePoint.sphereChartedSpace
  RiemannSphereOnePoint.sphere_isManifold RiemannSphereOnePoint.sphere_riemannSurface

noncomputable section

namespace GromovWitten.FixedMaps

variable {P Q : ℕ} {g n d h : ℕ} {μ : Fin h → ℕ} {ε : ℝ}

/-- The classes of the fixed maps with discs joined to them. -/
def joinFixed (ε : ℝ) (hP : 0 < P) (hQ : 0 < Q) (hPQ : P.Coprime Q) (hμ : ∀ j, 0 < μ j)
    (x : FixedSpace g h n d) : BorderedMap.fixedLocus P Q ε g n d μ :=
  ⟨(join ε hP hQ hμ x.2.choose x.2.choose_spec.2).toModuli, by
    rw [toModuli_join_mem_fixedLocus hPQ, x.2.choose_spec.1]
    exact x.1.2⟩

variable {hP : 0 < P} {hQ : 0 < Q} {hPQ : P.Coprime Q} {hμ : ∀ j, 0 < μ j}

theorem coe_joinFixed {x : FixedSpace g h n d} {F : StableMap g (h + n) d} (hx : F.toModuli = x.1)
    (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ)) :
    (joinFixed ε hP hQ hPQ hμ x : BorderedMap.Moduli P Q ε g n d μ) =
      (join ε hP hQ hμ F hF).toModuli :=
  (toModuli_join_eq_iff hPQ).2 (x.2.choose_spec.1.trans hx.symm)

/-- Different classes give different ones with discs. -/
theorem joinFixed_injective :
    Function.Injective (joinFixed ε hP hQ hPQ hμ : FixedSpace g h n d → _) := by
  rintro ⟨x, F, hx, hF⟩ ⟨y, F', hy, hF'⟩ hxy
  refine Subtype.ext (Subtype.ext (hx.symm.trans (Eq.trans ?_ hy)))
  rw [← toModuli_join_eq_iff (ε := ε) (hP := hP) (hQ := hQ) (hμ := hμ) (hF := hF) (hF' := hF') hPQ,
    ← coe_joinFixed (hPQ := hPQ) (x := ⟨x, F, hx, hF⟩) hx hF, hxy]
  exact coe_joinFixed (hPQ := hPQ) (x := ⟨y, F', hy, hF'⟩) hy hF'

/-- **The fixed maps with boundary** are closed fixed maps with discs, unless the genus and the
degree are `0` and there are at most two discs and marked points. -/
theorem joinFixed_surjective (hgd : 0 < d ∨ 2 < 2 * g + (h + n)) :
    Function.Surjective (joinFixed ε hP hQ hPQ hμ : FixedSpace g h n d → _) := by
  rintro ⟨y, hy⟩
  obtain ⟨u, rfl⟩ : ∃ u : BorderedMap P Q ε g n d μ, u.toModuli = y := Quotient.exists_rep y
  obtain ⟨E, hE⟩ := BorderedMap.exists_isDiscPart hP hQ hPQ hμ hy
  rcases isEmpty_or_nonempty u.curve.closed with h1 | ⟨⟨x₀⟩⟩
  · obtain ⟨rfl, rfl, h2, h3, -⟩ := hE.numbers_eq
    omega
  · obtain ⟨F, hF, hFu⟩ := hE.exists_join hP hQ hμ hy x₀
    have h1 : F.toModuli ∈ fixedLocus g (h + n) d := by
      rwa [← toModuli_join_mem_fixedLocus (ε := ε) (hP := hP) (hQ := hQ) (hμ := hμ) (hF := hF) hPQ,
        hFu]
    exact ⟨⟨⟨_, h1⟩, F, rfl, hF⟩, Subtype.ext ((coe_joinFixed rfl hF).trans hFu)⟩

/-- In degree `0` the domains are stable curves, which do not exist for small genera. -/
theorem isEmpty_fixedSpace (hg : 2 * g + (h + n) ≤ 2) : IsEmpty (FixedSpace g h n 0) :=
  ⟨fun x => (x.2.choose.two_lt_of_degree_zero).not_ge hg⟩

/-- **In the other cases** with a boundary there is one fixed map, which consists of discs. -/
theorem fixedLocus_eq_discs (hPQ : P.Coprime Q) (h0 : 0 < h) (hn : h + n ≤ 2) :
    BorderedMap.fixedLocus P Q ε 0 n 0 μ = {(discs ε hP hQ hμ h0 hn).toModuli} := by
  refine Subset.antisymm (fun y hy => ?_)
    (singleton_subset_iff.2 (toModuli_discs_mem_fixedLocus hPQ))
  obtain ⟨u, rfl⟩ : ∃ u : BorderedMap P Q ε 0 n 0 μ, u.toModuli = y := Quotient.exists_rep y
  obtain ⟨E, hE⟩ := BorderedMap.exists_isDiscPart hP hQ hPQ hμ hy
  have : IsEmpty u.curve.closed := ⟨fun x₀ => by
    obtain ⟨F, -, -⟩ := hE.exists_join hP hQ hμ hy x₀
    have := F.two_lt_of_degree_zero
    omega⟩
  exact (hE.toModuli_discs_eq hP hQ hμ h0 hn).symm

/-- Isomorphic maps have the same automorphisms. -/
theorem BorderedMap.IsIso.permCongr_mem {u u' : BorderedMap P Q ε g n d μ}
    {e : RiemannSurface.Biholomorph u.curve.closed u'.curve.closed}
    {e' : u.curve.bordered ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ u'.curve.bordered} (h : u.IsIso u' e e')
    {σ : Equiv.Perm u.curve.carrier} (hσ : σ ∈ u.automorphisms) :
    (e.toEquiv.sumCongr e'.toEquiv).permCongr σ ∈ u'.automorphisms := by
  obtain ⟨f, f', hf, rfl⟩ := hσ
  exact ⟨_, _, h.symm.trans (hf.trans h), by ext (x | x) <;> rfl⟩

/-- The number of automorphisms of an isomorphism class of stable maps. -/
def BorderedMap.card : BorderedMap.Moduli P Q ε g n d μ → ℕ :=
  Quotient.lift (fun u => Nat.card u.automorphisms) fun u u' ⟨e, e', h⟩ =>
    Nat.card_congr ((e.toEquiv.sumCongr e'.toEquiv).permCongr.subtypeEquiv fun σ =>
      ⟨h.permCongr_mem, fun hσ => by
        have h1 := h.symm.permCongr_mem hσ
        rwa [show (biholSymm e).toEquiv.sumCongr e'.symm.toEquiv =
          (e.toEquiv.sumCongr e'.toEquiv).symm from rfl, ← Equiv.permCongr_symm,
          Equiv.symm_apply_apply] at h1⟩)

/-- A disc of winding `μ_j` contributes a factor `μ_j` to the number of automorphisms. -/
theorem card_joinFixed {x : FixedSpace g h n d} {F : StableMap g (h + n) d} (hx : F.toModuli = x.1)
    (hF : ∀ j : Fin h, F.toFun (F.curve.mark (j.castAdd n)) = (0 : ℂ)) :
    BorderedMap.card (joinFixed ε hP hQ hPQ hμ x : BorderedMap.Moduli P Q ε g n d μ) =
      Nat.card F.automorphisms * ∏ j, μ j := by
  rw [coe_joinFixed hx hF]
  exact card_automorphisms_join hPQ

end GromovWitten.FixedMaps
