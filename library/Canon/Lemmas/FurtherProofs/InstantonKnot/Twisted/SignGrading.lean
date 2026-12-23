/-
The homology of an instanton complex whose generators are numbered by three signs.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Parity.Official
import Canon.Lemmas.FurtherProofs.InstantonKnot.Twisted.NeckClasses
import Canon.Lemmas.FurtherProofs.InstantonKnot.Values.Turn

/-!
# The homology with eight generators

Let the generators of an instanton complex be numbered by three signs, which determine the degrees
modulo eight.  Then there are as many even as odd generators, and the homology has dimension at most
eight.  The operators of surfaces change the degree by two, so they vanish on the odd generators.

## Main results

* `InstantonFloer.Admissible.OrientationData.finrank_homology_le`: the dimension.
* `InstantonFloer.Admissible.OrientationData.ker_mu_ne_bot`: the operators of surfaces.
* `InstantonFloer.Admissible.OrientationData.card_eq_four`: the two parities.
-/

open scoped Manifold ContDiff
open Function Module FurtherProofs.InstantonKnot FurtherProofs.InstantonKnot.Official

noncomputable section

namespace InstantonFloer.Admissible

section Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {D : V →ₗ[ℂ] V}

/-- An operator which vanishes on a subspace of the chains vanishes on its classes. -/
theorem inducedEndomorphism_eq_zero {T : V →ₗ[ℂ] V} {S : Submodule ℂ V} (h : ∀ x ∈ S, T x = 0)
    {c : CyclesModBoundaries D} (hc : c ∈ classesIn D S) : inducedEndomorphism D T c = 0 := by
  obtain ⟨z, hz, rfl⟩ := hc
  rw [inducedEndomorphism]
  split_ifs
  · exact (congrArg _ (Subtype.ext (h z hz))).trans (map_zero (boundariesIn D).mkQ)
  · rfl

variable [FiniteDimensional ℂ V]

/-- The homology is not larger than the space of chains. -/
theorem finrank_cyclesModBoundaries_le : finrank ℂ (CyclesModBoundaries D) ≤ finrank ℂ V :=
  (Submodule.finrank_quotient_le _).trans (Submodule.finrank_le _)

/-- If the homology is as large as the space of chains, then all chains are cycles and none but zero
is a boundary. -/
theorem exists_mem_classesIn_ne_zero (h : finrank ℂ V ≤ finrank ℂ (CyclesModBoundaries D))
    {S : Submodule ℂ V} {z : V} (hz : z ∈ S) (h0 : z ≠ 0) : ∃ c ∈ classesIn D S, c ≠ 0 := by
  have h1 : finrank ℂ (CyclesModBoundaries D) + finrank ℂ (boundariesIn D) =
    finrank ℂ (LinearMap.ker D) := Submodule.finrank_quotient_add_finrank _
  have h2 := Submodule.finrank_le (LinearMap.ker D)
  have h3 : boundariesIn D = ⊥ := Submodule.finrank_eq_zero.1 (by omega)
  have h4 : LinearMap.ker D = ⊤ := Submodule.eq_top_of_finrank_eq (by omega)
  let z' : LinearMap.ker D := ⟨z, h4 ▸ Submodule.mem_top⟩
  refine ⟨_, ⟨z', hz, rfl⟩, fun h5 => h0 ?_⟩
  have h6 : z' = 0 := (Submodule.mem_bot ℂ).1 (h3 ▸ (Submodule.Quotient.mk_eq_zero _).1 h5)
  exact congrArg Subtype.val h6

end Algebra

/-- The sum of two and this odd degree is no degree. -/
private theorem signDegree_ne : ∀ s, signDegree s ≠ -(-signDegree ![-1, 1, 1] - (2 : ℕ)) := by
  decide

/-- There are four degrees of each parity. -/
private theorem card_signDegree_eq : ∀ q : ZMod 2, Fintype.card {s : Fin 3 → ℤˣ //
    ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (signDegree s) = q} = 4 := by
  decide

namespace OrientationData

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : Manifold.Orientation I M} {w : Set M} {a : FloerData o w} (d : OrientationData a)
  {s : a.CriticalClass → Fin 3 → ℤˣ} (hs : Bijective s)
include hs

/-- The space of chains has dimension eight. -/
private theorem finrank_eq : Finite a.CriticalClass ∧ finrank ℂ (a.CriticalClass →₀ ℂ) = 8 := by
  have := Finite.of_injective s hs.1
  have := Fintype.ofFinite a.CriticalClass
  exact ⟨inferInstance, (finrank_finsupp_self ℂ).trans (Fintype.card_of_bijective hs)⟩

/-- **The homology has dimension at most eight.** -/
theorem finrank_homology_le : finrank ℂ d.homology ≤ 8 := by
  have := (finrank_eq hs).1
  exact finrank_cyclesModBoundaries_le.trans_eq (finrank_eq hs).2

variable [T2Space M] [CompactSpace M] (hδ : IsDegree a.toWebData fun x => -signDegree (s x))
include hδ

/-- **The operators of surfaces are not injective** if the homology has dimension eight. -/
theorem ker_mu_ne_bot (h8 : finrank ℂ d.homology = 8) (η : M → ℂ) :
    LinearMap.ker (d.muOfMap η) ≠ ⊥ := by
  obtain ⟨x, hx⟩ := hs.2 ![-1, 1, 1]
  have := (finrank_eq hs).1
  obtain ⟨c, hc, h0⟩ := exists_mem_classesIn_ne_zero (S := Finsupp.supported ℂ ℂ {x})
    ((finrank_eq hs).2.trans h8.symm).le (Finsupp.single_mem_supported ℂ (1 : ℂ) rfl)
    (Finsupp.single_ne_zero.2 one_ne_zero)
  refine (Submodule.ne_bot_iff _).2 ⟨c, inducedEndomorphism_eq_zero (fun z hz => ?_) hc, h0⟩
  refine Finset.sum_eq_zero fun y hy => ?_
  obtain rfl : y = x := hz hy
  refine (congrArg _ (finsum_eq_zero_of_forall_eq_zero fun x' => ?_)).trans (smul_zero _)
  have h1 : d.trajectories y x' (2 : ℕ) = ∅ := Set.not_nonempty_iff_eq_empty.1 fun h => by
    have h2 := d.eq_sub_of_isDegree hδ h
    rw [neg_eq_iff_eq_neg, hx] at h2
    exact signDegree_ne _ h2
  rw [Finsupp.single_eq_zero]
  beta_reduce
  split_ifs with h3
  · rw [OrientationData.eq_zero_of_isClassIntegral h1 h3.choose_spec, Complex.ofReal_zero]
  · rfl

variable [I.Boundaryless] {d} {θ : M → ℂ} (hw : IsTransverseCurve I θ w)
  {ε : a.CriticalClass → ZMod 2} (hε : d.IsParity ε)
include hw hε

/-- **There are four generators of each parity.** -/
theorem card_eq_four (q : ZMod 2) : Nat.card {x // ε x = q} = 4 := by
  obtain ⟨x₀, -⟩ := hs.2 1
  have h1 (x) : ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (signDegree (s x)) =
      ε x + (ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2) (signDegree (s x₀)) - ε x₀) := by
    have h1 := IsParity.sub_eq hw hε hδ x₀ x
    have h2 : (2 : ZMod 2) = 0 := rfl
    rw [neg_sub_neg, map_sub] at h1
    linear_combination h1 + (ε x₀ - ε x) * h2
  rw [← card_signDegree_eq (q + (ZMod.castHom (by norm_num : 2 ∣ 8) (ZMod 2)
    (signDegree (s x₀)) - ε x₀)), ← Nat.card_eq_fintype_card]
  exact Nat.card_congr ((Equiv.ofBijective s hs).subtypeEquiv fun x => by
    rw [Equiv.ofBijective_apply, h1, add_left_inj])

end OrientationData

end InstantonFloer.Admissible
