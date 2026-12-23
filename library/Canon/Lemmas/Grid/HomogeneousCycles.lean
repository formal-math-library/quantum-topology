/-
Cycles of the associated graded grid complex and their bihomogeneous parts.
-/
import Canon.Lemmas.Grid.MonomialModel
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.Supported
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.DivisionRing

/-!
# Bihomogeneous parts of cycles of the associated graded grid complex

The associated graded grid complex of a grid diagram, in its model with basis the generators
`U^m x`, has a differential that lowers the Maslov grading of every generator by one and keeps
its Alexander multi-grading.  Hence the differential commutes with the projections onto the
generators of given bidegrees (`Grid.Diagram.blockedBoundary_filter`), every cycle is the sum of
its bihomogeneous parts, which are cycles (`Grid.Diagram.cycle_induction`), and a cycle with
generators of one Alexander multi-grading `s` that is not a boundary has a part of some bidegree
`(d, s)` that is not a boundary.

An endomorphism `D` with `D ∘ D = 0` of a vector space of odd dimension has a cycle that is not a
boundary (`Grid.exists_mem_ker_notMem_map_of_odd`): if all cycles were boundaries, the dimension
would be twice the rank of `D`.  So over a field in which `2 = 0`, if the generators of Alexander
multi-grading `s` are finite and odd in number, the homology has a non-zero summand of some
bidegree `(d, s)` (`Grid.Diagram.exists_gradedHomologyPiece_ne_bot_of_odd`).
-/

namespace Grid

/-- An endomorphism `D` with `D ∘ D = 0` of a vector space of odd dimension has a cycle that is
not a boundary. -/
theorem exists_mem_ker_notMem_map_of_odd {K ι : Type*} [Field K] (D : (ι →₀ K) →ₗ[K] (ι →₀ K))
    (hD : D ∘ₗ D = 0) (s : Finset ι)
    (hs : ∀ v ∈ Finsupp.supported K K (s : Set ι), D v ∈ Finsupp.supported K K (s : Set ι))
    (hodd : Odd s.card) :
    ∃ z ∈ Finsupp.supported K K (s : Set ι), D z = 0 ∧
      z ∉ (Finsupp.supported K K (s : Set ι)).map D := by
  classical
  by_contra hcon
  push Not at hcon
  let f : Finsupp.supported K K (s : Set ι) →ₗ[K] Finsupp.supported K K (s : Set ι) :=
    D.restrict hs
  have hfin : Module.Finite K (Finsupp.supported K K (s : Set ι)) :=
    Module.Finite.equiv (Finsupp.supportedEquivFinsupp (s : Set ι)).symm
  have hrank : Module.finrank K (Finsupp.supported K K (s : Set ι)) = s.card := by
    rw [LinearEquiv.finrank_eq (Finsupp.supportedEquivFinsupp (s : Set ι)),
      Module.finrank_finsupp_self]
    simp
  have hker : LinearMap.ker f = LinearMap.range f := by
    apply le_antisymm
    · intro w hw
      have hw' : D w.1 = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hw)
      obtain ⟨u, hu, hDu⟩ := hcon w.1 w.2 hw'
      exact ⟨⟨u, hu⟩, Subtype.ext hDu⟩
    · rintro _ ⟨u, rfl⟩
      rw [LinearMap.mem_ker]
      apply Subtype.ext
      exact LinearMap.congr_fun hD u.1
  have h := LinearMap.finrank_range_add_finrank_ker (K := K)
    (V := Finsupp.supported K K (s : Set ι)) (V₂ := Finsupp.supported K K (s : Set ι)) f
  rw [← hker, hrank] at h
  exact (Nat.not_even_iff_odd.2 hodd) ⟨_, h.symm⟩

namespace Diagram

variable {n : ℕ} (G : Diagram n) (k : Type*) [CommRing k] (S : EmptyRectB n → ℤˣ)
  (Z : Finset (Fin n))

/-- The blocked differential commutes with the projections onto the generators whose bidegree
satisfies a condition `p`: the part of `∂ v` in the bidegrees `γ` with `p (γ + (1, 0))` is the
image of the part of `v` in the bidegrees satisfying `p`. -/
theorem blockedBoundary_filter (p : ℤ × (G.Component → ℚ) → Prop) [DecidablePred p]
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) :
    G.blockedBoundary k S Z (v.filter fun g => p (G.generatorDegree g)) =
      (G.blockedBoundary k S Z v).filter fun g => p (G.generatorDegree g + (1, 0)) := by
  have h1 : G.blockedBoundary k S Z (v.filter fun g => p (G.generatorDegree g)) ∈
      Finsupp.supported k k {g | G.generatorDegree g + (1, 0) ∈ {γ | p γ}} :=
    G.blockedBoundary_mem_supported_degree k S Z {γ | p γ} (by
      rw [Finsupp.mem_supported]
      intro g hg
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
      exact hg.2)
  have h2 : G.blockedBoundary k S Z (v.filter fun g => ¬ p (G.generatorDegree g)) ∈
      Finsupp.supported k k {g | G.generatorDegree g + (1, 0) ∈ {γ | ¬ p γ}} :=
    G.blockedBoundary_mem_supported_degree k S Z {γ | ¬ p γ} (by
      rw [Finsupp.mem_supported]
      intro g hg
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg
      exact hg.2)
  have h3 : (G.blockedBoundary k S Z (v.filter fun g => p (G.generatorDegree g))).filter
      (fun g => p (G.generatorDegree g + (1, 0))) =
      G.blockedBoundary k S Z (v.filter fun g => p (G.generatorDegree g)) := by
    rw [Finsupp.filter_eq_self_iff]
    intro g hg
    exact (Finsupp.mem_supported k _).1 h1 (Finsupp.mem_support_iff.2 hg)
  have h4 : (G.blockedBoundary k S Z (v.filter fun g => ¬ p (G.generatorDegree g))).filter
      (fun g => p (G.generatorDegree g + (1, 0))) = 0 := by
    rw [Finsupp.filter_eq_zero_iff]
    intro g hg
    by_contra hne
    exact (Finsupp.mem_supported k _).1 h2 (Finsupp.mem_support_iff.2 hne) hg
  conv_rhs => rw [← Finsupp.filter_add_filter_not v (fun g => p (G.generatorDegree g)),
    map_add, Finsupp.filter_add, h3, h4, add_zero]

/-- **Induction on the bihomogeneous parts of a cycle.**  A property of chains that holds for
zero, is kept by sums, and holds for the cycles that are combinations of generators of one
bidegree in a set `D`, holds for every cycle that is a combination of generators with bidegrees
in `D`. -/
theorem cycle_induction (D : Set (ℤ × (G.Component → ℚ)))
    (P : ((Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k) → Prop) (h0 : P 0)
    (hadd : ∀ v w, P v → P w → P (v + w))
    (hhom : ∀ γ ∈ D, ∀ v ∈ G.gradedPiece k ∅ γ.1 γ.2, G.blockedBoundary k S ∅ v = 0 → P v)
    (v : (Equiv.Perm (Fin n) × (Fin n → ℕ)) →₀ k)
    (hv : v ∈ Finsupp.supported k k {g | G.generatorDegree g ∈ D})
    (hcycle : G.blockedBoundary k S ∅ v = 0) : P v := by
  classical
  induction hN : v.support.card using Nat.strong_induction_on generalizing v with
  | _ N ih =>
    by_cases hv0 : v = 0
    · rw [hv0]
      exact h0
    obtain ⟨g, hg⟩ := Finsupp.support_nonempty_iff.2 hv0
    have hγ : G.generatorDegree g ∈ D := (Finsupp.mem_supported k v).1 hv hg
    rw [← Finsupp.filter_add_filter_not v (fun g' => G.generatorDegree g' = G.generatorDegree g)]
    refine hadd _ _ (hhom _ hγ _ ?_ ?_) (ih _ ?_ _ ?_ ?_ rfl)
    · unfold gradedPiece
      rw [Finsupp.mem_supported]
      intro g' hg'
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg'
      exact ⟨fun i hi => absurd hi (Finset.notMem_empty i), hg'.2⟩
    · rw [G.blockedBoundary_filter k S ∅ (fun γ => γ = G.generatorDegree g), hcycle,
        Finsupp.filter_zero]
    · rw [← hN, Finsupp.support_filter]
      exact Finset.card_lt_card (Finset.filter_ssubset.2 ⟨g, hg, fun h => h rfl⟩)
    · rw [Finsupp.mem_supported]
      intro g' hg'
      rw [Finset.mem_coe, Finsupp.support_filter, Finset.mem_filter] at hg'
      exact (Finsupp.mem_supported k v).1 hv hg'.1
    · rw [G.blockedBoundary_filter k S ∅ (fun γ => ¬ γ = G.generatorDegree g), hcycle,
        Finsupp.filter_zero]

/-- **An odd number of generators forces homology.**  Over a field in which `2 = 0`, if the
generators `U^m x` of Alexander multi-grading `s` are finite and odd in number, then for some
Maslov grading `d` there is a cycle of bidegree `(d, s)` that is not the boundary of an element
of bidegree `(d + 1, s)`. -/
theorem exists_cycle_notMem_map_of_odd {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (s : G.Component → ℚ) (t : Finset (Equiv.Perm (Fin n) × (Fin n → ℕ)))
    (ht : ∀ g, g ∈ t ↔ (G.generatorDegree g).2 = s) (hodd : Odd t.card) :
    ∃ d : ℤ, ∃ z ∈ G.gradedPiece K ∅ d s, G.blockedBoundary K S ∅ z = 0 ∧
      z ∉ (G.gradedPiece K ∅ (d + 1) s).map (G.blockedBoundary K S ∅) := by
  have hset : (t : Set (Equiv.Perm (Fin n) × (Fin n → ℕ))) =
      {g | G.generatorDegree g ∈ {γ : ℤ × (G.Component → ℚ) | γ.2 = s}} := by
    ext g
    simp [ht]
  have hset' : {g : Equiv.Perm (Fin n) × (Fin n → ℕ) |
      G.generatorDegree g + (1, 0) ∈ {γ : ℤ × (G.Component → ℚ) | γ.2 = s}} =
      {g | G.generatorDegree g ∈ {γ : ℤ × (G.Component → ℚ) | γ.2 = s}} := by
    ext g
    simp
  have hs : ∀ v ∈ Finsupp.supported K K (t : Set (Equiv.Perm (Fin n) × (Fin n → ℕ))),
      G.blockedBoundary K S ∅ v ∈
        Finsupp.supported K K (t : Set (Equiv.Perm (Fin n) × (Fin n → ℕ))) := by
    intro v hv
    rw [hset] at hv ⊢
    have h := G.blockedBoundary_mem_supported_degree K S ∅ _ hv
    rwa [hset'] at h
  obtain ⟨z, hzW, hz0, hznot⟩ := exists_mem_ker_notMem_map_of_odd (G.blockedBoundary K S ∅)
    (G.blockedBoundary_comp_blockedBoundary_of_two_eq_zero (k := K) h2 S ∅) t hs hodd
  by_contra hcon
  push Not at hcon
  apply hznot
  rw [hset] at hzW
  refine G.cycle_induction K S {γ : ℤ × (G.Component → ℚ) | γ.2 = s}
    (fun v => v ∈ (Finsupp.supported K K (t : Set (Equiv.Perm (Fin n) × (Fin n → ℕ)))).map
      (G.blockedBoundary K S ∅)) (Submodule.zero_mem _) (fun v w hv hw => Submodule.add_mem _ hv hw)
    ?_ z hzW hz0
  intro γ hγ v hv hv0
  have hγ' : γ.2 = s := hγ
  rw [hγ'] at hv
  refine Submodule.map_mono ?_ (hcon γ.1 v hv hv0)
  unfold gradedPiece
  refine Finsupp.supported_mono ?_
  rintro g ⟨-, hg⟩
  rw [Finset.mem_coe, ht, hg]

/-- Over a field in which `2 = 0`, if the generators `U^m x` of Alexander multi-grading `s` are
finite and odd in number, then for some Maslov grading `d` the classes, in the homology of the
count of rectangles, of the cycles of bidegree `(d, s)` do not all vanish. -/
theorem exists_gradedHomologyPiece_ne_bot_of_odd {K : Type*} [Field K] (h2 : (2 : K) = 0)
    (s : G.Component → ℚ) (t : Finset (Equiv.Perm (Fin n) × (Fin n → ℕ)))
    (ht : ∀ g, g ∈ t ↔ (G.generatorDegree g).2 = s) (hodd : Odd t.card) :
    ∃ d : ℤ, G.gradedHomologyPiece K S d s ≠ ⊥ := by
  obtain ⟨d, z, hz, hz0, hznot⟩ := G.exists_cycle_notMem_map_of_odd S h2 s t ht hodd
  refine ⟨d, fun hbot => hznot ?_⟩
  have hmem : G.toMinusHomology K S d s ⟨z, ⟨LinearMap.mem_ker.2 hz0, hz⟩⟩ ∈
      (LinearMap.range (G.toMinusHomology K S d s)).toAddSubgroup :=
    LinearMap.mem_range_self _ _
  rw [G.range_toMinusHomology K S d s, hbot] at hmem
  have h0 : G.toMinusHomology K S d s ⟨z, ⟨LinearMap.mem_ker.2 hz0, hz⟩⟩ = 0 :=
    AddSubgroup.mem_bot.1 hmem
  have hker := LinearMap.mem_ker.2 h0
  rw [G.ker_toMinusHomology K S d s, Submodule.mem_comap] at hker
  exact hker

end Diagram

end Grid
