import Mathlib.Algebra.Module.Projective
import Mathlib.RingTheory.Ideal.Maps
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Bands of lattices in twisted Hecke stacks

A modification of a bundle off a divisor is a lattice between two fixed lattices (a band). Three
facts about bands give the fibres of the Hecke stack over an arbitrary bundle:

* a band only sees the quotient of its ends, so lattices in a band over the curve are lattices in
  the band over the formal neighbourhood, and the comparison respects multiplication by the
  equations of the divisor (`Submodule.bandEquiv`, `Submodule.smul_comap_le_comap_iff`);
* a band in a direct summand is cut out of the band in the whole module by two conditions
  (`Submodule.summandBandEquiv`), so that a twisted bundle reduces to a trivial one;
* the vanishing of elements of a projective module over the parameters is a closed condition
  (`Module.Projective.tmul_eq_zero_iff_span_coord_le_ker`), so reductions of the structure group
  that extend over the divisor form a closed subfunctor of a band.
-/

universe u v w

open TensorProduct

namespace Submodule

section Band

variable {S : Type u} {T : Type v} [CommRing S] [CommRing T] [Algebra S T]
  {M : Type w} [AddCommGroup M] [Module S M]
  {N : Type w} [AddCommGroup N] [Module S N] [Module T N] [IsScalarTower S T N]

/-- Lattices above `lo` correspond along a map `f` to lattices above `lo'`, over a larger ring,
when `f` induces a bijection of the quotients and the larger ring acts on the quotient through
the smaller one. -/
def bandEquiv (f : M →ₗ[S] N) (lo : Submodule S M) (lo' : Submodule T N)
    (hlo : ∀ m, f m ∈ lo' ↔ m ∈ lo) (hsurj : ∀ n, ∃ m, n - f m ∈ lo')
    (hact : ∀ t : T, ∃ s : S, ∀ n : N, t • n - s • n ∈ lo') :
    { L : Submodule T N // lo' ≤ L } ≃o { L : Submodule S M // lo ≤ L } where
  toFun L := ⟨(L.1.restrictScalars S).comap f, fun m hm => L.2 ((hlo m).2 hm)⟩
  invFun L :=
    ⟨{ carrier := {n | ∃ m ∈ L.1, n - f m ∈ lo'}
       zero_mem' := ⟨0, L.1.zero_mem, by simp⟩
       add_mem' := by
         rintro a b ⟨m, hm, h⟩ ⟨m', hm', h'⟩
         exact ⟨m + m', add_mem hm hm', by
           simpa [add_sub_add_comm] using add_mem h h'⟩
       smul_mem' := by
         rintro t n ⟨m, hm, h⟩
         obtain ⟨s, hs⟩ := hact t
         refine ⟨s • m, L.1.smul_mem s hm, ?_⟩
         have := add_mem (hs n) (lo'.smul_of_tower_mem s h)
         simpa [smul_sub] using this },
      fun n hn => ⟨0, L.1.zero_mem, by simpa using hn⟩⟩
  left_inv L := by
    refine Subtype.ext (Submodule.ext fun n => ⟨?_, fun hn => ?_⟩)
    · rintro ⟨m, hm, h⟩
      simpa using add_mem (L.2 h) hm
    · obtain ⟨m, hm⟩ := hsurj n
      exact ⟨m, by simpa using L.1.sub_mem hn (L.2 hm), hm⟩
  right_inv L := by
    refine Subtype.ext (Submodule.ext fun m => ⟨?_, fun hm => ⟨m, hm, by simp⟩⟩)
    rintro ⟨m', hm', h⟩
    have : m - m' ∈ L.1 := L.2 ((hlo _).1 (by simpa using h))
    simpa using add_mem this hm'
  map_rel_iff' {L L'} := by
    refine ⟨fun h n hn => ?_, fun h m hm => h hm⟩
    obtain ⟨m, hm⟩ := hsurj n
    have : f m ∈ L'.1 := h (show f m ∈ L.1 by simpa using L.1.sub_mem hn (L.2 hm))
    simpa using add_mem (L'.2 hm) this

/-- The comparison of bands respects the relation `g • L ≤ L'`, hence equality of lattices after
inverting an equation `g`. -/
theorem smul_comap_le_comap_iff (f : M →ₗ[S] N) (lo' : Submodule T N)
    (hsurj : ∀ n, ∃ m, n - f m ∈ lo') {L L' : Submodule T N} (hL : lo' ≤ L) (hL' : lo' ≤ L')
    (g : S) :
    (∀ m ∈ (L.restrictScalars S).comap f, g • m ∈ (L'.restrictScalars S).comap f) ↔
      ∀ n ∈ L, algebraMap S T g • n ∈ L' := by
  refine ⟨fun h n hn => ?_, fun h m hm => by simpa using h (f m) hm⟩
  obtain ⟨m, hm⟩ := hsurj n
  have h₁ : f (g • m) ∈ L' := h m (show f m ∈ L by simpa using L.sub_mem hn (hL hm))
  have h₂ : algebraMap S T g • (n - f m) ∈ L' := hL' (lo'.smul_mem _ hm)
  simpa [smul_sub] using add_mem h₂ h₁

end Band

section Summand

variable {S : Type u} [CommRing S] {E F : Type w} [AddCommGroup E] [Module S E]
  [AddCommGroup F] [Module S F]

/-- A lattice in the band between `lo` and `hi` of a direct summand is a lattice `L` in the band
of the whole module that contains the fixed part `lo''` of the complement and projects into it. -/
def summandBandEquiv (lo hi : Submodule S E) (lo'' : Submodule S F) :
    { L : Submodule S E // lo ≤ L ∧ L ≤ hi } ≃o
      { L : Submodule S (E × F) // lo.prod lo'' ≤ L ∧ L ≤ hi.prod lo'' } where
  toFun L := ⟨L.1.prod lo'', Submodule.prod_mono L.2.1 le_rfl, Submodule.prod_mono L.2.2 le_rfl⟩
  invFun L :=
    ⟨L.1.comap (LinearMap.inl S E F),
      fun e he => L.2.1 ⟨he, lo''.zero_mem⟩, fun e he => (L.2.2 he).1⟩
  left_inv L := Subtype.ext (Submodule.ext fun e => ⟨fun he => he.1, fun he => ⟨he, lo''.zero_mem⟩⟩)
  right_inv L := by
    refine Subtype.ext (Submodule.ext fun ⟨e, x⟩ => ⟨fun ⟨he, hx⟩ => ?_, fun h => ⟨?_, (L.2.2 h).2⟩⟩)
    · have h₀ : ((0 : E), x) ∈ L.1 := L.2.1 ⟨lo.zero_mem, hx⟩
      have h₁ : (e, (0 : F)) ∈ L.1 := he
      simpa using add_mem h₁ h₀
    · change (e, (0 : F)) ∈ L.1
      simpa using sub_mem h (L.2.1 (show ((0 : E), x) ∈ lo.prod lo'' from
        ⟨lo.zero_mem, (L.2.2 h).2⟩))
  map_rel_iff' {L L'} := ⟨fun h e he => (h (show (e, (0 : F)) ∈ L.1.prod lo'' from
    ⟨he, lo''.zero_mem⟩)).1, fun h => Submodule.prod_mono h le_rfl⟩

end Summand

end Submodule

namespace Module.Projective

variable {A : Type u} [CommRing A] {P : Type w} [AddCommGroup P] [Module A P]

/-- The locus where a family of elements of a projective module vanishes is closed: it is cut out
by the ideal of the values of all linear forms on them. -/
theorem tmul_eq_zero_iff_span_coord_le_ker [Module.Projective A P] {ι : Type*} (x : ι → P)
    (B : Type v) [CommRing B] [Algebra A B] :
    (∀ i, (1 : B) ⊗ₜ[A] x i = 0) ↔
      Ideal.span (Set.range fun p : ι × (P →ₗ[A] A) => p.2 (x p.1)) ≤
        RingHom.ker (algebraMap A B) := by
  classical
  refine ⟨fun h => Ideal.span_le.2 ?_, fun h i => ?_⟩
  · rintro _ ⟨⟨i, φ⟩, rfl⟩
    have := congrArg (fun z => TensorProduct.rid A B (LinearMap.lTensor B φ z)) (h i)
    simpa [Algebra.smul_def] using this
  · obtain ⟨s, hs⟩ := Module.projective_def'.1 ‹Module.Projective A P›
    have hx : x i = (s (x i)).sum fun p a => a • p := by
      simpa [Finsupp.linearCombination_apply] using (LinearMap.congr_fun hs (x i)).symm
    rw [hx, Finsupp.sum, TensorProduct.tmul_sum]
    refine Finset.sum_eq_zero fun p _ => ?_
    have : algebraMap A B (s (x i) p) = 0 :=
      RingHom.mem_ker.1 (h (Ideal.subset_span ⟨⟨i, (Finsupp.lapply p).comp s⟩, rfl⟩))
    rw [← TensorProduct.smul_tmul, Algebra.smul_def, this, zero_mul, TensorProduct.zero_tmul]

end Module.Projective
