/-
Solutions on all bundles over a four-orbifold which are the same on its ends.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Companion.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.ModTwo.OrbitDifferential
import Canon.Lemmas.FurtherProofs.Orbifold.Puncture.Cone
import Canon.Lemmas.FurtherProofs.Orbifold.SignChart
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.UniformGroups

/-!
# Sums over all bundles

Near isolated points of the strata of a four-orbifold bubbles of small charge change the bundle.  So
the numbers of solutions on one bundle satisfy no boundary formula, but their sums over all bundles
which are the same on the ends do.  The orbifold without these points has further ends, over their
links, and there the solutions are counted modulo all automorphisms of the links.

## Main definitions

* `FurtherProofs.Orbifold.QuaternionBundle.Ends.AreIsomorphic W' W G`: isomorphic bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.Ends.outerNumber`: the number of solutions on a bundle
  over the orbifold without the points.
* `FurtherProofs.Orbifold.ModTwoSlice.IsLink N`: the links of the points.
* `FurtherProofs.Orbifold.ModTwoSlice.IsConical`: orbifolds with such points.
* `FurtherProofs.Orbifold.ModTwoSlice.AreAllBundles`: a list of all bundles with solutions.
* `FurtherProofs.Orbifold.ModTwoSlice.totalNumber`: the number of solutions on these bundles.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set
open FurtherProofs.PropertyP (FormSpace)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] {T T' : MetricFrame I M 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'}

namespace QuaternionBundle.Ends

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  [MeasurableSpace E'] [BorelSpace E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {κ ι : Type*} {N : κ → SliceDatum J} {N₀ : ι → SliceDatum J}
  {ε : κ → ℝ}

/-- The bundles with the ends `W'` and `W` are isomorphic, and far out on the end `k` the
isomorphism is an automorphism in `G k`. -/
def AreIsomorphic (W' : F'.Ends N ε) (W : F.Ends N ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) : Prop :=
  ∃ (U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) (b : M → FormSpace), F'.IsBundleMap F (.refl M) U (fun _ => 1) b ∧
    ∃ R, ∀ k t, R < ε k * t → (∀ y, (W'.endAt k).map (t, y) = (W.endAt k).map (t, y)) ∧
      (fun y => U ((W'.endAt k).map (t, y))) ∈ G k

variable [J.Boundaryless]

/-- The groups `G` at the old ends, and all automorphisms at the new ends. -/
def outerGroups (N₀ : ι → SliceDatum J) (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]))
    (k : κ ⊕ ι) : Subgroup ((Sum.elim N N₀ k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]) :=
  k.rec G fun i => (N₀ i).bundle.automorphisms

variable [I.Boundaryless] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M]

/-- The number of solutions with limits in the orbits `s` at the old ends and `t` at the new ones,
modulo automorphisms. -/
def outerNumber {ε : κ ⊕ ι → ℝ} (W : F.Ends (Sum.elim N N₀) ε)
    (G : ∀ k, Subgroup ((N k).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (P : Family F Unit)
    (s : ∀ k, (N k).Orbit (G k)) (t : ∀ i, (N₀ i).Orbit (N₀ i).bundle.automorphisms) : ℤ :=
  F.orbitNumber (W.symmetries (outerGroups N₀ G)) (P.problem fun _ _ => ())
    {z | z.2 ∈ W.withOrbits (outerGroups N₀ G) fun k => k.rec s t} 1

end QuaternionBundle.Ends

namespace ModTwoSlice

/-- The slice `N` has no perturbation, the automorphisms of its bundle join all flat connections,
and the numbers of trajectories cancel. -/
structure IsLink (N : ModTwoSlice) : Prop where
  term_eq_zero (A : N.datum.Slice → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]) (y : N.datum.Slice) :
    N.datum.term.toFun A y = 0
  isUniformGroup : N.datum.IsUniformGroup N.datum.bundle.automorphisms
  subsingleton : Subsingleton (N.datum.Orbit N.datum.bundle.automorphisms)
  orbitDifferential_eq_zero (s t : N.datum.Orbit N.datum.bundle.automorphisms) :
    N.orbitDifferential N.datum.bundle.automorphisms s t = 0

variable {κ ι : Type} {N : κ → ModTwoSlice} {ε : κ → ℝ}

section Points

variable (F) (W : F.Ends (fun k => (N k).datum) ε)
  (G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])) (N₀ : ModTwoSlice) (q : ι → M)
  (c : ι → OpenPartialHomeomorph (ℝ × N₀.datum.Slice) M) (r : ι → ℝ)
  (O : TopologicalSpace.Opens M) (C : Set M) (ν : ℕ)

/-- Near the points `q i` the orbifold is a cone over the link `N₀`.  The rest is `O`, where bubbles
take away the dimension `ν` or more.  The closed set `C` contains the ends but none of the points,
and all components of strata with points in `C` have ends. -/
structure IsConical : Prop where
  isLink : N₀.IsLink
  injective : q.Injective
  isConeAt (i : ι) : F.IsConeAt N₀.datum (q i) (c i) (r i)
  isClopenOnStrata (i : ι) : IsClopenOnStrata I {q i}
  mem_iff (x : M) : x ∈ O ↔ ∀ i, x ≠ q i
  hasIndexStep : HasIndexStep ν I O
  isSharp : IsSharp I O
  not_isClopenOnStrata (x : O) : ¬IsClopenOnStrata I {x}
  hasSignChart (x : O) : HasSignChart 4 I x
  isClosed : IsClosed C
  mem (x : M) : 0 < W.time x → x ∈ C
  notMem (i : ι) : q i ∉ C
  exists_time_pos (U : Set M) : IsClopen U → U.Nonempty → ∃ y ∈ U, 0 < W.time y
  exists_time_pos_strata (U : Set M) : IsClopenOnStrata I U → (U ∩ C).Nonempty →
    ∃ y ∈ U, 0 < W.time y
  isSymmetryGroup (k : κ) : (N k).datum.IsSymmetryGroup (G k)

end Points

variable [I.Boundaryless] [T2Space M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {W : F.Ends (fun k => (N k).datum) ε}
  {G : ∀ k, Subgroup ((N k).datum.Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])} {C : Set M} {P : Family F Unit}
  {β : Type} {T₁ : β → MetricFrame I M 4} {F₁ : ∀ i, QuaternionBundle (T₁ i)}

variable (P W G) in
/-- Up to automorphisms in `G` far out, each bundle which is the same as `F` near `C` and carries a
solution of dimension zero is exactly one of the bundles `F₁ i`. -/
structure AreAllBundles (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C) (hP : P.IsWithin C)
    (hF : ∀ i, (F₁ i).IsRelative F C) : Prop where
  eq_of_areIsomorphic {i j : β} :
    ((hF i).ends W hW).AreIsomorphic ((hF j).ends W hW) G → i = j
  exists_areIsomorphic {T' : MetricFrame I M 4} {F' : QuaternionBundle T'}
    (h : F'.IsRelative F C) {x z} :
    z ∈ ((h.carryFamily hC hP).problem fun _ _ => ()).solutions
      ((h.ends W hW).ofDimension ((h.carryFamily hC hP).problem fun _ _ => ()) x 0) →
        ∃ i, (h.ends W hW).AreIsomorphic ((hF i).ends W hW) G

variable (P W G) in
/-- The number of solutions on all bundles `F₁ i`, with limits in the orbits `s`. -/
def totalNumber [Fintype β] (hC : IsClosed C) (hW : ∀ x, 0 < W.time x → x ∈ C)
    (hP : P.IsWithin C) (hF : ∀ i, (F₁ i).IsRelative F C) (s : ∀ k, (N k).datum.Orbit (G k)) : ℤ :=
  ∑ i, (F₁ i).orbitNumber (((hF i).ends W hW).symmetries G)
    (((hF i).carryFamily hC hP).problem fun _ _ => ())
      {z | z.2 ∈ ((hF i).ends W hW).withOrbits G s} 1

end ModTwoSlice

end FurtherProofs.Orbifold
