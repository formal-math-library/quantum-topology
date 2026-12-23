/-
Perturbations which automorphisms keep, carried along equivalences of bundles over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Equivalence.Families
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.BundleMapTrans
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.Dense
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.SameBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Symmetry.Basic

/-!
# Invariant perturbations under equivalences of bundles over orbifolds

Let bundles over two orbifolds be equivalent, and let automorphisms of them correspond.  Then their
actions on connections correspond.  So the image of a family of equations which the one automorphism
keeps is kept by the other.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsEquivalence.carry_carry`: the connections.
* `FurtherProofs.Orbifold.Family.keeps_carry`: **the image of a family**.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open FurtherProofs.PropertyP (FormSpace)
open FurtherProofs.InstantonKnot (formMap formMap_formMap)

noncomputable section

namespace FurtherProofs.Orbifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [OrbifoldSpace I M] [I.Boundaryless] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [OrbifoldSpace I' N] [I'.Boundaryless] [T2Space N] [T2Space M]
  {j : OpenPartialHomeomorph N M} {U : M → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {U' V : N → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {K : Set N}

section

variable {n : ℕ} {T : MetricFrame I M n} {T' : MetricFrame I' N n} {F : QuaternionBundle T}
  {F' : QuaternionBundle T'} (e : F'.IsEquivalence F j V K) {b : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
  {b' : N → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hU : ∀ x q, V x (U' x q) = U (j x) (V x q))
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} (hA : F.IsConnection A)
include hU hA

/-- **Equivalences which commute with automorphisms** of the two bundles. -/
theorem QuaternionBundle.IsEquivalence.carry_add (h : F.IsBundleMap F (.refl M) U (fun _ => 1) b)
    (h' : F'.IsBundleMap F' (.refl N) U' (fun _ => 1) b') (x : N) :
    formMap 1 ((U' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (e.carry A x) + b' x =
      e.carry (fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A y) + b y) x := by
  have h1 : F'.IsConnection
      fun x => formMap 1 ((U' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (e.carry A x) + b' x :=
    h'.isConnection rfl (e.isConnection_carry.2 hA)
  have h2 : F'.IsConnection
      (e.carry fun y => formMap 1 ((U y).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) (A y) + b y) :=
    e.isConnection_carry.2 (h.isConnection rfl hA)
  refine congrFun ((OrbifoldSpace.isOpenQuotientMap_proj I' N).surjective.injective_comp_right
    (InstantonKnot.MetricBundle.IsSmooth.eq_of_dense (F := F'.forms.cover) h1.1 h2.1
      OrbifoldSpace.dense_regular fun y hy => ?_)) x
  show formMap 1 _ (e.carry A (OrbifoldSpace.proj y)) + b' _ =
    e.carry _ (OrbifoldSpace.proj y)
  generalize hx : OrbifoldSpace.proj (I := I') y = x
  have h3 := h'.trans e.isBundleMap
  have h4 := e.isBundleMap.trans h
  rw [OpenPartialHomeomorph.refl_trans] at h3
  rw [OpenPartialHomeomorph.trans_refl] at h4
  obtain ⟨-, h5⟩ := h3.eq_of_regular (e.mem_source x) h4
    (hx ▸ OrbifoldSpace.lift_mem_regular_iff.2 hy) fun z _ _ =>
      LinearIsometryEquiv.ext fun q => hU z q
  have h6 : ((U' x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) =
      ((V x).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) ∘L ((U (j x)).symm : ℍ[ℝ] →L[ℝ] ℍ[ℝ]) :=
    ContinuousLinearMap.ext fun q => (U' x).injective ((V x).injective (by simp [hU]))
  rw [IsEquivalence.carry_apply, IsEquivalence.carry_apply, map_add, map_add, formMap_formMap,
    formMap_formMap, h6, one_mul, mul_one, add_assoc, add_assoc, add_comm _ (b' x),
    add_comm _ (e.shift x)]
  exact congrArg _ h5

/-- Bounded automorphisms. -/
theorem QuaternionBundle.IsEquivalence.carry_carry (h : F.IsTurn F U b) (h' : F'.IsTurn F' U' b') :
    h'.carry (e.carry A) = e.carry (h.carry A) :=
  funext fun x => e.carry_add hU hA h.isBundleMap h'.isBundleMap x

end

variable [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [MeasurableSpace E']
  [BorelSpace E'] [MeasurableSpace N] [BorelSpace N] {T : MetricFrame I M 4}
  {T' : MetricFrame I' N 4} {F : QuaternionBundle T} {F' : QuaternionBundle T'} {Λ : Type*}
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] {P : Family F Λ} {C : Set M} {b : M → FormSpace}
  {b' : N → FormSpace}

/-- **The image of a family** which an automorphism keeps. -/
theorem Family.keeps_carry (hP : P.IsWithin C) (e : F'.IsEquivalence F j V K) (hC : IsClosed C)
    (hK : ∀ x ∈ K, j x ∉ C) {h : F.IsTurn F U b} (h' : F'.IsTurn F' U' b')
    (hU : ∀ x q, V x (U' x q) = U (j x) (V x q)) {l : Λ} (hl : h.Keeps (P.term l)) :
    h'.Keeps ((P.carry hP e hC hK).term l) := by
  intro A hA x
  obtain ⟨A, rfl⟩ := e.carry.surjective A
  rw [e.isConnection_carry] at hA
  rw [e.carry_carry hU hA h h', Family.term_carry hP e hC hK (h.isConnection_carry.2 hA),
    Family.term_carry hP e hC hK hA, hl A hA]
  by_cases hx : x ∈ K
  · rw [hP.term_eq_zero (hK x hx), map_zero, map_zero]
  · have h1 : U (j x) = U' x := LinearIsometryEquiv.ext fun q => by
      have := hU x q
      rw [e.lift_eq hx] at this
      exact this.symm
    rw [h1]

end FurtherProofs.Orbifold
