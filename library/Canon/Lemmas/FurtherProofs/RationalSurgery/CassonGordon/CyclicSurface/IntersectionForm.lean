/-
The intersection form of the square of the triangulated Fermat surface.
-/
import Canon.Lemmas.CassonGordon.CyclicSurface.ProductSpan
import Canon.Lemmas.CassonGordon.CyclicSurface.Vanishing
import Canon.Lemmas.FurtherProofs.RationalSurgery.Duality.Oriented.SelfPairing
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularCohomology.RingMap
import Canon.Lemmas.FurtherProofs.RationalSurgery.SingularCohomology.SphereFactor

/-!
# The intersection form of the square of the Fermat surface

The form is the evaluation of the cup product.  Hence the two top classes span a hyperbolic plane,
orthogonal to the products of classes of degree one, on which the form is the negative product of
the forms of the two factors.

## Main results

* `AlgebraicTopology.Oriented.exists_evaluation`: the form is an evaluation of cup products.
* `Knot.CassonGordon.CyclicSurface.exists_formula_selfPairing`: the formulas.
-/

open Set Function AlgebraicTopology FurtherProofs.RationalSurgery.AlgebraicTopology DirectSum

noncomputable section

namespace FurtherProofs.RationalSurgery.AlgebraicTopology

variable {X : Type} [TopologicalSpace X]

/-- The cup product of two classes as an element of the ring. -/
theorem of_cupProductB {R : Type} [CommRing R] {i j : ℕ} (a : singularCohomologyB R X R i)
    (b : singularCohomologyB R X R j) :
    DirectSum.of (fun k => singularCohomologyB R X R k) i a *
        DirectSum.of (fun k => singularCohomologyB R X R k) j b =
      DirectSum.of (fun k => singularCohomologyB R X R k) (i + j)
        (cupProductB (LinearMap.mul R R) a b) :=
  DirectSum.of_mul_of _ _

/-- Classes of degree one anticommute. -/
theorem of_one_mul_of_one {R : Type} [CommRing R] (a b : singularCohomologyB R X R 1) :
    DirectSum.of (fun k => singularCohomologyB R X R k) 1 a *
        DirectSum.of (fun k => singularCohomologyB R X R k) 1 b =
      -(DirectSum.of (fun k => singularCohomologyB R X R k) 1 b *
        DirectSum.of (fun k => singularCohomologyB R X R k) 1 a) := by
  have hf : (LinearMap.mul R R).flip = LinearMap.mul R R :=
    LinearMap.ext fun x => LinearMap.ext fun y => mul_comm y x
  have key := gradedMonoid_mk_cupProductB_comm (LinearMap.mul R R) a b
  rw [hf, show ((-1 : ℤ) ^ (1 * 1)) = -1 by norm_num, neg_one_zsmul] at key
  rw [of_cupProductB, of_cupProductB, ← map_neg]
  exact DirectSum.of_eq_of_gradedMonoid_eq key

namespace Oriented

/-- **The form of a compact manifold evaluates cup products.** -/
theorem exists_evaluation {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M] {k : ℕ}
    {O : singularChain M (k + k) → M → Prop} (hO : IsOrientation O) :
    ∃ μ : singularCohomologyB ℚ M ℚ (k + k) →ₗ[ℚ] ℚ, ∀ x y : singularCohomologyB ℚ M ℚ k,
      selfPairing hO rfl x y = μ (cupProductB (LinearMap.mul ℚ ℚ) x y) := by
  obtain ⟨z, hz⟩ := exists_isOrientedFundamentalChain hO isCompact_univ
  have hdz : singularChainBoundary M (k + k) z = 0 := by
    have h : singularChainBoundary M (k + k) z ∈ singularChainsIn M (univ : Set M)ᶜ (k + k - 1) :=
      hz.1
    exact eq_zero_of_mem_singularChainsIn_of_disjoint (by simp) h h
  let ev : singularCochain M ℚ (k + k) →ₗ[ℚ] ℚ :=
    { toFun := fun φ => Finsupp.linearCombination ℤ φ z
      map_add' := fun φ ψ => linearCombination_add_cochain _ _ _
      map_smul' := fun c φ => by
        rw [RingHom.id_apply, linearCombination_smul_cochain, smul_eq_mul] }
  refine ⟨Submodule.liftQ _ (ev.comp (singularCocyclesB ℚ M ℚ (k + k)).subtype) fun φ hφ => ?_,
    fun x y => ?_⟩
  · have h : φ.1 ∈ coboundariesOn (univ : Set M) (k + k) := by
      rw [coboundariesOn_univ]
      exact hφ
    exact linearCombination_eq_zero_of_mem_coboundariesOn h
      ((mem_singularChainsIn_iff z).2 fun _ _ _ => mem_univ _) hdz
  · obtain ⟨φ, hφ, rfl⟩ := exists_cocycleClass_eq x
    obtain ⟨ψ, hψ, rfl⟩ := exists_cocycleClass_eq y
    rw [selfPairing_mk_eq hO rfl hφ hψ isCompact_univ (fun σ hσ => by
      rw [compl_univ] at hσ
      exact (hσ (stdSimplex.vertex 0)).elim) hz]
    rfl

end Oriented

end FurtherProofs.RationalSurgery.AlgebraicTopology

namespace FurtherProofs.RationalSurgery.Knot.CassonGordon.CyclicSurface

open _root_.Knot.CassonGordon _root_.Knot.CassonGordon.CyclicSurface

variable {N : ℕ} [NeZero N] [Fact (1 < N)]

/-- The top class of the first factor. -/
def fstTop : singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2 :=
  singularCohomologyB.map ℚ ℚ 2 ContinuousMap.fst topClass

/-- The top class of the second factor. -/
def sndTop : singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ 2 :=
  singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd topClass

omit [NeZero N] [Fact (1 < N)] in
/-- Products of classes of one factor, in the ring of the square. -/
theorem map_mul_map {f : C(CyclicSurface N × CyclicSurface N, CyclicSurface N)} {i j : ℕ}
    (a : singularCohomologyB ℚ (CyclicSurface N) ℚ i)
    (b : singularCohomologyB ℚ (CyclicSurface N) ℚ j) :
    DirectSum.of (fun k => singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ k) i
        (singularCohomologyB.map ℚ ℚ i f a) *
      DirectSum.of (fun k => singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ k) j
        (singularCohomologyB.map ℚ ℚ j f b) =
      DirectSum.of (fun k => singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ k) (i + j)
        (singularCohomologyB.map ℚ ℚ (i + j) f (cupProductB (LinearMap.mul ℚ ℚ) a b)) := by
  rw [of_cupProductB, singularCohomologyB.map_cupProductB]

/-- The class of degree `k` of the square, in the ring. -/
@[reducible] def squareClass (k : ℕ) :
    singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ k →ₗ[ℚ]
      ⨁ i, singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ i :=
  DirectSum.lof ℚ ℕ (fun i => singularCohomologyB ℚ (CyclicSurface N × CyclicSurface N) ℚ i) k

omit [NeZero N] [Fact (1 < N)] in
/-- A product of classes of the two factors, in the ring. -/
theorem squareClass_crossClass (x y : singularCohomologyB ℚ (CyclicSurface N) ℚ 1) :
    squareClass 2 (crossClass x y) =
      squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.fst x) *
        squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.snd y) :=
  (of_cupProductB (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.fst x)
    (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.snd y)).symm

/-- The product of two products of classes of the two factors. -/
theorem crossClass_mul_crossClass (x y x' y' : singularCohomologyB ℚ (CyclicSurface N) ℚ 1) :
    squareClass 2 (crossClass x y) * squareClass 2 (crossClass x' y') =
      (-(totalDegree (cupProductB (LinearMap.mul ℚ ℚ) x x') *
        totalDegree (cupProductB (LinearMap.mul ℚ ℚ) y y'))) •
          (squareClass 2 fstTop * squareClass 2 sndTop) := by
  have hone : ∀ (f : C(CyclicSurface N × CyclicSurface N, CyclicSurface N))
      (a a' : singularCohomologyB ℚ (CyclicSurface N) ℚ 1),
      squareClass 1 (singularCohomologyB.map ℚ ℚ 1 f a) *
          squareClass 1 (singularCohomologyB.map ℚ ℚ 1 f a') =
        totalDegree (cupProductB (LinearMap.mul ℚ ℚ) a a') •
          squareClass 2 (singularCohomologyB.map ℚ ℚ 2 f topClass) := fun f a a' => by
    rw [← map_smul, ← map_smul, ← eq_totalDegree_smul_topClass]
    exact map_mul_map a a'
  have hanti : squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.snd y) *
      squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.fst x') =
      -(squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.fst x') *
        squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.snd y)) :=
    of_one_mul_of_one _ _
  rw [squareClass_crossClass, squareClass_crossClass, mul_assoc,
    ← mul_assoc (squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.snd y)), hanti,
    neg_mul, mul_neg, mul_assoc, ← mul_assoc, hone, hone, smul_mul_smul_comm, ← neg_smul]
  rfl

/-- **The intersection form of the square.** -/
theorem exists_formula_selfPairing
    {O : singularChain (CyclicSurface N × CyclicSurface N) 4 →
      CyclicSurface N × CyclicSurface N → Prop} (hO : IsOrientation O) :
    ∃ κ : ℚ, κ ≠ 0 ∧
      (∀ x y x' y', Oriented.selfPairing hO (rfl : 2 + 2 = 4) (crossClass x y) (crossClass x' y') =
        -κ * totalDegree (cupProductB (LinearMap.mul ℚ ℚ) x x') *
          totalDegree (cupProductB (LinearMap.mul ℚ ℚ) y y')) ∧
      (∀ x y, Oriented.selfPairing hO (rfl : 2 + 2 = 4) fstTop (crossClass x y) = 0 ∧
        Oriented.selfPairing hO (rfl : 2 + 2 = 4) sndTop (crossClass x y) = 0) ∧
      Oriented.selfPairing hO (rfl : 2 + 2 = 4) fstTop fstTop = 0 ∧
      Oriented.selfPairing hO (rfl : 2 + 2 = 4) sndTop sndTop = 0 ∧
      Oriented.selfPairing hO (rfl : 2 + 2 = 4) fstTop sndTop = κ := by
  let P := CyclicSurface N × CyclicSurface N
  obtain ⟨μ, hμ⟩ := Oriented.exists_evaluation (k := 2) hO
  -- evaluate through the ring
  have hB : ∀ (a b : singularCohomologyB ℚ P ℚ 2) (c : singularCohomologyB ℚ P ℚ (2 + 2)),
      squareClass 2 a * squareClass 2 b = squareClass (2 + 2) c →
        Oriented.selfPairing hO (rfl : 2 + 2 = 4) a b = μ c := fun a b c h => by
    rw [hμ]
    exact congrArg μ (DirectSum.of_injective (2 + 2) ((of_cupProductB a b).symm.trans h))
  set κ := Oriented.selfPairing hO (rfl : 2 + 2 = 4) (fstTop (N := N)) sndTop with hκ
  have hκc : κ = μ (cupProductB (LinearMap.mul ℚ ℚ) (fstTop (N := N)) sndTop) := hμ _ _
  have h3 : ∀ z : singularCohomologyB ℚ (CyclicSurface N) ℚ (2 + 1), z = 0 := fun z =>
    cohomology_eq_zero (m := 0) z
  have h4 : ∀ z : singularCohomologyB ℚ (CyclicSurface N) ℚ (2 + 2), z = 0 := fun z =>
    cohomology_eq_zero (m := 1) z
  have hpp : ∀ x y x' y',
      Oriented.selfPairing hO (rfl : 2 + 2 = 4) (crossClass x y) (crossClass x' y') =
        -κ * totalDegree (cupProductB (LinearMap.mul ℚ ℚ) x x') *
          totalDegree (cupProductB (LinearMap.mul ℚ ℚ) y y') := fun x y x' y' => by
    rw [hB _ _ ((-(totalDegree (cupProductB (LinearMap.mul ℚ ℚ) x x') *
        totalDegree (cupProductB (LinearMap.mul ℚ ℚ) y y'))) •
          cupProductB (LinearMap.mul ℚ ℚ) (fstTop (N := N)) sndTop) ?_, map_smul, ← hκc,
      smul_eq_mul]
    · ring
    rw [crossClass_mul_crossClass, map_smul]
    exact congrArg _ (of_cupProductB _ _)
  have hzero2 : ∀ (f : C(P, CyclicSurface N)) (a : singularCohomologyB ℚ (CyclicSurface N) ℚ 1),
      squareClass 2 (singularCohomologyB.map ℚ ℚ 2 f topClass) *
        squareClass 1 (singularCohomologyB.map ℚ ℚ 1 f a) = 0 := fun f a =>
    (map_mul_map _ _).trans (by rw [h3 (cupProductB _ topClass a), map_zero, map_zero])
  have hzero4 : ∀ f : C(P, CyclicSurface N),
      squareClass 2 (singularCohomologyB.map ℚ ℚ 2 f topClass) *
        squareClass 2 (singularCohomologyB.map ℚ ℚ 2 f topClass) = squareClass (2 + 2) 0 :=
    fun f => (map_mul_map _ _).trans (by
      rw [h4 (cupProductB _ topClass topClass), map_zero, map_zero, map_zero])
  have hfc : ∀ x y, Oriented.selfPairing hO (rfl : 2 + 2 = 4) fstTop (crossClass x y) = 0 :=
    fun x y => by
      rw [hB _ _ 0 ?_, map_zero]
      rw [squareClass_crossClass, ← mul_assoc, fstTop, hzero2, zero_mul, map_zero]
  have hsc : ∀ x y, Oriented.selfPairing hO (rfl : 2 + 2 = 4) sndTop (crossClass x y) = 0 :=
    fun x y => by
      rw [hB _ _ 0 ?_, map_zero]
      have hc : Commute (squareClass 2 (sndTop (N := N)))
          (squareClass 1 (singularCohomologyB.map ℚ ℚ 1 ContinuousMap.fst x)) :=
        commute_of_even ℚ (by decide) _ _
      rw [squareClass_crossClass, ← mul_assoc, hc.eq, mul_assoc, sndTop, hzero2, mul_zero,
        map_zero]
  have hff : Oriented.selfPairing hO (rfl : 2 + 2 = 4) (fstTop (N := N)) fstTop = 0 := by
    exact (hB _ _ 0 (hzero4 _)).trans (map_zero μ)
  have hss : Oriented.selfPairing hO (rfl : 2 + 2 = 4) (sndTop (N := N)) sndTop = 0 := by
    exact (hB _ _ 0 (hzero4 _)).trans (map_zero μ)
  refine ⟨κ, fun h0 => ?_, hpp, fun x y => ⟨hfc x y, hsc x y⟩, hff, hss, rfl⟩
  -- otherwise the top class of the second factor would be orthogonal to everything
  have hzero : sndTop (N := N) = 0 := by
    refine Oriented.eq_zero_of_selfPairing hO (by norm_num) (rfl : 2 + 2 = 4) fun z => ?_
    obtain ⟨a, b, x, rfl⟩ := exists_eq_combination z
    rw [← fstTop, ← sndTop, map_add, map_add, map_smul, map_smul, map_sum, hss,
      (Oriented.selfPairing_isSymm hO (rfl : 2 + 2 = 4) (by decide)).eq, ← hκ, h0,
      Finset.sum_eq_zero fun u _ => hsc _ _]
    simp
  obtain ⟨p⟩ := (instPathConnectedSpace (N := N)).nonempty
  have h := congrArg (fun z => totalDegree (singularCohomologyB.map ℚ ℚ 2 (slice p) z)) hzero
  simp only [sndTop, map_zero] at h
  rw [← LinearMap.comp_apply (singularCohomologyB.map ℚ ℚ 2 (slice p))
    (singularCohomologyB.map ℚ ℚ 2 ContinuousMap.snd), ← singularCohomologyB.map_comp,
    snd_comp_slice, singularCohomologyB.map_id, LinearMap.id_apply, totalDegree_topClass] at h
  exact one_ne_zero h

end FurtherProofs.RationalSurgery.Knot.CassonGordon.CyclicSurface
