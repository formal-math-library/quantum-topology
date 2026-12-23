import Canon.Lemmas.Duality.CupPairingInvariance
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.Components.FundamentalCycle
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.CupSquare
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.NegativeDefiniteFilling.SecondBetti
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.RelativeCohomology.Forget
import Mathlib.AlgebraicGeometry.EllipticCurve.Jacobian.Basic
import Mathlib.Order.CompletePartialOrder
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.Tactic.FindSyntax

/-!
# The form of a disjoint union

Let a compact oriented four-manifold be the union of finitely many disjoint open pieces.  Its
relative classes are families of relative classes of the pieces, squares add up, each piece of a
negative definite manifold is negative definite, and second Betti numbers add up.

## Main results

* `FurtherProofs.DInvariant.FloerAnalysis.IsCupSquare.exists_sum_pieces`: squares add up.
* `FurtherProofs.DInvariant.FloerAnalysis.IsNegativeDefinite.piece`: the pieces of a negative
  definite manifold.
* `FurtherProofs.DInvariant.FloerAnalysis.isRelativeRestrictionBijective_piece`: unique relative
  lifts on a piece.
* `FurtherProofs.DInvariant.FloerAnalysis.finrank_eq_sum_pieces`: second Betti numbers add up. -/

open scoped Manifold ContDiff

open Set TopologicalSpace AlgebraicTopology FurtherProofs.DInvariant.AlgebraicTopology

noncomputable section

namespace FurtherProofs.DInvariant.FloerAnalysis

open _root_.FloerAnalysis

section Space

variable {R : Type} [CommRing R] {A : Type} [AddCommGroup A] [Module R A]
  {X : Type} [TopologicalSpace X] {ι : Type*} [Fintype ι] {U : ι → Opens X}
  (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)

include hd hc in
/-- Restriction to the pieces is bijective, relative to any sets equal to the traces of `T`. -/
theorem bijective_pieces_of_eq (T : Set X) (m : ℕ) {S : ∀ i, Set (U i)}
    (hS : ∀ i, S i = Subtype.val ⁻¹' T) (hm : ∀ i, MapsTo (opensInclusion (U i)) (S i) T) :
    Function.Bijective (LinearMap.pi fun i =>
      relativeCohomology.map R A (m + 1) (opensInclusion (U i)) (hm i) :
        relativeCohomology R X A T (m + 1) →ₗ[R] ∀ i, relativeCohomology R (U i) A (S i) (m + 1)) := by
  obtain rfl : S = fun i => Subtype.val ⁻¹' T := funext hS
  exact bijective_piecesRestrict hd hc T m

include hd hc in
/-- The absolute classes of a space are the families of those of its pieces. -/
theorem bijective_pieces_singularCohomologyB (m : ℕ) :
    Function.Bijective (LinearMap.pi fun i =>
      singularCohomologyB.map R A (m + 1) (opensInclusion (U i)) :
        singularCohomologyB R X A (m + 1) →ₗ[R] ∀ i, singularCohomologyB R (U i) A (m + 1)) := by
  have h := bijective_piecesRestrict (R := R) (A := A) hd hc ∅ m
  have he : ∀ i, Function.Bijective
      (relativeCohomology.forget R (U i) A (Subtype.val ⁻¹' (∅ : Set X)) (m + 1)) := fun i =>
    relativeCohomology.forget_empty_bijective R A preimage_empty _
  have hX := relativeCohomology.forget_empty_bijective R A (rfl : (∅ : Set X) = ∅) (m + 1)
  refine ⟨fun a b hab => ?_, fun a => ?_⟩
  · obtain ⟨a, rfl⟩ := hX.2 a
    obtain ⟨b, rfl⟩ := hX.2 b
    refine congrArg _ (h.1 (funext fun i => (he i).1 ?_))
    rw [piecesRestrict_apply, piecesRestrict_apply, forget_map_opensInclusion,
      forget_map_opensInclusion]
    exact congrFun hab i
  · choose a' ha' using fun i => (he i).2 (a i)
    obtain ⟨c, rfl⟩ := h.2 a'
    exact ⟨relativeCohomology.forget R X A ∅ (m + 1) c,
      funext fun i => (forget_map_opensInclusion c i).symm.trans (ha' i)⟩

end Space

variable {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X] {ι : Type*} {U : ι → Opens X}

omit [T2Space X] [CompactSpace X] in
/-- The boundary of an open piece maps into the boundary. -/
theorem mapsTo_boundary_piece (i : ι) :
    MapsTo (opensInclusion (U i)) ((𝓡∂ 4).boundary (U i)) ((𝓡∂ 4).boundary X) := fun _ hy =>
  ModelWithCorners.isBoundaryPoint_iff_isBoundaryPoint_val.1 hy

variable [IsManifold (𝓡∂ 4) ∞ X] [Fintype ι]
  (hd : Pairwise fun i j => Disjoint (U i : Set X) (U j)) (hc : ∀ x, ∃ i, x ∈ U i)

omit [T2Space X] [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold (𝓡∂ 4) ∞ X]
  [Fintype ι] in
include hd hc in
/-- A piece of a compact space is compact. -/
theorem compactSpace_piece (i : ι) : CompactSpace (U i) :=
  isCompact_iff_compactSpace.1 (Manifold.isClopen_of_pairwise_disjoint U hd hc i).1.isCompact

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 4) ∞ X] in
include hd hc in
/-- The rational classes relative to the boundary are the families of those of the pieces. -/
theorem bijective_pieces_boundary :
    Function.Bijective (LinearMap.pi fun i =>
      relativeCohomology.map ℚ ℚ 2 (opensInclusion (U i)) (mapsTo_boundary_piece i) :
        relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2 →ₗ[ℚ]
          ∀ i, relativeCohomology ℚ (U i) ℚ ((𝓡∂ 4).boundary (U i)) 2) :=
  bijective_pieces_of_eq hd hc _ 1 (fun _ => ModelWithCorners.boundary_open) _

omit [T2Space X] [CompactSpace X] [IsManifold (𝓡∂ 4) ∞ X] in
include hd hc in
/-- Unique relative lifts pass to the pieces. -/
theorem isRelativeRestrictionBijective_piece
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2) (i : ι) :
    IsRelativeRestrictionBijective ℚ (U i) ℚ ((𝓡∂ 4).boundary (U i)) 2 := by
  classical
  have hB := bijective_pieces_boundary hd hc
  have hA := bijective_pieces_singularCohomologyB (R := ℚ) (A := ℚ) hd hc 1
  have hcomm : ∀ (a : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) (j : ι),
      relativeCohomology.forget ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2
          (relativeCohomology.map ℚ ℚ 2 (opensInclusion (U j)) (mapsTo_boundary_piece j) a) =
        singularCohomologyB.map ℚ ℚ 2 (opensInclusion (U j))
          (relativeCohomology.forget ℚ X ℚ ((𝓡∂ 4).boundary X) 2 a) := fun a j => by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ a
    rfl
  refine ⟨(injective_iff_map_eq_zero _).2 fun b hb0 => ?_, fun c => ?_⟩
  · obtain ⟨a, ha⟩ := hB.2 (Pi.single i b)
    have hai : ∀ j, relativeCohomology.map ℚ ℚ 2 (opensInclusion (U j))
        (mapsTo_boundary_piece j) a = Pi.single (M := fun j =>
          relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) i b j := congrFun ha
    have h0 : relativeCohomology.forget ℚ X ℚ ((𝓡∂ 4).boundary X) 2 a = 0 :=
      (injective_iff_map_eq_zero _).1 hA.1 _ (funext fun j => by
        refine (hcomm a j).symm.trans ?_
        rw [hai]
        by_cases hji : j = i
        · subst hji
          rw [Pi.single_eq_same, hb0]
          rfl
        · rw [Pi.single_eq_of_ne hji, map_zero]
          rfl)
    rw [← Pi.single_eq_same (M := fun j =>
      relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) i b, ← hai i,
      (injective_iff_map_eq_zero _).1 hb.1 a h0, map_zero]
  · obtain ⟨C, hC⟩ := hA.2 (Pi.single i c)
    obtain ⟨a, rfl⟩ := hb.2 C
    exact ⟨_, (hcomm a i).trans ((congrFun hC i).trans (Pi.single_eq_same (M := fun j => singularCohomologyB ℚ (U j) ℚ 2) i c))⟩

omit [IsManifold (𝓡∂ 4) ∞ X] in
include hd hc in
/-- **Second Betti numbers add up.** -/
theorem finrank_eq_sum_pieces
    (hb : IsRelativeRestrictionBijective ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    Module.finrank ℤ (singularCohomologyB ℤ X ℤ 2) =
      ∑ i, Module.finrank ℤ (singularCohomologyB ℤ (U i) ℤ 2) := by
  have := compactSpace_piece hd hc
  have hp := isRelativeRestrictionBijective_piece hd hc hb
  have : ∀ i, Module.Finite ℚ (relativeCohomology ℚ (U i) ℚ ((𝓡∂ 4).boundary (U i)) 2) :=
    fun i => finite_relativeCohomology_boundary (hp i)
  rw [← finrank_relativeCohomology_boundary hb,
    (LinearEquiv.ofBijective _ (bijective_pieces_boundary hd hc)).finrank_eq,
    Module.finrank_pi_fintype]
  exact Finset.sum_congr rfl fun i _ => finrank_relativeCohomology_boundary (hp i)

include hd hc in
/-- The value of the cup square of a relative cocycle is the sum of the values of the cup squares
of its restrictions. -/
theorem cupValue_eq_sum_pieces {oX : Manifold.Orientation (𝓡∂ 4) X}
    {z : singularChain X (2 + 2)} (hz : Manifold.IsFundamentalCycle oX z)
    {zp : ∀ i, singularChain (U i) (2 + 2)}
    (hzp : ∀ i, Manifold.IsFundamentalCycle (oX.restrictOpens (U i)) (zp i))
    (φ : relativeCocycles ℚ X ℚ ((𝓡∂ 4).boundary X) 2) :
    Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2 φ.1 φ.1) z =
      ∑ i, Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℚ ℚ) 2 2
        (relativeCocycleMap ℚ ℚ 2 (opensInclusion (U i)) (mapsTo_boundary_piece i) φ).1
        (relativeCocycleMap ℚ ℚ 2 (opensInclusion (U i)) (mapsTo_boundary_piece i) φ).1) (zp i) := by
  rw [cupValue_eq_of_mk_eq hz
    (Manifold.IsFundamentalCycle.sum_push_pieces hd hc finrank_euclideanSpace_fin hzp)
    (φ := φ) rfl, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← linearCombination_singularCochainMap_eq (R := ℚ), singularCochainMap_cochainCup]
  rfl

omit [Fintype ι] in
include hd hc in
/-- The pieces of a compact oriented manifold have fundamental cycles. -/
theorem exists_isFundamentalCycle_opens (oX : Manifold.Orientation (𝓡∂ 4) X) :
    ∃ zp : ∀ i, singularChain (U i) (2 + 2),
      ∀ i, Manifold.IsFundamentalCycle (oX.restrictOpens (U i)) (zp i) := by
  have := compactSpace_piece hd hc
  choose zp hzp using fun i =>
    Manifold.exists_isFundamentalCycle_halfSpace (m := 3) (oX.restrictOpens (U i))
  exact ⟨zp, hzp⟩

include hd hc in
/-- **Squares add up over the pieces.** -/
theorem IsCupSquare.exists_sum_pieces {oX : Manifold.Orientation (𝓡∂ 4) X}
    {c : relativeCohomology ℚ X ℚ (∅ : Set X) 2} {q : ℚ} (h : IsCupSquare oX c q) :
    ∃ qp : ι → ℚ, q = ∑ i, qp i ∧ ∀ i, IsCupSquare (oX.restrictOpens (U i))
      (relativeCohomology.map ℚ ℚ 2 (opensInclusion (U i)) (mapsTo_empty _ _) c) (qp i) := by
  obtain ⟨z, φ, hz, rfl, rfl⟩ := h
  obtain ⟨zp, hzp⟩ := exists_isFundamentalCycle_opens hd hc oX
  exact ⟨_, cupValue_eq_sum_pieces hd hc hz hzp φ, fun i =>
    ⟨zp i, relativeCocycleMap ℚ ℚ 2 (opensInclusion (U i)) (mapsTo_boundary_piece i) φ, hzp i,
      rfl, rfl⟩⟩

include hd hc in
/-- **The pieces of a negative definite manifold are negative definite.** -/
theorem IsNegativeDefinite.piece {oX : Manifold.Orientation (𝓡∂ 4) X}
    (hX : IsNegativeDefinite oX) (i : ι) : IsNegativeDefinite (oX.restrictOpens (U i)) := by
  classical
  have := compactSpace_piece hd hc
  obtain ⟨⟨z, hz⟩, hneg⟩ := hX
  obtain ⟨zp, hzp⟩ := exists_isFundamentalCycle_opens hd hc oX
  refine ⟨⟨zp i, hzp i⟩, fun a ha q hq => ?_⟩
  obtain ⟨z', φ', hz', hφ', rfl⟩ := hq
  have hB := bijective_pieces_boundary hd hc
  obtain ⟨b, hb⟩ := hB.2 (Pi.single i a)
  obtain ⟨d, hd'⟩ := hB.2 (Pi.single i (Submodule.Quotient.mk φ'))
  have hb' : ∀ j, relativeCohomology.map ℚ ℚ 2 (opensInclusion (U j)) (mapsTo_boundary_piece j) b =
      Pi.single (M := fun j => relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) i a j :=
    congrFun hb
  obtain ⟨ψ, rfl⟩ := Submodule.Quotient.mk_surjective _ d
  have hψ : ∀ j, (Submodule.Quotient.mk (relativeCocycleMap ℚ ℚ 2 (opensInclusion (U j))
      (mapsTo_boundary_piece j) ψ) :
        relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) = Pi.single (M := fun j =>
          relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) i (Submodule.Quotient.mk φ') j :=
    congrFun hd'
  have hb0 : b ≠ 0 := fun h0 => ha (by
    rw [← Pi.single_eq_same (M := fun j =>
      relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) i a, ← hb', h0, map_zero])
  have hcl : relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _)
      (Submodule.Quotient.mk ψ : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2) =
      relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _) b := by
    refine (bijective_pieces_of_eq hd hc (∅ : Set X) 1 (S := fun _ => ∅)
      (fun _ => preimage_empty.symm) fun _ => mapsTo_empty _ _).1 (funext fun j => ?_)
    have hc' : ∀ e : relativeCohomology ℚ X ℚ ((𝓡∂ 4).boundary X) 2,
        relativeCohomology.map ℚ ℚ 2 (opensInclusion (U j)) (mapsTo_empty _ _)
            (relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id X) (mapsTo_empty _ _) e) =
          relativeCohomology.map ℚ ℚ 2 (ContinuousMap.id (U j)) (mapsTo_empty _ _)
            (relativeCohomology.map ℚ ℚ 2 (opensInclusion (U j)) (mapsTo_boundary_piece j) e) :=
      fun e => by
        obtain ⟨θ, rfl⟩ := Submodule.Quotient.mk_surjective _ e
        rfl
    refine (hc' (Submodule.Quotient.mk ψ)).trans (Eq.trans ?_ (hc' b).symm)
    rw [hb']
    refine (congrArg _ (hψ j)).trans ?_
    by_cases hji : j = i
    · subst hji
      rw [Pi.single_eq_same, Pi.single_eq_same, hφ']
    · rw [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hji]
  have hlt := hneg b hb0 _ ⟨z, ψ, hz, hcl, rfl⟩
  rw [cupValue_eq_sum_pieces hd hc hz hzp ψ,
    Finset.sum_eq_single i (fun j _ hji => ?_) (fun h => absurd (Finset.mem_univ i) h)] at hlt
  · rwa [cupValue_eq_of_mk_eq hz' (hzp i) (φ := φ') ((Pi.single_eq_same (M := fun j =>
      relativeCohomology ℚ (U j) ℚ ((𝓡∂ 4).boundary (U j)) 2) i _).symm.trans (hψ i).symm)]
  · rw [cupValue_eq_of_mk_eq (hzp j) (hzp j) (φ' := 0)
      ((hψ j).trans ((Pi.single_eq_of_ne hji _).trans (Submodule.Quotient.mk_zero _).symm))]
    simp

end FurtherProofs.DInvariant.FloerAnalysis

end
