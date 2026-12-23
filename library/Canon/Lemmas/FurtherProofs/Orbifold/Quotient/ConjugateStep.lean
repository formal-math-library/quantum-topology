/-
Quotients of symmetric sums as cobordisms.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.MovedSum
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.SumEnds
import Canon.Lemmas.FurtherProofs.Orbifold.Singular

/-!
# Quotients of symmetric sums as cobordisms

A four-manifold is the sum of a cylinder and the projective plane, with an involution which is
complex conjugation on the side of the plane.  The quotient is a cobordism from the quotient of the
slice to itself.

## Main definition

* `FurtherProofs.Orbifold.ConjugateStep N m`: such cobordisms, with their metrics and bundles.

## Main results

* `FurtherProofs.Orbifold.OrbifoldSpace.IsInvolution.proj_mem_singularSet_iff`: the singular
  points of a quotient by an involution.
* `FurtherProofs.Orbifold.IsSymmetricSum.exists_conjugateStep`: quotients of symmetric sums.
-/

open scoped Manifold ContDiff Topology Quaternion
open Set Manifold
open Kirby (ProjectivePlane)
open FurtherProofs.InstantonKnot (CircleSum latitudeFrame latitudeMap)

noncomputable section

namespace FurtherProofs.Orbifold

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X]

/-- **The quotient of a sum of a cylinder and the projective plane** by an involution `m`, as a
cobordism from the slice `N` to itself. -/
structure ConjugateStep (N : SliceDatum (𝓡 3)) [CompactSpace (Cover (𝓡 3) N.Slice)]
    (m : Move I X) where
  /-- The metric. -/
  frame : MetricFrame I X 4
  /-- The bundle. -/
  bundle : QuaternionBundle frame
  isMoving : bundle.IsMoving m
  /-- The sum. -/
  sum : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi
  size_lt_one : sum.size 2 < 1
  isConjugateSum : IsConjugateSum bundle N.onCover m sum
  /-- The ends. -/
  ends : bundle.Cobordism (fun _ : Fin 1 => N) fun _ : Fin 1 => N
  /-- Each point is joined to the ends inside its stratum. -/
  exists_isPreconnected (x : X) : ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧
    (∃ y ∈ C, 0 < ends.time y) ∧ ∀ y ∈ C, y ∈ singularSet I X ↔ x ∈ singularSet I X
  /-- The ends of the manifold. -/
  coverEnds : bundle.onCover.Cobordism (fun _ : Fin 1 => N.onCover) fun _ : Fin 1 => N.onCover
  coverEnds_inl (p : ℝ × N.onCover.Slice) :
    (coverEnds.endAt (.inl 0)).map p = sum.outer (p.1 - 1, p.2)
  coverEnds_inr (p : ℝ × N.onCover.Slice) :
    (coverEnds.endAt (.inr 0)).map p = sum.outer (p.1 + 1, p.2)
  exists_isBelow : ∃ W : bundle.onCover.Ends
    (fun k => (Sum.elim (fun _ : Fin 1 => N) (fun _ : Fin 1 => N) k).onCover)
      (Sum.elim (fun _ => -1) fun _ => 1), ends.IsBelow W ∧ coverEnds.IsReindexed W (Equiv.refl _)

variable {N : SliceDatum (𝓡 3)} [CompactSpace (Cover (𝓡 3) N.Slice)]
  {m' : Move (𝓡 3) N.Slice} {m : Move I X}
  {s' : Finset (Move (𝓡 3) N.Slice)} {s : Finset (Move I X)}
  {S : CircleSum N.onCover.Slice ProjectivePlane (Cover I X) (latitudeMap (1 / 2)) Real.pi}

/-- The singular points of a quotient by an involution lie below the fixed points. -/
theorem OrbifoldSpace.IsInvolution.proj_mem_singularSet_iff [I.Boundaryless]
    (h : OrbifoldSpace.IsInvolution s m) {y : Cover I X} :
    proj y ∈ singularSet I X ↔ move m y = y := by
  have hc : Continuous (move m : Cover I X → Cover I X) :=
    continuousOn_univ.1 (h.source_eq ▸ (move m).continuousOn)
  rw [proj_mem_singularSet]
  constructor
  · intro h1
    by_contra hne
    obtain ⟨A, B, hA, hB, hyA, hyB, hAB⟩ := t2_separation hne
    refine h1 (B ∩ move m ⁻¹' A) ((hB.inter (hA.preimage hc)).mem_nhds ⟨hyB, hyA⟩)
      fun u hu v hv huv => ?_
    obtain h2 | h2 := h.eq_or_eq_move huv
    · exact h2.symm
    · exact (disjoint_left.1 hAB hu.2 (h2 ▸ hv.1)).elim
  · intro hy W hW hi
    obtain ⟨u, hu, hu'⟩ := (dense_regular (I := I) (X := X)).inter_nhds_nonempty
      (Filter.inter_mem hW (hc.continuousAt (x := y) (hy.symm ▸ hW)))
    exact h.move_ne hu (hi hu'.2 hu'.1 (h.proj_move u))

/-- **The quotient of a symmetric sum** with the bundle `F`, which has the property `p`. -/
theorem IsSymmetricSum.exists_conjugateStep [I.Boundaryless] [T2Space X]
    (h : IsSymmetricSum m' m S) (hs : OrbifoldSpace.IsInvolution s m)
    (hs' : OrbifoldSpace.IsInvolution s' m') (hNm : N.bundle.IsMoving m') {T : MetricFrame I X 4}
    {F : QuaternionBundle T} (hF : IsConjugateSum F N.onCover m S)
    {j : OpenPartialHomeomorph (ℝ × N.Slice) X}
    (hj : N.bundle.cylinder.toMetricBundle.IsIdentification F.toMetricBundle j)
    (hjs : j.source = (fun q => (q.1, proj q.2)) '' S.outer.source)
    (hjS : ∀ q ∈ S.outer.source, j (q.1, proj q.2) = proj (S.outer q)) (hS : S.size 2 < 1)
    (hK : ∀ r, ∃ K, IsCompact K ∧ (S.outer '' {q | r < |q.1|})ᶜ ⊆ K)
    (hC : ∀ (r : ℝ) (x : Cover I X), ∃ C : Set (Cover I X), IsPreconnected C ∧ x ∈ C ∧
      (∃ q ∈ S.outer.source, r < q.1 ∧ S.outer q ∈ C) ∧ ∀ y ∈ C, move m y = y ↔ move m x = x)
    {p : ∀ T : MetricFrame I X 4, QuaternionBundle T → Prop} (hp : p T F) :
    ∃ Q : ConjugateStep N m, Q.sum = S ∧ p Q.frame Q.bundle := by
  obtain ⟨W, W', W₁, hW, hW₁, hW0, hW1, hW2, hW3⟩ := exists_isBelow_of_circleSum hs
    hF.isIdentification hj hjs hjS hS hK
  refine ⟨⟨T, F, h.isMoving hF hs hs' hNm, S, hS, hF, W, fun x => ?_, W₁, hW2, hW3, W', hW, hW₁⟩,
    rfl, hp⟩
  obtain ⟨C, h1, h2, ⟨q, hq, hq1, hqC⟩, h3⟩ := hC 1 (lift x)
  refine ⟨proj '' C, h1.image _ continuous_proj.continuousOn, ⟨_, h2, proj_lift x⟩,
    ⟨_, mem_image_of_mem _ hqC, ?_⟩, ?_⟩
  · let p : ℝ × N.Slice := (q.1 - 1, proj q.2)
    have h5 : (W.endAt (.inr 0)).map p = proj (S.outer q) :=
      (hW1 p).trans ((congrArg (fun t => j (t, proj q.2)) (sub_add_cancel q.1 1)).trans (hjS q hq))
    have h6 : 0 < (1 : ℝ) * p.1 := by simpa [p] using hq1
    exact h5 ▸ h6.trans_eq (W.isEndSystem.apply_map (.inr 0) p
      (((W.endAt (.inr 0)).mem_source_map p).2 h6)).symm
  · rintro _ ⟨y, hy, rfl⟩
    rw [hs.proj_mem_singularSet_iff, h3 y hy, ← hs.proj_mem_singularSet_iff, proj_lift]

end FurtherProofs.Orbifold
