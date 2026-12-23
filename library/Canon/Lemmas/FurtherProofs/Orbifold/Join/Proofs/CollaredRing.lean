/-
The product of a closed two-orbifold and the circle as a slice with collars.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Collared
import Canon.Lemmas.FurtherProofs.Orbifold.Join.Proofs.Cross
import Canon.Lemmas.FurtherProofs.Orbifold.Join.RingCollar

/-!
# Products with the circle have collars

The product of a closed two-orbifold `S` and the circle is a closed three-orbifold with collars of
two copies of `S`.  In polar coordinates the cylinder over it is the product of `S` and the
punctured plane, so the area form of `S` is a two-form on the cylinder.

## Main result

* `FurtherProofs.Orbifold.Join.IsRingSymmetry.exists_isCollared`
-/

open scoped Manifold Quaternion Topology
open Set Module Filter

noncomputable section

namespace FurtherProofs.Orbifold.Join

open OrbifoldSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
  [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {S : Type} [TopologicalSpace S] [Nonempty S]
  [OrbifoldSpace J S] {TS : MetricFrame J S 2} {G : QuaternionBundle TS}

/-- **Polar coordinates** of the cylinder over the product. -/
private theorem exists_polarMap [OrbifoldSpace (𝓡 3) (S × Circle)]
    {T : MetricFrame (𝓡 3) (S × Circle) 3} {F : QuaternionBundle T} (hF : ∀ p,
      G.cylinder.AgreesAt F.toMetricBundle (fun p => (p.2, Circle.exp (-(2 * Real.pi * p.1)))) p) :
    ∃ e : OpenPartialHomeomorph (ℝ × (S × Circle)) (ℝ × ℝ × S), e.source = univ ∧
      (∀ p, e p = ring id p) ∧ T.cylinder.IsPositive TS.cylinder.cylinder e := by
  obtain ⟨e, hs, he, hT, -⟩ := MetricBundle.exists_isCovered_of_isCoveredAt
    (F' := F.toMetricBundle.cylinder) (F := G.toMetricBundle.cylinder.cylinder) (f := ring id)
    (U := fun _ => .refl ℝ ℍ[ℝ]) isOpen_univ
    (fun p _ q _ h => Prod.ext (eq_of_ring_eq h).1 (eq_of_ring_eq h).2) fun p _ => by
      obtain ⟨θ, h1, h2⟩ := exists_angle hF (((MetricBundle.AgreesAlong.refl
        F.toMetricBundle).agreesAt (mem_univ p.2)).isCoveredAt)
      exact isCoveredAt_ring h1 h2
  exact ⟨e, hs, he, hT⟩

variable [J.Boundaryless] [T2Space S] [CompactSpace S] {η : Type} [Fintype η] [DecidableEq η]
  {K : η → FloerSlice} {SK : ∀ j, (K j).Symmetry} {k : ∀ j, (K j).Space → S × Circle}
  {n : ∀ j, (K j).Space → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}

/-- **The product of `S` and the circle** has collars of two copies of `S`. -/
theorem IsRingSymmetry.exists_isCollared (h : IsRingSymmetry G SK k n) (hE : finrank ℝ E = 2)
    (hS : ∀ s : S, lift s ∈ (regular : Set (Cover J S))) :
    ∃ (_ : OrbifoldSpace (𝓡 3) (S × Circle)) (T : MetricFrame (𝓡 3) (S × Circle) 3)
      (F : QuaternionBundle T) (w : Bool → OpenPartialHomeomorph (ℝ × S) (S × Circle))
      (α : ℝ × (S × Circle) → Matrix (Fin 4) (Fin 4) ℝ), IsCollared G F w SK k n α := by
  obtain ⟨_, T, F, hF⟩ := exists_ring hE G
  obtain ⟨w, hw, hwF, hw1, hw0⟩ := exists_ringPair hF
  obtain ⟨e, hes, he, heT⟩ := exists_polarMap hF
  obtain ⟨α, hα, hα'⟩ := heT.exists_isPulledBackAt hes (isOrientingForm_areaForm (TS := TS))
  refine ⟨_, T, F, w, α, hw, hwF, h.isRing.isDivision hF, fun j => (h.group_eq j).trans ?_, hα,
    fun o p => ?_, fun j p => ?_⟩
  · simp only [hw0]
  · have h1 := (agreesAlong_tube (hwF o)).isPositive
    have h2 (q : ℝ × ℝ × S) : q ∈ (tube (w o)).source := ⟨mem_univ _, hw.mem_source o q.2⟩
    refine (isPulledBackAt_areaForm hS (h1.trans heT) ⟨h2 p, hes.ge trivial⟩ (.of_forall fun q =>
      ?_)).of_trans (hα' _) (h2 p) h1 heT isOrientingForm_areaForm
    exact (congrArg (fun q => q.2.2) (he (tube (w o) q))).trans (congrArg Prod.fst (hw1 o q.2))
  · have h1 : e (Prod.map id (k j) p) = ring (k j) p := he _
    have h2 := (hα' (Prod.map id (k j) p)).symm (b := α) (hes.ge trivial) heT
      isOrientingForm_areaForm
    rw [h1] at h2
    refine ((h.isFormNear j p).comp (i := e.symm) (h.isRing.isCoveredAt_ring j p).continuousAt
      (h1 ▸ e.map_source (hes.ge trivial)) heT.symm h2).congr (.of_forall fun q => ?_)
    exact (congrArg e.symm (he (Prod.map id (k j) q)).symm).trans (e.left_inv (hes.ge trivial))

end FurtherProofs.Orbifold.Join
