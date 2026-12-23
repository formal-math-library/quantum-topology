/-
Metrics of the surface of all changes of a cube which are given in the last changes.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.LocalIsometry
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.PrescribedIsometry
import Canon.Lemmas.FurtherProofs.SingularCube.LastChanges

/-!
# Metrics which are given in the last changes of a cube

The surface of all changes of a cube has a metric which is the cylinder over the metric of a link
where and when the balls show its pictures.  In the last changes it may be given.

## Main result

* `FurtherProofs.SingularCube.exists_totalFrame_of_isIsometry`
-/

open scoped Manifold ContDiff Topology
open Set Manifold Function Metric

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

variable {Y : Type} {N m : ℕ} {φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y}

/-- The places and times of the last changes. -/
private def lastChanges (m : ℕ) (φ : Fin N → EuclideanSpace ℝ (Fin 3) → Y) : Set (ℝ × Y) :=
  ⋃ (i : Fin N) (j : Fin m) (_ : (j : ℕ) = 0),
    Icc (eventTime i j) (eventTime i j + 1) ×ˢ (φ i '' closedBall 0 1)

private theorem mem_lastChanges {p : ℝ × Y} : p ∈ lastChanges m φ ↔ ∃ (i : Fin N) (j : Fin m),
    (j : ℕ) = 0 ∧ p.1 ∈ Icc (eventTime i j) (eventTime i j + 1) ∧ p.2 ∈ φ i '' closedBall 0 1 := by
  simp only [lastChanges, mem_iUnion, exists_prop, mem_prod]

/-- In a still region no change is in progress. -/
private theorem notMem_lastChanges {v : Fin N → Fin (m + 1)} {p : ℝ × Y}
    (hp : p ∈ stillRegion φ v) : p ∉ lastChanges m φ := fun h => by
  obtain ⟨i, j, -, h1, hi⟩ := mem_lastChanges.1 h
  exact (le_or_gt (v i) j.castSucc).elim (fun h => ((hp i hi j).1 h).not_ge h1.2)
    fun h => ((hp i hi j).2 (Fin.castSucc_lt_iff_succ_le.1 h)).not_ge h1.1

/-- Before and after the last changes the balls show the pictures one or zero. -/
private theorem exists_mem_stillRegion {p : ℝ × Y} (hp : p ∈ lateRegion m φ)
    (hp' : p ∉ lastChanges m φ) :
    ∃ v : Fin N → Fin (m + 1), (∀ i, (v i : ℕ) ≤ 1) ∧ p ∈ stillRegion φ v := by
  have h (i : Fin N) : ∃ a : Fin (m + 1), (a : ℕ) ≤ 1 ∧
      (p.2 ∈ φ i '' closedBall 0 1 → p.1 ∈ restTimes i a) := by
    by_cases h1 : ∀ j : Fin m, (j : ℕ) = 0 → eventTime i j + 1 < p.1
    · refine ⟨0, Nat.zero_le 1, fun hi j => ⟨fun _ => ?_, fun hj => ?_⟩⟩
      · exact (Nat.eq_zero_or_pos (j : ℕ)).elim (h1 j) (hp i hi j)
      · exact absurd (hj.trans_lt' (Fin.succ_pos j)) (lt_irrefl _)
    · push Not at h1
      obtain ⟨k, hk, h1⟩ := h1
      refine ⟨k.succ, by simp [hk], fun hi j => ⟨fun hj => hp i hi j ?_, fun hj => ?_⟩⟩
      · simpa [hk] using Fin.le_def.1 hj
      · obtain rfl : j = k := Fin.ext (hk ▸ by simpa [hk] using Fin.le_def.1 hj)
        exact not_le.1 fun h2 => hp' (mem_lastChanges.2 ⟨i, j, hk, ⟨h2, h1⟩, hi⟩)
  choose v hv hv' using h
  exact ⟨v, hv, hv'⟩

variable [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {L : (Fin N → Fin 3) → Set Y}

private theorem isClosed_lastChanges [T2Space Y] (h : IsSaddleCube L φ) :
    IsClosed (lastChanges m φ) :=
  isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ => isClosed_iUnion_of_finite
    fun _ => isClosed_Icc.prod ((isCompact_closedBall 0 1).image
      (h.isLocalDiffeomorph i).contMDiff.continuous).isClosed

/-- During a last change all other changes in its ball are over. -/
private theorem lastChanges_subset (h : IsSaddleCube L φ) : lastChanges m φ ⊆ lateRegion m φ := by
  intro p hp i hi j hj
  obtain ⟨k, l, hl, h1, hk⟩ := mem_lastChanges.1 hp
  obtain rfl : i = k := by_contra fun hik => disjoint_left.1 (h.disjoint hik)
    (image_mono (closedBall_subset_closedBall one_le_two) hi)
    (image_mono (closedBall_subset_closedBall one_le_two) hk)
  have h2 := eventTime_add_period_le (i := i) (Fin.lt_def.2 (hl.trans_lt hj) : l < j)
  linarith [twenty_le_period m i, h1.1]

variable [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] {Q : SaddleEquations}

/-- **A metric of the surface of all changes**: where and when the balls show the pictures of a link
it is the cylinder over the metric of the link.  In the last changes the metric `A` is given, up to
isometry. -/
theorem exists_totalFrame_of_isIsometry (h : IsSaddleCube L φ) (Z : CubeEquations Q L φ)
    {S₀ : InstantonKnot.MetricFrame (𝓡 3) Y 3}
    {S : ∀ v, MetricFrame (𝓡 3) (ConeManifold (Z.cone v)) 3} (hS : ∀ v, (S v).IsPositiveOver S₀)
    (hSS : ∀ v w y, (∀ i, y ∈ φ i '' closedBall 0 1 → v i = w i) →
      (S v).AgreesAt (S w) (ConeManifold.change _ _) y)
    {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) X]
    {A : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) X 4}
    {j : OpenPartialHomeomorph X (ConeManifold (Z.surface h m))}
    (hj : ∀ {R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold (Z.surface h m)) 4},
      R.IsPositiveOver S₀.cylinder → A.IsPositive R j)
    (hjt : j.target = lateRegion m φ)
    (hA : ∀ v : Fin N → Fin (m + 1), (∀ i, (v i : ℕ) ≤ 1) → ∀ {O : Set (ℝ × Y)} (hO : IsOpen O),
      O ⊆ stillRegion φ v → A.IsIsometry (S (pictures v)).cylinder
        ((j.trans (ConeManifold.cylinderChange (Z.cone (pictures v))
          (Z.surface h m)).symm.toOpenPartialHomeomorph).trans (.ofSet O hO))) :
    ∃ R : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (ConeManifold (Z.surface h m)) 4,
      R.IsPositiveOver S₀.cylinder ∧ A.IsIsometry R j ∧
        ∀ v : Fin N → Fin (m + 1), ∀ p ∈ stillRegion φ v,
          (S (pictures v)).cylinder.AgreesAt R (ConeManifold.cylinderChange _ _) p := by
  obtain ⟨R, hR, hSR⟩ := exists_totalFrame h Z m hS hSS
  have hD : IsOpen (lastChanges m φ)ᶜ := (isClosed_lastChanges h).isOpen_compl
  have h1 : A.IsIsometry R (j.restrOpen _ (j.isOpen_inter_preimage hD)) := .of_forall fun x hx => by
    obtain ⟨v, hv, hxv⟩ := exists_mem_stillRegion (hjt ▸ j.map_source hx.1) hx.2.2
    obtain ⟨c, hc, hcx, hcR⟩ := hSR v (j x) hxv
    exact ⟨((j.trans (ConeManifold.cylinderChange _ _).symm.toOpenPartialHomeomorph).trans
      (.ofSet _ (isOpen_stillRegion h v))).trans c, ⟨⟨⟨hx.1, mem_univ _⟩, hxv⟩, hc⟩,
      (j.continuousAt hx.1).eventually hcx,
      (hA v hv (isOpen_stillRegion h v) subset_rfl).trans hcR.isIsometry⟩
  obtain ⟨R₁, h2, h3, h4⟩ := MetricFrame.exists_isIsometry_of_restrOpen (hj hR) hD
    (compl_subset_iff_union.1 (compl_subset_compl.2 (hjt ▸ lastChanges_subset h))) _ h1
    fun x hx hx' => ⟨hx, hx'⟩
  exact ⟨R₁, hR.of_isPositive h2, h3, fun v p hp => MetricFrame.AgreesAt.comp
    (T'' := (S (pictures v)).cylinder) (a := ConeManifold.cylinderChange _ _)
    (h4 p (notMem_lastChanges hp)) (hSR v p hp)⟩

end FurtherProofs.SingularCube
