/-
Products with the two-sphere with three cone points as quotients by four moves.
-/
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.FundamentalGroup.Sphere
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.FlatConnections
import Canon.Lemmas.FurtherProofs.Orbifold.Quotient.Uniformized
import Canon.Lemmas.FurtherProofs.WebHomology.TurnoverBundle

/-!
# Quotients by half turns

The products of the line and of the plane with the two-sphere with three cone points are quotients
of simply connected manifolds by the identity and three half turns.  If the fibres of a bundle of
quaternion algebras are twisted at the singular points, then each half turn acts on some of them.

## Main results

* `FurtherProofs.WebHomology.Turnover.simplyConnectedSpace_cover`
* `FurtherProofs.WebHomology.Turnover.isFourfold`
* `FurtherProofs.WebHomology.Turnover.isFourfold_plane`
-/

open scoped Manifold Quaternion Topology
open Set Metric Filter

noncomputable section

namespace FurtherProofs

open Orbifold Orbifold.OrbifoldSpace

/-- A move which keeps a point with a twisted fibre acts on this fibre, if there is no other one. -/
theorem WebHomology.exists_isTwistedFrame_of_move {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless] {X : Type*} [TopologicalSpace X]
    [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}
    {s : Finset (Move I X)} (hs : IsUniformized (univ : Set (Cover I X)) s) (hm : ∀ m, m ∈ s)
    {e g : Move I X} (he : ∀ y : Cover I X, move e y = y) (hg : g ≠ e) {x : X}
    (hx : move g (lift x) = lift x) (hd : IsDoubleAt I (lift x : Cover I X))
    (hF : F.toMetricBundle.IsTwistedAt x) :
    ∃ P C, F.IsTwistedFrame x g P C ∧ ∀ q, C (C q) = q := by
  obtain ⟨m, P, C, hP⟩ := QuaternionBundle.exists_isTwistedFrame hF
  obtain ⟨W, hW, h1⟩ := hP.exists_fibre hd
  have h2 : Tendsto (move g) (𝓝 (lift x : Cover I X)) (𝓝 (lift x)) := by
    have h2 := (move g).continuousAt (hs.subset_source (hm g) (mem_univ (lift x)))
    rwa [ContinuousAt, hx] at h2
  obtain ⟨u, hu, huW, hgu⟩ := dense_regular.inter_nhds_nonempty (inter_mem hW (h2 hW))
  obtain h3 | h3 := h1 u huW hu _ hgu (proj_move g (hs.subset_source (hm g) (mem_univ u)))
  · exact absurd (hs.injOn (mem_univ u) hu (hm g) (hm e) (h3.trans (he u).symm)) hg
  · obtain rfl := hs.injOn (mem_univ u) hu (hm g) (hm m) h3
    exact ⟨P, C, hP, hP.apply_apply hd⟩

end FurtherProofs

namespace FurtherProofs.WebHomology.Turnover

open TightWeb Orbifold Orbifold.OrbifoldSpace

instance simplyConnectedSpace_cover :
    SimplyConnectedSpace (Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover)) :=
  have : SimplyConnectedSpace (sphere (0 : Space) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 2) le_rfl
  SimplyConnectedSpace.prod (X := ℝ) (Y := sphere (0 : Space) 1)

/-- The half turns keep singular points. -/
private theorem exists_move_lift_eq {g : ℤˣ × ℤˣ} (hg : g ≠ 1) :
    ∃ s : Turnover, (lift s : Cover (𝓡 2) Turnover) ∉ regular ∧
      move (I := 𝓡 2) (X := Turnover) g (lift s) = lift s := by
  let _ := action
  obtain ⟨k, hk⟩ := exists_halfTurn_eq hg
  let y : sphere (0 : Space) 1 := ⟨EuclideanSpace.single k 1, by simp⟩
  have hy : g • y = y := Subtype.ext ((hk _).symm.trans (PiLp.ext fun i => by
    rw [halfTurn_apply]
    split_ifs with hi
    · rfl
    · simp [y, hi]))
  obtain ⟨c, hc⟩ : ∃ c : ℤˣ × ℤˣ, c • y = (lift (map y) : Cover (𝓡 2) Turnover) :=
    isFiniteQuotient_map.eq_iff.1 (proj_lift (I := 𝓡 2) (map y)).symm
  have h1 : g • c • y = c • y := by rw [smul_comm, hy]
  rw [hc] at h1
  exact ⟨map y, fun h2 => hg (h2 g h1), h1⟩

private theorem isUniformized : IsUniformized
    (univ : Set (Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover))) (Finset.univ : Finset (ℤˣ × ℤˣ)) := by
  let _ := action
  have h := isFiniteQuotient_map.isUniformized.prod isOpen_univ
  rwa [univ_prod_univ] at h

private theorem move_one (y : Cover (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover)) :
    move (I := 𝓘(ℝ, ℝ).prod (𝓡 2)) (X := ℝ × Turnover) (1 : ℤˣ × ℤˣ) y = y :=
  letI := action
  Prod.ext rfl (one_smul (ℤˣ × ℤˣ) (α := sphere (0 : Space) 1) y.2)

/-- **Twisted bundles** over the product of the line and the two-sphere with three cone points. -/
theorem isFourfold {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × Turnover) 3} {F : QuaternionBundle T}
    (h : ∀ p : ℝ × Turnover, (lift p.2 : Cover (𝓡 2) Turnover) ∉ regular →
      F.toMetricBundle.IsTwistedAt p) :
    F.IsFourfold (Finset.univ : Finset (ℤˣ × ℤˣ)) (1 : ℤˣ × ℤˣ) := by
  refine ⟨isUniformized, rfl, Finset.mem_univ (α := ℤˣ × ℤˣ) 1, move_one,
    fun {g : ℤˣ × ℤˣ} hg' (hg : g ≠ 1) => ?_⟩
  obtain ⟨s, hs, hgs⟩ := exists_move_lift_eq hg
  exact ⟨(0, s), exists_isTwistedFrame_of_move isUniformized (Finset.mem_univ (α := ℤˣ × ℤˣ))
    move_one hg (Prod.ext rfl hgs) (isLocallyDouble.prod.isDoubleAt _) (h (0, s) hs)⟩

/-- **Twisted bundles** over the product of the plane and the two-sphere with three cone points. -/
theorem isFourfold_plane {T : MetricFrame (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (ℝ × ℝ × Turnover) 4}
    {F : QuaternionBundle T} (h : ∀ p : ℝ × ℝ × Turnover,
      (lift p.2.2 : Cover (𝓡 2) Turnover) ∉ regular → F.toMetricBundle.IsTwistedAt p) :
    F.IsFourfold (Finset.univ : Finset (ℤˣ × ℤˣ)) (1 : ℤˣ × ℤˣ) := by
  have h0 : IsUniformized (univ : Set (Cover (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2)))
      (ℝ × ℝ × Turnover))) (Finset.univ : Finset (ℤˣ × ℤˣ)) := by
    have h := isUniformized.prod isOpen_univ
    rwa [univ_prod_univ] at h
  have h1 (y : Cover (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (ℝ × ℝ × Turnover)) :
      move (I := 𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod (𝓡 2))) (X := ℝ × ℝ × Turnover) (1 : ℤˣ × ℤˣ) y = y :=
    Prod.ext rfl (move_one y.2)
  refine ⟨h0, rfl, Finset.mem_univ (α := ℤˣ × ℤˣ) 1, h1,
    fun {g : ℤˣ × ℤˣ} hg' (hg : g ≠ 1) => ?_⟩
  obtain ⟨s, hs, hgs⟩ := exists_move_lift_eq hg
  exact ⟨(0, 0, s), exists_isTwistedFrame_of_move h0 (Finset.mem_univ (α := ℤˣ × ℤˣ)) h1 hg
    (Prod.ext rfl (Prod.ext rfl hgs)) (isLocallyDouble.prod.prod.isDoubleAt _) (h (0, 0, s) hs)⟩

end FurtherProofs.WebHomology.Turnover
