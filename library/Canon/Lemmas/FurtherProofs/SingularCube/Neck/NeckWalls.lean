/-
The necks of a cube as walls in one bundle.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Crossings
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.ExistsReplicas
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Sheets
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.Levels

/-!
# The necks of a cube in one bundle

The necks round two changes cross the graphs of the links and each other.  There the metric is the
turned one, for which all of them are pieces of cylinders.  So one bundle has all necks as walls,
and near the graphs of the links it is the given one, with the turned metric.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.exists_walls_of_necks`
-/

open Manifold Metric Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N} {R : X.Realization (m + 1)}
  {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {α δ r : ℝ} {G : R.frame.Stretch}
  {P : Fin N × Fin m → Set S3} {D : Fin N × Fin m → SliceDatum (𝓡 3)}
  {c : ∀ z, OpenPartialHomeomorph (ℝ × (D z).Slice)
    (ConeManifold (R.equations.surface X.isSaddleCube (m + 1)))}
  {n : ∀ z, ℝ × (D z).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]} {f : Fin N × Fin m → ℝ × S3 → ℝ}
  {T' : ∀ z, MetricFrame (𝓡 3) (D z).Slice 3} {B : ∀ z, QuaternionBundle (T' z)}
  {S : ∀ z, letI := borel (D z).Slice; haveI : BorelSpace (D z).Slice := ⟨rfl⟩; SliceTerm (B z)}
  {A : Fin N × Fin m → (R.frame.stretch G).Stretch} {n' : ∀ z, ℝ × (D z).Slice → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {W : ∀ z, Set (D z).Slice}

/-- **One bundle for all necks of a cube.**  It is equivalent to the given one with the turned
metric, and it has changed only on a compact set `K` near the necks, off the graphs of the links. -/
theorem SaddleCube.Realization.exists_walls_of_necks (hs : X.AreSteps s)
    (hα : IsNarrow N (m + 1) α) (hδ : 0 < δ) (hδ' : δ ≤ 1 / 4)
    (hP : ∀ z, ∀ l ≠ z.1, Disjoint (P z) (X.ball l '' closedBall 0 (3 / 2)))
    (h : ∀ z, R.IsNeck z.1 z.2.succ z.2.castSucc (P z) (s z.1) δ (D z) (c z) (n z) (f z))
    (hW : ∀ z, IsSheeted (R.bundle.stretch G) (A z) δ
      { Slice := (D z).Slice, frame := T' z, bundle := B z, term := S z } (c z) (n' z)
        {u | s z.1 (c z (0, u)).2 ∈ Icc (2 * α) (1 - 2 * α)} (W z)) (hr : -4 < r) :
    ∃ (T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
        (ConeManifold (R.equations.surface X.isSaddleCube (m + 1))) 4) (F : QuaternionBundle T)
      (V : ConeManifold (R.equations.surface X.isSaddleCube (m + 1)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ])
      (K : Set (ℝ × S3))
      (J : ∀ z, Wall F { Slice := (D z).Slice, frame := T' z, bundle := B z, term := S z } r),
      (R.bundle.stretch G).IsEquivalence F (.refl _) V K ∧
      (∀ p ∈ K, (∀ v, 1 < |p.1 - (R.withSteps hs).graph v p.2|) ∧ ∃ z, |f z p| < δ / 2) ∧
      (∀ z, ∀ x ∈ (J z).core, |f z x| < δ / 2) ∧
      ∀ z, ∃ κ > 0, ∀ x, (J z).place x = κ * f z x := by
  -- the necks meet the other walls only where the bundle is a cylinder
  have h1 (z) {p : ℝ × (D z).Slice} (hp : p ∈ (c z).source) : |f z (c z p)| < δ := by
    have h2 := hp
    rw [(h z).source_eq] at h2
    rw [(h z).apply hp]
    exact abs_lt.2 h2.1
  have h2 (z) {p : ℝ × (D z).Slice} (hp : p ∈ (c z).source)
      (hs' : s z.1 (c z p).2 ∈ Icc (2 * α) (1 - 2 * α)) :
      s z.1 (c z (0, p.2)).2 ∈ Icc (2 * α) (1 - 2 * α) := by
    have h3 := hp
    rw [(h z).source_eq] at h3
    obtain ⟨y, hy | hy⟩ := (h z).exists_eq_or h3.1 (by linarith [hs'.1, hα.pos] :
      (0 : ℝ) < s z.1 (c z p).2).ne'
    all_goals
      rw [← Prod.mk.eta (p := p), hy _ h3.1] at hs'
      rwa [hy 0 ⟨neg_neg_iff_pos.2 hδ, hδ⟩]
  obtain ⟨T, F, V, E, hE, J, hT, hV, hF, hFE, hVE, hE₀, hE₁, hJ, hJ'⟩ := exists_walls_of_crossing hδ
    (F := R.bundle.stretch G)
    (N := fun z => { Slice := (D z).Slice, frame := T' z, bundle := B z, term := S z })
    (fun z => (hW z).source_eq) (fun z => (hW z).isPositive) (fun z => (hW z).map_mul)
    (fun z => (hW z).isCovered) (fun z => (h z).continuous) (fun z p hp => (h z).apply hp)
    (fun z x hx => (h z).mem_target hx) (fun z => (hW z).isClosed) (fun z => (hW z).isOpen)
    (fun z => (hW z).subset) (fun z p hp => (hW z).eq_refl hp) (fun z => (hW z).isIdentification)
    (fun z p hp hp' => (hW z).isStraight hp hp')
    (D₀ := {p : ℝ × S3 | ∃ v, |p.1 - (R.withSteps hs).graph v p.2| ≤ 1})
    (fun z p hp ⟨v, hv⟩ => h2 z hp ((h z).mem_Icc_of_graph hs hα hδ' (hP z) (h1 z hp) hv))
    (fun z z' hz p hp hp' => h2 z hp ((h z).mem_Icc_of_ne hs hα hδ' (hP z) hz (hP z') (h z')
      (h1 z hp) (by
        have h3 := h1 z' ((c z').map_target hp')
        rwa [(c z').right_inv hp'] at h3))) hr
  have h3 {p : ℝ × S3} (hp : p ∈ (Eᶜ : Set (ℝ × S3))) : ∃ z, |f z p| < δ / 2 := by
    by_contra! h4
    exact hp (hE₁ h4)
  have h4 : IsCompact (Eᶜ : Set (ℝ × S3)) := by
    let b (z : Fin N × Fin m) : ℝ := eventTime z.1 z.2.succ + 5 +
      |eventTime z.1 z.2.castSucc - eventTime z.1 z.2.succ|
    refine (isCompact_iUnion fun z : Fin N × Fin m => isCompact_Icc.prod isCompact_univ :
      IsCompact (⋃ z : Fin N × Fin m, Icc (eventTime z.1 z.2.succ - 4) (b z) ×ˢ
        (univ : Set S3))).of_isClosed_subset hE.isClosed_compl fun p hp => mem_iUnion.2 ?_
    obtain ⟨z, hz⟩ := h3 hp
    have h5 := (h z).mem_Ioo ((lt_of_abs_lt hz).trans (half_lt_self hδ))
    refine ⟨z, ⟨h5.1.le, h5.2.le.trans (add_le_add_right ?_ _)⟩, trivial⟩
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (hs.mem_Icc z.1 p.2).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (hs.mem_Icc z.1 p.2).2)
  refine ⟨T, F, V, Eᶜ, J, QuaternionBundle.isEquivalence_of_isCovered hT hV hF hE h4 hVE hFE,
    fun p hp => ⟨fun v => ?_, h3 hp⟩, hJ, fun z => (hJ' z).imp fun κ hκ => ⟨hκ.1, hκ.2.1⟩⟩
  by_contra! h5
  exact hp (hE₀ ⟨v, h5⟩)

end FurtherProofs.SingularCube
