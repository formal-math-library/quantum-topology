/-
The walls of the links of a cube for a bundle with necks.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Along
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.Remodelled
import Canon.Lemmas.FurtherProofs.SingularCube.Neck.GraphWalls

/-!
# The walls of the links for a bundle with necks

A bundle over the orbifold of all changes of a cube is changed near necks, but not near the links.
So the links are walls.  For the last links, near which the metric is not turned, the walls may be
given.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.IsTurned.exists_walls`
-/

open Manifold Metric Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold

/-- The unit sphere of 4-space. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {N m : ℕ} {X : SaddleCube N} {R : X.Realization (m + 1)}
  {s : Fin N → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {α : ℝ} {κ : ℝ × S3 → ℝ} {G G₀ : R.frame.Stretch}
  {φ : ℝ × S3 → ℝ} {T : MetricFrame 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3))
    (ConeManifold (R.equations.surface X.isSaddleCube (m + 1))) 4} {F : QuaternionBundle T}
  {V : ConeManifold (R.equations.surface X.isSaddleCube (m + 1)) → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {Q : Set (ℝ × S3)} {r : ℝ}
  (c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)))

/-- **The links are walls** for a bundle which is changed off them.  The metric `G` is turned, and
for the metric `G₀`, in which the time has the speed `κ`, walls `w` of the last links are given. -/
theorem SaddleCube.Realization.IsTurned.exists_walls (hG : R.IsTurned s α κ G φ)
    (hs : X.AreSteps s) (hG₀ : ∀ p : ℝ × S3, G₀.toFun p = 1 + (κ p - 1) • Matrix.single 0 0 1)
    (hF : (R.bundle.stretch G).IsEquivalence F (.refl _) V Q)
    (hQ : ∀ p ∈ Q, ∀ v, 1 < |p.1 - (R.withSteps hs).graph v p.2|) (hr : -4 < r)
    {B : Set (Fin N → Fin (m + 2))} (hB : ∀ v ∈ B, ∀ i, (v i : ℕ) ≤ 1)
    {w : ∀ v : B, Wall ((R.bundle.stretch G₀).remodel c₀) (R.slice (pictures v.1)).datum r}
    (hw : ∀ v, (w v).IsAlong fun p : ℝ × S3 => p.1 - (R.withSteps hs).graph v.1 p.2)
    (hwm : ∀ v p, (w v).map p = ((R.withSteps hs).graph v.1 (R.homeo _ p.2) +
      1 / (4 * (r + 4)) * p.1, R.homeo _ p.2)) :
    ∃ (Q' : Set (ℝ × S3)) (K : ∀ v, Wall (F.remodel c₀) (R.slice (pictures v)).datum r),
      (F.remodel c₀).IsEquivalence ((R.bundle.stretch G₀).remodel c₀) (.refl _)
        (fun x => (V x).symm) Q' ∧
      (∀ v, (K v).IsAlong fun p : ℝ × S3 => p.1 - (R.withSteps hs).graph v p.2) ∧
      (∀ v p, (K v).map p = ((R.withSteps hs).graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1,
        R.homeo _ p.2)) ∧
      (∀ v, ∀ x ∈ (K v).core, x ∉ Q) ∧ ∀ v : B, (K v).IsReplica (w v) (.refl _) Q' := by
  obtain ⟨Q₀, hQ₀, hGQ, hQB⟩ := hG.exists_isCompact hs
  have h0 := ((hF.of_stretch (G' := G₀) hQ₀ fun p hp =>
    (hG₀ p).trans (hGQ p hp).symm).remodel c₀).symm_refl
  have h1 := (hF.remodel c₀).symm_refl
  have hK (v) : ∃ K : Wall (F.remodel c₀) (R.slice (pictures v)).datum r,
      (K.IsAlong fun p : ℝ × S3 => p.1 - (R.withSteps hs).graph v p.2) ∧
      (∀ p, K.map p = ((R.withSteps hs).graph v (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1,
        R.homeo _ p.2)) ∧ (∀ x ∈ K.core, x ∉ Q) ∧
      ∀ hv : v ∈ B, K.IsReplica (w ⟨v, hv⟩) (.refl _) (Q ∪ Q₀) := by
    by_cases hv : v ∈ B
    · obtain ⟨K, h2, h3, h4, h5⟩ := h0.exists_wall (w ⟨v, hv⟩) <| disjoint_left.2 fun p hp hp' => by
        have h6 := (hw ⟨v, hv⟩).abs_lt_one hp'
        obtain hp | hp := hp
        · exact (hQ p hp v).not_gt h6
        · linarith [hQB v (hB v hv) p hp, neg_abs_le (p.1 - (R.withSteps hs).graph v p.2)]
      exact ⟨K, ⟨fun p => (congrFun h3 p).trans ((hw ⟨v, hv⟩).place_eq p), fun hp =>
        (hw ⟨v, hv⟩).abs_lt_one (h2.subset hp)⟩, fun p => (h4 p).trans (hwm ⟨v, hv⟩ p),
        fun x hx hx' => disjoint_left.1 h5.disjoint_core (.inl hx') hx, fun _ => h5⟩
    · obtain ⟨K₀, h2, h3, h4⟩ := hG.exists_wall hs hr v
      obtain ⟨K₁, h5, h6, h7⟩ := K₀.exists_remodel c₀
      obtain ⟨K, h8, h9, h10, h11⟩ := h1.exists_wall K₁ <| disjoint_left.2 fun p hp hp' =>
        (hQ p hp v).not_gt (h4 p (h5.subset hp'))
      exact ⟨K, ⟨fun p => (congrFun h9 p).trans ((congrFun h6 p).trans (h2 p)), fun hp =>
        h4 _ ((h8.trans h5).subset hp)⟩, fun p => (h10 p).trans ((h7 p).trans (h3 p)),
        fun x hx hx' => disjoint_left.1 h11.disjoint_core hx' hx, fun h => absurd h hv⟩
  choose K h2 h3 h4 h5 using hK
  exact ⟨Q ∪ Q₀, K, h0, h2, h3, h4, fun v => h5 v v.2⟩

end FurtherProofs.SingularCube
