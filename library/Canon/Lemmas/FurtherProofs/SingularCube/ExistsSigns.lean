/-
The choice of the orientations between the walls of the last links.
-/
import Canon.Lemmas.FurtherProofs.Orbifold.Walls.PartForm
import Canon.Lemmas.FurtherProofs.SingularCube.DataSigns
import Canon.Lemmas.FurtherProofs.SingularCube.LastPassages
import Canon.Lemmas.FurtherProofs.SingularCube.WallForm

/-!
# Orientations which belong to the almost complex structures

The almost complex structures of the data of a cube of resolutions are products with a two-form on
the orbifold of all changes.  Near the walls of the last links this two-form is that of the vector
fields of the vertices.  So there are orientations between the walls which belong to it.

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_areDataSigns`: **these
  orientations.**
-/

open Filter Manifold Metric Set SingularInstanton
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {P : Diagram.PD} {o : P.Orientation} {X : ResolutionCubeData P o}
  {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch}
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  (hr : 0 < r)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
include hr hK

/-- The points between two of the last links lie after all but the last changes. -/
private theorem mem_lateRegion {v u : lastLinks P.numCrossings 5} (h : u < v)
    {p : Passage (K v) (K u)} (x : p.part) : (x.1 : ℝ × S3) ∈ lateRegion 5 Z.ball := by
  have h1 {v : lastLinks P.numCrossings 5} (hv : (x.1 : ℝ × S3) ∈ stillRegion Z.ball v.1) :
      (x.1 : ℝ × S3) ∈ lateRegion 5 Z.ball := fun i hi j hj =>
    (hv i hi j).1 (Fin.le_def.2 ((v.2 i).trans hj))
  rcases exists_mem_changes_or_mem_stillRegion hr hK h x with ⟨i, hi, hx, -⟩ | hx | hx
  · intro l hl j hj
    obtain rfl : l = i := by_contra fun hli => disjoint_left.1 (Z.disjoint hli)
      (image_mono (closedBall_subset_closedBall one_le_two) hl)
      (image_mono (closedBall_subset_closedBall one_le_two) hi)
    linarith [eventTime_add_period_le (i := l) (Fin.lt_def.2 hj : (0 : Fin 5) < j),
      twenty_le_period 5 l, hx.1]
  exacts [h1 hx, h1 hx]

/-- **Orientations which belong to the almost complex structures** exist. -/
theorem SaddleCube.Realization.HasMetrics.exists_areDataSigns
    {Ψ : (ℝ × S3) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × S3)}
    {χ : (P.Crossing → Fin 2) → S3 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ S3} (h : R.HasMetrics X Ψ χ) {w : Set S3}
    {f₀ : R.ground.Space → ℍ[ℝ]} {S : ∀ v, VertexSlice X (R.vertex (raise _ v)) v}
    {g₀ : ∀ v, (R.vertex (raise _ v)).Space → ℍ[ℝ]}
    (hS : ∀ v, (S v).IsLiftedBy w f₀ (R.homeo _) (χ v) (g₀ v))
    (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
      ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
    (p₀ : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u)) :
    ∃ Ω D c, ∃ p : ∀ ⦃v u : lastLinks P.numCrossings 5⦄, u < v → Passage (K v) (K u),
      AreDataSigns S Ψ Ω D c p := by
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : PiLp 2 fun _ : Fin 3 => ℝ, ‖w₀‖ = 1 :=
    ⟨EuclideanSpace.single 0 1, by simp⟩
  obtain ⟨Ω, h1, hΩ, h0, hb⟩ := h.exists_form hw₀
  have h2 (v : P.Crossing → Fin 2) :
      ∃ (D : (R.slice (pictures (lastLink v).1)).datum.NormalSigns) (c : _), (S v).IsSignedBy D c ∧
        ∀ z ∈ (K (lastLink v)).map.source, Ω ((K (lastLink v)).map z) = D.unitForm.toFun z.2 := by
    obtain ⟨a, ha, ham, haf⟩ := h.exists_wallForm (hS v) hr hKm hΩ h1 h0
    obtain ⟨u, rfl⟩ := h.exists_unitForm (hS v) ha haf
    obtain ⟨D, c, rfl, hD⟩ := (S v).exists_isSignedBy haf
    exact ⟨D, c, hD, ham⟩
  choose D₁ c hD₁ hD₁' using h2
  let N (v : lastLinks P.numCrossings 5) : SliceDatum (𝓡 3) := (R.slice (pictures v.1)).datum
  obtain ⟨D, hD⟩ : ∃ D : ∀ v, (N v).NormalSigns, ∀ v, D (lastLink v) = D₁ v :=
    ⟨Equiv.piCongrLeft _ lastEquiv D₁,
      Equiv.piCongrLeft_apply_apply (fun v => (N v).NormalSigns) lastEquiv D₁⟩
  have hDs (v : P.Crossing → Fin 2) : (S v).IsSignedBy (D (lastLink v)) (c v) :=
    (hD v).symm ▸ hD₁ v
  have hDN (v : lastLinks P.numCrossings 5) : (R.slice (pictures v.1)).HasNormalSigns (D v) := by
    obtain ⟨v, rfl⟩ := exists_lastLink_eq v
    exact (hDs v).hasNormalSigns
  have hDm (v : lastLinks P.numCrossings 5) : ∀ z ∈ (K v).map.source,
      Ω ((K v).map z) = (D v).unitForm.toFun z.2 := by
    obtain ⟨v, rfl⟩ := exists_lastLink_eq v
    rw [hD]
    exact hD₁' v
  have h2 ⦃v u : lastLinks P.numCrossings 5⦄ (huv : u < v) : ∃ p : Passage (K v) (K u),
      p.BelongsTo (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
        (D v) (D u) Ω := by
    have h3 (x : ℝ × S3) (hx : x ∈ (p₀ huv).part) : ∃ C,
        ((R.frame.stretch G).remodel c₀).IsBoundedAt C Ω x := by
      obtain ⟨C, hC⟩ := hb x (mem_lateRegion hr hK huv ⟨x, hx⟩)
      let _ : MeasurableSpace (ConeManifold (R.equations.surface Z.isSaddleCube 5)) := borel _
      have : BorelSpace (ConeManifold (R.equations.surface Z.isSaddleCube 5)) := ⟨rfl⟩
      obtain ⟨C', hC'⟩ := MetricFrame.IsBoundedAt.exists_stretch
        (X := ConeManifold (R.equations.surface Z.isSaddleCube 5)) (w := Ω) hC (.of_forall h1) G
      have h4 := ((R.bundle.stretch G).isIdentification_remodel c₀).symm.toIsIdentification
      exact ⟨C', h4.isBoundedAt trivial hC' (.of_forall fun _ => rfl)⟩
    obtain ⟨t, ht, hte, C, b, hC, hCt⟩ := (p₀ huv).toWallPart.exists_twoForm hr.le
      (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
      ConeManifold.isLocallyDouble ConeManifold.isSharp (Ω := Ω) (fun x _ => h1 x) h3
      (v := fun k => (Passage.wallSigns (D v) (D u) k).unitForm)
      (Sum.rec (fun _ => hDm v) fun _ => hDm u)
    obtain ⟨p, -, hp⟩ := (p₀ huv).toWallPart.exists_passage (hDN v) (hDN u) ht hte hC hCt
    exact ⟨p, hp⟩
  choose p hp using h2
  exact ⟨Ω, D, c, p, hΩ, hDs, hp, fun v a b y ha hb => (hDm v _ ha).trans (hDm v _ hb).symm⟩

end FurtherProofs.SingularCube
