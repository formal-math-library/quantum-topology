/-
The self-dual two-form of all changes between the links of two vertices.
-/
import Canon.Lemmas.FurtherProofs.SingularCobordism.IdentifiedForm
import Canon.Lemmas.FurtherProofs.SingularCube.DataForm
import Canon.Lemmas.FurtherProofs.SingularCube.PairMetric
import Canon.Lemmas.FurtherProofs.SingularCube.PassagePictures

/-!
# The two-form of all changes between two links

## Main result

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.isFormOver_passage`: between the
  links of two vertices the two-form of all changes is that of the official almost complex
  structures.
-/

open Set Manifold Metric SingularInstanton TranslationFamily
open scoped Manifold ContDiff Quaternion Topology

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab fieldForm productMatrix)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

/-- The two-form near the point. -/
private theorem IsNear.isFormOver {N m : ℕ} {Z : SaddleCube N} {R : Z.Realization m} {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*}
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y]
    [OrbifoldSpace I Y] {T : MetricFrame I Y 4} {q : Y → ℝ × S3} {x : Y} {Ψ : ℝ × S3 → ℝ × S3}
    {r : Y → ℝ × S3} (h : IsNear R T q Ψ r x)
    (hΨ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ Ψ)
    {B B' : ℝ × S3 → Matrix (Fin 4) (Fin 4) ℝ} {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ}
    (hΩ : R.frame.IsFormOver sphereFrame.cylinder B Ψ Ω {q x}) (hB : B' (r x) = B (Ψ (q x))) :
    T.IsFormOver sphereFrame.cylinder B' r (Ω ∘ q) {x} := by
  obtain ⟨k, c, hx, hkx, hk, hr⟩ := h
  have h1 {f : ConeManifold (R.equations.surface Z.isSaddleCube m) → ℝ × S3}
      (hf : ContMDiff (M := ℝ × S3) (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ f)
      (y : Cover 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) _) :
      MDifferentiableAt 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) (f ∘ proj) y :=
    (hf.comp ConeManifold.contMDiff_proj y).mdifferentiableAt (by simp)
  have h2 := (congrArg (fun z => ((Ψ z).1 + c, (Ψ z).2)) hkx).symm.trans (hr x hx)
  have h3 := (hΩ.translate (c := c) (B' := B') (fun y _ => h1 hΨ y) (by
    rintro _ rfl
    exact (congrArg B' h2).trans hB)).of_isIdentification
      (fun y _ => h1 ((hΨ.fst.add contMDiff_const).prodMk hΨ.snd) y) hk hr
  rintro y hy rfl
  exact (congrArg (fun z => productMatrix (fieldForm (Ω z))) hkx).symm.trans (h3 y hy ⟨hx, hkx⟩)

variable {P : Diagram.PD} {o : P.Orientation}

/-- The metric and the almost complex structure of a pair of vertices are those of all changes, also
as a product. -/
private theorem mul_eq_mul_of_notMem {X : ResolutionCubeData P o}
    {v u w : P.Crossing → Fin 2} (huv : u < v) {τ τ₀ : P.Crossing → ℝ} {s t : ℝ} {x : ℍ[ℝ]}
    (H : ∀ i, x ∈ pieceBall X i → v i ≠ u i ∧ s - τ i = t - τ₀ i ∨
      ((w i = 1 → t ≤ τ₀ i) ∧ (w i = 0 → τ₀ i + 1 ≤ t)) ∧ (v i = u i → w i = v i) ∧
        (v i ≠ u i → (w i = 1 → s ≤ τ i) ∧ (w i = 0 → τ i + 1 ≤ s)))
    (hx : ‖x‖ = 1)
    (hS : (s, x) ∉ movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ) :
    (t, x) ∉ dataSurface X τ₀ ∧ pairMetrics X huv τ s x * movedComplex X huv τ s x =
      dataMetric X τ₀ t x * dataComplex X τ₀ t x := by
  obtain ⟨O, hO, hm⟩ := exists_isMovedOn_pair X huv H
  have h1 := hm.mem_iff hO hx
  rw [sub_add_cancel] at h1
  have h2 := mt h1.2 hS
  have h3 := hm.gram_eq hO hx h2
  rw [sub_add_cancel] at h3
  exact ⟨h2, congrArg₂ (· * ·) h3 (movedComplex_eq huv H hx h2)⟩

/-- The two-form of all changes near a point at which the balls are at the time of a change or show
the picture of a vertex. -/
private theorem SaddleCube.Realization.HasMetrics.isFormOver_of_isNear
    {Z : SaddleCube P.numCrossings} {R : Z.Realization 5} {X : ResolutionCubeData P o}
    {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
      𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
      sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
    {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ} (hΩ : R.IsDataForm X Ψ Ω)
    {v u : P.Crossing → Fin 2} (huv : u < v) {τ : P.Crossing → ℝ}
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} {Y : Type*} [TopologicalSpace Y] [OrbifoldSpace I Y]
    {T : MetricFrame I Y 4} {q : Y → ℝ × S3} {t : Y → ℝ} {x : Y}
    (hx : IsNear R T q Ψ (fun y => (t y, (Ψ (q y)).2)) x)
    (H : q x ∈ lateRegion 5 Z.ball ∧ ∃ w : P.Crossing → Fin 2, ∀ i,
      (q x).2 ∈ Z.ball i '' closedBall 0 1 →
        v i ≠ u i ∧ t x - τ i = (Ψ (q x)).1 - eventTime i (0 : Fin 5) ∨
        ((w i = 1 → (Ψ (q x)).1 ≤ eventTime i (0 : Fin 5)) ∧
          (w i = 0 → eventTime i (0 : Fin 5) + 1 ≤ (Ψ (q x)).1)) ∧ (v i = u i → w i = v i) ∧
        (v i ≠ u i → (w i = 1 → t x ≤ τ i) ∧ (w i = 0 → τ i + 1 ≤ t x)))
    (hS : (t x, toQuaternion (Ψ (q x)).2) ∉
      movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ) :
    T.IsFormOver sphereFrame.cylinder (fun q =>
        pairMetrics X huv τ q.1 (toQuaternion q.2) * movedComplex X huv τ q.1 (toQuaternion q.2))
      (fun y => (t y, (Ψ (q y)).2)) (fun y => Ω (q y)) {x} := by
  obtain ⟨hl, w, hw⟩ := H
  have h1 (i) (hi : toQuaternion (Ψ (q x)).2 ∈ pieceBall X i) := hw i
    ((h.mem_ball_iff _ i).1 (image_mono ball_subset_closedBall (h.isCubeOfData.mem_ball hi)))
  have h2 := mul_eq_mul_of_notMem huv (τ₀ := fun i => eventTime i (0 : Fin 5)) (τ := τ) h1
    (norm_toQuaternion_coe _) hS
  have h3 : R.frame.IsFormOver sphereFrame.cylinder (fun q =>
    dataMetric X (fun i => eventTime i (0 : Fin 5)) q.1 (toQuaternion q.2) *
      dataComplex X (fun i => eventTime i (0 : Fin 5)) q.1 (toQuaternion q.2)) Ψ Ω {q x} :=
    fun z hz hzx => hΩ z hz (by
      rw [mem_singleton_iff.1 hzx]
      exact ⟨hl, h2.1⟩)
  exact hx.isFormOver Ψ.contMDiff h3 h2.2

namespace SaddleCube.Realization.HasMetrics

variable {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)
  {c₀ : ModelChange 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓘(ℝ, ℝ).prod (𝓡 3))}
  {s : Fin P.numCrossings → C^∞⟮𝓡 3, S3; 𝓘(ℝ), ℝ⟯} {hs : Z.AreSteps s} {β : ℝ × S3 → ℝ}
  {G : R.frame.Stretch} (hβ : Z.IsBaseClock β)
  (hG : ∀ p : ℝ × S3, (R.withSteps hs).graph 1 p.2 ≤ p.1 + 3 →
    G.toFun p = 1 + ((deriv (fun t => β (t, p.2)) p.1)⁻¹ - 1) • Matrix.single 0 0 1)
  [MeasurableSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  [BorelSpace (Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))]
  {r : ℝ} {g : ℝ × ℝ → ℝ} {f : ℝ × ℝ × ℝ → ℝ} {L : Slab r} {K : ∀ v : lastLinks P.numCrossings 5,
    Wall ((R.bundle.stretch G).remodel c₀) (R.slice (pictures v.1)).datum r}
  {v u : P.Crossing → Fin 2} (hr : 0 < r) (hf : L.IsNeckClock g f)
  (hK : IsClockCube (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5)))
    (S := fun v => R.slice (pictures v)) β g ((R.withSteps hs).place r) K)
  (hKm : ∀ v (p : ℝ × (R.slice (pictures v.1)).Space), (K v).map p =
    ((R.withSteps hs).graph v.1 (R.homeo _ p.2) + 1 / (4 * (r + 4)) * p.1, R.homeo _ p.2))
  (huv : u < v) {hv : embed (raise _ v) ∈ lastLinks P.numCrossings 5}
  {hu : embed (raise _ u) ∈ lastLinks P.numCrossings 5} {p : Passage (K ⟨_, hv⟩) (K ⟨_, hu⟩)}
  {Q : p.frame.Stretch}

include h hβ hG hr hf hK hKm huv in
/-- **The two-form of all changes is that of the official almost complex structures** on the part
between the links of two vertices, for all times of the pieces. -/
theorem isFormOver_passage {τ : parameterSpace (differing v u)}
    (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
      (cubeClock β f ((R.withSteps hs).place r) _ _ (pieceTimes huv.le τ)) Q)
    {Ω : ℝ × S3 → PiLp 2 fun _ : Fin 3 => ℝ} (hΩ : R.IsDataForm X Ψ Ω) :
    (p.frame.stretch Q).IsFormOver sphereFrame.cylinder (fun q =>
        pairMetrics X huv τ q.1 (toQuaternion q.2) * movedComplex X huv τ q.1 (toQuaternion q.2))
      (fun x => (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1,
        (Ψ x.1).2)) (fun x => Ω x.1)
      {x | (officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1,
        toQuaternion (Ψ x.1).2) ∉
          movedSurface (pieceBall X) (differing v u) (pairSurface X huv) τ} := fun y hy hyS => by
  have h1 := h.isNear hβ hG hr hf hK hKm huv hQ (proj y)
  have h2 := h.exists_pictures hβ hG hr hf hK huv hQ (proj y)
  exact h.isFormOver_of_isNear hΩ huv h1 h2 hyS y hy rfl

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
