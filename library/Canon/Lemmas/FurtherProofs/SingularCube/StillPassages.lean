/-
The static parts of the passages between two vertices of a cube.
-/
import Canon.Lemmas.FurtherProofs.SingularCube.FamilyFunctions
import Canon.Lemmas.FurtherProofs.SingularCube.OfficialTimes
import Canon.Lemmas.FurtherProofs.SingularCube.PassageTimes

/-!
# The static parts of a passage

At an official time after the pieces before a vertex and before those after it nothing changes in
the passage between two vertices: the balls show the pictures of this vertex, and the passage is
the cylinder over its link.

## Main results

* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.mem_stillRegion`: the pictures at
  an official time.
* `FurtherProofs.SingularCube.SaddleCube.Realization.HasMetrics.exists_isIdentification`: the
  passage between the pieces.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Metric SingularInstanton TranslationFamily

noncomputable section

namespace FurtherProofs.SingularCube

open Orbifold OrbifoldSpace
open InstantonKnot (Slab)

private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {P : Diagram.PD} {o : P.Orientation}

namespace SaddleCube.Realization.HasMetrics

variable {Z : SaddleCube P.numCrossings} {R : Z.Realization 5}
  {X : ResolutionCubeData P o}
  {Ψ : (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 3),
    𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {χ : (P.Crossing → Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯
    sphere (0 : EuclideanSpace ℝ (Fin 4)) 1} (h : R.HasMetrics X Ψ χ)

variable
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
  {τ : parameterSpace (differing v u)} {Q : p.frame.Stretch}
  (hQ : p.HasClock (M := Remodel c₀ (ConeManifold (R.equations.surface Z.isSaddleCube 5))) β
    (cubeClock β f ((R.withSteps hs).place r) _ _ (pieceTimes huv.le τ)) Q)
include h hβ hG hr hf hK hKm huv hQ

omit hKm in
/-- **The pictures at an official time.**  After the changes before the vertex `w` and before those
after it the balls show the pictures of `w`. -/
theorem mem_stillRegion {w : P.Crossing → Fin 2} (huw : u ≤ w) (hwv : w ≤ v) {x : p.part}
    (hb : ∀ i ∈ differing v w, τ.1 i + 1 < officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
      (pieceTimes huv.le τ) x.1)
    (ha : ∀ i ∈ differing w u, officialTime Ψ β g f ((R.withSteps hs).place r) r _ _
      (pieceTimes huv.le τ) x.1 < τ.1 i) : x.1 ∈ stillRegion Z.ball (embed (raise _ w)) := by
  have h1 := exists_mem_changes_or_mem_stillRegion hr hK (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) huv x
  rcases h1 with ⟨i, hi, hx, hiC⟩ | hx
  · have h2 := (eventually_officialTime_eq (Ψ := Ψ) hβ hr hf hK huv hi hx).self_of_nhds
      (pieceTimes huv.le τ)
    have h3 := (h.fst_apply_mem_Icc hi hx).1
    have h4 : (pieceTimes huv.le τ).1 (i, 0) = τ.1 i :=
      (if_pos rfl : (if (0 : Fin 5) = 0 then τ.1 i else 0) = τ.1 i)
    rcases (mem_differing_iff hwv huw).1 ((mem_changes_raise huv.le).1 hiC).2 with h5 | h5
    · linarith [hb i h5, h3.2]
    · linarith [ha i h5, h3.1]
  · have h2 : officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1 =
        passageTime β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) x.1 -
          softMax _ (-(pieceTimes huv.le τ).1) :=
      hx.elim (fun hx => h.officialTime_eq hx _) fun hx => h.officialTime_eq hx _
    rw [h2] at hb ha
    refine mem_stillRegion_of_lt hβ hG hr hf hK (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) huv hQ huw hwv
      (fun i hi => ?_) fun i hi => ?_
    · obtain ⟨h3, h4⟩ := (mem_changes_raise hwv).1 hi
      exact (congrArg (· + 1) (if_pos h3)).trans_lt (hb _ h4)
    · obtain ⟨h3, h4⟩ := (mem_changes_raise huw).1 hi
      exact (ha _ h4).trans_eq (if_pos h3).symm

/-- **Between the pieces** before the vertex `w` and those after it a passage is the cylinder over
the link of `w`, for the official time. -/
theorem exists_isIdentification {w : P.Crossing → Fin 2}
    (hw : embed (raise _ w) ∈ lastLinks P.numCrossings 5) (huw : u ≤ w) (hwv : w ≤ v) {O : Set ℝ}
    (hO : IsOpen O) (hb : ∀ t ∈ O, ∀ i ∈ differing v w, τ.1 i + 1 < t)
    (ha : ∀ t ∈ O, ∀ i ∈ differing w u, t < τ.1 i) :
    ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures (embed (raise _ w)))).Space) p.part,
      (R.slice (pictures (embed (raise _ w)))).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch Q).toMetricBundle e ∧ e.source = {z | z.1 ∈ O} ∧ ∀ z, z.1 ∈ O →
          officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) (e z).1 =
            z.1 ∧ ((e z).1 : ℝ × S3).2 = R.homeo _ z.2 := by
  have h1 {t : ℝ} (ht : t ∈ O) (i) (hi : i ∈ changes (embed (raise _ v)) (embed (raise _ w))) :
      (pieceTimes huv.le τ).1 i + 1 < t := by
    obtain ⟨h3, h4⟩ := (mem_changes_raise hwv).1 hi
    exact (congrArg (· + 1) (if_pos h3)).trans_lt (hb t ht _ h4)
  have h2 {t : ℝ} (ht : t ∈ O) (i) (hi : i ∈ changes (embed (raise _ w)) (embed (raise _ u))) :
      t < (pieceTimes huv.le τ).1 i := by
    obtain ⟨h3, h4⟩ := (mem_changes_raise huw).1 hi
    exact (ha t ht _ h4).trans_eq (if_pos h3).symm
  have h3 := exists_isIdentification_of_isOpen hβ hG hr hf hK (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) huv hQ
    hKm (w := ⟨_, hw⟩) huw hwv hO (fun t ht => h1 ht) fun t ht => h2 ht
  refine h3.imp fun e he => ⟨he.1, he.2.1, fun z hz => ?_⟩
  have h4 := he.2.2 z hz
  have h5 := mem_stillRegion_of_lt hβ hG hr hf hK (v := ⟨_, hv⟩) (u := ⟨_, hu⟩) huv hQ
    (w := embed (raise _ w)) huw hwv (x := e z) (by rw [h4.1]; exact h1 hz)
      (by rw [h4.1]; exact h2 hz)
  exact ⟨(h.officialTime_eq h5 _).trans h4.1, h4.2⟩

/-- **Before all changes** a passage is the cylinder over its first link, for the official time. -/
theorem exists_isIdentification_first {t : ℝ} (ht : ∀ i ∈ differing v u, t ≤ τ.1 i) :
    ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures (embed (raise _ v)))).Space) p.part,
      (R.slice (pictures (embed (raise _ v)))).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch Q).toMetricBundle e ∧ e.source = {z | z.1 < t} ∧ ∀ z, z.1 < t →
          officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) (e z).1 =
            z.1 ∧ ((e z).1 : ℝ × S3).2 = R.homeo _ z.2 :=
  h.exists_isIdentification hβ hG hr hf hK hKm huv hQ hv huv.le le_rfl isOpen_Iio
    (fun _ _ _ hi => absurd rfl (mem_differing.1 hi)) fun _ hs i hi => lt_of_lt_of_le hs (ht i hi)

/-- **After all changes** it is the cylinder over its last link. -/
theorem exists_isIdentification_last {t : ℝ} (ht : ∀ i ∈ differing v u, τ.1 i + 1 ≤ t) :
    ∃ e : OpenPartialHomeomorph (ℝ × (R.slice (pictures (embed (raise _ u)))).Space) p.part,
      (R.slice (pictures (embed (raise _ u)))).bundle.cylinder.toMetricBundle.IsIdentification
        (p.bundle.stretch Q).toMetricBundle e ∧ e.source = {z | t < z.1} ∧ ∀ z, t < z.1 →
          officialTime Ψ β g f ((R.withSteps hs).place r) r _ _ (pieceTimes huv.le τ) (e z).1 =
            z.1 ∧ ((e z).1 : ℝ × S3).2 = R.homeo _ z.2 :=
  h.exists_isIdentification hβ hG hr hf hK hKm huv hQ hu le_rfl huv.le isOpen_Ioi
    (fun _ hs i hi => lt_of_le_of_lt (ht i hi) hs) fun _ _ _ hi => absurd rfl (mem_differing.1 hi)

end SaddleCube.Realization.HasMetrics

end FurtherProofs.SingularCube
