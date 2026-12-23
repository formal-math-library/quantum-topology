/-
The sections of rotated triangles are good.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Coordinates.GoodSection
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.Coordinates
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.CornerNear
import Canon.Lemmas.FloerApplications.Signs.Triangle.Rotation.EndReparam
import Canon.Lemmas.FloerAnalysis.REG.DecayDerivatives
import Canon.Lemmas.FloerAnalysis.TRI.RectangleAssociativity
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationChart
import Canon.Lemmas.FloerAnalysis.TRI.TriangleRotationPieces

/-!
# Exponential ends of rotated triangles

The rotation carries each end of the strip to the next one and is there a translation or a half
turn up to an error that dies out exponentially.  So a triangle that converges exponentially at its
three ends does so rotated, and the section of a triangle rotated twice in a chart family is good.

## Main results

* `FloerTheory.RectangleSigns.convergesExponentially_comp_near`: an end read through such a map.
* `FloerTheory.RectangleSigns.rotateTriangle_ends`: the ends of a rotated triangle.
* `FloerTheory.RectangleSigns.rep_mem_triangleSections_turnedUpper`: the section is good.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter HeegaardFloer
open FloerAnalysis hiding triangleStrip
open FloerAnalysis.Orientation (EndLimit)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_mem_strip)
open Complex (I)
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip cornerPoint triangleSections)

noncomputable section

namespace FloerTheory.RectangleSigns

section End

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {f g : ℝ × ℝ → X} {z : X} {σ η : ℤˣ} {T : ℝ}

/-- A map with an exponential limit in the preferred coordinates converges exponentially with all
derivatives. -/
theorem convergesExponentially_of_endLimit
    (hsrc : ∀ q ∈ strip, T ≤ ((σ : ℤ) : ℝ) * q.2 → f q ∈ (extChartAt 𝓘(ℝ, E) z).source)
    (h : EndLimit (fun q => extChartAt 𝓘(ℝ, E) z (f q))
      (fun _ => extChartAt 𝓘(ℝ, E) z z) σ) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => f (endMap σ p)) z := by
  set c := extChartAt 𝓘(ℝ, E) z z
  obtain ⟨S, δ, C, hS, -, -, hδ, hb, hd⟩ := h.exists_bounds_ge T
  have hb' : HasBoundedDerivs (fun p => extChartAt 𝓘(ℝ, E) z (f (endMap σ p)) - c) S := by
    refine Transverse.hasBoundedDerivs_congr (Orientation.hasBoundedDerivs_of_uniformBounds
      ((Orientation.uniformBounds_of_hasBoundedDerivs hb).add
        (HasUniformDerivBounds.of_const (c := fun _ : Unit => -c) fun _ => le_rfl)
        (uniqueDiffOn_halfStrip S))) fun p _ => ?_
    simp [sub_eq_add_neg]
  refine ⟨δ / 2, half_pos hδ, S, fun p hp => hsrc _ ?_ ?_, hb.1, fun n => ?_⟩
  · exact endMap_mem_strip σ ⟨hp.1, mem_univ _⟩
  · refine hS.trans (le_of_le_of_eq hp.2 ?_)
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [endMap_apply]
  · obtain ⟨D, -, hD⟩ := exists_iteratedFDerivWithin_exp_decay hb' hδ.le
      (C := C * Real.exp (-δ * S)) (fun p hp => (hd p hp).trans_eq (by
        rw [mul_assoc, ← Real.exp_add]; ring_nf)) n
    refine ⟨D * Real.exp (δ / 2 * S), fun p hp => (hD p hp).trans_eq ?_⟩
    rw [mul_assoc, ← Real.exp_add]
    ring_nf

/-- **An end read through an asymptotically affine map.** -/
theorem convergesExponentially_comp_near
    (h : ConvergesExponentially 𝓘(ℝ, E) (fun p => f (endMap (η * σ) p)) z)
    {e Φ : ℝ × ℝ → ℝ × ℝ} (he : EndLimit e (fun _ => 0) σ) {v : ℝ × ℝ}
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, ((η : ℤ) : ℝ) * s + v.1 ∈ Icc (0 : ℝ) 1)
    (hΦ : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 →
      Φ p = ((η : ℤ) : ℝ) • p + v + e p ∧ Φ p ∈ strip)
    (hg : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → g p = f (Φ p)) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => g (endMap σ p)) z := by
  obtain ⟨⟨S, hS⟩, hlim⟩ := endLimit_extChartAt h
  obtain ⟨T₁, hT₁⟩ := exists_forall_norm_le_of_endLimit he one_pos
  refine convergesExponentially_of_endLimit (T := max (max T T₁) (S + |v.2| + 1))
    (fun p hp hpT => ?_) ((hlim.comp_near he hv hΦ).congr (T₀ := T) fun p hp hpT => by
      simp only [Function.comp_apply, hg p hp hpT])
  simp only [max_le_iff] at hpT
  obtain ⟨⟨h₀, h₁⟩, h₂⟩ := hpT
  have he2 := (norm_snd_le (e p)).trans (hT₁ p hp h₁)
  rw [Real.norm_eq_abs, abs_le] at he2
  rw [hg p hp h₀]
  refine hS (Φ p) (hΦ p hp h₀).2 ?_
  rw [(hΦ p hp h₀).1]
  simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul, Units.val_mul, Int.cast_mul]
  rcases Int.units_eq_one_or σ with rfl | rfl <;>
    rcases Int.units_eq_one_or η with rfl | rfl <;> simp at h₂ ⊢ <;>
      linarith [le_abs_self v.2, neg_abs_le v.2]

/-- Convergence depends on the values deep in the end alone. -/
theorem convergesExponentially_congr
    (h : ConvergesExponentially 𝓘(ℝ, E) (fun p => f (endMap σ p)) z)
    (hg : ∀ p ∈ strip, T ≤ ((σ : ℤ) : ℝ) * p.2 → g p = f p) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => g (endMap σ p)) z :=
  convergesExponentially_comp_near (η := 1) (v := 0) (e := fun _ => 0) (Φ := id) (T := T)
    (by rwa [one_mul]) (EndLimit.const 0 σ) (fun s hs => by simpa using hs)
    (fun p hp _ => ⟨by simp, hp⟩) hg

variable {u : C(closedBall (0 : ℂ) 1, X)} {x y v : X}

/-- The corner form at the middle vertex in the coordinates of the middle corner. -/
theorem cornerForm_negI_eq {q : ℝ × ℝ} (hq : q.2 < 0) :
    cornerForm (-I) (diskExtension u) q = stripForm u (cornerPoint q) := by
  rw [← Orientation.diskExtension_stripPoint_eq,
    stripPoint_eq_of_halfPlanePoint (FarFloer.ContactIndependence.add_one_ne_zero hq)
      (FarFloer.ContactIndependence.halfPlanePoint_cornerPoint hq),
    Orientation.stripPoint_eq_stripMap]
  rfl

/-- **The ends of a rotated triangle** are the ends of the triangle, moved on by one vertex. -/
theorem rotateTriangle_ends
    (hx : ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (endMap (-1) p)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, E)
      (fun p => stripForm u (cornerPoint (endMap (-1) p))) y)
    (hv : ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm u (endMap 1 p)) v) :
    ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm (rotateTriangle u) (endMap (-1) p)) v ∧
      ConvergesExponentially 𝓘(ℝ, E)
        (fun p => stripForm (rotateTriangle u) (cornerPoint (endMap (-1) p))) x ∧
      ConvergesExponentially 𝓘(ℝ, E) (fun p => stripForm (rotateTriangle u) (endMap 1 p)) y := by
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨e, T₀, he, hΦ⟩ := exists_cornerCoord_left
    refine convergesExponentially_comp_near (f := stripForm u) (η := -1) (σ := -1) (T := T₀)
      (Φ := cornerCoord) (v := ((1 : ℝ), (0 : ℝ))) (by simpa using hv) he
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2]) (fun p hp ht => ?_)
      fun p hp ht => stripForm_rotateTriangle u (hΦ p hp (by simpa using ht)).1
    obtain ⟨hpt, e'⟩ := hΦ p hp (by simpa using ht)
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  · obtain ⟨e, T₀, he, hΦ⟩ := exists_cornerCoord_corner
    refine convergesExponentially_comp_near (f := stripForm u) (η := 1) (σ := -1) (T := T₀)
      (g := fun q => stripForm (rotateTriangle u) (cornerPoint q))
      (Φ := cornerCoord ∘ cornerPoint) (v := ((0 : ℝ), Real.log 2 / π)) (by simpa using hx) he
      (fun s hs => by simpa using hs) (fun q hq ht => ?_)
      fun q hq ht => stripForm_rotateTriangle u (hΦ q hq (by simpa using ht)).1
    obtain ⟨hpt, e'⟩ := hΦ q hq (by simpa using ht)
    exact ⟨by simpa using e', (mapsTo_cornerCoord hpt).1⟩
  · obtain ⟨e, T₀, he, hΦ⟩ := exists_cornerCoord_right
    refine convergesExponentially_comp_near (f := stripForm u ∘ cornerPoint) (η := -1) (σ := 1)
      (T := T₀) (v := ((1 : ℝ), -(Real.log 2 / π))) (by simpa using hy) he
      (Φ := fun p => -p + ((1 : ℝ), -(Real.log 2 / π)) + e p)
      (fun s hs => by constructor <;> simp <;> linarith [hs.1, hs.2])
      (fun p hp ht => ⟨by simp, (hΦ p hp (by simpa using ht)).2.1⟩) fun p hp ht => ?_
    obtain ⟨hpt, -, -, e'⟩ := hΦ p hp (by simpa using ht)
    rw [stripForm_rotateTriangle u hpt, e']
    rfl

end End

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X}
  {Φ : (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Set ((ℝ × ℝ) × X)} {ρ R : ℝ}

/-- **The section of a triangle rotated twice** is good, when the triangle is smooth with
exponential ends. -/
theorem rep_mem_triangleSections_turnedUpper {p : ℝ≥0∞} [Fact (1 ≤ p)]
    (hc : IsTriangleChart Tβ Tγ Tα y v x Φ Ψ V W ρ R) {u : C(closedBall (0 : ℂ) 1, X)}
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) ∞ (diskExtension u) puncturedTriangle)
    (hx : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => cornerForm 1 (diskExtension u) (q.1, -q.2)) x)
    (hy : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ)
      (fun q => cornerForm (-I) (diskExtension u) (q.1, -q.2)) y)
    (hv : ConvergesExponentially 𝓘(ℝ, Fin d → ℂ) (cornerForm 1 (diskExtension u)) v)
    {ξ : Punctured.PuncturedSections d isSpaced_zero p}
    (hξ : IsTriangleSection Φ ρ (Punctured.rep ξ) (turnedUpperTriangle u)) :
    Punctured.rep ξ ∈ triangleSections d := by
  have e : ∀ w : C(closedBall (0 : ℂ) 1, X), ∀ q : ℝ × ℝ,
      cornerForm 1 (diskExtension w) q = stripForm w q := fun w q => by rw [stripForm_eq_cornerForm]
  have hdeep : ∀ {q : ℝ × ℝ}, (1 : ℝ) ≤ (((-1 : ℤˣ) : ℤ) : ℝ) * q.2 → q.2 < 0 := fun h => by
    simp at h
    linarith
  obtain ⟨h₁, h₂, h₃⟩ := rotateTriangle_ends (u := u) (x := x) (y := y) (v := v)
    (by simpa [endMap_apply, e] using hx)
    (convergesExponentially_congr (f := cornerForm (-I) (diskExtension u)) (T := 1)
      (g := fun q => stripForm u (cornerPoint q)) (by simpa [endMap_apply] using hy)
      fun q _ hq => (cornerForm_negI_eq (hdeep hq)).symm)
    (by rw [← stripForm_eq_cornerForm] at hv; simpa [endMap_apply] using hv)
  obtain ⟨h₁', h₂', h₃'⟩ := rotateTriangle_ends h₁ h₂ h₃
  refine rep_mem_triangleSections_of_triangle hc
    (contMDiffOn_rotateTriangle (contMDiffOn_rotateTriangle hsm)) ?_ ?_ ?_ hξ
  · simpa [endMap_apply, e] using h₁'
  · simpa [endMap_apply] using convergesExponentially_congr
      (g := cornerForm (-I) (diskExtension (rotateTriangle (rotateTriangle u)))) (T := 1) h₂'
      fun q _ hq => cornerForm_negI_eq (hdeep hq)
  · rw [← stripForm_eq_cornerForm]
    simpa [endMap_apply] using h₃'

end FloerTheory.RectangleSigns

end
