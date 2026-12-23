/-
The members near a rectangle with a disc at an infinite end as readings, and their direction.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Coordinates.Setting
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.GluingData

/-!
# Readings at an infinite end

A section near the spliced one that reads a rectangle is a reading of it in the glued chart family
at the height of the rectangle of the pieces.  Beyond the band the form at the point of the disc is
the coordinate of that reading by the form alone at the moved point.  So the configuration is
directed by minus the sign of that border at the spliced sections, as soon as at every reading
where such a border frames the operator the coordinate times the sign grows with it (Ozsváth and
Szabó, proof of Theorem 8.16, with signs).

## Main definitions

* `FloerTheory.RectangleSigns.HasVertexSign`: the sign of the border at the spliced sections.

## Main results

* `FloerTheory.RectangleSigns.frameValue_eq_rectangleCoordinate`: the value is a coordinate.
* `FloerTheory.RectangleSigns.exists_isRectangleReading_of_frame`: the reading.
* `FloerTheory.RectangleSigns.isDirectedVertex_of_readings`: the direction from the sign.
-/

open scoped Manifold ContDiff Topology ENNReal Real
open Set Metric Filter MeasureTheory
open HeegaardFloer
open SingularInstanton FloerAnalysis FloerAnalysis.Punctured

noncomputable section

namespace FloerTheory.RectangleSigns

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ}

omit [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] in
/-- **The value at the disc is a coordinate.**  Beyond the band the form at the point of the disc
is the form at the moved point in the glued family, whatever the height. -/
theorem frameValue_eq_rectangleCoordinate {h : ℝ} (hh : 0 < h) {j : Bool} {T : ℝ} {p₀ : ℝ × ℝ}
    (hT : |p₀.2| + 3 * h < T) (Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ)
    (ℓ : (Fin d → ℂ) →L[ℝ] ℝ) (b : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    frameValue j T (Ψ !j) p₀ ℓ b.2 =
      rectangleCoordinate h (glueVertex j T Ψ) 0 (p₀ + (0, 2 * GLUA.pieceShift T j)) ℓ b := by
  obtain ⟨s, t⟩ := p₀
  obtain ⟨h₁, h₂⟩ := abs_le.1 (le_refl |t|)
  have hw : rectangleBandWeight h (t + 2 * GLUA.pieceShift T j) = 0 := by
    refine bandWeight_eq_zero hh ?_
    cases j
    · exact Or.inr (by simp [GLUA.pieceShift]; linarith)
    · exact Or.inl (by simp [GLUA.pieceShift]; linarith)
  cases j
  · simp only [GLUA.pieceShift, cond_false] at hw
    simp [frameValue, rectangleCoordinate, bandPoint, glueVertex, GLUB.glueTime, GLUA.pieceShift,
      hw, show ¬ t + (2 * T + -T) ≤ 0 by linarith, add_assoc,
      show 2 * T + (-T + -T) = 0 by ring]
  · simp only [GLUA.pieceShift, cond_true, mul_neg] at hw
    simp [frameValue, rectangleCoordinate, bandPoint, glueVertex, GLUB.glueTime, GLUA.pieceShift,
      hw, show t + (-(2 * T) + T) ≤ 0 by linarith, add_assoc,
      show -(2 * T) + (T + T) = 0 by ring]

variable {a b c e : Fin d → Circle → S} {j : Bool}
  {x y z v w : SymmetricProductSpace S d}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {J : RectangleFields S d}
  {K : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {R : RectangleClass (torus fun m => range (a m)) (torus fun m => range (b m))
    (torus fun m => range (c m)) (torus fun m => range (e m)) (bif j then w else x) y z
    (bif j then v else w)}
  {h ρ R₀ T : ℝ} {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → SymmetricProductSpace S d}
  {Ψ : Bool → (ℝ × ℝ) × SymmetricProductSpace S d → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))}
  {W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace S d)}

/-- **The reading of a member** from a section of the frame that reads it. -/
theorem exists_isRectangleReading_of_frame
    (H : IsJoinedRectangleVertex j (torus fun m => range (a m)) (torus fun m => range (b m))
      (torus fun m => range (c m)) (torus fun m => range (e m)) h x y z v w Φ Ψ V W ρ R₀)
    (hh : 1 / 5 ≤ h) (hT : |h| + R₀ + 1 ≤ T) (m : rectangleModuli J R)
    (hm : |m.1.1 - h| < bandRadius h) {C₀ : Finset ℝ} {hC : IsSpaced C₀} (hC₀ : C₀ = {0, h})
    (ξ : PuncturedSections d hC 4)
    (hξ : IsBandSection h (glueVertex j T Φ) ρ (m.1.1 - h) (rep ξ) m.1.2)
    (hzero : rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
      ((0, m.1.1 - h), ξ) = 0) :
    ∃ ξ' : RectangleW d hh, rep ξ' = rep ξ ∧
      IsRectangleReading a b c e J m.1 hh (glueVertex j T Φ) (glueVertex j T Ψ) (m.1.1 - h) ξ' := by
  subst hC₀
  exact ⟨ξ, rfl, _, y, z, _, _, _, _, _, isSmoothRectangle_of_mem m.2,
    H.isRectangleChart_glue hT, (add_sub_cancel _ _).symm, hm, hξ, hzero⟩

variable {W' : Type*} [MetricSpace W'] {f : SymmetricProductSpace S d → W'}
  (hemb : Topology.IsEmbedding f) {o : RectangleSignFunction S d} {σ : ℤ}
  {𝒞 : Set (Set ↥(rectangleModuli J R) × (↥(rectangleModuli J R) → ℝ))}

variable (j a b c e x y z v w q u J K) in
/-- At the spliced sections of the rectangle `q` and the disc `u` that read members of `M`, the
border by the height column and the form at the point of the disc frames, with the sign `-σ`. -/
def HasVertexSign (M : Set (ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)))
    (o : RectangleSignFunction S d) (σ : ℤ) : Prop :=
  letI : MetricSpace (SymmetricProductSpace S d) := hemb.comapMetricSpace f
  ∀ (h c₀ ρ R₀ : ℝ) (hh : 1 / 5 ≤ h) Φ Ψ (V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ)))
    (W : Bool → Set ((ℝ × ℝ) × SymmetricProductSpace S d)) (C : Bool → Finset ℝ)
    (hC : ∀ k, IsSpaced (C k)) (hC₀ : C (!j) = ∅) (n : Bool → ℕ)
    (P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) 4 (Fin (n k) → ℝ))
    (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ),
  IsVertexData j (torus fun m => range (a m)) (torus fun m => range (b m))
    (torus fun m => range (c m)) (torus fun m => range (e m)) x y z v w q u J K h c₀ ρ R₀
    Φ Ψ V W P p₀ ℓ →
  ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (m : M)
    (ζ : PuncturedSections d (hN.isSpaced hC) 4) (ξ : RectangleW d hh),
    |m.1.1 - (h + c₀)| ≤ δ → ‖ζ‖ ≤ δ →
    rep ξ = rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)) →
    IsRectangleReading a b c e J m.1 hh (glueVertex j T Φ) (glueVertex j T Ψ) (m.1.1 - h) ξ →
    IsRectangleFraming (coordinateBorder
        (heightLinearization J hh (glueVertex j T Φ) (m.1.1 - h) ξ) 0
        (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T j)))))
      (sliceLinearization J hh (glueVertex j T Φ) (m.1.1 - h) ξ) ∧
    o h hh (glueVertex j T Φ) (m.1.1 - h) ξ (coordinateBorder
        (heightLinearization J hh (glueVertex j T Φ) (m.1.1 - h) ξ) 0
        (ℓ.comp (rectangleEval hh (p₀ + (0, 2 * GLUA.pieceShift T j))))) = -σ

/-- **The direction is minus the sign of the border at the spliced sections.**  If at every reading
framed by a form at a point the sign of that border times a coordinate grows with the coordinate of
the form, and near the spliced sections that sign is `-σ`, then `σ` directs the configuration. -/
theorem isDirectedVertex_of_readings
    (hq : 1 / 5 < q.1)
    (hgrow : ∀ (m : rectangleModuli J R) (t : ℝ) (ht : 1 / 5 ≤ t) Φ Ψ (δ : ℝ)
      (ξ : RectangleW d ht) (q₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ), 1 / 5 < m.1.1 →
      IsRectangleReading a b c e J m.1 ht Φ Ψ δ ξ → q₀ ∈ interior strip →
      IsRectangleFraming (coordinateBorder (heightLinearization J ht Φ δ ξ) 0
        (ℓ.comp (rectangleEval ht q₀))) (sliceLinearization J ht Φ δ ξ) →
      ∃ g ∈ 𝒞, m ∈ g.1 ∧ ∃ N ∈ 𝓝 m,
        ContinuousOn (fun n : rectangleModuli J R => rectangleCoordinate t Ψ 0 q₀ ℓ n.1) N ∧
        InjOn (fun n : rectangleModuli J R => rectangleCoordinate t Ψ 0 q₀ ℓ n.1) N ∧
        ∀ n ∈ N, ∀ n' ∈ N,
          rectangleCoordinate t Ψ 0 q₀ ℓ n.1 < rectangleCoordinate t Ψ 0 q₀ ℓ n'.1 →
          (o t ht Φ δ ξ (coordinateBorder (heightLinearization J ht Φ δ ξ) 0
              (ℓ.comp (rectangleEval ht q₀))) : ℝ) * g.2 n <
            o t ht Φ δ ξ (coordinateBorder (heightLinearization J ht Φ δ ξ) 0
              (ℓ.comp (rectangleEval ht q₀))) * g.2 n')
    (hlaw : HasVertexSign a b c e j x y z v w q u J K hemb (rectangleModuli J R) o σ) :
    letI : MetricSpace (SymmetricProductSpace S d) := hemb.comapMetricSpace f
    IsDirectedVertex j x y z v w q u J K 4 𝒞 σ := by
  let : MetricSpace (SymmetricProductSpace S d) := hemb.comapMetricSpace f
  intro h c₀ ρ R₀ Φ Ψ V W C hC hC₀ n P p₀ ℓ hd
  obtain ⟨δ, hδ, T₀, hT₀⟩ := hlaw h c₀ ρ R₀ hd.le_height Φ Ψ V W C hC hC₀ n P p₀ ℓ hd
  have hh : (0 : ℝ) < h := by linarith [hd.le_height]
  have hq' : 0 < q.1 - 1 / 5 := sub_pos.2 hq
  refine ⟨min δ (min ((bandRadius h - |c₀|) / 2) ((q.1 - 1 / 5) / 2)),
    lt_min hδ (lt_min (by linarith [hd.abs_lt]) (half_pos hq')),
    max T₀ (max (|h| + R₀ + 1) (|p₀.2| + 3 * h)), fun T hT hN m ζ hm hζ _ hband hzero => ?_⟩
  obtain ⟨hT', hTR, hTp⟩ : T₀ < T ∧ |h| + R₀ + 1 < T ∧ |p₀.2| + 3 * h < T := by
    simpa only [gt_iff_lt, max_lt_iff] using hT
  have hrad : |m.1.1 - h| < bandRadius h := by
    have h₁ := hm.trans ((min_le_right _ _).trans (min_le_left _ _))
    have h₂ := abs_sub_le (m.1.1 - h) c₀ 0
    rw [sub_zero, sub_zero, sub_sub] at h₂
    linarith [hd.abs_lt]
  obtain ⟨ξ, hξ, hread⟩ := exists_isRectangleReading_of_frame hd.joined hd.le_height hTR.le m hrad
    hd.punctures _ hband hzero
  obtain ⟨hfr, ho⟩ := hT₀ T hT' hN m ζ ξ (hm.trans (min_le_left _ _))
    (hζ.trans (min_le_left _ _)) hξ hread
  have hq₀ : p₀ + (0, 2 * GLUA.pieceShift T j) ∈ interior strip := by
    rw [strip, interior_prod_eq, interior_Icc, interior_univ]
    exact ⟨by simpa using hd.point, mem_univ _⟩
  have hm₅ : 1 / 5 < m.1.1 := by
    have h₁ := (abs_le.1 (hm.trans ((min_le_right _ _).trans (min_le_right _ _)))).1
    linarith [hd.height_eq]
  obtain ⟨g, hg, hmg, N, hN', hcont, hinj, hmono⟩ := hgrow m h hd.le_height _ _ _ ξ _ ℓ hm₅ hread
    hq₀ hfr
  have he : (fun n : rectangleModuli J R => frameValue j T (Ψ !j) p₀ ℓ n.1.2) =
      fun n => rectangleCoordinate h (glueVertex j T Ψ) 0 (p₀ + (0, 2 * GLUA.pieceShift T j)) ℓ
        n.1 := funext fun n => frameValue_eq_rectangleCoordinate hh hTp Ψ ℓ n.1
  refine ⟨g, hg, hmg, N, hN', he ▸ hcont, he ▸ hinj, fun n hn n' hn' hlt => ?_⟩
  rw [frameValue_eq_rectangleCoordinate hh hTp Ψ ℓ n.1,
    frameValue_eq_rectangleCoordinate hh hTp Ψ ℓ n'.1] at hlt
  have := hmono n' hn' n hn hlt
  rw [ho] at this
  push_cast at this
  linarith

end FloerTheory.RectangleSigns

end
