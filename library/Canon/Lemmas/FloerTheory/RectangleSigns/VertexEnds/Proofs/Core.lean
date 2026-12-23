/-
The signed end of rectangles at a regular rectangle with a regular disc at an infinite end.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.BandPrior
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.FramePoint
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.GluingData
import Canon.Lemmas.FloerTheory.RectangleSigns.VertexEnds.Proofs.SignedEnd
import Canon.Lemmas.FloerAnalysis.TRI.Proofs.RectangleVertexCore

/-!
# The signed end at an infinite end of a rectangle

A regular rectangle of index `-1` and a regular disc of index one at one of the two infinite ends
of its strip give, for coordinates in which a sign directs the configuration, an end of that sign
of the rectangles of the class of the splice (Ozsváth and Szabó, proof of Theorem 8.16, with
signs).

## Main results

* `FloerTheory.RectangleSigns.isSignedEnd_frameEndSet_of_class`: the signed end.
-/

open Set Metric Filter MeasureTheory HeegaardFloer
open scoped Manifold ContDiff Topology ENNReal Real
open FloerAnalysis
open FloerTheory.SignedRectangles (IsSignedEnd)
open GLUB (stripPointIn)

noncomputable section

namespace FloerTheory.RectangleSigns

variable {N : ℕ} {D : MultiDiagram N} (Δ : MultiAnalyticData D)
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {W : Type*} [MetricSpace W]
  {e : SymmetricProductSpace D.Surface D.d → W} (hemb : Topology.IsEmbedding e)
  {a b c g : Fin N} {P : Fin 4 → D.PathOn} {σ : Fin 4 → ℝ → ℝ}
  {J : RectangleFields D.Surface D.d} {x y z v w : SymmetricProductSpace D.Surface D.d}
  {R : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
    (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) x y z v}
  {q : ℝ × C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d)}

/-- **The signed end at an infinite end.**  A regular rectangle of index `-1` and a regular disc
of index one at the vertex `v` (`k = false`) or `x` (`k = true`), directed by `σ'`, give an end of
that sign of the space of rectangles of the class that those near the splice have. -/
theorem isSignedEnd_frameEndSet_of_class (hp : 2 < p) (hp' : p ≠ ⊤) (hab : a ≠ b) (hbc : b ≠ c)
    (hcg : c ≠ g) (hga : g ≠ a) (hac : a ≠ c)
    (hP : ∀ m, IsNearlySymmetricPathFor SymmetricProductSpace.mk Δ.nearDiagonal Δ.metric (P m))
    (hJ : IsMovedRectangleFamily Δ.nearDiagonal Δ.metric P σ J) (hq : q ∈ rectangleModuli J R)
    (hqreg : IsRegularRectangle (D.curve a) (D.curve b) (D.curve c) (D.curve g) p J q)
    (hR : Polygon.IsRectangleClassIndex (D.curve a) (D.curve b) (D.curve c) (D.curve g) R (-1))
    (k : Bool)
    {φ : WhitneyClass (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v) (bif k then x else w)}
    (hu : u ∈ moduliSpace 𝓘(ℝ, Fin D.d → ℂ) (P (bif k then 0 else 3))
      (torus (range ∘ D.curve a)) (torus (range ∘ D.curve (bif k then b else g)))
      (bif k then w else v) (bif k then x else w) φ)
    (hureg : TR.IsRegularDisc p (P (bif k then 0 else 3)) (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v)
      (bif k then x else w) u)
    (hφ : IsMaslovIndex (range ∘ D.curve a) (range ∘ D.curve (bif k then b else g)) φ 1)
    {κ : RectangleClass (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) (bif k then w else x) y z
      (bif k then v else w)}
    {σ' : ℤ} (hσ : σ' = 1 ∨ σ' = -1)
    {𝒞 : Set (Set ↥(rectangleModuli J κ) × (↥(rectangleModuli J κ) → ℝ))}
    (hchart : ∀ m : rectangleModuli J κ,
      ∃ e : OpenPartialHomeomorph ↥(rectangleModuli J κ) ℝ, m ∈ e.source)
    (hdir : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      IsDirectedVertex k x y z v w q u J (P (bif k then 0 else 3)) p 𝒞 σ')
    (hclass : letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
      ∃ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (ℓ : ℝ) (hℓ : 0 < ℓ)
        (u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace D.Surface D.d))
        (hu' : BoundaryIn (rectangleBoundary 0 (Real.tanh (π * ℓ)) (torus (range ∘ D.curve a))
          (torus (range ∘ D.curve b)) (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g))
          (bif k then w else x) y z (bif k then v else w)) u'), |ℓ - q.1| ≤ ε →
        (∀ (s : Icc (0 : ℝ) 1) (t : ℝ), dist (frameTurn k u' (stripPointIn s t))
          (GLUB.splice (fun s t => frameTurn k q.2 (stripPointIn s t))
            (fun s t => frameTurn k u (stripPointIn s t)) 0 (2 * T) s t) ≤ ε) →
        rectangleClassAt (tanh_heights hℓ) u' hu' = κ) :
    letI : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
    IsSignedEnd 𝒞 (frameEndSet (fun m : ↥(rectangleModuli J κ) => m.1.2) (fun m => m.1.1) k
      q.1 q.2 u) σ' := by
  let : MetricSpace (SymmetricProductSpace D.Surface D.d) := hemb.comapMetricSpace e
  have hag : a ≠ g := hga.symm
  have his : a ≠ bif k then b else g := by cases k <;> assumption
  obtain ⟨hh₀, hW, -, -⟩ := id hq
  obtain ⟨-, hWw, huq, hhol⟩ := id hu
  have hend : ∀ z' : closedBall (0 : ℂ) 1, ‖(z' : ℂ)‖ = 1 → (z' : ℂ).re = 0 → u z' ∈
      torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve (bif k then b else g)) :=
    fun z' hn hre => ⟨hWw.2.2.1 z' hn hre.ge, hWw.2.2.2 z' hn hre.le⟩
  have hd₀ := hWw.1 StripPath.bottomPoint rfl ▸
    hend StripPath.bottomPoint (by simp [StripPath.bottomPoint]) (by simp [StripPath.bottomPoint])
  have hd₁ := hWw.2.1 StripPath.topPoint rfl ▸
    hend StripPath.topPoint (by simp [StripPath.topPoint]) (by simp [StripPath.topPoint])
  have hw : w ∈ torus (range ∘ D.curve a) ∩ torus (range ∘ D.curve (bif k then b else g)) := by
    cases k
    exacts [hd₁, hd₀]
  -- the chart families and the coefficients in them
  have hcoef := Δ.hasRectangleCoefficients hab hbc hcg P σ
  obtain ⟨h, c₀, Φ, Ψ, V, W', ρ, R₀, hq0, hh, hc₀, H, hnear, hsec⟩ :=
    Δ.exists_rectangleVertexCharts hab hbc hcg hag hp hp' hP hcoef hJ k hR hq hqreg hw hu
  have hρ := H.rectangle.radius_pos
  have hr : ρ / 2 < ρ := half_lt_self hρ
  obtain ⟨C, hCk, hC₀⟩ : ∃ C : Bool → Finset ℝ, C k = {0, h} ∧ C (!k) = ∅ :=
    ⟨fun m => if m = k then {0, h} else ∅, if_pos rfl, if_neg (Bool.not_ne_self k)⟩
  have hC : ∀ m, IsSpaced (C m) := fun m => by
    rcases Bool.eq_or_eq_not m k with rfl | rfl
    · exact hCk ▸ isSpaced_pair hh
    · exact hC₀ ▸ Punctured.isSpaced_empty
  obtain ⟨ξ, hξ, hξle, ⟨R₁, hab₁⟩, hzero, hbij⟩ := hsec (C k) (hC k) hCk
  have habT : ∀ᶠ T in atTop, ∃ R', Punctured.IsPuncturedCoeff ({0, h} : Finset ℝ)
      ((univ : Set (EuclideanSpace ℝ (Fin 0))) ×ˢ Ioo (-bandRadius h) (bandRadius h)) ρ R'
      (rectangleLead h (glueVertex k T Φ) fun _ => J)
      (rectangleZero h (glueVertex k T Φ) fun _ => J) := by
    filter_upwards [eventually_ge_atTop (|h| + R₀ + 1)] with T hT
    exact hcoef _ _ _ _ h hh _ _ _ _ _ _ (H.isRectangleChart_glue hT) univ _ isOpen_univ
      (hJ.isSmoothRectangleFamilies 0)
  have hdisc : TR.IsDiscChart (torus (range ∘ D.curve a))
      (torus (range ∘ D.curve (bif k then b else g))) (bif k then w else v)
      (bif k then x else w) (Φ !k) (Ψ !k) (V !k) (W' !k) ρ R₀ := by
    cases k <;> exact H.disc
  have hWD : IsWhitneyDisk (torus (range ∘ D.curve a))
      (bif k then torus (range ∘ D.curve b) else torus (range ∘ D.curve g))
      (bif k then w else v) (bif k then x else w) u := by
    cases k <;> exact hWw
  -- the centre of the disc and the pieces
  obtain ⟨z₁, z₂, hne⟩ := GLUA.exists_ne_of_isMaslovIndex (D.isCurveFamily_curve a)
    (D.isCurveFamily_curve _) (D.pair a _ his).crosses hd₀ hφ one_ne_zero hWw huq
  have hne' : ∀ c', ∃ q', u q' ≠ c' := fun c' => by
    by_contra! hc'
    exact hne ((hc' z₁).trans (hc' z₂).symm)
  obtain ⟨ψ, Rc, εc, Φc, hεc, hsupp, hψ, hpair, hcen, hid⟩ := H.exists_frameCentre
    (S := rectangleModuli J κ) (ev := fun m : rectangleModuli J κ => m.1.2)
    (continuous_snd.comp continuous_subtype_val) hWD (hne' _)
    (StripDisc.contMDiffOn_stripForm hhol.1)
    fun q' hq' => (hnear q' ⟨Ioo_subset_Icc_self hq', mem_univ _⟩).1
  obtain ⟨m, Q, hm, hrad, hU, hD, ha₁, hb₁, ⟨hreg₂, ha₂, hb₂, hfun⟩, col, hreg₁, B, hB, δ, hδ,
      hδr, hδU, F, -, hF, hFv⟩ :=
    Δ.exists_rectangleVertexPieces hab hag hp hp' (hP (bif k then 0 else 3)) hφ hd₀ hd₁ hu hureg
      hc₀ H hnear hC₀ hξ hξle hab₁ hzero hbij hψ hsupp hpair
  -- glued zeros
  have hpos : 0 < h + c₀ := hq0 ▸ hh₀
  obtain ⟨η₁, M₁, L₁, σ₁, -, hend₁⟩ := hJ.exists_hasEndPath hpos k
  obtain ⟨η₂, M₂, L₂, σ₂, -, hend₂⟩ := hJ.exists_hasEndPath hpos (!k)
  have hI : Icc (-(1 / 4) : ℝ) (1 / 4) ⊆ Ioo (-(1 / 2) : ℝ) (1 / 2) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hglue : Punctured.HasGluedBandZeros Q hC₀ h Φ J c₀ :=
    H.hasGluedBandZeros hp hp' hC₀ hCk hr hrad hc₀ hab₁
      (habT.mono fun T => fun ⟨R', hR'⟩ => ⟨R', hCk.symm ▸ isPuncturedCoeff_height hR'⟩)
      hend₁ hend₂ (Δ.isStripCoeff_movedPath his k (hP _) hdisc) hI isOpen_Ioo hI
      (fun x₀ => contDiffOn_coefficients_movedPath (!k) (hP _).1 x₀)
      (fun s hs => movedPath_zero k _ hs) ha₁ hb₁ ha₂ hb₂ hreg₁ hreg₂ hB hδ hδr hδU hF hFv
  -- members and readings
  obtain ⟨n, e', he⟩ := Δ.exists_isStripTarget
  have hmem := H.exists_member_of_frame_zero (hC := hC) (p := p) (U := q.2) (D := u) (k := κ)
    (J := J) (c₀ := c₀) hr hCk hp hp' hc₀ habT
    (fun L hL ζ hζ q' t => (hJ.nearlySymmetric (L, ζ) ⟨hL, ball_subset_closedBall hζ,
      disjoint_left.1 (disjoint_ball_rectangleCorners _) hζ⟩).1.1 0
      (left_mem_Icc.2 zero_le_one) q' t)
    (fun L hL u' hu' hsm heq =>
      Δ.isHolomorphicRectangle_of_moved hab hcg hag hJ hL hu' hsm heq)
    (hq0 ▸ hclass)
  have hsec' : ∀ T, |h| + R₀ + 1 ≤ T → ∀ m : rectangleModuli J κ, |m.1.1 - h| < bandRadius h →
      (∀ q' ∈ rectangleStrip h,
        (q', stripForm m.1.2 (bandPoint h (m.1.1 - h) q')) ∈ glueVertexSet k T R₀ W' ∧
        ‖glueVertex k T Ψ (q', stripForm m.1.2 (bandPoint h (m.1.1 - h) q'))‖ ≤ ρ / 2) →
      ∃ ξ : Punctured.PuncturedSections D.d (hC k) p,
        EqOn (Punctured.rep ξ)
          (fun q' => glueVertex k T Ψ (q', stripForm m.1.2 (bandPoint h (m.1.1 - h) q')))
          (rectangleStrip h) ∧
        rectangleEquation h (glueVertex k T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, m.1.1 - h), ξ) = 0 := by
    intro T hT m hm hread
    obtain ⟨hℓ, hWm, hhm, -⟩ := m.2
    obtain ⟨bx, bv, by', bz⟩ := Δ.rectangle_moved_bounds hab hbc hcg hag hJ hℓ hWm hP hhm
      (he a b hab).contMDiff
    exact H.exists_frameSection_of_reading (hC := hC) hCk (he a b hab) hp' hr hT hm hhm
      bx bv by' bz hread
  -- the rectangle is not constant
  obtain ⟨⟨⟨hxa, hxb⟩, -, hyc⟩, -⟩ := rectangle_vertices_mem hh₀ hW
  have hneU : ∃ q', q.2 q' ≠ bif k then v else x := by
    by_contra! hc'
    have e₀ := (apply_rectangleVertex hW 0).symm.trans (hc' _)
    have e₁ := (apply_rectangleVertex hW 1).symm.trans (hc' _)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at e₀ e₁
    exact D.notMem_torus_of_mem hab hbc hac hxa hxb (e₀.trans e₁.symm ▸ hyc)
  have : Subsingleton (Fin (m k) → ℝ) := by rw [hm]; infer_instance
  -- the point of evaluation and the normalisations
  have hDW : ∀ q' : ℝ × ℝ, q'.1 ∈ Ioo (0 : ℝ) 1 → (q', stripForm u q') ∈ W' !k :=
    fun q' hq' => (hnear q' ⟨Ioo_subset_Icc_self hq', mem_univ _⟩).1
  obtain ⟨p₀, ℓ, w₀, hp₀, hw₀, hder⟩ :=
    exists_frame_point H hWD (hne' _) (StripDisc.contMDiffOn_stripForm hhol.1) hDW
  have hbound : ∀ i, ∃ L, 0 ≤ L ∧ ∀ η : Punctured.PuncturedSections D.d (hC i) p, ∀ r' : ℝ,
      (∀ q', ‖Punctured.rep η q'‖ ≤ r') → ‖(Q i).functional η‖ ≤ L * r' := fun i => by
    rcases Bool.eq_or_eq_not i k with rfl | rfl
    · exact ⟨0, le_rfl, fun η r' _ => by simp [Subsingleton.elim ((Q _).functional η) 0]⟩
    · exact exists_functional_le_weight hp hp' hC₀ _ hψ hfun
  have hdata : IsVertexData k (torus (range ∘ D.curve a)) (torus (range ∘ D.curve b))
      (torus (range ∘ D.curve c)) (torus (range ∘ D.curve g)) x y z v w q u J
      (P (bif k then 0 else 3)) h c₀ ρ R₀ Φ Ψ V W' Q p₀ ℓ :=
    ⟨hq0, hh, hc₀, H, hnear, hCk, hC₀, hm, hrad, hU, hD, ha₁, hb₁, ha₂, hb₂, ⟨col, hreg₁⟩, hreg₂,
      ⟨ξ, hξ, hξle, hzero, hbij⟩, hp₀, w₀, hw₀, hder⟩
  rw [hq0] at hW ⊢
  have hcen' := H.exists_frameCentre_iff hr hCk hC₀ hrad hD
    (U := q.2) (ℓ := fun m : rectangleModuli J κ => m.1.1) hεc hsupp hid hfun
  exact isSignedEnd_frameEndSet H hr hCk hC₀ hrad hU hD hp hp' hc₀ hW hWD hneU (hne' w) hchart
    (hcen q.2)
    (IsJoinedRectangleVertex.exists_frame_spliced_of_centre H hr hCk hC₀ hrad hU hD hp hp' hc₀
      hglue hcen' hmem)
    (IsJoinedRectangleVertex.exists_forall_frame_eq_of_centre H hr hCk hC₀ hrad hU hD hp hp' hc₀
      hglue hcen' hsec')
    hsec'
    (fun _ hδ' => exists_norm_band_zero_le H hp hp' hC₀ hCk hr hrad hc₀ hab₁
      (habT.mono fun T => fun ⟨R', hR'⟩ => ⟨R', hCk.symm ▸ isPuncturedCoeff_height hR'⟩)
      hend₁ hend₂ (Δ.isStripCoeff_movedPath his k (hP _) hdisc) hI isOpen_Ioo hI
      (fun x₀ => contDiffOn_coefficients_movedPath (!k) (hP _).1 x₀)
      (fun s hs => movedPath_zero k _ hs) ha₁ hb₁ ha₂ hb₂ hreg₁ hreg₂ hB hδ hδr hδU hF hFv
      hbound hδ')
    ⟨Ioo_subset_Icc_self hp₀, mem_univ _⟩ (hDW p₀ hp₀) hw₀ hder hσ
    (hdir h c₀ ρ R₀ Φ Ψ V W' C hC hC₀ m Q p₀ ℓ hdata)

end FloerTheory.RectangleSigns

end
