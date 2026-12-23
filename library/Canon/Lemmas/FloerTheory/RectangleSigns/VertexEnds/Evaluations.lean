/-
Evaluations along the neck of a rectangle with a disc at an infinite end.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Vertex.TopEvaluations
import Canon.Lemmas.FloerAnalysis.TRI.RectangleVertexEnds

/-!
# Evaluations at an infinite end of a rectangle

In the frame of the rectangle a form at a point of the disc is read at the moved point, beyond the
band, so whatever the height.  Where the form grows along the disc read with its far end above,
its value is lower at the longer of two nearby necks, and members spliced over a short interval of
lengths have sections near the spliced one in norm once small zeros are near in norm.  Hence a
direction of the coordinates near the spliced section is one along the neck (Ozsváth and Szabó,
*Holomorphic disks and topological invariants for closed three-manifolds*, §8.4.3, with signs).

## Main definitions

* `FloerTheory.RectangleSigns.frameValue`: the value of a form at the moved point of the disc.

## Main results

* `FloerTheory.RectangleSigns.frameValue_lt_of_isSplicedAt`: it is lower at the longer neck.
* `FloerTheory.RectangleSigns.exists_frame_evaluations`: the evaluations along the neck.
-/

open scoped Manifold ContDiff Topology ENNReal
open Set Metric Filter
open HeegaardFloer (strip)
open FloerAnalysis FloerAnalysis.Punctured
open GLUB (stripPointIn)

noncomputable section

namespace FloerTheory.RectangleSigns

/-- The value of the form `ℓ`, in the chart of the disc, at the point of the frame over `p₀`. -/
def frameValue {d : ℕ} {X : Type*} [TopologicalSpace X] (j : Bool) (T : ℝ)
    (Ψ : (ℝ × ℝ) × X → Fin d → ℂ) (p₀ : ℝ × ℝ) (ℓ : (Fin d → ℂ) →L[ℝ] ℝ)
    (u : C(closedBall (0 : ℂ) 1, X)) : ℝ :=
  ℓ (Ψ (p₀, stripForm u (p₀ + (0, 2 * GLUA.pieceShift T j))))

variable {j : Bool} {d : ℕ} {X : Type*} [MetricSpace X]

/-- The moved point of the disc, read with the end above. -/
theorem frameMove_add_eq (j : Bool) (T : ℝ) (p₀ : ℝ × ℝ) :
    frameMove j (frameMove j p₀ + (0, 2 * T)) = p₀ + (0, 2 * GLUA.pieceShift T j) := by
  cases j <;> ext <;> simp [frameMove, StripTurn.turn_apply, GLUA.pieceShift]
  ring

/-- **The value is lower at the longer neck**, where the form separates the disc at two times. -/
theorem frameValue_lt_of_isSplicedAt {Ψ : (ℝ × ℝ) × X → Fin d → ℂ}
    {D u u' : C(closedBall (0 : ℂ) 1, X)} {f₁ : Icc (0 : ℝ) 1 → ℝ → X} {p₀ : ℝ × ℝ}
    (hp₀ : p₀ ∈ strip) {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {T δ ε e : ℝ} (hδ : 0 ≤ δ)
    (hT : |p₀.2| + δ + 1 < T) (hε : ε ≤ e)
    (hwin : ∀ c c', dist c (stripForm D (frameMove j (frameMove j p₀ + (0, 0)))) ≤ e →
      dist c' (stripForm D (frameMove j (frameMove j p₀ + (0, -δ)))) ≤ e →
      ℓ (Ψ (p₀, c')) < ℓ (Ψ (p₀, c)))
    (hu : GLUB.IsSplicedAt f₁ (fun s t => frameTurn j D (stripPointIn s t)) ε 0 (2 * T)
      fun s t => frameTurn j u (stripPointIn s t))
    (hu' : GLUB.IsSplicedAt f₁ (fun s t => frameTurn j D (stripPointIn s t)) ε 0 (2 * T + δ)
      fun s t => frameTurn j u' (stripPointIn s t)) :
    frameValue j T Ψ p₀ ℓ u' < frameValue j T Ψ p₀ ℓ u := by
  have hm : frameMove j p₀ ∈ strip := frameMove_mem_strip_iff.2 hp₀
  have hs' : ∀ t : ℝ, ((frameMove j p₀).1, t) ∈ strip := fun t => ⟨hm.1, mem_univ _⟩
  have hlow : -|p₀.2| ≤ (frameMove j p₀).2 := by
    cases j <;> simp [frameMove, StripTurn.turn_apply, le_abs_self, neg_abs_le]
  have hdist : ∀ (v : C(closedBall (0 : ℂ) 1, X)) (c : ℝ), 0 ≤ c → c ≤ δ →
      GLUB.IsSplicedAt f₁ (fun s t => frameTurn j D (stripPointIn s t)) ε 0 (2 * T + c)
        (fun s t => frameTurn j v (stripPointIn s t)) →
      dist (stripForm v (p₀ + (0, 2 * GLUA.pieceShift T j)))
        (stripForm D (frameMove j (frameMove j p₀ + (0, -c)))) ≤ e := fun v c hc₀ hcδ hs => by
    have h := hs.2 ⟨(frameMove j p₀).1, hm.1⟩ ((frameMove j p₀).2 + 2 * T)
    simp only [GLUB.splice, GLUB.apply_stripPointIn] at h
    rw [if_neg (by linarith), show (frameMove j p₀).2 + 2 * T - (2 * T + c) =
        (frameMove j p₀).2 + -c by ring,
      stripForm_frameTurn j v (hs' _), stripForm_frameTurn j D (hs' _)] at h
    rw [← frameMove_add_eq j T p₀]
    simpa [Prod.add_def] using h.trans hε
  have du := hdist u 0 le_rfl hδ (by simpa using hu)
  rw [neg_zero] at du
  exact hwin _ _ du (hdist u' δ hδ le_rfl hu')

variable {p : ℝ≥0∞} [Fact (1 ≤ p)] [ChartedSpace (Fin d → ℂ) X] {Ta Tb Tc Td : Set X}
  {h ρ R r c₀ : ℝ} {x y z v w : X}
  {Φ : Bool → (ℝ × ℝ) × (Fin d → ℂ) → X} {Ψ : Bool → (ℝ × ℝ) × X → Fin d → ℂ}
  {V : Bool → Set ((ℝ × ℝ) × (Fin d → ℂ))} {W : Bool → Set ((ℝ × ℝ) × X)}
  {C : Bool → Finset ℝ} {hC : ∀ k, IsSpaced (C k)} {G : Bool → Type*}
  [∀ k, NormedAddCommGroup (G k)] [∀ k, NormedSpace ℝ (G k)]
  {P : ∀ k, PuncturedPiece (CR.realSubspace d) (hC k) p (G k)}
  {U D : C(closedBall (0 : ℂ) 1, X)}
  {J : ℝ × ℂ → ∀ q : X, TangentSpace 𝓘(ℝ, Fin d → ℂ) q →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) q}
  {k : RectangleClass Ta Tb Tc Td (bif j then w else x) y z (bif j then v else w)}
  {𝒞 : Set (Set ↥(rectangleModuli J k) × (↥(rectangleModuli J k) → ℝ))} {σ : ℤ}

/-- **The evaluations along the neck.**  Where small zeros of the glued band equation are near the
spliced section in norm and a value of a form is directed by `σ` times a coordinate at the members
whose sections are near it in norm, it is so at the members spliced over short intervals of late
lengths, and lower at the far end. -/
theorem exists_frame_evaluations
    (H : IsJoinedRectangleVertex j Ta Tb Tc Td h x y z v w Φ Ψ V W ρ R) (hr : r < ρ)
    (hCj : C j = {0, h}) (hC₀ : C (!j) = ∅) (hrad : ∀ k, (P k).coeff.radius = r)
    (hU : ∀ q ∈ rectangleStrip h, stripForm U (bandPoint h c₀ q) = Φ j (q, rep (P j).sol q))
    (hD : ∀ q ∈ strip, stripForm D q = Φ (!j) (q, rep (P !j).sol q))
    (hp : 2 < p) (hp' : p ≠ ⊤) (hc : |c₀| < bandRadius h)
    (hnode : frameTurn j D (vertexPoint 2) = frameTurn j U (vertexPoint 0))
    (hsec : ∀ T, |h| + R + 1 ≤ T → ∀ a : rectangleModuli J k, |a.1.1 - h| < bandRadius h →
      (∀ q ∈ rectangleStrip h,
        (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)) ∈ glueVertexSet j T R W ∧
        ‖glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q))‖ ≤ r) →
      ∃ ξ : PuncturedSections d (hC j) p,
        EqOn (rep ξ) (fun q => glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
          (rectangleStrip h) ∧
        rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
          ((0, a.1.1 - h), ξ) = 0)
    (hprior : ∀ δ > 0, ∃ m > 0, ∀ᶠ T in atTop, ∀ (hN : IsLongNeck C T) (t : ℝ)
      (ζ : PuncturedSections d (hN.isSpaced hC) p), |t - c₀| ≤ m →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, t), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
      (∀ q, ‖rep ζ q‖ ≤ m) → ‖ζ‖ ≤ δ)
    {p₀ : ℝ × ℝ} (hp₀ : p₀ ∈ strip) (hp₀W : (p₀, stripForm D p₀) ∈ W !j)
    {ℓ : (Fin d → ℂ) →L[ℝ] ℝ} {w₀ : ℝ} (hw₀ : 0 < w₀)
    (hder : HasDerivAt
      (fun s => ℓ (Ψ (!j) (p₀, stripForm D (frameMove j (frameMove j p₀ + (0, s)))))) w₀ 0)
    (hsign : ∃ δ > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ (hN : IsLongNeck C T) (a : rectangleModuli J k)
      (ζ : PuncturedSections d (hN.isSpaced hC) p), |a.1.1 - (h + c₀)| ≤ δ → ‖ζ‖ ≤ δ →
      EqOn (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)))
        (fun q => glueVertex j T Ψ (q, stripForm a.1.2 (bandPoint h (a.1.1 - h) q)))
        (rectangleStrip h) →
      IsBandSection h (glueVertex j T Φ) ρ (a.1.1 - h)
        (rep (frameSections hC hC₀ hN (gluedSection P hN + ζ))) a.1.2 →
      rectangleEquation h (glueVertex j T Φ) (fun _ : EuclideanSpace ℝ (Fin 0) => J)
        ((0, a.1.1 - h), frameSections hC hC₀ hN (gluedSection P hN + ζ)) = 0 →
      ∃ c ∈ 𝒞, a ∈ c.1 ∧ ∃ N ∈ 𝓝 a,
        ContinuousOn (fun b : rectangleModuli J k => frameValue j T (Ψ !j) p₀ ℓ b.1.2) N ∧
        InjOn (fun b : rectangleModuli J k => frameValue j T (Ψ !j) p₀ ℓ b.1.2) N ∧
        ∀ b ∈ N, ∀ b' ∈ N,
          frameValue j T (Ψ !j) p₀ ℓ b'.1.2 < frameValue j T (Ψ !j) p₀ ℓ b.1.2 →
          (σ : ℝ) * c.2 b < σ * c.2 b') :
    ∃ ε > 0, ∃ δ > 0, ∃ T₀ : ℝ, ∀ L₀ > T₀, ∃ g : rectangleModuli J k → ℝ,
      (∀ a : rectangleModuli J k, |a.1.1 - (h + c₀)| ≤ ε → ∀ T ∈ Icc L₀ (L₀ + δ),
        GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 T
          (fun s t => frameTurn j a.1.2 (stripPointIn s t)) →
        ∃ c ∈ 𝒞, a ∈ c.1 ∧ ∃ N ∈ 𝓝 a, ContinuousOn g N ∧ InjOn g N ∧
          ∀ b ∈ N, ∀ b' ∈ N, g b' < g b → (σ : ℝ) * c.2 b < σ * c.2 b') ∧
      ∀ a b : rectangleModuli J k, |a.1.1 - (h + c₀)| ≤ ε → |b.1.1 - (h + c₀)| ≤ ε →
        GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 L₀
          (fun s t => frameTurn j a.1.2 (stripPointIn s t)) →
        GLUB.IsSplicedAt (fun s t => frameTurn j U (stripPointIn s t))
          (fun s t => frameTurn j D (stripPointIn s t)) ε 0 (L₀ + δ)
          (fun s t => frameTurn j b.1.2 (stripPointIn s t)) → g b < g a := by
  obtain ⟨δs, hδs, Ts, hsign⟩ := hsign
  obtain ⟨mN, hmN, hNev⟩ := hprior δs hδs
  obtain ⟨er, her, Tr, hread⟩ := H.exists_reading_of_near hr hCj hC₀ hrad hU hD hp hp' hc hmN
  obtain ⟨ηs, hηs, Gs, hshift⟩ := GLUB.exists_dist_splice_le
    (FloerAnalysis.hasLimits_stripPointIn (frameTurn j U))
    (hnode ▸ FloerAnalysis.hasLimits_stripPointIn (frameTurn j D))
    ((frameTurn j U).continuous.comp GLUB.continuous_stripPointIn)
    ((frameTurn j D).continuous.comp GLUB.continuous_stripPointIn) (half_pos her)
  have hfc : Continuous fun s : ℝ => stripForm D (frameMove j (frameMove j p₀ + (0, s))) := by
    refine (FarFloer.Signs.continuous_stripForm_moved (frameTurn j D)
      (frameMove_mem_strip_iff.2 hp₀ : frameMove j p₀ ∈ strip)).congr fun s => ?_
    have hq : ((frameMove j p₀).1, (frameMove j p₀).2 + s) ∈ strip :=
      ⟨(frameMove_mem_strip_iff.2 hp₀).1, mem_univ _⟩
    rw [stripForm_frameTurn j D hq]
    simp [Prod.add_def]
  obtain ⟨δ, hδ, hδη, e, he, hwin⟩ := FarFloer.Signs.exists_endpoint_window
    H.disc.isOpen_target H.disc.contMDiffOn_inverse.continuousOn hfc
    (p₀ := p₀) (by simpa [Prod.mk_zero_zero, frameMove_frameMove] using hp₀W) hw₀ hder hηs
  obtain ⟨TN, hTN⟩ := eventually_atTop.1 (hNev.and ((eventually_isLongNeck C).and
    ((eventually_gt_atTop (max (max Ts Tr) Gs)).and
      ((eventually_ge_atTop (|h| + R + 1)).and (eventually_gt_atTop (|p₀.2| + δ + 1))))))
  refine ⟨min (min (er / 2) e) (min mN δs), lt_min (lt_min (half_pos her) he) (lt_min hmN hδs),
    δ, hδ, 2 * TN, fun L₀ hL₀ => ?_⟩
  obtain ⟨T, rfl⟩ : ∃ T, L₀ = 2 * T := ⟨L₀ / 2, by ring⟩
  obtain ⟨hnear, hN, hTmax, hTR, hTp⟩ := hTN T (by linarith)
  obtain ⟨⟨hTs, hTr⟩, hTG⟩ : (Ts < T ∧ Tr < T) ∧ Gs < T := by
    simpa only [max_lt_iff] using hTmax
  have hTpos : 0 < T := hN.pos
  have hle₁ : min (min (er / 2) e) (min mN δs) ≤ er / 2 :=
    (min_le_left _ _).trans (min_le_left _ _)
  have hle₂ : min (min (er / 2) e) (min mN δs) ≤ e := (min_le_left _ _).trans (min_le_right _ _)
  refine ⟨fun b => frameValue j T (Ψ !j) p₀ ℓ b.1.2, fun a ha T' hT' hs => ?_,
    fun a b _ _ has hbs =>
      frameValue_lt_of_isSplicedAt hp₀ hδ.le hTp hle₂ hwin has hbs⟩
  obtain ⟨hℓ, hrd⟩ := hread T hTr hN a.1.1 a.1.2 (ha.trans (hle₁.trans (half_le_self her.le)))
    fun s t => FarFloer.Signs.dist_splice_le_of_isSplicedAt hs hle₁ (hshift 0 T' 0 (2 * T)
      (by linarith [hT'.1]) (by simpa using hηs.le)
      (by rw [abs_sub_comm, abs_of_nonneg (by linarith [hT'.1])]; linarith [hT'.2])) s t
  obtain ⟨ξ, hξ, hop⟩ := hsec T hTR a hℓ fun q hq => ⟨(hrd q hq).1, (hrd q hq).2.1⟩
  obtain ⟨ξ', rfl⟩ := (bijective_frameSections hC₀ hN).2 ξ
  obtain ⟨ζ, rfl⟩ : ∃ ζ, ξ' = gluedSection P hN + ζ :=
    ⟨ξ' - gluedSection P hN, (add_sub_cancel _ _).symm⟩
  have hsmall : ∀ q, ‖rep ζ q‖ ≤ mN := fun q => by
    rw [← sub_add_cancel q ((0, glueShift T j) : ℝ × ℝ),
      ← rep_frameSections (hC := hC) hC₀ hN ζ]
    set q' := q - ((0, glueShift T j) : ℝ × ℝ)
    by_cases hq : q' ∈ rectangleStrip h
    · have e' : rep (frameSections hC hC₀ hN ζ) q' =
          rep (frameSections hC hC₀ hN (gluedSection P hN + ζ)) q' -
            rep (frameSections hC hC₀ hN (gluedSection P hN)) q' := by
        simp [map_add]
      rw [e', hξ hq]
      exact (hrd q' hq).2.2
    · rw [rep_of_notMem _ (by rwa [hCj, ← rectangleStrip_eq]), norm_zero]
      exact hmN.le
  have hm : |a.1.1 - h - c₀| ≤ mN := by
    rw [sub_sub]
    exact ha.trans ((min_le_right _ _).trans (min_le_left _ _))
  exact hsign T hTs hN a ζ (ha.trans ((min_le_right _ _).trans (min_le_right _ _)))
    (hnear hN _ ζ hm hop hsmall) hξ
    ⟨⟨r, hr, fun q hq => by rw [hξ hq]; exact (hrd q hq).2.1⟩, fun q hq => by
      rw [hξ hq]
      exact ((H.isRectangleChart_glue hTR).right_inv _ (hrd q hq).1).2.symm⟩ hop

end FloerTheory.RectangleSigns

end
