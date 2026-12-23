/-
The wound family of a tube frame presents the filling along the parallel.
-/
import Canon.Lemmas.FloerAnalysis.SURG.BandShiftIsotopy
import Canon.Lemmas.FloerAnalysis.SURG.Proofs.WindingSurgery
import Canon.Lemmas.FurtherProofs.ContactClass.Wound.Family

/-!
# The diagram of the filling along the parallel

In a tube frame the longitude is a parallel of the tube.  Wound in the band of the meridian and back
again it still bounds a disc of the filling in which parallels are meridians.  So with the
translates of the other cores it presents this filling, on the surface of the frame and with its
lower circles.

## Main result

* `FloerAnalysis.Surgery.IsTubeFrame.isSmoothDiagram_wound`: the diagram.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag

noncomputable section

namespace FloerAnalysis.Surgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {F : WindingFrame S (t + 1)} {a₀ δ₀ δ : ℝ} {σ : ℝ × ℝ → ℝ} {f : ℝ → ℝ}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M]
  {oM : Manifold.Orientation (𝓡 3) M} {s : ℤ}

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] in
/-- A parallel is the circle of the slope of its filling. -/
theorem range_slopeLoop_zero_one (θ₀ : ℝ) :
    range (slopeLoop T 0 1 (-1) s fun _ => -θ₀) =
      range fun a : ℝ => T 0 (a, (Circle.exp θ₀ : ℂ)) := by
  refine subset_antisymm
    (range_subset_iff.2 fun u => ⟨Complex.arg (u : ℂ) + s * -θ₀, by simp [slopeLoop]⟩) ?_
  rintro _ ⟨a, rfl⟩
  refine ⟨Circle.exp (a + s * θ₀), ?_⟩
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (a + s * θ₀)))
  simp only [slopeLoop, Int.cast_one, Int.cast_zero, Int.cast_neg, one_mul, zero_mul, zero_add,
    neg_mul, neg_neg, hk]
  rw [show a + s * θ₀ + k * (2 * π) + s * -θ₀ = a + k * (2 * π) by ring]
  exact T.apply_add_int_mul 0 a k _

/-- **The diagram of the filling along the parallel**: the lower circles and the family wound by a
shift that comes back. -/
theorem IsTubeFrame.isSmoothDiagram_wound (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ)) (Fl : Filling oY T 0 1 (-1) s M oM)
    (hf : F.IsWoundProfile δ f) (hf0 : ∀ x, δ ≤ |x| → f x = 0) {w : S}
    (hw : w ∉ circleSet F.lower ∪ circleSet (F.wound f)) :
    IsSmoothDiagram oM (t + 1) 1 oX (Fl.extend ∘ C) (Fl.lowerBody φ) (Fl.upperBody φ)
      (fun i => Φ ∘ F.lower i) (fun j => Φ ∘ F.wound f j) ![Φ w] := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  have hmem : ∀ x : S, Fl.extend (level C (Φ x)) ∈ Fl.upperBody φ := fun x =>
    (h.mem_upperBody_iff Fl hφ (Φ x) 0).2 le_rfl
  have hcont : Continuous fun x : S => Fl.extend (level C (Φ x)) :=
    (show Continuous (Fl.extend ∘ level C) from continuous_iff_continuousAt.2 fun x =>
      (Fl.isLocalDiffeomorphAt_extend (show level C x ∈ K.complement from
        h.mem_complement (x, 0))).contMDiffAt.continuousAt.comp
        (contMDiff_level h.isLocalDiffeomorph).continuous.continuousAt).comp Φ.continuous
  have hdis : Disjoint (range (slopeLoop T 0 1 (-1) s fun _ => -F.s₀))
      (⋃ i, φ i '' closedFeet) := by
    rw [range_slopeLoop_zero_one, disjoint_left]
    rintro _ ⟨a, rfl⟩
    exact W.parallel_notMem_feet a
  -- the discs
  have hdiscs : ∀ j, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ Fl.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = Fl.extend (level C (Φ (F.wound f j u))) := by
    intro j
    obtain ⟨D, hD, hDU, -, hDe⟩ :=
      exists_upperDisc hφ (c := fun _ => (0 : ℝ)) (fun _ => by simp) continuous_const hdis Fl j
    have he : Topology.IsEmbedding fun u : Circle =>
        D ⟨u, MOV.circle_mem_closedBall u⟩ :=
      hD.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ _)
    have hbd : ∀ k : Circle → S, Continuous k →
        (level C ∘ Φ) '' range k ⊆
          range (upperCircle T φ (fun _ => 0) 0 1 (-1) s (fun _ => -F.s₀) j) →
        ∃ D' : C(closedBall (0 : ℂ) 1, M), range D' ⊆ Fl.upperBody φ ∧
          ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
            D' z = Fl.extend (level C (Φ (k u))) := by
      intro k hk hkr
      refine MOV.exists_disc_of_range_eq he (hcont.comp hk) ?_
        ⟨⟨D, hD.continuous⟩, hDU, fun z u hz => ?_⟩
      · rintro _ ⟨u, rfl⟩
        obtain ⟨v, hv⟩ := hkr ⟨k u, mem_range_self u, rfl⟩
        exact ⟨v, (hDe _ v rfl).trans (congrArg Fl.extend hv)⟩
      · exact congrArg D (Subtype.ext hz)
    rcases eq_or_ne j F.μ with rfl | hj
    · have hlong : Continuous F.long := F.isRadius.isSmoothEmbedding.isEmbedding.continuous
      obtain ⟨D₀, hD₀, hD₀e⟩ := hbd F.long hlong (by
        rw [← range_comp]
        simp only [W.index_eq, upperCircle, Fin.snoc_last]
        rw [range_slopeLoop_zero_one]
        exact W.level_long.le)
      have hs : ∀ r : ℝ, IsShift δ (fun x => r * f x) := fun r =>
        ⟨hf.isShift.lt_one, contDiff_const.mul hf.isShift.contDiff,
          fun x hx => ⟨0, by simp [hf0 x hx]⟩⟩
      have hG := ((F.isBand F.μ).contMDiff_bandShift_prod (σ := fun r x => r * f x)
        (contDiff_fst.mul (hf.isShift.contDiff.comp contDiff_snd)) hs).continuous
      have h0 : ∀ u, bandShift (F.band F.μ) (fun x => 0 * f x) (F.long u) = F.long u := fun u => by
        by_cases hx : ∃ p : ℝ × ℝ, |p.2| < 1 ∧ F.band F.μ p = F.long u
        · obtain ⟨p, hp, hpu⟩ := hx
          rw [← hpu, (F.isBand F.μ).bandShift_apply _ hp]
          simp
        · push Not at hx
          exact bandShift_of_notMem _ hx
      obtain ⟨D₁, hD₁, hD₁e⟩ := MOV.exists_disc_of_homotopy
        (G := fun p : ℝ × Circle => Fl.extend (level C (Φ
          (bandShift (F.band F.μ) (fun x => p.1 * f x) (F.long p.2)))))
        (hcont.comp (hG.comp (continuous_fst.prodMk (hlong.comp continuous_snd))))
        (fun _ _ _ => hmem _)
        ⟨D₀, hD₀, fun z u hz => (hD₀e z u hz).trans (by simp only [h0])⟩
      exact ⟨D₁, hD₁, fun z u hz => (hD₁e z u hz).trans (by simp [F.wound_self])⟩
    · obtain ⟨D₀, hD₀, hD₀e⟩ := hbd _ (F.isSmoothEmbedding_core j).isEmbedding.continuous (by
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (W.index_eq ▸ hj)
        rw [WindingFrame.core, W.level_core]
        simp [upperCircle])
      have hgc := continuous_graphCircle_mul (F.isBand j) translateHeight_spec.1.continuous
        translateHeight_spec.2.1
      have h0 : ∀ u, graphCircle (F.band j) (fun r => (0 : ℝ) * translateHeight r) u =
          F.core j u := fun u => by simp [WindingFrame.core, Pi.zero_def]
      have h1 : ∀ u, graphCircle (F.band j) (fun r => (1 : ℝ) * translateHeight r) u =
          F.wound f j u := fun u => by
        rw [WindingFrame.wound, update_of_ne hj]
        simp
      obtain ⟨D₁, hD₁, hD₁e⟩ := MOV.exists_disc_of_homotopy
        (G := fun p : ℝ × Circle => Fl.extend (level C (Φ
          (graphCircle (F.band j) (fun r => p.1 * translateHeight r) p.2))))
        (hcont.comp hgc) (fun _ _ _ => hmem _)
        ⟨D₀, hD₀, fun z u hz => (hD₀e z u hz).trans (by simp only [h0])⟩
      exact ⟨D₁, hD₁, fun z u hz => (hD₁e z u hz).trans (by simp only [h1])⟩
  have hΦs : ∀ c : Circle → S, Φ.symm ∘ (Φ ∘ c) = c := fun c =>
    funext fun _ => Φ.symm_apply_apply _
  have hset : ∀ c : Fin (t + 1) → Circle → S,
      (⋃ i, range (Φ ∘ c i)) = Φ '' (⋃ i, range (c i)) := fun c => by
    simp only [image_iUnion, range_comp]
  have hconn : ∀ c : Fin (t + 1) → Circle → S, IsPreconnected (⋃ i, range (c i))ᶜ →
      w ∉ (⋃ i, range (c i)) → IsConnected (⋃ i, range (Φ ∘ c i))ᶜ := fun c hc hz => by
    rw [hset, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
    exact IsConnected.image ⟨⟨_, hz⟩, hc⟩ _ Φ.continuous.continuousOn
  have hdisj : ∀ {c : Fin (t + 1) → Circle → S},
      Pairwise (Disjoint on (range ∘ c)) →
      Pairwise fun i j => Disjoint (range (Φ ∘ c i)) (range (Φ ∘ c j)) := fun hc i j hij => by
    simp only [range_comp]
    exact (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hc hij)
  simp only [mem_union, not_or] at hw
  exact h.isSmoothDiagram Fl hφ hH (a := fun i => Φ ∘ F.lower i) (b := fun j => Φ ∘ F.wound f j)
    (fun i => isSmoothEmbedding_symm_comp Φ (F.lower_isSmoothEmbedding i))
    (fun j => isSmoothEmbedding_symm_comp Φ (F.isSmoothEmbedding_wound hf.isShift j))
    (hdisj F.lower_disjoint) (hdisj (F.isCurveFamily_wound hf.isShift).disjoint)
    (hconn _ F.lower_isPreconnected hw.1)
    (hconn _ (WindingFrame.isPreconnected_wound hf.isShift) hw.2)
    (fun i => by
      rw [range_comp, ← image_comp]
      exact W.lower_disc i)
    (fun j => by
      obtain ⟨D, hD, hDe⟩ := hdiscs j
      exact ⟨D, D.continuous, hD, hDe⟩)
    (fun i j r u e => exists_axesChart_of_velocity Φ
      (isSmoothEmbedding_symm_comp Φ (F.lower_isSmoothEmbedding i))
      (isSmoothEmbedding_symm_comp Φ (F.isSmoothEmbedding_wound hf.isShift j)) e (by
        rw [hΦs, hΦs]
        exact hf.crosses_lower i j r u (Φ.injective e)))
    (w := Φ w) (by
      rw [hset, hset, ← image_union]
      rintro ⟨x, hx, e⟩
      exact hx.elim (Φ.injective e ▸ hw.1) (Φ.injective e ▸ hw.2))

end FloerAnalysis.Surgery

end
