/-
The wound diagrams of a tube frame are diagrams of the large surgeries.
-/
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.TubeFrame
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.Proofs.WindingSlope
import Canon.Lemmas.FurtherProofs.RationalSurgery.FloerAnalysis.SURG.WindingTriple

/-!
# The diagrams of the large surgeries

In a tube frame the lower circles with the winding family are a diagram of every surgery with
coefficient one more than the turns: the wound longitude is the circle of that slope on the torus
and the translates are moved in their bands from the circles around the tunnels.

## Main results

* `FloerAnalysis.Surgery.IsTubeFrame.isDiagramOf_tripleZ`: the diagram of the surgery.
-/

open scoped Manifold ContDiff Topology Real
open Set Filter Function Metric Manifold3 Manifold3.TunnelFilling FloerAnalysis.Diag
open FloerAnalysis.Isotopy (IsBand)

noncomputable section

namespace FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

open _root_.FloerAnalysis _root_.FloerAnalysis.Surgery
open FurtherProofs.RationalSurgery

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [ChartedSpace E3 Y] [IsManifold (𝓡 3) ∞ Y]
  {oY : Manifold.Orientation (𝓡 3) Y} {K : Knot.Link (𝓡 3) Y 1} {t : ℕ} {T : Knot.Tube K}
  {φ : Fin t → E3 → Y} {X : Type} [TopologicalSpace X] [T2Space X] [CompactSpace X]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] [IsManifold (𝓡 2) ∞ X]
  {oX : Manifold.Orientation (𝓡 2) X} {C : X × ℝ → Y} {S : Type} [TopologicalSpace S]
  [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S] {Φ : S ≃ₘ^∞⟮𝓘(ℝ, ℂ), 𝓡 2⟯ X}
  {oS : Manifold.Orientation 𝓘(ℝ, ℂ) S} {F : WindingFrame S (t + 1)} {a₀ δ₀ : ℝ}
  {σ : ℝ × ℝ → ℝ}

omit [RiemannSurface S] [Nonempty S] in
/-- A family of graphs in a band, as a function of the family's parameter and the circle. -/
theorem continuous_graphCircle_mul {G : ℝ × ℝ → S} (hG : IsBand G) {f : ℝ → ℝ}
    (hf : Continuous f) (hper : Periodic f (2 * π)) :
    Continuous fun p : ℝ × Circle => graphCircle G (fun s => p.1 * f s) p.2 := by
  have hq : Topology.IsQuotientMap (Prod.map (id : ℝ → ℝ) Circle.exp) :=
    ((IsOpenQuotientMap.id (X := ℝ)).prodMap ⟨Circle.exp_surjective, Circle.exp.continuous,
      Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap⟩).isQuotientMap
  refine hq.continuous_iff.2 ?_
  have e : ((fun p : ℝ × Circle => graphCircle G (fun s => p.1 * f s) p.2) ∘ Prod.map id Circle.exp)
      = fun p : ℝ × ℝ => G (p.2, p.1 * f p.2) := funext fun p =>
    Manifold.circleDescent_exp (hG.periodic_graph (h := fun s => p.1 * f s)
      fun s => congrArg (p.1 * ·) (hper s)) p.2
  rw [e]
  exact hG.contMDiff.continuous.comp
    (continuous_snd.prodMk (continuous_fst.mul (hf.comp continuous_snd)))

omit [T2Space Y] [IsManifold (𝓡 3) ∞ Y] [T2Space X] [CompactSpace X] [IsManifold (𝓡 2) ∞ X]
  [RiemannSurface S] [Nonempty S] in
/-- The winding curve misses the closed feet. -/
theorem IsTubeFrame.windingCurve_notMem_feet (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (a b : ℕ) (u : Circle) :
    level C (Φ (windingCurve (F.band F.μ) F.long (1 / 2) (1 / 4) a b u)) ∉
      ⋃ i, φ i '' closedFeet := by
  by_cases hu : ∀ θ : ℝ, |θ| < 1 / 2 → u ≠ Circle.exp θ
  · obtain ⟨x, hx⟩ := W.level_long ▸
      mem_range_self (f := fun v => (level C ∘ Φ) (F.long v)) u
    rw [F.isRadius.windingCurve_eq (F.isBand _) a b WindingFrame.isMiddle (by norm_num) hu]
    simp only [comp_apply] at hx
    rw [← hx]
    exact W.parallel_notMem_feet x
  · push Not at hu
    obtain ⟨θ, hθ, rfl⟩ := hu
    have hθ1 : |θ| < 1 := hθ.trans (by norm_num)
    rw [F.isRadius.windingCurve_exp (F.isBand _) a b hθ1]
    have h := W.level_band (F.s₀ + windingShift (1 / 2) (1 / 4) a b θ, θ) hθ1
    simp only [comp_apply] at h
    rw [h]
    refine W.band_notMem_feet _ _ ?_
    rw [sub_sub_cancel_left, abs_neg, abs_mul, abs_of_pos W.pos]
    nlinarith [W.pos]

/-- **The diagram of the large surgery.** -/
theorem IsTubeFrame.isDiagramOf_tripleZ (W : IsTubeFrame T φ (level C ∘ Φ) F a₀ δ₀ σ)
    (h : SurfaceCollar oY T φ oX C) (hφ : IsTunnelCharts T.closedTube φ)
    (hH : IsSmoothHandlebody (t + 1) (tunnelExterior T φ))
    (hoS : ∀ x, oS.toFun x =
      (Complex.basisOneI.reindex (finCongr Complex.finrank_real_complex.symm)).orientation)
    (hΦ : oS.Preserves oX Φ) (a b : ℕ) {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E3 M] [IsManifold (𝓡 3) ∞ M] {oM : Manifold.Orientation (𝓡 3) M}
    (hM : IsOrientedDehnSurgery oY T (fun _ => ((a + b + 1 : ℕ) : ℤ)) (fun _ => 1) oM) :
    ((F.tripleZ a b).pair 0 1 (by decide)).IsDiagramOf oM := by
  have : T2Space S := Φ.symm.toHomeomorph.t2Space
  obtain ⟨Fl⟩ := Filling.nonempty_of_isOrientedDehnSurgery hM (r := -1) (s := 0) (by norm_num)
  have hι : Injective (level C ∘ Φ) := fun x y e =>
    Φ.injective (congrArg Prod.fst (h.injective e))
  obtain ⟨f, hf, hfr⟩ := exists_windingSlope hι (F.isBand F.μ) F.isRadius W.contDiff_angle
    W.angle_add_two_pi W.angle_zero W.pos W.le_one W.level_band W.level_long a b
    (δ := 1 / 2) (ε := 1 / 4) WindingFrame.isMiddle (by norm_num)
  have hdis : Disjoint (range (slopeLoop T ((a + b + 1 : ℕ) : ℤ) 1 (-1) 0 f))
      (⋃ i, φ i '' closedFeet) := by
    rw [← hfr, disjoint_left]
    rintro _ ⟨u, rfl⟩
    exact W.windingCurve_notMem_feet a b u
  have hmem : ∀ x : S, Fl.extend (level C (Φ x)) ∈ Fl.upperBody φ := fun x =>
    (h.mem_upperBody_iff Fl hφ (Φ x) 0).2 le_rfl
  have hcont : Continuous fun x : S => Fl.extend (level C (Φ x)) :=
    (show Continuous (Fl.extend ∘ level C) from continuous_iff_continuousAt.2 fun x =>
      (Fl.isLocalDiffeomorphAt_extend (show level C x ∈ K.complement from
        h.mem_complement (x, 0))).contMDiffAt.continuousAt.comp
        (contMDiff_level h.isLocalDiffeomorph).continuous.continuousAt).comp Φ.continuous
  -- the discs
  have hdiscs : ∀ j, ∃ D : C(closedBall (0 : ℂ) 1, M), range D ⊆ Fl.upperBody φ ∧
      ∀ (z : closedBall (0 : ℂ) 1) (u : Circle), (z : ℂ) = u →
        D z = Fl.extend (level C (Φ (F.winding a b j u))) := by
    intro j
    obtain ⟨D, hD, hDU, -, hDe⟩ :=
      exists_upperDisc hφ (c := fun _ => (0 : ℝ)) (fun _ => by simp) hf.continuous hdis Fl j
    have he : Topology.IsEmbedding fun u : Circle =>
        D ⟨u, MOV.circle_mem_closedBall u⟩ :=
      hD.comp (Topology.IsEmbedding.subtypeVal.codRestrict _ _)
    have hbd : ∀ k : Circle → S, Continuous k →
        (level C ∘ Φ) '' range k ⊆
          range (upperCircle T φ (fun _ => 0) ((a + b + 1 : ℕ) : ℤ) 1 (-1) 0 f j) →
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
    · refine hbd _ (F.isSmoothEmbedding_winding a b _).isEmbedding.continuous ?_
      rw [F.winding_self, ← range_comp]
      simp only [W.index_eq, upperCircle, Fin.snoc_last]
      rw [← W.index_eq]
      exact hfr.le
    · obtain ⟨D₀, hD₀, hD₀e⟩ := hbd _ (F.isSmoothEmbedding_core j).isEmbedding.continuous (by
        obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 (W.index_eq ▸ hj)
        rw [WindingFrame.core, W.level_core]
        simp [upperCircle])
      have hgc := continuous_graphCircle_mul (F.isBand j) translateHeight_spec.1.continuous
        translateHeight_spec.2.1
      have h0 : ∀ u, graphCircle (F.band j) (fun s => (0 : ℝ) * translateHeight s) u =
          F.core j u := fun u => by simp [WindingFrame.core, Pi.zero_def]
      have h1 : ∀ u, graphCircle (F.band j) (fun s => (1 : ℝ) * translateHeight s) u =
          F.winding a b j u := fun u => by
        rw [WindingFrame.winding, windingFamily, update_of_ne hj, WindingFrame.longFamily,
          update_of_ne hj]
        simp
      obtain ⟨D₁, hD₁, hD₁e⟩ := MOV.exists_disc_of_homotopy
        (G := fun p : ℝ × Circle => Fl.extend (level C (Φ
          (graphCircle (F.band j) (fun s => p.1 * translateHeight s) p.2))))
        (hcont.comp hgc) (fun _ _ _ => hmem _)
        ⟨D₀, hD₀, fun z u hz => (hD₀e z u hz).trans (by simp only [h0])⟩
      exact ⟨D₁, hD₁, fun z u hz => (hD₁e z u hz).trans (by simp only [h1])⟩
  have hΦs : ∀ c : Circle → S, Φ.symm ∘ (Φ ∘ c) = c := fun c =>
    funext fun _ => Φ.symm_apply_apply _
  have hset : ∀ c : Fin (t + 1) → Circle → S,
      (⋃ i, range (Φ ∘ c i)) = Φ '' (⋃ i, range (c i)) := fun c => by
    simp only [image_iUnion, range_comp]
  have hconn : ∀ c : Fin (t + 1) → Circle → S, IsPreconnected (⋃ i, range (c i))ᶜ →
      F.zPoint ∉ (⋃ i, range (c i)) → IsConnected (⋃ i, range (Φ ∘ c i))ᶜ := fun c hc hz => by
    rw [hset, ← image_compl_eq (f := ⇑Φ) Φ.bijective]
    exact IsConnected.image ⟨⟨_, hz⟩, hc⟩ _ Φ.continuous.continuousOn
  have hzl : F.zPoint ∉ ⋃ i, range (F.lower i) := F.notMem_lower (t := 1 / 4) (by norm_num)
  have hzw : F.zPoint ∉ ⋃ i, range (F.winding a b i) :=
    F.notMem_winding a b (t := 1 / 4) (by norm_num)
  have hdisj : ∀ {c : Fin (t + 1) → Circle → S},
      Pairwise (Disjoint on (range ∘ c)) →
      Pairwise fun i j => Disjoint (range (Φ ∘ c i)) (range (Φ ∘ c j)) := fun hc i j hij => by
    simp only [range_comp]
    exact (disjoint_image_iff (f := ⇑Φ) Φ.injective).2 (hc hij)
  have hsd := h.isSmoothDiagram Fl hφ hH (a := fun i => Φ ∘ F.lower i)
    (b := fun j => Φ ∘ F.winding a b j)
    (fun i => isSmoothEmbedding_symm_comp Φ (F.lower_isSmoothEmbedding i))
    (fun j => isSmoothEmbedding_symm_comp Φ (F.isSmoothEmbedding_winding a b j))
    (hdisj F.lower_disjoint) (hdisj (F.isCurveFamily_winding a b).disjoint)
    (hconn _ F.lower_isPreconnected hzl) (hconn _ (F.isPreconnected_winding a b) hzw)
    (fun i => by
      rw [range_comp, ← image_comp]
      exact W.lower_disc i)
    (fun j => by
      obtain ⟨D, hD, hDe⟩ := hdiscs j
      exact ⟨D, D.continuous, hD, hDe⟩)
    (fun i j s u e => exists_axesChart_of_velocity Φ
      (isSmoothEmbedding_symm_comp Φ (F.lower_isSmoothEmbedding i))
      (isSmoothEmbedding_symm_comp Φ (F.isSmoothEmbedding_winding a b j)) e (by
        rw [hΦs, hΦs]
        exact F.crosses_lower_winding a b i j s u (Φ.injective e)))
    (w := Φ F.zPoint) (by
      rw [hset, hset, ← image_union]
      rintro ⟨x, hx, e⟩
      exact hx.elim (Φ.injective e ▸ hzl) (Φ.injective e ▸ hzw))
  have hw : level (Fl.extend ∘ C) ∘ ![Φ F.zPoint] =
      level (IsSmoothDiagram.pullCollar Φ (Fl.extend ∘ C)) ∘ fun _ : Fin 1 => F.zPoint :=
    funext fun m => by rw [Subsingleton.elim m 0]; rfl
  have hd := hsd.isComplexHeegaardDiagram hoS hΦ
  rw [hw] at hd
  exact ⟨Fl.lowerBody φ, Fl.upperBody φ,
    (level (IsSmoothDiagram.pullCollar (S := S) Φ (Fl.extend ∘ C)) : S → M), hd⟩

end FurtherProofs.RationalSurgery.FloerAnalysis.Surgery

end
