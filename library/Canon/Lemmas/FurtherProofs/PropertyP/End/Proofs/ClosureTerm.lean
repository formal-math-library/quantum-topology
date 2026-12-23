/-
The equation of critical points on the odd covering of the closed manifold of a knot.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.LayerTerm
import Canon.Lemmas.FurtherProofs.PropertyP.End.Proofs.RootCover
import Canon.Lemmas.FurtherProofs.PropertyP.Start.Proofs.Connected
import Canon.Lemmas.FurtherProofs.SurgeryFrame.Proofs.OrientedFrame

/-!
# The equation on the closed manifold of a knot

On the covering of the two dual functions of the closed manifold of a knot there is a twisted frame
and a layer of loops, the meridians, such that the following holds for all odd functions of the
holonomy.  If no representation of the group of the knot lies on the graph of the function, the
equation of critical points has at most two solutions up to twisted gauge transformations, and they
are regular.

## Main results

* `FurtherProofs.PropertyP.exists_loopLayer_closed`
-/

open Set Filter Topology GaugeAnalysis.KnotClosure GaugeAnalysis.KnotExterior Gauge
open InstantonFloer.Closed FarTopology.InstantonClosed.Casson
open scoped Manifold ContDiff Quaternion

noncomputable section

namespace FurtherProofs.PropertyP

attribute [local instance] finrank_real_complex_fact'

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {T : Knot.Tube K}

section Covering

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [T2Space N] [CompactSpace N] [ConnectedSpace N] [MeasurableSpace N]
  [BorelSpace N] {o : Manifold.Orientation (𝓡 3) N} {f : OrientedFrame o} {G : Type*} [Group G]
  [Finite G] [MulAction G N] {q : G → ℍ[ℝ]} {π : N → Closed T} {g h : G} {K₁ K₂ : C(ℝ × ℝ, N)}
  {φ : C(ℝ × EuclideanSpace ℝ (Fin 2), N)} {R : C(K.complement, N)} {δ : ℝ}
  {β : ContDiffBump (0 : ℝ)} {σ : Equiv.Perm (Fin 3)}

/-- **The critical points of the terms of the layer.**  There are at most two classes, and they are
regular, if no representation of the group of the knot lies on the graph of the odd function. -/
theorem IsCoordinates.exists_isGaugeEquivalent_of_isCritical (hco : IsCoordinates T π g h K₁ K₂ φ R)
    (hp : IsQuotientCoveringMap π G)
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (hG : ∀ k l : G, k * l = l * k) (hq : q g * q h = -(q h * q g)) (ht : IsTwist f.toFun q)
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ) (hδ : δ ≤ 1 / 2)
    (hl : IsLoopCoordinates q f.toFun φ (layerBox δ) (fun i => layerVec (σ i)) 0 (2 * Real.pi))
    (hb : layerVec (σ 0) = (1, 0)) (hβ : β.rOut < δ) (c : ℕ →₀ ℝ)
    (H : ¬ ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
        Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ (T.parallelClass 0) * u⁻¹ =
          torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α)))) :
    let P := (hl.loopLayer f.isFrame ht (hco.isLoopWeight hp ht hδ (b := fun i => layerVec (σ i)) hb
      hβ (-(Equiv.Perm.sign σ : ℤ)))).oddTerm ht c
    (∀ A : Fin 3 → Form N, (∀ i, P.IsCritical (A i)) →
      ∃ i j, i ≠ j ∧ IsGaugeEquivalent f.toFun q (A i) (A j)) ∧
    ∀ A, P.IsCritical A → P.IsRegular A := by
  intro P
  have hP := hco.isLayerTerm hp ht hδ hs hl hb hβ (-(Equiv.Perm.sign σ : ℤ)) c
  have hC := (isCompact_Icc (a := 1 / 2 - β.rOut) (b := 1 / 2 + β.rOut)).prod
    (isCompact_Icc (a := -β.rOut) (b := β.rOut))
  have hC' : Icc (1 / 2 - β.rOut) (1 / 2 + β.rOut) ×ˢ Icc (-β.rOut) β.rOut ⊆
      Ioo 0 1 ×ˢ Ioo (-(1 / 2)) (1 / 2) :=
    prod_mono (fun r hr => ⟨by linarith [hr.1], by linarith [hr.2]⟩)
      fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hκ : Continuous fun z : ℝ × ℝ => layerWeight β z.1 z.2 := (contDiff_layerWeight β).continuous
  have hκ1 := integral_layerWeight (hβ.le.trans hδ)
  have hk : ∀ r ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (-(1 / 2) : ℝ) (1 / 2),
      -(-(Equiv.Perm.sign σ : ℤ) * layerWeight β r s) * layerJacobian f φ (0, !₂[r, s]) =
        layerWeight β r s := fun r _ s _ => by
    by_cases h2 : layerWeight β r s = 0
    · rw [h2, mul_zero, neg_zero, zero_mul]
    · obtain ⟨h3, h4⟩ := abs_lt_of_layerWeight_ne_zero h2
      rw [layerJacobian_eq_sign fun i => hl.mfderiv_eq (0, !₂[r, s]) i
        ⟨h3.trans hβ, h4.trans hβ⟩]
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h5 | h5 <;> simp [h5]
  exact ⟨fun A hA => IsLayerSolution.exists_isGaugeEquivalent (fun i => hP.isLayerSolution (hA i))
    hp hco hT hq ht hs hC hC' hκ hκ1 hk H,
    fun A hA => hP.isRegular hp hco hq ht hs hC hC' hT hG hA hκ hκ1 hk H⟩

end Covering

/-- The frame is constant in the coordinates of the covering. -/
private theorem exists_layerBox {a : RootData (Fin 2) (Closed T)}
    {e : Fin 3 → (y : Closed T) → TangentSpace (𝓡 3) y}
    {φ : ℝ × EuclideanSpace ℝ (Fin 2) → a.Cover}
    (hs : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) ∞ φ)
    (hφ : ∀ t, a.proj (φ t) = layerPoint T t) {σ : Equiv.Perm (Fin 3)}
    (h : ∀ᶠ w in 𝓝 !₂[(1 / 2 : ℝ), 0], ∀ p i, e i (layerPoint T (p, w)) =
      mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) (layerPoint T) (p, w) (layerVec (σ i))) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ t ∈ layerBox δ, ∀ i, mfderiv 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2)) (𝓡 3) φ t
      (layerVec (σ i)) = a.liftFrame e i (φ t) := by
  have h2 : Tendsto (fun z : ℝ × ℝ => !₂[z.1, z.2]) (𝓝 (1 / 2, 0)) (𝓝 !₂[1 / 2, 0]) := by
    refine Continuous.tendsto (f := fun z : ℝ × ℝ => !₂[z.1, z.2]) ?_ (1 / 2, 0)
    simp only [toLp_eq_add_smul]
    fun_prop
  obtain ⟨δ, hδ, h3⟩ := Metric.eventually_nhds_iff.1 (h2.eventually h)
  refine ⟨min δ (1 / 2), lt_min hδ one_half_pos, min_le_right _ _, fun t ht i => ?_⟩
  have h4 : !₂[t.2 0, t.2 1] = t.2 := by
    ext i
    fin_cases i <;> rfl
  have h5 := h3 (y := (t.2 0, t.2 1)) (by
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero]
    exact (max_lt ht.1 ht.2).trans_le (min_le_left _ _)) t.1 i
  rw [h4] at h5
  have h6 := mfderiv_comp t
    ((RootData.contMDiff_proj (a := a) (I := 𝓡 3) (n := ∞) (φ t)).mdifferentiableAt (by simp))
    ((hs t).mdifferentiableAt (by simp))
  rw [show a.proj ∘ φ = layerPoint T from funext hφ] at h6
  refine (RootData.isInvertible_mfderiv_proj (I := 𝓡 3) (φ t)).injective ?_
  rw [RootData.mfderiv_proj_liftFrame]
  exact (DFunLike.congr_fun h6 (layerVec (σ i))).symm.trans (h5.symm.trans
    (congrArg (fun x => (e i x : EuclideanSpace ℝ (Fin 3))) (hφ t).symm))

open Canon Canon.Sutured in
/-- **The equation on the covering.**  For each orientation of the closed manifold of a knot, the
covering of its two dual functions has a frame and a layer of loops with the following property.  If
no representation of the group of the knot lies on the graph of an odd function, two of three
critical points of its term are equivalent, and all are regular. -/
theorem exists_loopLayer_closed {K' : Canon.Knot} {F : SeifertSurface K'.1}
    {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)} {E : Piece SphereThree} {θ : SphereThree → ℂ}
    (hX : IsSurfaceExterior F τ E θ)
    (hX' : ∀ (t : ℝ) (w : ℂ), T.toFun 0 (t, w) = toSphereThree (τ (Circle.exp t, w)))
    (hT : T.parallelClass 0 ∈ commutator (FundamentalGroup K.complement (T.basePoint 0)))
    (o : Manifold.Orientation (𝓡 3) (Closed T)) {a : RootData (Fin 2) (Closed T)} {r : ℝ}
    (h0 : a.toFun 0 = narrowDual T r) (h1 : a.toFun 1 = waistDual T) [MeasurableSpace a.Cover]
    [BorelSpace a.Cover] :
    ∃ (e : OrientedFrame o) (o' : Manifold.Orientation (𝓡 3) a.Cover) (f : OrientedFrame o')
      (φ : ℝ × EuclideanSpace ℝ (Fin 2) → a.Cover) (D C : Set (ℝ × EuclideanSpace ℝ (Fin 2)))
      (b : Fin 3 → ℝ × EuclideanSpace ℝ (Fin 2)) (W : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (ht : IsTwist f.toFun pairTwist)
      (hl : IsLoopCoordinates pairTwist f.toFun φ D b 0 (2 * Real.pi))
      (hW : IsLoopWeight (Fin 2 → ℤˣ) φ D (b 0) C W), f.toFun = a.liftFrame e.toFun ∧
        (∀ t, a.proj (φ t) = layerPoint T t) ∧ ∀ c : ℕ →₀ ℝ,
          (¬ ∃ (ρ : FundamentalGroup K.complement (T.basePoint 0) →*
            Matrix.specialUnitaryGroup (Fin 2) ℂ) (u : Matrix.specialUnitaryGroup (Fin 2) ℂ)
            (α : ℝ), u * ρ (T.meridianClass 0) * u⁻¹ = torusSU2 (Circle.exp α) ∧
              u * ρ (T.parallelClass 0) * u⁻¹ =
                torusSU2 (Circle.exp (Real.pi + c.sum fun k a => a * Real.sin (k * α)))) →
          (∀ A : Fin 3 → Form a.Cover,
            (∀ i, ((hl.loopLayer f.isFrame ht hW).oddTerm ht c).IsCritical (A i)) →
              ∃ i j, i ≠ j ∧ IsGaugeEquivalent f.toFun pairTwist (A i) (A j)) ∧
          ∀ A, ((hl.loopLayer f.isFrame ht hW).oddTerm ht c).IsCritical A →
            ((hl.loopLayer f.isFrame ht hW).oddTerm ht c).IsRegular A := by
  have := connectedSpace_closed T hX hX'
  obtain ⟨e₀⟩ := SurgeryFrame.nonempty_orientedFrame o
  obtain ⟨e, σ, hσ, hσe⟩ := exists_layerFrame T e₀
    (θ := fun y => ⟨closedAngle T θ y, mem_sphere_zero_iff_norm.2 (norm_closedAngle T hX hX' y)⟩)
    ((contMDiff_closedAngle T hX hX').codRestrict_sphere _)
    fun y => Circle.ext (closedAngle_inr T hX hX' y)
  obtain ⟨o', f, hf⟩ := exists_orientedFrame (a.isLocalFrameOn_liftFrame e.isFrame)
  obtain ⟨g, h, K₁, K₂, φ, R, hco, hq⟩ := (isOddCover_proj T h0 h1).exists_isCoordinates
  have := pathConnectedSpace_cover T h0 h1
  have hp := a.isQuotientCoveringMap_proj
  have hπ := RootData.isLocalDiffeomorph_proj (a := a) (𝓡 3) ∞
  have hs := hco.contMDiff_rect hπ
  have ht : IsTwist f.toFun pairTwist := hf ▸ a.isTwist e.toFun
  obtain ⟨δ, hδ, hδ1, hδe⟩ := exists_layerBox hs (fun t => hco.map_rect t.1 t.2) hσe
  rw [← hf] at hδe
  have hb : layerVec (σ 0) = (1, 0) := by rw [hσ]; rfl
  let β : ContDiffBump (0 : ℝ) := ⟨δ / 4, δ / 2, by positivity, by linarith⟩
  have hβ : β.rOut < δ := half_lt_self hδ
  let hl := hco.isLoopCoordinates hp ht hδ1 hπ (b := fun i => layerVec (σ i)) hb hδe
  exact ⟨e, o', f, φ, _, _, _, _, ht, hl, _, hf, fun t => hco.map_rect t.1 t.2, fun c H =>
    hco.exists_isGaugeEquivalent_of_isCritical hp hT (fun _ _ => mul_comm _ _) hq ht hs hδ1 hl hb hβ
      c H⟩

end FurtherProofs.PropertyP

end
