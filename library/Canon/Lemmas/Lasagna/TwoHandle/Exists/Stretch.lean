/-
Flat sheets stretched over the discs of a standard filling.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Straighten
import Canon.Lemmas.Lasagna.TwoHandle.Standard
import Canon.Lemmas.Manifold.RadialPush

/-!
# Stretching flat sheets

A filling with flat sheets at the coordinates of the strands, and balls off the tubes, becomes
standard when in every chart the first coordinate is pushed outwards off a small disc: all of it
but the flat discs then lies in a ball `g (R B)`.  The push fixes a neighbourhood of the cocores.

## Main results

* `Lasagna.HandleChart.exists_supportedFamily_outward`: the push of the plane.
* `Lasagna.HandleChart.IsSheets.exists_stretched`: the isotopic standard filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

namespace HandleChart

/-- A family supported in the punctured disc of radius `ρ` whose last stage pushes everything
outside the disc of radius `ε` beyond the radius `c < ρ`. -/
theorem exists_supportedFamily_outward {ε c ρ : ℝ} (hε : 0 < ε) (hc : 0 ≤ c) (hcρ : c < ρ) :
    ∃ σ : ℝ → ℂ → ℂ, Manifold.IsSupportedFamily (ball (0 : ℂ) ρ ∩ {0}ᶜ) σ ∧
      ∀ w, ε ≤ ‖w‖ → c < ‖σ 1 w‖ := by
  have hρ : 0 < ρ := hc.trans_lt hcρ
  have hint : interior (closedBall (0 : ℂ) ρ) = ball 0 ρ := interior_closedBall _ hρ.ne'
  obtain ⟨σ, hσ, hσP⟩ := Manifold.exists_supportedFamily_radialPush
    (Q := closedBall (0 : ℂ) ρ) (N := {w | c < ‖w‖}) (P := closedBall (0 : ℂ) ρ \ ball 0 ε)
    (isCompact_closedBall _ _) (convex_closedBall _ _) (by rw [hint]; exact mem_ball_self hρ)
    (isOpen_lt continuous_const continuous_norm)
    (fun y hy => by
      rw [frontier_closedBall _ hρ.ne', mem_sphere_zero_iff_norm] at hy
      simpa [hy] using hcρ)
    sdiff_subset le_rfl zero_lt_one (c := ε / ρ) (by positivity)
    (fun y hy => by
      rw [gauge_closedBall hρ.le]
      gcongr
      exact le_of_not_gt fun h => hy.2 (mem_ball_zero_iff.2 h))
  rw [hint] at hσ
  refine ⟨σ, hσ.mono (inter_subset_inter_right _ fun y (hy : 0 < gauge _ y) (h : y = 0) => by
    simp [h] at hy), fun w hw => ?_⟩
  rcases le_or_gt ‖w‖ ρ with h | h
  · exact (hσP ⟨w, ⟨mem_closedBall_zero_iff.2 h, fun hb => (mem_ball_zero_iff.1 hb).not_ge hw⟩,
      rfl⟩).1
  · rw [hσ.eq_of_notMem 1 fun hb => h.not_gt (mem_ball_zero_iff.1 hb.1)]
    exact hcρ.trans h

/-- A real linear map of the plane scales the determinant of two vectors by its own. -/
theorem det_apply_apply (A : ℂ →ₗ[ℝ] ℂ) (u v : ℂ) :
    (A u).re * (A v).im - (A u).im * (A v).re =
      LinearMap.det A * (u.re * v.im - u.im * v.re) := by
  have h : ∀ a b : ℂ, Complex.basisOneI.det ![a, b] = a.re * b.im - a.im * b.re := fun a b => by
    simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply,
      Complex.coe_basisOneI_repr]
    ring
  rw [← h, ← h, ← Module.Basis.det_comp]
  congr 1
  ext l
  fin_cases l <;> rfl

variable {H : HandleChart o g η T} {k : (Fin m → ℕ) × (Fin m → ℕ)} {ε : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

omit [T2Space W] in
/-- Beyond the radius `2 - R` the chart lies in the ball `g (R B)`. -/
theorem apply_mem_smul_ball {R : ℝ} (hR : R ∈ Ioo (0 : ℝ) 1) (i : Fin m) {w x : ℂ}
    (hw : 2 - R < ‖w‖) (hw2 : ‖w‖ < 2) (hx : ‖x‖ < 1) :
    H i (w, x) ∈ (fun p => g (R • p)) '' ball 0 1 := by
  rw [H.eq_radial' i w x (by linarith [hR.2]) hw2 hx]
  refine ⟨((2 - ‖w‖) / R) • (T i (Complex.arg w, x) : EuclideanSpace ℝ (Fin 4)), ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, norm_eq_of_mem_sphere, mul_one,
      Real.norm_of_nonneg (div_nonneg (by linarith) hR.1.le), div_lt_one hR.1]
    linarith
  · simp only [smul_smul, mul_div_cancel₀ _ hR.1.ne']

/-- **Stretching.**  A filling with flat sheets and balls off the tubes is supportedly and
transversely isotopic to a standard one. -/
theorem IsSheets.exists_stretched (hm : IsHandleMaps o T g η)
    (h : H.IsSheets ε F.surface (fun (a : Strand k) _ => a.point)
      (fun _ _ => ((0 : ℂ), Complex.I)))
    (hB : ∀ j i, ∀ q ∈ handleTube ε, H i q ∉ (F.ball j).image) :
    ∃ (R : ℝ) (D : Diagram Ls (cable T k))
      (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls),
      H.SupportedIsotopic F G ∧ H.IsStandard R D G := by
  obtain ⟨K, hK, hKi, hSK, hBK⟩ := F.exists_compact_interior
  obtain ⟨r, hr, -, hcases, hrad⟩ := H.exists_radius hm hK hKi (r₀ := 0) one_pos
  set R := (r + 1) / 2 with hR'
  have hR : R ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
  obtain ⟨σ, hσ, hσ1⟩ := exists_supportedFamily_outward h.pos (c := 2 - R) (ρ := 2 - r)
    (by linarith [hR.2]) (by linarith [hr.2])
  have hσball : ball (0 : ℂ) (2 - r) ∩ {0}ᶜ ⊆ ball 0 2 :=
    inter_subset_left.trans (ball_subset_ball (by linarith [hr.1]))
  obtain ⟨β, hβ, -, hβ1, Cβ, hCβ, hCβV, hβ0⟩ := Manifold.exists_contDiff_eq_one_near
    (isCompact_closedBall (0 : ℂ) r) isOpen_ball (closedBall_subset_ball hr.2)
  let Θ : ℝ → ℂ × ℂ → ℂ × ℂ := fun t p => (σ (t * β p.2) p.1, p.2)
  have hΘ : Manifold.IsSupportedFamily ((ball (0 : ℂ) (2 - r) ∩ {0}ᶜ) ×ˢ ball (0 : ℂ) 1) Θ :=
    hσ.fibre_fst hβ hCβ hCβV hβ0
  obtain ⟨ψ, hψ, hψ0, hψb, hψout, hψC, hψH, hψT⟩ :=
    H.exists_isotopy_charts (O := fun _ => _) (Θ := fun _ => Θ)
      (fun _ => prod_mono hσball Subset.rfl) (fun _ => hΘ)
  obtain ⟨G, hG, -, -⟩ := F.exists_isIsotopyTo hψ hψ0 hψb
  obtain ⟨-, -, -, -, hc, hf, hn⟩ := id hG
  -- near the strands the family is the product
  have hnear : ∀ t (w : ℂ) (x : ℂ), ‖x‖ < r → Θ t =ᶠ[𝓝 (w, x)] Prod.map (σ t) _root_.id :=
    fun t w x hx => by
    have h1 := eventually_nhdsSet_iff_forall.1 hβ1 x (mem_closedBall_zero_iff.2 hx.le)
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds h1] with p hp
    have hp' : β p.2 = 1 := hp
    simp [Θ, hp', Prod.map]
  have hder : ∀ t (w : ℂ) (x : ℂ), ‖x‖ < r → ∀ u v,
      fderiv ℝ (Θ t) (w, x) (u, v) = (fderiv ℝ (σ t) w u, v) := fun t w x hx u v => by
    rw [(hnear t w x hx).fderiv_eq]
    have h2 : HasFDerivAt (Prod.map (σ t) (_root_.id : ℂ → ℂ))
        ((fderiv ℝ (σ t) w).prodMap (ContinuousLinearMap.id ℝ ℂ)) (w, x) :=
      HasFDerivAt.prodMap (p := (w, x)) (((hσ.contDiff t).differentiable (by simp)) w).hasFDerivAt
        (hasFDerivAt_id x)
    rw [h2.fderiv]
    rfl
  -- the points that are moved
  have hdom : handleTube ε ⊆ handleDomain := handleTube_subset h.le_one
  have hlt : ∀ a : Strand k, ‖a.point‖ < r := fun a => by
    have h0 : ((0 : ℂ), a.point) ∈ handleTube ε := h.mem_tube a (mem_ball_self h.pos)
    rcases hrad a.1 _ (hdom h0) (hSK ((h.carrier_iff a.1 0 (mem_ball_self h.pos) _
      (h.norm_lt a 0 (mem_ball_self h.pos))).2 ⟨a, rfl, rfl⟩)) with h' | h'
    · exact h'
    · simp only [norm_zero] at h'
      linarith [hr.2]
  have hmove : ∀ y ∈ K, (∀ i, y ∉ H i '' handleTube ε) →
      ψ 1 y ∈ (fun p => g (R • p)) '' ball 0 1 := fun y hy hyt => by
    by_cases hch : ∃ i, ∃ q ∈ handleDomain, H i q = y
    · obtain ⟨i, ⟨w, x⟩, hq, rfl⟩ := hch
      rw [hψH 1 i _ hq]
      have hx : ‖x‖ < 1 := mem_ball_zero_iff.1 hq.2
      have hq' : (Θ 1 (w, x)) ∈ handleDomain :=
        (hΘ.mono (prod_mono hσball Subset.rfl)).mapsTo 1 hq
      refine apply_mem_smul_ball hR i ?_ (mem_ball_zero_iff.1 hq'.1) hx
      show 2 - R < ‖(Θ 1 (w, x)).1‖
      by_cases hw : 2 - r < ‖w‖
      · rw [show Θ 1 (w, x) = (w, x) from hΘ.eq_of_notMem 1 fun hm' =>
          hw.not_gt (mem_ball_zero_iff.1 hm'.1.1)]
        simp only
        linarith [hr.2]
      · have hxr : ‖x‖ < r := (hrad i _ hq hy).resolve_right hw
        rw [show Θ 1 (w, x) = _ from (hnear 1 w x hxr).eq_of_nhds]
        exact hσ1 w (not_lt.1 fun hwε => hyt i
          ⟨(w, x), ⟨mem_ball_zero_iff.2 hwε, hq.2⟩, rfl⟩)
    · push Not at hch
      rw [hψout 1 y fun i ⟨q, hq, e⟩ => hch i q ⟨hσball hq.1, hq.2⟩ e]
      rcases hcases y hy with ⟨p, hp, rfl⟩ | ⟨i, q, hq, -, e⟩
      · refine ⟨R⁻¹ • p, ?_, by simp only [smul_smul, mul_inv_cancel₀ hR.1.ne', one_smul]⟩
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hR.1.le, inv_mul_eq_div,
          div_lt_one hR.1]
        linarith [mem_ball_zero_iff.1 hp, hr.2]
      · exact absurd e (hch i q hq)
  -- the surface outside the ball
  have houter : ∀ y ∈ F.surface.carrier, ψ 1 y ∉ (fun p => g (R • p)) '' ball 0 1 →
      ∃ (a : Strand k) (w : ℂ), w ∈ ball (0 : ℂ) ε ∧ y = H a.1 (w, a.point) ∧
        ‖σ 1 w‖ ≤ 2 - R ∧ ψ 1 y = H a.1 (σ 1 w, a.point) := fun y hy hout => by
    obtain ⟨i, ⟨w, x⟩, hq, rfl⟩ : ∃ i, y ∈ H i '' handleTube ε := by
      by_contra hne
      push Not at hne
      exact hout (hmove y (hSK hy) hne)
    obtain ⟨a, rfl, rfl⟩ := (h.carrier_iff i w hq.1 x (mem_ball_zero_iff.1 hq.2)).1 hy
    have e : ψ 1 (H a.1 (w, a.point)) = H a.1 (σ 1 w, a.point) := by
      rw [hψH 1 a.1 _ (hdom hq), (hnear 1 w _ (hlt a)).eq_of_nhds]
      rfl
    refine ⟨a, w, hq.1, rfl, not_lt.1 fun hlt' => hout ?_, e⟩
    rw [e]
    have h2 := (hΘ.mono (prod_mono hσball Subset.rfl)).mapsTo 1 (hdom hq)
    rw [(hnear 1 w _ (hlt a)).eq_of_nhds] at h2
    exact apply_mem_smul_ball hR a.1 hlt' (mem_ball_zero_iff.1 h2.1) a.norm_point_lt
  have hback : ∀ (a : Strand k) (w : ℂ), ‖w‖ ≤ 2 - R → ∃ w' ∈ ball (0 : ℂ) ε, σ 1 w' = w ∧
      ψ 1 (H a.1 (w', a.point)) = H a.1 (w, a.point) := fun a w hw => by
    obtain ⟨w', rfl⟩ := (hσ.bijective 1).2 w
    have hw' : w' ∈ ball (0 : ℂ) ε :=
      mem_ball_zero_iff.2 (not_le.1 fun hle => (hσ1 w' hle).not_ge hw)
    refine ⟨w', hw', rfl, ?_⟩
    rw [hψH 1 a.1 _ (hdom (h.mem_tube a hw')), (hnear 1 w' _ (hlt a)).eq_of_nhds]
    rfl
  have htan : ∀ (a : Strand k) (w : ℂ), w ∈ ball (0 : ℂ) ε → ∀ u v,
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) (H.push a.1 (w, a.point) (u, v)) =
        H.push a.1 (σ 1 w, a.point) (fderiv ℝ (σ 1) w u, v) := fun a w hw u v => by
    rw [hψT 1 a.1 _ (hdom (h.mem_tube a hw)), hder 1 w _ (hlt a),
      (hnear 1 w _ (hlt a)).eq_of_nhds]
    rfl
  have hin : ∀ j, (G.ball j).image ⊆ (fun p => g (R • p)) '' ball 0 1 := fun j => by
    rw [← image_image_ball hG j]
    rintro _ ⟨y, hy, rfl⟩
    exact hmove y (hBK j hy) fun i ⟨q, hq, e⟩ => hB j i q hq (e ▸ hy)
  have hdet : ∀ w u v : ℂ, (fderiv ℝ (σ 1) w u).re * (fderiv ℝ (σ 1) w v).im -
      (fderiv ℝ (σ 1) w u).im * (fderiv ℝ (σ 1) w v).re =
        (fderiv ℝ (σ 1) w).det * (u.re * v.im - u.im * v.re) := fun w u v =>
    det_apply_apply (fderiv ℝ (σ 1) w : ℂ →ₗ[ℝ] ℂ) u v
  have hpos : ∀ w, 0 < (fderiv ℝ (σ 1) w).det := fun w => hσ.det_fderiv_pos 1 w
  obtain ⟨D, hD⟩ : ∃ D : Diagram Ls (cable T k), H.IsStandard R D G := by
    refine H.exists_isStandard_of_outside hm hR (k := k) G hin ?_ ?_ ?_
    · intro x hx
      rw [← hc]
      constructor
      · rintro ⟨y, hy, rfl⟩
        obtain ⟨a, w, -, rfl, hle, e⟩ := houter y hy hx
        exact ⟨a, σ 1 w, hle, e⟩
      · rintro ⟨a, w, hw, rfl⟩
        obtain ⟨w', hw', -, e⟩ := hback a w hw
        exact ⟨_, (h.carrier_iff a.1 w' hw' _ (h.norm_lt a w' hw')).2 ⟨a, rfl, rfl⟩, e⟩
    · intro q hq
      rw [← hf]
      constructor
      · rintro ⟨q₀, hq₀, rfl⟩
        obtain ⟨a, w, hw, hy, hle, -⟩ :=
          houter q₀.1.proj (F.surface.proj_mem_carrier_of_mem_frames hq₀).1 hq
        obtain ⟨u, v, huv, rfl⟩ := (h.frames_iff a w hw q₀ hy).1 hq₀
        refine ⟨a, σ 1 w, fderiv ℝ (σ 1) w u, fderiv ℝ (σ 1) w v, hle, ?_, ?_⟩
        · rw [hdet, mul_left_comm]
          exact mul_neg_of_pos_of_neg (hpos w) huv
        · simp only [Prod.map_apply, fderiv_const_apply, zero_apply, htan a w hw]
      · rintro ⟨a, w, u, v, hw, huv, rfl⟩
        obtain ⟨w', hw', rfl, -⟩ := hback a w hw
        obtain ⟨u', rfl⟩ := (hσ.bijective_fderiv 1 w').2 u
        obtain ⟨v', rfl⟩ := (hσ.bijective_fderiv 1 w').2 v
        refine ⟨(H.push a.1 (w', a.point) (u', 0), H.push a.1 (w', a.point) (v', 0)),
          (h.frames_iff a w' hw' _ rfl).2 ⟨u', v', ?_, by simp⟩, ?_⟩
        · rw [hdet, mul_left_comm] at huv
          exact neg_of_mul_neg_right huv (hpos w').le
        · rw [Prod.map_apply, htan a w' hw', htan a w' hw']
    · intro v hv
      rw [← hn]
      constructor
      · rintro ⟨v₀, hv₀, rfl⟩
        obtain ⟨a, w, hw, hy, hle, -⟩ :=
          houter v₀.proj (F.surface.proj_mem_carrier_of_mem_normal hv₀) hv
        rw [(h.normal_iff a w hw v₀ hy).1 hv₀, htan a w hw, map_zero]
        exact ⟨a, σ 1 w, hle, rfl⟩
      · rintro ⟨a, w, hw, rfl⟩
        obtain ⟨w', hw', rfl, -⟩ := hback a w hw
        exact ⟨_, (h.normal_iff a w' hw' _ rfl).2 rfl, by rw [htan a w' hw', map_zero]⟩
  refine ⟨R, D, G, ⟨ψ, hG, fun u _ => ?_, hψC⟩, hD⟩
  -- a thin tube is fixed
  obtain ⟨-, -, -, C, hC, hCO, hCfix⟩ := hσ
  have hC0 : (0 : ℂ) ∉ C := fun hm' => (hCO hm').2 rfl
  obtain ⟨δ, hδ, hδC⟩ := Metric.isOpen_iff.1 hC.isClosed.isOpen_compl 0 hC0
  have hs := h.mono (lt_min hδ h.pos) (min_le_right δ ε)
  have htube : handleTube (min δ ε) ⊆ handleTube ε :=
    prod_mono (ball_subset_ball (min_le_right _ _)) Subset.rfl
  have hid : ∀ q ∈ handleTube (min δ ε), Θ u =ᶠ[𝓝 q] _root_.id := fun q hq => by
    filter_upwards [(hC.isClosed.isOpen_compl.preimage continuous_fst).mem_nhds
      (show q.1 ∉ C from hδC (ball_subset_ball (min_le_left _ _) hq.1))] with p hp
    exact Prod.ext (hCfix _ _ hp) rfl
  have hs' := hs.map (φ := ψ u) (S' := F.surface.push (ψ u)) (Θ := fun _ => _root_.id)
    (z' := fun a _ => a.point) (fun _ => contDiff_id)
    (fun i q => by rw [fderiv_id]; exact injective_id)
    (fun i => mapsTo_id _) (fun i => surjOn_id _)
    (fun i q hq => by rw [hψH u i q (hdom (htube hq)), (hid q hq).eq_of_nhds])
    (fun i q hq v => by
      rw [hψT u i q (hdom (htube hq)), (hid q hq).eq_of_nhds, (hid q hq).fderiv_eq])
    (fun a w _ => rfl) rfl rfl rfl
  refine hs'.isTransverse fun j i q hq hqm => ?_
  obtain ⟨y, hy, hye⟩ := hqm
  refine hB j i q (htube hq) ?_
  have e : ψ u (H i q) = H i q := by
    rw [hψH u i q (hdom (htube hq)), (hid q hq).eq_of_nhds, id_eq]
  exact EquivLike.injective (ψ u) (hye.trans e.symm) ▸ hy

end HandleChart

end Lasagna

end
