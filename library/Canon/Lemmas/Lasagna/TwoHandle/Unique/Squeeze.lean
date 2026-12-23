/-
The stretch of the cores towards the 0-handle.
-/
import Canon.Lemmas.Lasagna.TwoHandle.CoreStretch
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Interior
import Canon.Lemmas.Lasagna.TwoHandle.Exists.Moved
import Canon.Lemmas.Lasagna.TwoHandle.Unique.BallCarried
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Defs
import Canon.Lemmas.Lasagna.TwoHandle.Unique.Raise
import Canon.Lemmas.Manifold.RadialStretch

/-!
# Squeezing into the 0-handle

A stretch of the cores pushes a compact set off the cocores into a ball `g (ρ B)` and keeps the
standard fillings of smaller radius.  So a filling carried within that set from a standard one
becomes standard, with the same value.

## Main results

* `Lasagna.HandleChart.exists_isSqueeze`: stretches exist.
* `Lasagna.HandleChart.IsStandard.exists_squeezed`: the squeezed filling.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

universe v w

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}

namespace HandleChart

variable (H : HandleChart o g η T)

/-- **Stretches exist**: they push a compact set of interior points which avoids closed tubes
around the cocores into the 0-handle. -/
theorem exists_isSqueeze (hm : IsHandleMaps o T g η) {C : Set W} (hC : IsCompact C)
    (hCi : ∀ x ∈ C, (𝓡∂ 4).IsInteriorPoint x) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hCδ : ∀ i (w x : ℂ), ‖w‖ ≤ δ → ‖x‖ < 1 → H i (w, x) ∉ C) {r₀ R₀ : ℝ}
    (hr₀ : r₀ ∈ Ioo (0 : ℝ) 1) (hR₀ : R₀ < 1) :
    ∃ (R ρ : ℝ) (h : ℝ → ℝ) (S : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W), R₀ < R ∧ R < 1 ∧
      H.IsSqueeze r₀ R δ ρ C h S := by
  obtain ⟨r, ⟨hr0, hr1⟩, hr₀r, hK, hKchart⟩ := H.exists_radius hm hC hCi hr₀.2
  set ρ : ℝ := (r + 1) / 2
  have hrρ : r < ρ := by simp only [ρ]; linarith
  have hρ1 : ρ < 1 := by simp only [ρ]; linarith
  obtain ⟨h, hhs, hhd, ⟨s₀, hs₀, hh0⟩, hhL, hhδ⟩ :=
    Manifold.exists_stretchProfile (δ := δ) (L := 2 - r₀) (a := 2 - (ρ + r₀) / 2) hδ
      (by linarith [hr₀.2]) (by linarith)
  set R : ℝ := (max (max R₀ r) 0 + 1) / 2
  have hmax : max (max R₀ r) 0 < 1 := max_lt (max_lt hR₀ hr1) one_pos
  have hR1 : R < 1 := by simp only [R]; linarith
  have hRR₀ : max (max R₀ r) 0 < R := by simp only [R]; linarith
  have hR0 : 0 < R := (le_max_right _ _).trans_lt hRR₀
  have hrR : r < R := ((le_max_right R₀ r).trans (le_max_left _ _)).trans_lt hRR₀
  obtain ⟨Θ, hΘ, hΘn, hΘ1, hΘL⟩ := Manifold.exists_supportedFamily_stretch hhs hhd hs₀ hh0
    (L := 2 - r₀) (by linarith [hr₀.1]) hhL hR0 hR1
  obtain ⟨S, hS, hS0, hSb, hSfix, -, hSH, -⟩ :=
    H.exists_isotopy_charts (O := fun _ => handleDomain) (Θ := fun _ => Θ)
      (fun _ => Subset.rfl) fun _ => hΘ
  refine ⟨R, ρ, h, S, ((le_max_left R₀ r).trans (le_max_left _ _)).trans_lt hRR₀, hR1,
    ⟨hS, hS0, hSb⟩, hr₀r.trans hrρ, hρ1, fun u p hp => ?_, hhs, hhd, hh0 0 hs₀.le,
    ⟨1, Filter.eventually_of_mem (Iio_mem_nhds hs₀) fun s hs => by rw [one_mul, hh0 s hs.le]⟩,
    hhL, by linarith, fun i w x hw hx => ?_, ?_⟩
  · by_cases hch : ∃ i, g p ∈ H i '' handleDomain
    · obtain ⟨i, q, hq, he⟩ := hch
      rw [← he, hSH u i q hq, hΘL u q (H.two_sub_le_norm_of_apply_eq hm hr₀.2 hq
        (mem_closedBall_zero_iff.1 hp) he.symm)]
    · exact hSfix u _ fun i hi => hch ⟨i, hi⟩
  · have hq : (w, x) ∈ handleDomain :=
      ⟨mem_ball_zero_iff.2 hw, mem_ball_zero_iff.2 (hx.trans_lt hR1)⟩
    rw [hSH 1 i _ hq, hΘ1 _ hx]
  · rintro _ ⟨y, hy, rfl⟩
    by_cases hch : ∃ i, y ∈ H i '' handleDomain
    · obtain ⟨i, q, hq, rfl⟩ := hch
      rw [hSH 1 i q hq]
      refine H.apply_mem_image_smul_ball hρ1 (hΘ.mapsTo 1 hq) ?_
      have hz := mem_ball_zero_iff.1 hq.2
      have hw : δ < ‖q.1‖ := not_le.1 fun hle => hCδ i q.1 q.2 hle hz hy
      have hh : 2 - ρ < h ‖q.1‖ :=
        (by linarith : 2 - ρ < h δ).trans ((strictMono_of_deriv_pos hhd) hw)
      rcases hKchart i q hq hy with hx | hx
      · rw [hΘ1 q (hx.le.trans hrR.le)]
        show 2 - ρ < ‖((h ‖q.1‖ / ‖q.1‖ : ℝ) : ℂ) * q.1‖
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
          (div_nonneg (by linarith) (norm_nonneg _)),
          div_mul_cancel₀ _ (hδ.trans hw).ne']
        exact hh
      · obtain ⟨-, t, ⟨ht0, ht1⟩, hn⟩ := hΘn 1 q
        rw [hn]
        rcases le_or_gt ‖q.1‖ (h ‖q.1‖) with hle | hlt
        · nlinarith
        · nlinarith
    · rw [hSfix 1 y fun i hi => hch ⟨i, hi⟩]
      rcases hK y hy with ⟨p, hp, rfl⟩ | ⟨i, q, hq, -, rfl⟩
      · have hρ0 : 0 < ρ := hr0.trans hrρ
        refine ⟨ρ⁻¹ • p, ?_, by simp only [smul_inv_smul₀ hρ0.ne']⟩
        rw [mem_ball_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hρ0.le,
          inv_mul_lt_one₀ hρ0]
        exact (mem_ball_zero_iff.1 hp).trans hrρ
      · exact absurd ⟨i, mem_image_of_mem _ hq⟩ hch

section Squeezed

variable {H}

variable {r r₀ R' δ ρ : ℝ} {C : Set W} {h : ℝ → ℝ} {S : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}

omit [T2Space W] in
/-- A stretch moves no point of `g (r B)` and none of its tangent vectors. -/
theorem IsSqueeze.tangentMap_ball (hS : H.IsSqueeze r₀ R' δ ρ C h S) (hr : r ≤ r₀) (hr0 : 0 ≤ r)
    {b : Ball o} (hb : b.toFun = fun p => g (r • p))
    {v : TangentBundle (𝓡 4) (EuclideanSpace ℝ (Fin 4))}
    (hv : v.proj ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    tangentMap (𝓡∂ 4) (𝓡∂ 4) (S 1) (tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v) =
      tangentMap (𝓡 4) (𝓡∂ 4) b.toFun v := by
  rw [← tangentMap_comp_at v ((S 1).mdifferentiable (by simp) _) (b.mdifferentiableAt_toFun hv)]
  refine tangentMap_eq_of_eqOn_closedBall (fun p hp => ?_) hv
    (((S 1).mdifferentiable (by simp) _).comp _ (b.mdifferentiableAt_toFun hv))
    (b.mdifferentiableAt_toFun hv)
  rw [comp_apply, hb]
  refine hS.2.2.2.1 1 _ (mem_closedBall_zero_iff.2 ?_)
  rw [norm_smul, Real.norm_of_nonneg hr0]
  exact (mul_le_of_le_one_right hr0 (mem_closedBall_zero_iff.1 hp)).trans hr

variable {k : (Fin m → ℕ) × (Fin m → ℕ)} {ι : Type} [Fintype ι] {Ls : ι → SphereLink}
  {D : Diagram Ls (cable T k)}
  {F G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- A stretch keeps the standard fillings of small radius. -/
theorem IsSqueeze.image_isStandard (hS : H.IsSqueeze r₀ R' δ ρ C h S)
    (hm : IsHandleMaps o T g η) (hF : H.IsStandard r D F) (hr : r ≤ r₀)
    (hR : ∀ a : Strand k, ‖a.point‖ < R') :
    S 1 '' F.surface.carrier = F.surface.carrier ∧
      Prod.map (tangentMap (𝓡∂ 4) (𝓡∂ 4) (S 1)) (tangentMap (𝓡∂ 4) (𝓡∂ 4) (S 1)) ''
        F.surface.frames = F.surface.frames ∧
      tangentMap (𝓡∂ 4) (𝓡∂ 4) (S 1) '' F.surface.normal = F.surface.normal := by
  obtain ⟨⟨hr0, hr1⟩, -, hc, hf, hn⟩ := hF
  obtain ⟨-, -, -, hfix, hh, hd, h0, hlin, hL, -, hform, -⟩ := id hS
  obtain ⟨b, hb⟩ := hm.exists_innerBall ⟨hr0, hr1⟩
  rw [← hb] at hc hf hn
  have hsmall : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      S 1 (b.toFun p) = b.toFun p := fun p hp => by
    rw [hb]
    refine hfix 1 _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hr0.le]
    exact (mul_le_of_le_one_right hr0.le (mem_closedBall_zero_iff.1 hp)).trans hr
  obtain ⟨hC, hCf, hCn⟩ := image_cores_stretch (k := k) hh hd h0 hlin (S 1)
    (hL 2 (by linarith)) hr0 (by linarith) (hL (2 - r) (by linarith))
    (fun i w x hw _ hx => hform i w x hw hx.le) hR
  refine ⟨?_, ?_, ?_⟩
  · rw [hc, image_union, hC, image_image]
    exact congrArg _ (image_congr fun p hp => hsmall p (D.carrier_subset' hp))
  · rw [hf, image_union, hCf, image_image]
    exact congrArg _ (image_congr fun q hq => Prod.ext
      (hS.tangentMap_ball hr hr0.le hb
        (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).1))
      (hS.tangentMap_ball hr hr0.le hb
        (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_frames hq).2)))
  · rw [hn, image_union, hCn, image_image]
    exact congrArg _ (image_congr fun v hv => hS.tangentMap_ball hr hr0.le hb
      (D.carrier_subset' (D.surface.proj_mem_carrier_of_mem_normal hv)))

/-- **The squeezed filling**: if a standard filling of small radius is carried within `C` to `G`,
then a stretch carries `G` to a standard filling with the same value. -/
theorem IsStandard.exists_squeezed {R : Type w} [CommRing R] {N : ℕ} (A : Theory.{v} R N)
    [LinearOrder ι]
    (hm : IsHandleMaps o T g η) (hF : H.IsStandard r D F) (hC : IsCompact C)
    (hFG : F.IsCarriedWithin C G) (hS : H.IsSqueeze r₀ R' δ ρ C h S) (hr : r ≤ r₀)
    (hR : ∀ a : Strand k, ‖a.point‖ < R') :
    ∃ (G₃ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls) (D₃ : Diagram Ls (cable T k)),
      G.IsIsotopyTo S G₃ ∧ H.IsStandard ρ D₃ G₃ ∧
      ∀ (d : ι → ℤ × ℤ) (v : ∀ j, A.space (Ls j) (d j)),
        cabledValue A D₃ d v = cabledValue A D d v := by
  obtain ⟨hSc, hSf, hSn⟩ := hS.image_isStandard hm hF hr hR
  obtain ⟨⟨hSs, hS0, hSb⟩, hrρ, hρ1, hfix, -, -, -, -, -, -, -, hSC⟩ := id hS
  obtain ⟨Dρ, hDρ, hval⟩ := hF.exists_raise A hm (hr.trans_lt hrρ) hρ1
  obtain ⟨G₃, hG₃, -, -⟩ := G.exists_isIsotopyTo hSs hS0 hSb
  obtain ⟨θ, M, ⟨hθs, hθ0, hθb⟩, hθC, hball, hcar, hfr, hMc, hM, hMt, hFn, hGn⟩ := hFG
  obtain ⟨-, -, -, hG₃b, hG₃c, hG₃f, hG₃n⟩ := id hG₃
  set s := S 1
  have hsymm : ∀ {x : W}, s x = x → s.symm x = x := fun {x} hx =>
    s.toEquiv.symm_apply_eq.2 hx.symm
  have hsF : ∀ j, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 4)) 1,
      s ((F.ball j).toFun p) = (F.ball j).toFun p := fun j p hp => by
    rw [hF.2.1 j p hp]
    refine hfix 1 _ (mem_closedBall_zero_iff.2 ?_)
    rw [norm_smul, Real.norm_of_nonneg hF.1.1.le]
    exact (mul_le_of_le_one_right hF.1.1.le
      (mem_ball_zero_iff.1 (D.image_subset' j (mem_image_of_mem _ hp))).le).trans hr
  have hback : ∀ x ∈ F.surface.carrier, s.symm x ∈ F.surface.carrier := fun x hx => by
    obtain ⟨y, hy, rfl⟩ := hSc.symm.subset hx
    rwa [Diffeomorph.symm_apply_apply]
  let θ' : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W := fun u => (s.symm.trans (θ u)).trans s
  have hd : tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ' 1) = fun v => tangentMap (𝓡∂ 4) (𝓡∂ 4) s
      (tangentMap (𝓡∂ 4) (𝓡∂ 4) (θ 1) (tangentMap (𝓡∂ 4) (𝓡∂ 4) s.symm v)) := funext fun v => by
    simp only [θ', tangentMap_trans_apply]
  have hundo : ∀ v, tangentMap (𝓡∂ 4) (𝓡∂ 4) s.symm (tangentMap (𝓡∂ 4) (𝓡∂ 4) s v) = v :=
    fun v => tangentMap_symm_tangentMap s v
  have hcarried : F.IsCarriedWithin (s '' C) G₃ := by
    refine ⟨θ', fun u x => tangentMap (𝓡∂ 4) (𝓡∂ 4) s (M u (s.symm x)),
      ⟨s.contMDiff.comp (hθs.comp (contMDiff_fst.prodMk (s.symm.contMDiff.comp contMDiff_snd))),
        fun x => by simp [θ', hθ0], fun u x hx => ?_⟩,
      fun u x hx => ?_, fun j p hp => ?_, ?_, ?_, ?_, fun u hu x hx => ⟨?_, fun hx' => ?_⟩,
      fun u hu q hq => ?_, ?_, ?_⟩
    · show s (θ u (s.symm x)) = x
      rw [hsymm (hSb 1 x hx), hθb u x hx, hSb 1 x hx]
    · have : s.symm x ∉ C := fun h => hx ⟨_, h, s.apply_symm_apply x⟩
      show s (θ u (s.symm x)) = x
      rw [hθC u _ this, Diffeomorph.apply_symm_apply]
    · show s (θ 1 (s.symm ((F.ball j).toFun p))) = _
      rw [hsymm (hsF j p hp), hball j p hp]
      exact hG₃b j p hp
    · rw [← hG₃c, ← hcar, image_image]
      conv_lhs => rw [← hSc, image_image]
      exact image_congr fun x _ => by simp [θ']
    · rw [← hG₃f, ← hfr, image_image]
      conv_lhs => rw [← hSf, image_image]
      exact image_congr fun q _ => Prod.ext (by simp [hd, hundo]) (by simp [hd, hundo])
    · exact (s.contMDiff.continuous_tangentMap (by simp)).comp_continuousOn (hMc.comp
        (continuous_fst.prodMk (s.symm.continuous.comp continuous_snd)).continuousOn
        fun q hq => ⟨hq.1, hback _ hq.2⟩)
    · rw [tangentMap_proj, (hM u hu _ (hback x hx)).1, Diffeomorph.apply_symm_apply]
    · refine congrArg (tangentMap (𝓡∂ 4) (𝓡∂ 4) s) ((hM u hu _ (hback x hx)).2 ?_)
      rcases hx' with hx' | hx'
      · exact Or.inl fun h => hx' ⟨_, h, s.apply_symm_apply x⟩
      · refine Or.inr ?_
        rw [F.boundary_eq'] at hx' ⊢
        rcases hx' with hx' | hx'
        · rw [OrientedFramedLink.carrier_empty] at hx'
          exact hx'.elim
        · obtain ⟨j, p, hp, rfl⟩ := mem_iUnion.1 hx'
          refine Or.inr (mem_iUnion.2 ⟨j, p, hp, ?_⟩)
          exact (hsymm (hsF j p (sphere_subset_closedBall p.2))).symm
    · obtain ⟨p, hp, rfl⟩ := hSf.symm.subset hq
      have key := tangentMap_notMem_span_of_injective (I := 𝓡∂ 4) (I' := 𝓡∂ 4) s
        (v := M u p.1.proj) (a := p.1) (b := p.2)
        (hM u hu _ (F.surface.proj_mem_carrier_of_mem_frames hp).1).1.symm
        ((F.surface.proj_snd_eq_of_mem_frames hp).trans
          (hM u hu _ (F.surface.proj_mem_carrier_of_mem_frames hp).1).1.symm)
        ((s.isLocalDiffeomorph _).mfderivToContinuousLinearEquiv (by simp)).injective
        (hMt u hu p hp)
      simp only [Prod.map_fst, Prod.map_snd, tangentMap_proj]
      rw [Diffeomorph.symm_apply_apply]
      exact key
    · conv_lhs => rw [← hSn, hFn, image_image]
      conv_rhs => rw [← hSc, image_image]
      exact image_congr fun x _ => by simp only [Diffeomorph.symm_apply_apply]
    · rw [← hG₃n, hGn, image_image, image_image, image_image]
      conv_rhs => rw [← hSc, image_image]
      exact image_congr fun x _ => by simp only [hd, hundo, Diffeomorph.symm_apply_apply]
  obtain ⟨D₃, hD₃, hval₃⟩ := hDρ.exists_of_isCarriedWithin A hm
    (hC.image s.continuous) hSC hcarried
  exact ⟨G₃, D₃, hG₃, hD₃, fun d v => (hval₃ d v).trans (hval d v)⟩

end Squeezed

end HandleChart

end Lasagna

end
