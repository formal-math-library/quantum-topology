/-
A dotted sphere centred on a cocore resized, with its dot squeezed to the equator.
-/
import Canon.Lemmas.Lasagna.TwoHandle.Neck.Lens.LensSphere
import Canon.Lemmas.Lasagna.Decomposition.Balls
import Canon.Lemmas.Manifold.GermExtension

/-!
# Resizing a sphere centred on a cocore

A sphere centred on a cocore may be given any radius that fits the chart, by an isotopy supported
in the chart which keeps the cocores and so leaves the body alone.  On the way the dot, which
misses the cocore, may be squeezed into any neighbourhood of the equator of the new sphere.

## Main results

* `Lasagna.HandleChart.IsLensSphere.exists_resized`: the new sphere.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

namespace FoldModel

/-- The first coordinates multiplied by `a`. -/
private def stretch01 (a : ℝ) : Space →L[ℝ] Space :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => !₂[a * v 0, a * v 1, v 2, v 3]
      map_add' := fun u v => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun t v => by ext i; fin_cases i <;> simp [mul_left_comm] }

private theorem stretch01_apply (a : ℝ) (v : Space) :
    stretch01 a v = !₂[a * v 0, a * v 1, v 2, v 3] := rfl

private theorem stretch01_eq_zero {a : ℝ} (ha : a ≠ 0) {v : Space} (h : stretch01 a v = 0) :
    v = 0 := by
  rw [stretch01_apply] at h
  ext i
  have := congrArg (fun w : Space => w i) h
  fin_cases i <;> simp [ha] at this ⊢ <;> exact this

/-- The radius `r` sent to `a r + b`, the direction turned by a linear map. -/
private def warp (a b : ℝ) (A : Space →L[ℝ] Space) (v : Space) : Space :=
  (a * ‖v‖ + b) • ‖A v‖⁻¹ • A v

private theorem warp_one_zero {A : Space →L[ℝ] Space} (hA : ∀ v, A v = v) (v : Space) :
    warp 1 0 A v = v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [warp]
  · rw [warp, hA, one_mul, add_zero, smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 hv), one_smul]

private theorem norm_warp {a b : ℝ} {A : Space →L[ℝ] Space} {v : Space} (h : 0 ≤ a * ‖v‖ + b)
    (hA : A v ≠ 0) : ‖warp a b A v‖ = a * ‖v‖ + b := by
  rw [warp, norm_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 hA),
    mul_one, Real.norm_of_nonneg h]

/-- Warps are undone by warps. -/
private theorem warp_warp {a b : ℝ} {A B : Space →L[ℝ] Space} (ha : a ≠ 0)
    (hBA : ∀ v, B (A v) = v) {v : Space} (hv : v ≠ 0) (h : 0 < a * ‖v‖ + b) :
    warp a⁻¹ (-(b / a)) B (warp a b A v) = v := by
  have hAv : A v ≠ 0 := fun e => hv (by rw [← hBA v, e, map_zero])
  have hn := norm_ne_zero_iff.2 hv
  conv_lhs => rw [warp, norm_warp h.le hAv]
  rw [warp, map_smul, map_smul, hBA, smul_smul (a * ‖v‖ + b), norm_smul,
    Real.norm_of_nonneg (mul_nonneg h.le (inv_nonneg.2 (norm_nonneg _))), smul_smul, smul_smul]
  refine (congrArg (· • v) ?_).trans (one_smul ℝ v)
  have := norm_ne_zero_iff.2 hAv
  field_simp
  ring

private theorem contDiffAt_warp {a b : ℝ} {A : Space →L[ℝ] Space} {v : Space} (hv : v ≠ 0)
    (hA : A v ≠ 0) : ContDiffAt ℝ ∞ (warp a b A) v :=
  ((contDiffAt_const.mul (contDiffAt_norm ℝ hv)).add contDiffAt_const).smul
    (((A.contDiff.contDiffAt.norm ℝ hA).inv (norm_ne_zero_iff.2 hA)).smul A.contDiff.contDiffAt)

/-- The differential of a warp on vectors across the radius. -/
private theorem fderiv_warp_apply {a b : ℝ} {A : Space →L[ℝ] Space} {v u : Space} (hv : v ≠ 0)
    (hA : A v ≠ 0) (hu : inner ℝ v u = 0) :
    fderiv ℝ (warp a b A) v u =
      ((a * ‖v‖ + b) / ‖A v‖) • (A u - (inner ℝ (A v) (A u) / ‖A v‖ ^ 2) • A v) := by
  have hl : HasDerivAt (fun t : ℝ => v + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add v
  have hd := ((contDiffAt_warp (a := a) (b := b) hv hA).differentiableAt (by simp)).hasFDerivAt
  refine (hd.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)).unique ?_
  have hlA : HasDerivAt (fun t : ℝ => A (v + t • u)) (A u) 0 :=
    A.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl rfl
  have hnA : 0 < ‖A v‖ := norm_pos_iff.2 hA
  have h1 : HasDerivAt (fun t : ℝ => ‖v + t • u‖) 0 0 := by
    have h := hl.norm_sq.sqrt (by simpa using hv)
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero, hu, mul_zero, zero_div] at h
    exact h
  have h2 : HasDerivAt (fun t : ℝ => ‖A (v + t • u)‖) (inner ℝ (A v) (A u) / ‖A v‖) 0 := by
    have h := hlA.norm_sq.sqrt (by simpa using hA)
    simp only [Real.sqrt_sq (norm_nonneg _), zero_smul, add_zero] at h
    refine h.congr_deriv ?_
    field_simp
  have h3 := ((h1.const_mul a).add_const b).smul ((h2.fun_inv (by simpa using hA)).smul hlA)
  refine h3.congr_deriv ?_
  simp only [zero_smul, add_zero, mul_zero, smul_sub, smul_smul, smul_add]
  rw [sub_eq_add_neg, ← neg_smul]
  congr 2
  ring

end FoldModel

open FoldModel

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}
  {T : Knot.Tube L} {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] [T2Space W] {o : Manifold.Orientation (𝓡∂ 4) W}
  {g : EuclideanSpace ℝ (Fin 4) → W} {η : Fin m → ℂ × ℂ → W}
  {ι : Type} [Finite ι] {Ls : ι → SphereLink}

/-- An isotopy which is the identity near a filling carries it to itself. -/
theorem Filling.isIsotopyTo_self {κ : Type} [Finite κ] {Ks : κ → SphereLink}
    (G : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ks)
    {ψ : ℝ → W ≃ₘ^∞⟮𝓡∂ 4, 𝓡∂ 4⟯ W}
    (hψ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 4)) (𝓡∂ 4) ∞ fun p : ℝ × W => ψ p.1 p.2)
    (h0 : ∀ x, ψ 0 x = x) (hb : ∀ u, ∀ x ∈ (𝓡∂ 4).boundary W, ψ u x = x)
    (hfix : ∀ x, (x ∈ G.surface.carrier ∨ ∃ j, x ∈ (G.ball j).image) → ψ 1 =ᶠ[𝓝 x] _root_.id) :
    G.IsIsotopyTo ψ G := by
  refine ⟨hψ, h0, hb, fun j p hp => (hfix _ (Or.inr ⟨j, mem_image_of_mem _ hp⟩)).eq_of_nhds,
    ?_, ?_, ?_⟩
  · exact (EqOn.image_eq fun x hx => (hfix x (Or.inl hx)).eq_of_nhds).trans (image_id _)
  · refine (EqOn.image_eq fun P hP => ?_).trans (image_id _)
    exact Prod.ext (tangentMap_eq_self_of_eventuallyEq
      (hfix _ (Or.inl (G.surface.proj_mem_carrier_of_mem_frames hP).1)))
      (tangentMap_eq_self_of_eventuallyEq
        (hfix _ (Or.inl (G.surface.proj_mem_carrier_of_mem_frames hP).2)))
  · refine (EqOn.image_eq fun P hP => ?_).trans (image_id _)
    exact tangentMap_eq_self_of_eventuallyEq
      (hfix _ (Or.inl (G.surface.proj_mem_carrier_of_mem_normal hP)))

namespace HandleChart

variable {H : HandleChart o g η T} {i : Fin m} {q : Space → W} {c : Space} {ρ R : ℝ}
  {F : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls}
  {F₀ : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) Ls}

/-- **A sphere resized, its dot squeezed to the equator.**  The body stays as it is. -/
theorem IsLensSphere.exists_resized (h : H.IsLensSphere i q c ρ R F)
    (hF : H.IsTransverse (fun j => (F.ball j).image) F.surface.frames)
    (hb : IsBody q c R F₀ F) {ρ' : ℝ} (hρ' : 0 < ρ') (hR' : 2 * ρ' < R) {O : Set Space}
    (hO : IsOpen O) (hEO : ∀ x : Space, ‖x - c‖ = ρ' → x 2 = c 2 → x 3 = c 3 → x ∈ O) :
    ∃ F' : Filling o (OrientedFramedLink.empty (𝓡∂ 4) W) fun j : Option ι => j.elim roundUnknot Ls,
      H.IsLensSphere i q c ρ' R F' ∧ IsBody q c R F₀ F' ∧
      (F'.ball none).image ⊆ q '' (O ∩ ball c R) ∧ H.TransverseIsotopic F F' := by
  have hρ := h.pos
  have hR0 : 0 < R := by linarith
  set B := ball c R
  have hqd : ∀ z ∈ B, IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ q z := fun z hz =>
    h.isLocalDiffeomorphAt hz
  -- the chart about the origin
  set p : Space → W := fun v => q (c + v) with hp
  have hpB : ∀ {v : Space}, v ∈ ball (0 : Space) R → c + v ∈ B := fun {v} hv =>
    mem_ball_iff_norm.2 (by simpa using mem_ball_zero_iff.1 hv)
  have hBp : ∀ {x : Space}, x ∈ B → x - c ∈ ball (0 : Space) R := fun {x} hx =>
    mem_ball_zero_iff.2 (mem_ball_iff_norm.1 hx)
  have hpimg : ∀ s : Set Space, p '' s = q '' ((c + ·) '' s) := fun s => (image_image _ _ _).symm
  have hpB' : p '' ball 0 R = q '' B := by
    rw [hpimg, show (fun x => c + x) '' ball (0 : Space) R = B from Set.ext fun x =>
      ⟨fun ⟨v, hv, e⟩ => e ▸ hpB hv, fun hx => ⟨x - c, hBp hx, add_sub_cancel c x⟩⟩]
  have hinjp : InjOn p (ball 0 R) := fun v hv w hw e =>
    add_left_cancel (h.injOn (hpB hv) (hpB hw) e)
  have hpd : ∀ z ∈ ball (0 : Space) R, IsLocalDiffeomorphAt (𝓡 4) (𝓡∂ 4) ∞ p z := fun z hz => by
    refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint ?_ ?_
    · filter_upwards [isOpen_ball.mem_nhds hz] with y hy
      exact (hqd _ (hpB hy)).contMDiffAt.comp y (contMDiffAt_const.add contMDiffAt_id)
    · rw [hp, show (fun v => q (c + v)) = q ∘ (c + ·) from rfl,
        mfderiv_comp z ((hqd _ (hpB hz)).contMDiffAt.mdifferentiableAt (by simp))
          (differentiableAt_id.const_add c).mdifferentiableAt, mfderiv_eq_fderiv]
      have : fderiv ℝ (fun v : Space => c + v) z = ContinuousLinearMap.id ℝ Space :=
        ((hasFDerivAt_id z).const_add c).fderiv
      rw [this]
      obtain ⟨D, hD, -⟩ := h.preservesAt _ (hpB hz)
      show Bijective fun v => mfderiv (𝓡 4) (𝓡∂ 4) q (c + z) v
      rw [show (fun v => mfderiv (𝓡 4) (𝓡∂ 4) q (c + z) v) = D from funext fun v => (hD v).symm]
      exact D.bijective
  have hshift : ∀ v ∈ ball (0 : Space) R, ∀ w : Space,
      tangentMap (𝓡 4) (𝓡∂ 4) p ⟨v, w⟩ = tangentMap (𝓡 4) (𝓡∂ 4) q ⟨c + v, w⟩ :=
    fun v hv w => by
      rw [hp, show (fun z => q (c + z)) = q ∘ (c + ·) from rfl,
        tangentMap_comp_at (⟨v, w⟩ : TangentBundle (𝓡 4) Space)
          ((hqd _ (hpB hv)).contMDiffAt.mdifferentiableAt (by simp))
          (differentiableAt_id.const_add c).mdifferentiableAt]
      congr 1
      simp only [tangentMap, mfderiv_eq_fderiv]
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      exact congrArg (fun D : Space →L[ℝ] Space => D w) ((hasFDerivAt_id v).const_add c).fderiv
  -- the dot, seen in the chart
  obtain ⟨S, hS, hSB, hSimg⟩ : ∃ S : Set Space, IsCompact S ∧ S ⊆ ball 0 R ∧
      p '' S = (F.ball none).image := by
    refine ⟨invFunOn p (ball 0 R) '' (F.ball none).image,
      (F.ball none).isCompact_image.image_of_continuousOn ?_, ?_, ?_⟩
    · intro y hy
      obtain ⟨v, hv, rfl⟩ : y ∈ p '' ball 0 R := hpB'.symm ▸ h.image_subset hy
      exact (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_ball hinjp hv
        (hpd v hv)).contMDiffAt.continuousAt.continuousWithinAt
    · rintro _ ⟨y, hy, rfl⟩
      exact invFunOn_mem (hpB'.symm.subset (h.image_subset hy))
    · rw [image_image]
      refine (image_congr fun y hy => ?_).trans (image_id _)
      exact invFunOn_eq (hpB'.symm.subset (h.image_subset hy))
  have hS01 : ∀ v ∈ S, v 0 ^ 2 + v 1 ^ 2 ≠ 0 := fun v hv e => by
    have h0 : v 0 = 0 ∧ v 1 = 0 := ⟨by nlinarith [sq_nonneg (v 1)], by nlinarith [sq_nonneg (v 0)]⟩
    obtain ⟨z, hz, e'⟩ := (h.cocore_iff _ (hpB (hSB hv)) i).2 ⟨rfl, by simp [h0.1], by simp [h0.2]⟩
    refine disjoint_left.1 (hF.1 none) (hSimg ▸ mem_image_of_mem p hv) ?_
    exact mem_iUnion.2 ⟨i, z, mem_ball_zero_iff.2 hz, e'.symm⟩
  -- where the dot goes as the squeeze gets strong
  let Φ : (ℝ × ℝ) × Space → Space := fun w =>
    (ρ' + w.1.1 * (‖w.2‖ - ρ)) • ‖(!₂[w.2 0, w.2 1, w.1.2 * w.2 2, w.1.2 * w.2 3] : Space)‖⁻¹ •
      (!₂[w.2 0, w.2 1, w.1.2 * w.2 2, w.1.2 * w.2 3] : Space)
  let N : Set ((ℝ × ℝ) × Space) :=
    {w | (!₂[w.2 0, w.2 1, w.1.2 * w.2 2, w.1.2 * w.2 3] : Space) ≠ 0}
  have hNo : IsOpen N := isOpen_ne_fun (by fun_prop) continuous_const
  have hΦ : ContinuousOn Φ N := by
    have hv : Continuous fun w : (ℝ × ℝ) × Space =>
        (!₂[w.2 0, w.2 1, w.1.2 * w.2 2, w.1.2 * w.2 3] : Space) := by fun_prop
    exact ((continuous_const.add (continuous_fst.fst.mul
      (continuous_snd.norm.sub continuous_const))).continuousOn).smul
      ((hv.norm.continuousOn.inv₀ fun w hw => norm_ne_zero_iff.2 hw).smul hv.continuousOn)
  let O' : Set Space := {v | c + v ∈ O} ∩ ball 0 R
  have hO' : IsOpen O' := (hO.preimage (continuous_const_add c)).inter isOpen_ball
  obtain ⟨P, Q, hP, -, hP0, hSQ, hPQ⟩ := generalized_tube_lemma
    (isCompact_singleton (x := ((0 : ℝ), (0 : ℝ)))) hS (hΦ.isOpen_inter_preimage hNo hO')
    fun w hw => by
      obtain ⟨⟨e, d⟩, v⟩ := w
      obtain ⟨hed, hv⟩ := hw
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (hed : (e, d) = ((0 : ℝ), (0 : ℝ)))
      have hne : (!₂[v 0, v 1, 0 * v 2, 0 * v 3] : Space) ≠ 0 := fun e => hS01 v hv (by
        have e0 := congrArg (fun u : Space => u 0) e
        have e1 := congrArg (fun u : Space => u 1) e
        simp at e0 e1
        simp [e0, e1])
      refine ⟨hne, ?_⟩
      have hn : ‖Φ ((0, 0), v)‖ = ρ' := by
        simp only [Φ, norm_smul, norm_inv, norm_norm]
        rw [inv_mul_cancel₀ (norm_ne_zero_iff.2 hne)]
        simp [hρ'.le]
      exact ⟨hEO _ (by simpa using hn) (by simp [Φ]) (by simp [Φ]),
        mem_ball_zero_iff.2 (hn.trans_lt (by linarith))⟩
  obtain ⟨δ, hδ, hδP⟩ := Metric.isOpen_iff.1 hP _ (hP0 rfl)
  set ε : ℝ := min (δ / 2) (min (ρ' / (2 * (R + ρ))) (1 / 2))
  have hε : 0 < ε := lt_min (by linarith) (lt_min (by positivity) (by norm_num))
  have hε1 : ε * (2 * (R + ρ)) ≤ ρ' := by
    rw [← le_div_iff₀ (by linarith)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  have hεδ : ((ε, ε) : ℝ × ℝ) ∈ P := hδP (mem_ball_iff_norm.2 (by
    have : ε ≤ δ / 2 := min_le_left _ _
    simp [Prod.norm_def, abs_of_pos hε]
    linarith))
  set lam : ℝ := 1 / ε
  have hlam : 0 < lam := by positivity
  -- the family
  let σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ s, σ s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let a : ℝ → ℝ := fun s => (1 - σ s) + σ s * ε
  let b : ℝ → ℝ := fun s => σ s * (ρ' - ε * ρ)
  let k : ℝ → ℝ := fun s => (1 - σ s) + σ s * lam
  have hpos : ∀ s, 0 < a s ∧ 0 < k s := fun s => by
    obtain ⟨h0, h1⟩ := hσ s
    rcases h1.lt_or_eq with h1 | h1
    · exact ⟨add_pos_of_pos_of_nonneg (sub_pos.2 h1) (by positivity),
        add_pos_of_pos_of_nonneg (sub_pos.2 h1) (by positivity)⟩
    · simp [a, k, h1, hε, hlam]
  have hρε : 0 < ρ' - ε * ρ := by nlinarith
  have hval : ∀ s (v : Space), v ≠ 0 → 0 < a s * ‖v‖ + b s := fun s v hv =>
    add_pos_of_pos_of_nonneg (mul_pos (hpos s).1 (norm_pos_iff.2 hv))
      (mul_nonneg (hσ s).1 hρε.le)
  have hne : ∀ s (v : Space), v ≠ 0 → stretch01 (k s) v ≠ 0 := fun s v hv e =>
    hv (stretch01_eq_zero (hpos s).2.ne' e)
  let f : ℝ → Space → Space := fun s => warp (a s) (b s) (stretch01 (k s))
  let Wd : Set Space := {0}ᶜ
  let K : Set Space := S ∪ sphere 0 ρ
  have hK : IsCompact K := hS.union (isCompact_sphere _ _)
  have hK0 : K ⊆ Wd := by
    rintro v (hv | hv) rfl
    · exact hS01 _ hv (by simp)
    · simp [hρ.ne] at hv
  have hf : ContDiffOn ℝ ∞ (uncurry f) (univ ×ˢ Wd) := by
    intro w hw
    refine ContDiffAt.contDiffWithinAt ?_
    have hσs : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
    have hA : ContDiff ℝ ∞ fun w : ℝ × Space => stretch01 (k w.1) w.2 := by
      simp only [stretch01_apply, k]
      rw [contDiff_piLp]
      intro j
      fin_cases j <;> simp <;> fun_prop
    have hAw : stretch01 (k w.1) w.2 ≠ 0 := hne _ _ hw.2
    exact ((((contDiff_const.sub hσs).add (hσs.mul contDiff_const)).comp contDiff_fst).contDiffAt
      |>.mul (contDiffAt_snd.norm ℝ hw.2) |>.add
        ((hσs.mul contDiff_const).comp contDiff_fst).contDiffAt).smul
      (((hA.contDiffAt.norm ℝ hAw).inv (norm_ne_zero_iff.2 hAw)).smul hA.contDiffAt)
  have hf0 : ∀ v ∈ Wd, f 0 v = v := fun v _ => by
    have : σ 0 = 0 := Real.smoothTransition.zero_of_nonpos le_rfl
    simp only [f, a, b, this, zero_mul, sub_zero, add_zero]
    exact warp_one_zero (fun u => by
      ext j; fin_cases j <;> simp [stretch01_apply, k, this]) v
  have hback : ∀ s, ∀ v ∈ Wd,
      warp (a s)⁻¹ (-(b s / a s)) (stretch01 (k s)⁻¹) (f s v) = v := fun s v hv =>
    warp_warp (hpos s).1.ne' (fun u => by
      have := (hpos s).2.ne'
      ext j; fin_cases j <;> simp [stretch01_apply, this]) hv (hval s v hv)
  have hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (f s) K := fun s _ v hv w hw e => by
    rw [← hback s v (hK0 hv), ← hback s w (hK0 hw), e]
  have hfne : ∀ s, ∀ v ∈ Wd, f s v ≠ 0 := fun s v hv e => by
    have := norm_warp (hval s v hv).le (hne s v hv)
    rw [show warp (a s) (b s) (stretch01 (k s)) v = f s v from rfl, e, norm_zero] at this
    linarith [hval s v hv]
  have hfd : ∀ s, ∀ v ∈ Wd, ContDiffAt ℝ ∞ (f s) v := fun s v hv =>
    contDiffAt_warp hv (hne s v hv)
  have hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ K, Bijective (fderiv ℝ (f s) v) := fun s _ v hv => by
    have hi : Injective (fderiv ℝ (f s) v) := by
      set g' := warp (a s)⁻¹ (-(b s / a s)) (stretch01 (k s)⁻¹)
      have hg : DifferentiableAt ℝ g' (f s v) := (contDiffAt_warp (hfne s v (hK0 hv))
        fun e =>
        hfne s v (hK0 hv) (stretch01_eq_zero (inv_ne_zero (hpos s).2.ne') e)).differentiableAt
          (by simp)
      have hev : g' ∘ f s =ᶠ[𝓝 v] _root_.id :=
        eventually_of_mem (isOpen_compl_singleton.mem_nhds (hK0 hv)) (hback s)
      have h1 := hev.fderiv_eq (𝕜 := ℝ)
      rw [fderiv_comp v hg ((hfd s v (hK0 hv)).differentiableAt (by simp)), fderiv_id] at h1
      exact Function.Injective.of_comp (f := fderiv ℝ g' (f s v))
        (by rw [← ContinuousLinearMap.coe_comp, h1]; exact injective_id)
    exact ⟨hi, LinearMap.surjective_of_injective (f := (fderiv ℝ (f s) v).toLinearMap) hi⟩
  have hKR : ∀ v ∈ K, ‖v‖ < R := by
    rintro v (hv | hv)
    · exact mem_ball_zero_iff.1 (hSB hv)
    · rw [mem_sphere_zero_iff_norm.1 hv]; linarith [h.two_mul_lt]
  have hmaps : ∀ s ∈ Icc (0 : ℝ) 1, ∀ v ∈ K, f s v ∈ ball (0 : Space) R ∨ v ∈ (∅ : Set Space) :=
    fun s _ v hv => Or.inl (mem_ball_zero_iff.2 (by
      rw [norm_warp (hval s v (hK0 hv)).le (hne s v (hK0 hv))]
      obtain ⟨h0, h1⟩ := hσ s
      have hv' := hKR v hv
      have : ρ' + ε * (‖v‖ - ρ) < R := by nlinarith
      rcases h1.lt_or_eq with h1 | h1
      · have := mul_lt_mul_of_pos_left hv' (sub_pos.2 h1)
        have := mul_le_mul_of_nonneg_left this.le h0
        simp only [a, b]
        nlinarith
      · simp only [a, b, h1]
        linarith))
  obtain ⟨Θ, τ, hΘ, -, hkeep, -, -, hτ1, -, hΘf⟩ :=
    Manifold.exists_supportedFamily_extending_keeping
    hK isOpen_compl_singleton hK0 hf hf0 isOpen_ball (V := (∅ : Set Space)) isOpen_empty
    (fun s y hy => hy.1.elim) hinj hder hmaps
  have hplane : ∀ t (v : Space), (Θ t v 0 = 0 ∧ Θ t v 1 = 0) ↔ v 0 = 0 ∧ v 1 = 0 := by
    let A : Submodule ℝ Space :=
      LinearMap.ker ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).toLinearMap.prod
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).toLinearMap)
    have hA : ∀ v : Space, v ∈ A ↔ v 0 = 0 ∧ v 1 = 0 := fun v => by simp [A]
    intro t v
    rw [← hA, ← hA]
    refine hkeep A (fun s _ y hy => ?_) t v
    rw [hA, hA]
    simp [f, warp, stretch01_apply, (hpos s).2.ne', (hval s y hy).ne']
    tauto
  have hΘ1 : ∀ᶠ v in 𝓝ˢ K, Θ 1 v = f 1 v := hΘf.mono fun v hv => by rw [hv 1, hτ1]
  have hσ1 : σ 1 = 1 := Real.smoothTransition.one_of_one_le le_rfl
  have ha1 : a 1 = ε := by simp [a, hσ1]
  have hb1 : b 1 = ρ' - ε * ρ := by simp [b, hσ1]
  have hk1 : k 1 = lam := by simp [k, hσ1]
  -- the new filling
  obtain ⟨ψ, hψ, hψ0, hψb, ⟨C, hC, hCB, -, hout⟩, happ, htan⟩ :=
    exists_isotopy_implant isOpen_ball hpd hinjp subset_rfl hΘ
  obtain ⟨Θ', hΘ', hinv⟩ := hΘ.exists_inverse
  have hfix : ∀ u, ∀ x ∉ q '' B, ψ u =ᶠ[𝓝 x] _root_.id := fun u x hx => by
    have hcl : IsClosed (p '' C) := (hC.image_of_continuousOn fun z hz =>
      (hpd z (hCB hz)).contMDiffAt.continuousAt.continuousWithinAt).isClosed
    filter_upwards [hcl.isOpen_compl.mem_nhds fun hx' => hx (hpB' ▸ image_mono hCB hx')] with y hy
    exact hout u y hy
  have hk : ∀ u, H.KeepsCocores (ψ u) := fun u => H.keepsCocores_of_chart (q := p) (θ := Θ u)
    (fun x hx => (hfix u x (hpB' ▸ hx)).eq_of_nhds) (happ u) fun v hv l => by
      rw [hp, h.cocore_iff _ (hpB (hΘ.mapsTo u hv)), h.cocore_iff _ (hpB hv)]
      simp [hplane u v]
  obtain ⟨F', hF', hball, -⟩ := F.exists_isIsotopyTo hψ hψ0 hψb
  have hiso := transverseIsotopic_of_keepsCocores hF' hk hF
  have hF₀' : F₀.IsIsotopyTo ψ F₀ :=
    F₀.isIsotopyTo_self hψ hψ0 hψb fun x hx => hfix 1 x fun hm => by
    obtain ⟨y, hy, rfl⟩ := hm
    rcases hx with hx | ⟨j, hx⟩
    · exact (hb.notMem h.toIsDottedSphere hy).1 hx
    · exact (hb.notMem h.toIsDottedSphere hy).2 j hx
  obtain ⟨-, -, -, -, hcar, hfr, hnor⟩ := id hF'
  have hψB : ∀ s : Set Space, s ⊆ ball 0 R → ψ 1 '' (p '' s) = p '' (Θ 1 '' s) := fun s hs => by
    rw [image_image, image_image]
    exact image_congr fun v hv => happ 1 v (hs hv)
  have hΘimg : Θ 1 '' ball 0 R = ball 0 R :=
    Subset.antisymm (image_subset_iff.2 (hΘ.mapsTo 1)) fun v hv =>
      ⟨Θ' 1 v, hΘ'.mapsTo 1 hv, (hinv 1 v).2⟩
  have hqB : ψ 1 '' (q '' B) = q '' B := by
    rw [← hpB', hψB _ Subset.rfl, hΘimg]
  have hbody : IsBody q c R F₀ F' := by
    obtain ⟨e1, e2, e3, e4⟩ := hb.map hF' hF₀'
    rw [image_comp, hqB] at e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩
  -- the values of the family on the sphere
  have hone : ∀ v ∈ K, Θ 1 =ᶠ[𝓝 v] f 1 := fun v hv =>
    eventually_nhdsSet_iff_forall.1 hΘ1 v hv
  have hsph : ∀ v : Space, ‖v‖ = ρ → ‖f 1 v‖ = ρ' ∧ (f 1 v 3 = 0 ↔ v 3 = 0) := fun v hv => by
    have hv0 : v ∈ Wd := fun e => by rw [e, norm_zero] at hv; linarith
    have hn := norm_warp (hval 1 v hv0).le (hne 1 v hv0)
    refine ⟨?_, ?_⟩
    · rw [show f 1 v = warp (a 1) (b 1) (stretch01 (k 1)) v from rfl, hn, ha1, hb1, hv]
      ring
    simp [f, warp, stretch01_apply, (hval 1 v hv0).ne']
  let T₀ : Set Space := {v | ‖v‖ = ρ ∧ v 3 = 0}
  let T₁ : Set Space := {v | ‖v‖ = ρ' ∧ v 3 = 0}
  have hT₀B : T₀ ⊆ ball 0 R := fun v hv =>
    mem_ball_zero_iff.2 (hv.1.trans_lt (by linarith [h.two_mul_lt]))
  have hT₁B : T₁ ⊆ ball 0 R := fun v hv => mem_ball_zero_iff.2 (hv.1.trans_lt (by linarith))
  have hT₀K : T₀ ⊆ K := fun v hv => Or.inr (mem_sphere_zero_iff_norm.2 hv.1)
  have hT : Θ 1 '' T₀ = T₁ := by
    refine Subset.antisymm ?_ fun w hw => ?_
    · rintro _ ⟨v, hv, rfl⟩
      rw [(hone v (hT₀K hv)).eq_of_nhds]
      exact ⟨(hsph v hv.1).1, (hsph v hv.1).2.2 hv.2⟩
    · have hw0 : w ≠ 0 := fun e => by have := hw.1; simp [e] at this; linarith
      set v := warp ε⁻¹ (-((ρ' - ε * ρ) / ε)) (stretch01 lam⁻¹) w
      have hcoef : ε⁻¹ * ‖w‖ + -((ρ' - ε * ρ) / ε) = ρ := by
        rw [hw.1]; field_simp; ring
      have hAw : stretch01 lam⁻¹ w ≠ 0 := fun e => hw0 (stretch01_eq_zero (by positivity) e)
      have hvn : ‖v‖ = ρ := by rw [norm_warp (by rw [hcoef]; exact hρ.le) hAw, hcoef]
      have hv3 : v 3 = 0 := by simp [v, warp, stretch01_apply, hw.2]
      refine ⟨v, ⟨hvn, hv3⟩, ?_⟩
      rw [(hone v (hT₀K ⟨hvn, hv3⟩)).eq_of_nhds]
      have := warp_warp (a := ε⁻¹) (b := -((ρ' - ε * ρ) / ε)) (A := stretch01 lam⁻¹)
        (B := stretch01 lam) (inv_ne_zero hε.ne') (fun u => by
          ext j; fin_cases j <;> simp [stretch01_apply, hlam.ne']) hw0 (hcoef.symm ▸ hρ)
      rw [inv_inv, show -(-((ρ' - ε * ρ) / ε) / ε⁻¹) = ρ' - ε * ρ by field_simp] at this
      simpa [f, ha1, hb1, hk1, v] using this
  have hround : ∀ r : ℝ, q '' roundSphere c r = p '' {v | ‖v‖ = r ∧ v 3 = 0} := fun r => by
    rw [hpimg]
    congr 1
    ext x
    refine ⟨fun hx => ⟨x - c, ⟨hx.1, by simp [hx.2]⟩, add_sub_cancel c x⟩, ?_⟩
    rintro ⟨v, ⟨hv, hv3⟩, rfl⟩
    exact ⟨by simpa using hv, by simp [hv3]⟩
  have himg : ∀ s : Set Space, (F'.ball none).toFun '' s = ψ 1 '' ((F.ball none).toFun '' s) :=
    fun s => by rw [image_image]; exact image_congr fun y _ => hball none y
  have hnone : (F'.ball none).image = p '' (Θ 1 '' S) := by
    rw [Ball.image, himg, ← hψB S hSB, hSimg, Ball.image]
  have hdot : Θ 1 '' S ⊆ O' := by
    rintro _ ⟨v, hv, rfl⟩
    rw [(hone v (Or.inl hv)).eq_of_nhds]
    have hm := (hPQ (mk_mem_prod hεδ (hSQ hv))).2
    have hAe : stretch01 lam v = lam • (!₂[v 0, v 1, ε * v 2, ε * v 3] : Space) := by
      ext j
      fin_cases j <;> simp [stretch01_apply, lam] <;> field_simp
    have e : Φ ((ε, ε), v) = f 1 v := by
      simp only [Φ, f, warp, ha1, hb1, hk1, hAe, norm_smul, Real.norm_of_nonneg hlam.le,
        smul_smul]
      congr 1
      field_simp
      ring
    exact e ▸ hm
  refine ⟨F', ⟨⟨hρ', hR', h.contMDiffOn, h.injOn, h.preservesAt, h.isInteriorPoint, ?_, ?_,
    fun x hx j hj => ?_, ?_, ?_, fun x hx hxc u w hu hw hu3 hw3 hpos' => ?_⟩, h.cocore_iff⟩, hbody, ?_,
    hiso⟩
  · rw [hnone, ← hpB']
    exact image_mono (hdot.trans inter_subset_right)
  · rw [hnone, hround]
    show p '' (Θ 1 '' S) ∩ p '' T₁ = _
    rw [← hT, ← hinjp.image_inter (hdot.trans inter_subset_right)
      (hT.symm ▸ hT₁B), ← Set.image_inter (hΘ.bijective 1).1, himg,
      show (F.ball none).toFun '' flatDisc = p '' (S ∩ T₀) by
        rw [hinjp.image_inter hSB hT₀B, hSimg, ← hround, h.image_inter],
      hψB _ (inter_subset_left.trans hSB)]
  · obtain ⟨y, hy, e⟩ := hj
    rw [hball] at e
    obtain ⟨x', hx', e'⟩ : q x ∈ ψ 1 '' (q '' B) := hqB.symm ▸ mem_image_of_mem q hx
    obtain ⟨x'', hx'', rfl⟩ := hx'
    exact h.notMem_image x'' hx'' j ⟨y, hy, ((ψ 1).injective (e'.trans e.symm)).symm⟩
  · rw [← hcar]
    conv_lhs => rw [← hqB]
    have hψi : Injective (ψ 1 : W → W) := (ψ 1).injective
    rw [← Set.image_inter hψi, h.carrier_inter, image_sdiff hψi, ← himg, hround]
    show ψ 1 '' (p '' T₀) \ _ = _
    rw [hψB _ hT₀B, hT, hround]
  · obtain ⟨l, hl, hn⟩ := h.exists_normal
    let l' : Space → ℝ := fun x => l (c + Θ' 1 (x - c)) *
      fderiv ℝ (Θ 1) (Θ' 1 (x - c)) (EuclideanSpace.single 3 1) 3
    have hsub : ContDiff ℝ ∞ fun x : Space => x - c := contDiff_id.sub contDiff_const
    refine ⟨l', ?_, fun x hx => ?_⟩
    · refine ContDiffOn.mul (hl.comp (contDiff_const.add
        ((hΘ'.contDiff 1).comp hsub)).contDiffOn fun x hx => hpB (hΘ'.mapsTo 1 (hBp hx))) ?_
      exact ((EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp
        ((((hΘ.contDiff 1).fderiv_right le_rfl).comp ((hΘ'.contDiff 1).comp hsub)).clm_apply
          contDiff_const)).contDiffOn
    · obtain ⟨v, hv, e⟩ : x - c ∈ Θ 1 '' T₀ := hT.symm ▸ ⟨hx.1, by simp [hx.2]⟩
      have hv' : Θ' 1 (x - c) = v := by rw [← e, (hinv 1 v).1]
      have hv0 : v ∈ Wd := hK0 (hT₀K hv)
      have hcv : c + v ∈ roundSphere c ρ := ⟨by simpa using hv.1, by simp [hv.2]⟩
      set e₃ : Space := EuclideanSpace.single 3 1
      have hA3 : stretch01 (k 1) e₃ = e₃ := by
        ext j; fin_cases j <;> simp [stretch01_apply, e₃]
      have hd : fderiv ℝ (Θ 1) v e₃ = ((a 1 * ‖v‖ + b 1) / ‖stretch01 (k 1) v‖) • e₃ := by
        rw [(hone v (hT₀K hv)).fderiv_eq,
          fderiv_warp_apply hv0 (hne 1 v hv0)
            (by simp [e₃, EuclideanSpace.inner_single_right, hv.2]),
          hA3, show inner ℝ (stretch01 (k 1) v) e₃ = 0 by
            simp [e₃, EuclideanSpace.inner_single_right, stretch01_apply, hv.2]]
        simp
      set μ := (a 1 * ‖v‖ + b 1) / ‖stretch01 (k 1) v‖
      have hμ : 0 < μ := div_pos (hval 1 v hv0) (norm_pos_iff.2 (hne 1 v hv0))
      have hl' : l' x = l (c + v) * μ := by simp [l', hv', hd, e₃]
      refine ⟨hl' ▸ mul_pos (hn _ hcv).1 hμ, fun hxc => ?_⟩
      have hxe : q x = ψ 1 (q (c + v)) := by
        rw [show q (c + v) = p v from rfl, happ 1 v (hT₀B hv), e, hp]
        simp
      rw [← hcar, hxe] at hxc
      obtain ⟨y, hy, ey⟩ := hxc
      have hmem := (hn _ hcv).2 ((ψ 1).injective ey ▸ hy)
      refine hnor.subset ⟨_, hmem, ?_⟩
      refine ((congrArg _ (hshift v (hT₀B hv) _).symm).trans (htan 1 v (hT₀B hv) _)).trans ?_
      rw [hshift _ (hΘ.mapsTo 1 (hT₀B hv)), e, add_sub_cancel]
      congr 1
      refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
      show fderiv ℝ (Θ 1) v (l (c + v) • e₃) = l' x • e₃
      rw [map_smul, hd, smul_smul, hl']
  · obtain ⟨v, hv, e⟩ : x - c ∈ Θ 1 '' T₀ := hT.symm ▸ ⟨hx.1, by simp [hx.2]⟩
    have hv0 : v ∈ Wd := hK0 (hT₀K hv)
    have hcv : c + v ∈ roundSphere c ρ := ⟨by simpa using hv.1, by simp [hv.2]⟩
    set A := stretch01 (k 1)
    set α := ‖A v‖ / (a 1 * ‖v‖ + b 1)
    have hα : 0 < α := div_pos (norm_pos_iff.2 (hne 1 v hv0)) (hval 1 v hv0)
    let back : Space → Space := fun w =>
      α • stretch01 (k 1)⁻¹ w - (inner ℝ v (α • stretch01 (k 1)⁻¹ w) / ρ ^ 2) • v
    have hAA : ∀ w, A (stretch01 (k 1)⁻¹ w) = w := fun w => by
      have := (hpos 1).2.ne'
      ext j; fin_cases j <;> simp [A, stretch01_apply, this]
    have hxv : x - c = α⁻¹ • A v := by
      rw [← e, (hone v (hT₀K hv)).eq_of_nhds]
      simp only [f, warp, α, inv_div, smul_smul]
      rfl
    have hback' : ∀ w : Space, inner ℝ (x - c) w = 0 →
        fderiv ℝ (Θ 1) v (back w) = w ∧ inner ℝ v (back w) = 0 := fun w hw => by
      have h0 : inner ℝ v (back w) = 0 := by
        simp only [back, inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hv.1]
        field_simp
        ring
      refine ⟨?_, h0⟩
      rw [hxv, real_inner_smul_left, mul_eq_zero, or_iff_right (inv_ne_zero hα.ne')] at hw
      rw [(hone v (hT₀K hv)).fderiv_eq, fderiv_warp_apply hv0 (hne 1 v hv0) h0]
      show ((a 1 * ‖v‖ + b 1) / ‖A v‖) •
        (A (back w) - (inner ℝ (A v) (A (back w)) / ‖A v‖ ^ 2) • A v) = w
      set γ := inner ℝ v (α • stretch01 (k 1)⁻¹ w) / ρ ^ 2
      have hAb : A (back w) = α • w - γ • A v := by simp only [back, map_sub, map_smul, hAA]; rfl
      have hn : ‖A v‖ ≠ 0 := norm_ne_zero_iff.2 (hne 1 v hv0)
      rw [hAb, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hw,
        real_inner_self_eq_norm_sq,
        show (α * 0 - γ * ‖A v‖ ^ 2) / ‖A v‖ ^ 2 = -γ by field_simp; ring, neg_smul,
        sub_neg_eq_add, sub_add_cancel, smul_smul,
        show (a 1 * ‖v‖ + b 1) / ‖A v‖ * α = 1 by
          have := (hval 1 v hv0).ne'
          simp only [α]
          field_simp, one_smul]
    obtain ⟨hu', hu0⟩ := hback' u hu
    obtain ⟨hw', hw0⟩ := hback' w hw
    have htr : ∀ w : Space, w 3 = 0 → back w 3 = 0 := fun w hw => by
      simp [back, stretch01_apply, hw, hv.2]
    have hxe : q x = ψ 1 (q (c + v)) := by
      rw [show q (c + v) = p v from rfl, happ 1 v (hT₀B hv), e, hp]
      simp
    rw [← hcar, hxe] at hxc
    obtain ⟨y, hy, ey⟩ := hxc
    have hpos₀ : 0 < sliceTriple v (back u) (back w) := by
      have hk0 := (hpos 1).2
      have key : sliceTriple v (back u) (back w) =
          α ^ 3 / (k 1) ^ 2 * sliceTriple (x - c) u w := by
        rw [hxv]
        simp only [back, sliceTriple, A, stretch01_apply, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, Matrix.cons_val]
        field_simp
        ring
      rw [key]
      positivity
    have hmem := h.mem_frames (c + v) hcv ((ψ 1).injective ey ▸ hy) (back u) (back w)
      (by simpa using hu0) (by simpa using hw0) (htr u hu3) (htr w hw3) (by simpa using hpos₀)
    refine hfr.subset ⟨_, hmem, ?_⟩
    have key : ∀ (z z' : Space), fderiv ℝ (Θ 1) v z = z' →
        tangentMap (𝓡∂ 4) (𝓡∂ 4) (ψ 1) (tangentMap (𝓡 4) (𝓡∂ 4) q ⟨c + v, z⟩) =
          tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, z'⟩ := fun z z' hz => by
      rw [← hshift v (hT₀B hv)]
      refine (htan 1 v (hT₀B hv) z).trans ?_
      rw [hshift _ (hΘ.mapsTo 1 (hT₀B hv)), e, add_sub_cancel]
      exact congrArg (fun d => tangentMap (𝓡 4) (𝓡∂ 4) q ⟨x, d⟩) hz
    exact Prod.ext (key _ _ hu') (key _ _ hw')
  · rw [hnone, hpimg]
    refine image_mono ?_
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨(hdot hv).1, hpB (hdot hv).2⟩

end HandleChart

end Lasagna

end
