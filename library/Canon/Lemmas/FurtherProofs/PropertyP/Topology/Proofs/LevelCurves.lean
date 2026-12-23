/-
The curves where two maps of a three-manifold to the circle are minus one.
-/
import Canon.Bridge.Proofs.Sutured.IsolatedFlow.Between.Signed
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.FurtherProofs.PropertyP.Topology.Proofs.CutFactors

/-!
# Level curves of two maps to the circle

Let `a` and `b` be maps of a three-manifold to the circle, and let a third map `F` to the circle
turn along the curves where both are `-1`.  Then these curves are carried to the circle by a local
homeomorphism, and some field is tangent to them and turns `F`.

## Main definitions and results

* `FurtherProofs.PropertyP.TurnsAlongLevel`
* `FurtherProofs.PropertyP.TurnsAlongLevel.isLocalHomeomorph`
* `FurtherProofs.PropertyP.TurnsAlongLevel.exists_field`
* `FurtherProofs.PropertyP.TurnsAlongLevel.exists_mul_pow`: so does every map that is there a
  large power of `F` times a fixed map.
-/

noncomputable section

open Set Filter Function Topology Complex Canon.Sutured
open scoped Manifold ContDiff ComplexConjugate

namespace FurtherProofs.PropertyP

/-- A continuous open map that is injective near every point is a local homeomorphism. -/
theorem isLocalHomeomorph_of_isOpenMap {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hc : Continuous f) (ho : IsOpenMap f) (h : ∀ x, ∃ U ∈ 𝓝 x, InjOn f U) :
    IsLocalHomeomorph f :=
  isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => by
    obtain ⟨U, hU, hi⟩ := h x
    obtain ⟨V, hVU, hV, hx⟩ := mem_nhds_iff.1 hU
    exact ⟨V, hV.mem_nhds hx, .of_continuous_injective_isOpenMap
      (hc.comp continuous_subtype_val) (hi.mono hVU).injective (ho.domRestrict hV)⟩

/-- A point of the circle next to `-1` is `-1` if it is real. -/
theorem eq_neg_one_of_im_eq_zero {z : ℂ} (h : ‖z‖ = 1) (hr : z.re < 0) (hi : z.im = 0) :
    z = -1 := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, h, one_pow]
  rw [hi] at h1
  exact Complex.ext (by rw [neg_re, one_re]; nlinarith) (by rw [hi, neg_im, one_im, neg_zero])

/-- Two points of the right half of the circle with the same imaginary part are equal. -/
theorem eq_of_im_eq {z w : ℂ} (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (hz0 : 0 < z.re) (hw0 : 0 < w.re)
    (h : z.im = w.im) : z = w := by
  have h1 : z.re * z.re + z.im * z.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, hz, one_pow]
  have h2 : w.re * w.re + w.im * w.im = 1 := by rw [← normSq_apply, normSq_eq_norm_sq, hw, one_pow]
  refine Complex.ext ((sq_eq_sq₀ hz0.le hw0.le).1 ?_) h
  rw [h] at h1
  linear_combination h1 - h2

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  {a b F w : N → ℂ}

/-- The maps `a`, `b`, `F` to the circle are smooth, and `F` turns along the curves where `a` and
`b` are `-1`. -/
structure TurnsAlongLevel (a b F : N → ℂ) : Prop where
  contMDiff_left : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a
  contMDiff_right : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b
  contMDiff : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F
  norm_left : ∀ x, ‖a x‖ = 1
  norm_right : ∀ x, ‖b x‖ = 1
  norm_eq_one : ∀ x, ‖F x‖ = 1
  surjective : ∀ x, a x = -1 → b x = -1 → Surjective fun v : EuclideanSpace ℝ (Fin 3) =>
    (rateAlong (fun _ => v) (fun y => (a y).im) x, rateAlong (fun _ => v) (fun y => (b y).im) x,
      turnRate (fun _ => v) F x)

/-- Coordinates next to a point of the level curves. -/
def levelMap (a b F : N → ℂ) (c : ℂ) (y : N) : ℝ × ℝ × ℝ :=
  ((a y).im, (b y).im, (conj c * F y).im)

/-- The differential of a pair of maps to vector spaces. -/
theorem hasMFDerivAt_pair {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : N → V} {g : N → W} {x : N}
    {f' : EuclideanSpace ℝ (Fin 3) →L[ℝ] V} {g' : EuclideanSpace ℝ (Fin 3) →L[ℝ] W}
    (hf : HasMFDerivAt (𝓡 3) 𝓘(ℝ, V) f x f') (hg : HasMFDerivAt (𝓡 3) 𝓘(ℝ, W) g x g') :
    HasMFDerivAt (𝓡 3) 𝓘(ℝ, V × W) (fun y => (f y, g y)) x (f'.prod g') :=
  ⟨hf.1.prodMk hg.1, hf.2.prodMk hg.2⟩

/-- The differential of the coordinates. -/
theorem mfderiv_levelMap {x : N} (ha : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) a x)
    (hb : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) b x) (hF : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) F x) (c : ℂ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (levelMap a b F c) x v =
      (rateAlong (fun _ => v) (fun y => (a y).im) x, rateAlong (fun _ => v) (fun y => (b y).im) x,
        (conj c * complexRate (fun _ => v) F x).im) := by
  rw [(rateAlong_re_im ha).2, (rateAlong_re_im hb).2]
  exact DFunLike.congr_fun (hasMFDerivAt_pair
    (imCLM.hasFDerivAt.hasMFDerivAt.comp x ha.hasMFDerivAt)
    (hasMFDerivAt_pair (imCLM.hasFDerivAt.hasMFDerivAt.comp x hb.hasMFDerivAt)
      (imCLM.hasFDerivAt.hasMFDerivAt.comp x
        ((ContinuousLinearMap.mul ℝ ℂ (conj c)).hasFDerivAt.hasMFDerivAt.comp x
          hF.hasMFDerivAt)))).mfderiv v

/-- The coordinates are smooth. -/
theorem contMDiff_levelMap (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ a) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ b)
    (hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ F) (c : ℂ) :
    ContMDiff (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ (levelMap a b F c) :=
  (imCLM.contDiff.contMDiff.comp ha).prodMk_space ((imCLM.contDiff.contMDiff.comp hb).prodMk_space
    ((imCLM.contDiff.comp (contDiff_const.mul contDiff_id :
      ContDiff ℝ ∞ fun w => conj c * w)).contMDiff.comp hF))

namespace TurnsAlongLevel

variable (h : TurnsAlongLevel a b F)
include h

/-- The coordinates have bijective differential at the point. -/
theorem bijective_mfderiv {x : N} (hax : a x = -1) (hbx : b x = -1) :
    Bijective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (levelMap a b F (F x)) x) := by
  have hF := (h.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x)
  let A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ × ℝ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (levelMap a b F (F x)) x
  have h1 : Surjective A := fun w => by
    obtain ⟨v, hv⟩ := h.surjective x hax hbx w
    refine ⟨v, (mfderiv_levelMap (h.contMDiff_left.mdifferentiableAt (by simp))
      (h.contMDiff_right.mdifferentiableAt (by simp)) hF _ v).trans (Eq.trans ?_ hv)⟩
    simp only [turnRate_eq_im hF]
    rfl
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp)).2 h1, h1⟩

variable [IsManifold (𝓡 3) ∞ N]

/-- **Level curves cover the circle.**  The curves where `a` and `b` are `-1` are carried to the
circle by a local homeomorphism. -/
theorem isLocalHomeomorph {f : {x // a x = -1 ∧ b x = -1} → Circle}
    (hf : ∀ z, (f z : ℂ) = F z) : IsLocalHomeomorph f := by
  have hca := h.contMDiff_left.continuous
  have hcb := h.contMDiff_right.continuous
  have hcF := h.contMDiff.continuous
  -- coordinates next to a point of the curves
  have key : ∀ z : {x // a x = -1 ∧ b x = -1}, ∃ φ : OpenPartialHomeomorph N (ℝ × ℝ × ℝ),
      z.1 ∈ φ.source ∧ ∀ y ∈ φ.source, (a y).re < 0 ∧ (b y).re < 0 ∧ 0 < (conj (F z) * F y).re ∧
        φ y = levelMap a b F (F z) y := fun ⟨x, hax, hbx⟩ => by
    obtain ⟨Φ, hx, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y =>
        contMDiff_levelMap h.contMDiff_left h.contMDiff_right h.contMDiff (F x) y)
      (h.bijective_mfderiv hax hbx)
    have hO : IsOpen {y | (a y).re < 0 ∧ (b y).re < 0 ∧ 0 < (conj (F x) * F y).re} :=
      (isOpen_lt (continuous_re.comp hca) continuous_const).inter
        ((isOpen_lt (continuous_re.comp hcb) continuous_const).inter
          (isOpen_lt continuous_const (continuous_re.comp (continuous_const.mul hcF))))
    have h1 : (conj (F x) * F x).re = 1 := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, h.norm_eq_one]
      norm_num
    refine ⟨Φ.toOpenPartialHomeomorph.restrOpen _ hO, ⟨hx, ?_⟩, fun y hy => ?_⟩
    · exact ⟨by simp [hax], by simp [hbx], h1.symm ▸ one_pos⟩
    · exact ⟨hy.2.1, hy.2.2.1, hy.2.2.2, (hΦ hy.1).symm⟩
  refine isLocalHomeomorph_of_isOpenMap ?_ ?_ fun z => ?_
  · exact continuous_induced_rng.2 ((hcF.comp continuous_subtype_val).congr fun z => (hf z).symm)
  · refine isOpenMap_iff_nhds_le.2 fun z S hS => ?_
    obtain ⟨φ, hz, hφ⟩ := key z
    obtain ⟨W, hW, hWS⟩ := (mem_nhds_subtype _ _ _).1 (mem_map.1 hS)
    -- the point of the curve over a number next to `F z`
    let q : Circle → ℝ × ℝ × ℝ := fun ζ => (0, 0, (conj (F z) * ζ).im)
    have hq : Continuous q := continuous_const.prodMk (continuous_const.prodMk
      (continuous_im.comp (continuous_const.mul continuous_subtype_val)))
    have h0 : q (f z) = φ z := by
      rw [(hφ _ hz).2.2.2, levelMap, z.2.1, z.2.2]
      simp [q, hf]
    have h1 := φ.map_source hz
    have h2 : Tendsto (fun ζ => φ.symm (q ζ)) (𝓝 (f z)) (𝓝 z) := by
      have h3 := φ.continuousAt_symm h1
      rw [← h0] at h3
      have h4 := h3.tendsto.comp hq.continuousAt
      rwa [h0, φ.left_inv hz] at h4
    have hre : Continuous fun ζ : Circle => (conj (F z) * ζ).re :=
      continuous_re.comp (continuous_const.mul continuous_subtype_val)
    have h3 : 0 < (conj (F z) * f z).re := hf z ▸ (hφ _ hz).2.2.1
    filter_upwards [h2 hW, hre.continuousAt.eventually_const_lt h3,
      hq.continuousAt.preimage_mem_nhds (φ.open_target.mem_nhds (h0 ▸ h1))] with ζ h4 h5 h6
    obtain ⟨h7, h8, h9, h10⟩ := hφ _ (φ.map_target h6)
    rw [φ.right_inv h6] at h10
    have h11 : F (φ.symm (q ζ)) = ζ := by
      have h12 := eq_of_im_eq (z := conj (F z) * F (φ.symm (q ζ))) (w := conj (F z) * ζ)
        (by rw [norm_mul, norm_conj, h.norm_eq_one, h.norm_eq_one, one_mul])
        (by rw [norm_mul, norm_conj, h.norm_eq_one, Circle.norm_coe, one_mul]) h9 h5
        (congrArg (fun p => p.2.2) h10).symm
      exact mul_left_cancel₀ ((map_ne_zero _).2 (norm_pos_iff.1 (h.norm_eq_one z ▸ one_pos))) h12
    have h12 : f ⟨φ.symm (q ζ),
        eq_neg_one_of_im_eq_zero (h.norm_left _) h7 (congrArg Prod.fst h10).symm,
        eq_neg_one_of_im_eq_zero (h.norm_right _) h8 (congrArg (fun p => p.2.1) h10).symm⟩ = ζ :=
      Circle.ext ((hf _).trans h11)
    rw [← h12]
    exact hWS h4
  · obtain ⟨φ, hz, hφ⟩ := key z
    refine ⟨Subtype.val ⁻¹' φ.source, (φ.open_source.preimage continuous_subtype_val).mem_nhds hz,
      fun y hy y' hy' he => Subtype.ext (φ.injOn hy hy' ?_)⟩
    have h2 : F y = F y' := by rw [← hf, he, hf]
    rw [(hφ _ hy).2.2.2, (hφ _ hy').2.2.2, levelMap, levelMap, y.2.1, y.2.2, y'.2.1, y'.2.2, h2]

/-- **A field along the level curves** that turns `F`. -/
theorem exists_field [T2Space N] [CompactSpace N] : ∃ Z : N → EuclideanSpace ℝ (Fin 3),
    ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun y => (⟨y, Z y⟩ : TangentBundle (𝓡 3) N)) ∧
    ∀ x, a x = -1 → b x = -1 → rateAlong Z (fun y => (a y).im) x = 0 ∧
      rateAlong Z (fun y => (b y).im) x = 0 ∧ 0 < turnRate Z F x := by
  have hM : ∀ {f : N → ℂ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f → ∀ x, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) f x :=
    fun hf x => hf.mdifferentiableAt (by simp)
  refine exists_field_of_local (C := fun x v => a x = -1 → b x = -1 →
    rateAlong (fun _ => v) (fun y => (a y).im) x = 0 ∧
      rateAlong (fun _ => v) (fun y => (b y).im) x = 0 ∧ 0 < turnRate (fun _ => v) F x)
    (fun y => convex_imp _ (convex_imp _ ((convex_rateAlong_eq _ y 0).inter
      ((convex_rateAlong_eq _ y 0).inter (convex_turnRate_pos F y))))) fun x => ?_
  by_cases hx : a x = -1 ∧ b x = -1
  · have h0 : 0 < (conj (F x) * F x).re := by
      rw [mul_comm, mul_conj, normSq_eq_norm_sq, h.norm_eq_one]
      norm_num
    have hre : Continuous fun y => (conj (F x) * F y).re :=
      continuous_re.comp (continuous_const.mul h.contMDiff.continuous)
    have hl := (contMDiff_levelMap h.contMDiff_left h.contMDiff_right h.contMDiff (F x) x).of_le
      (m := 1) (by simp)
    obtain ⟨B, hB, hBc, hBs⟩ := exists_mem_nhds_isClosed_subset
      ((Manifold.eventually_bijective_mfderiv hl (h.bijective_mfderiv hx.1 hx.2)).and
        (hre.continuousAt.eventually_const_lt h0))
    let f : Fin 3 → N → ℝ :=
      ![fun y => (a y).im, fun y => (b y).im, fun y => (conj (F x) * F y).im]
    have hf : ∀ i, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (f i) := fun i => by
      fin_cases i
      · exact imCLM.contDiff.contMDiff.comp h.contMDiff_left
      · exact imCLM.contDiff.contMDiff.comp h.contMDiff_right
      · exact (imCLM.contDiff.comp (contDiff_const.mul contDiff_id :
          ContDiff ℝ ∞ fun w => conj (F x) * w)).contMDiff.comp h.contMDiff
    have hr : ∀ y (v : EuclideanSpace ℝ (Fin 3)), rateAlong (fun _ => v) (f 2) y =
        (conj (F x) * complexRate (fun _ => v) F y).im := fun y v =>
      DFunLike.congr_fun (imCLM.hasFDerivAt.hasMFDerivAt.comp y
        ((ContinuousLinearMap.mul ℝ ℂ (conj (F x))).hasFDerivAt.hasMFDerivAt.comp y
          (hM h.contMDiff y).hasMFDerivAt)).mfderiv v
    obtain ⟨Z, hZ, h1⟩ := exists_field_of_rates (c := ![fun _ => 0, fun _ => 0, fun _ => 1])
      (A := fun _ => B) hf (fun i => by fin_cases i <;> exact contMDiff_const) (fun _ => hBc)
      fun y w => by
        by_cases hy : y ∈ B
        · obtain ⟨v, hv⟩ := (hBs hy).1.2 (w 0, w 1, w 2)
          have hv := (mfderiv_levelMap (hM h.contMDiff_left y) (hM h.contMDiff_right y)
            (hM h.contMDiff y) (F x) v).symm.trans hv
          refine ⟨v, fun i _ => ?_⟩
          fin_cases i
          · exact congrArg Prod.fst hv
          · exact congrArg (fun p => p.2.1) hv
          · exact (hr y v).trans (congrArg (fun p => p.2.2) hv)
        · exact ⟨0, fun _ h => absurd h hy⟩
    refine ⟨B, hB, Z, hZ.contMDiffOn, fun y hy _ _ => ⟨h1 0 y hy, h1 1 y hy, ?_⟩⟩
    have h2 : (conj (F x) * complexRate (fun _ => Z y) F y).im = 1 :=
      (hr y (Z y)).symm.trans (h1 2 y hy)
    rw [complexRate_eq (hM h.contMDiff y) (Eventually.of_forall h.norm_eq_one),
      show conj (F x) * (turnRate (fun _ => Z y) F y * I * F y) =
        turnRate (fun _ => Z y) F y * (conj (F x) * F y * I) by ring, im_ofReal_mul, mul_I_im] at h2
    exact (pos_iff_pos_of_mul_pos (h2 ▸ one_pos)).2 (hBs hy).2
  · have hc : IsClosed {x | a x = -1 ∧ b x = -1} :=
      (isClosed_eq h.contMDiff_left.continuous continuous_const).inter
        (isClosed_eq h.contMDiff_right.continuous continuous_const)
    refine ⟨{x | a x = -1 ∧ b x = -1}ᶜ, hc.isOpen_compl.mem_nhds hx, fun _ => 0,
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3))).contMDiffOn,
      fun y hy hya hyb => absurd ⟨hya, hyb⟩ hy⟩

/-- **Large powers turn.** A map that next to the level curves is a large power of `F` times a fixed
map turns along them. -/
theorem exists_mul_pow [T2Space N] [CompactSpace N]
    (hw : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ w) (hw1 : ∀ x, ‖w x‖ = 1) :
    ∃ K : ℕ, ∀ n ≥ K, ∀ G : N → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ G → (∀ x, ‖G x‖ = 1) →
      (∀ x, a x = -1 → b x = -1 → G =ᶠ[𝓝 x] fun y => w y * F y ^ n) → TurnsAlongLevel a b G := by
  obtain ⟨Z, hZ, hr⟩ := h.exists_field
  have hc : IsCompact {x | a x = -1 ∧ b x = -1} := (isClosed_eq h.contMDiff_left.continuous
    continuous_const |>.inter (isClosed_eq h.contMDiff_right.continuous continuous_const)).isCompact
  obtain ⟨L, -, hL⟩ := exists_pos_add_mul hc (continuous_turnRate hw hZ).continuousOn
    (continuous_turnRate h.contMDiff hZ).continuousOn (fun x hx => (hr x hx.1 hx.2).2.2.le)
    fun x hx h0 => absurd h0 (hr x hx.1 hx.2).2.2.ne'
  refine ⟨⌈L⌉₊, fun n hn G hG hG1 hGw => ⟨h.contMDiff_left, h.contMDiff_right, hG, h.norm_left,
    h.norm_right, hG1, fun x ha hb => ?_⟩⟩
  have hF := (h.contMDiff.mdifferentiableAt (by simp) : MDifferentiableAt _ _ _ x)
  have h1 : 0 < turnRate Z G x := by
    have h2 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℂ) (fun y => F y ^ n) x := hF.pow n
    rw [turnRate_congr (hGw x ha hb), turnRate_mul (hw.mdifferentiableAt (by simp)) h2 (hw1 x)
      (by rw [norm_pow, h.norm_eq_one, one_pow]), turnRate_pow hF (h.norm_eq_one x)]
    have h3 : L ≤ n := (Nat.le_ceil L).trans (by exact_mod_cast hn)
    have h4 := hL x ⟨ha, hb⟩
    have h5 := mul_le_mul_of_nonneg_right h3 (hr x ha hb).2.2.le
    linarith
  rintro ⟨α, β, γ⟩
  obtain ⟨v, hv⟩ := h.surjective x ha hb (α, β, 0)
  refine ⟨v + ((γ - turnRate (fun _ => v) G x) / turnRate Z G x) • Z x, ?_⟩
  have h2 : ∀ u : N → ℝ, rateAlong (fun _ => v + ((γ - turnRate (fun _ => v) G x) /
      turnRate Z G x) • Z x) u x = rateAlong (fun _ => v) u x +
        (γ - turnRate (fun _ => v) G x) / turnRate Z G x * rateAlong Z u x := fun u =>
    rateAlong_add_smul_right (fun _ => v) Z (fun _ => _) u x
  have h3 : turnRate (fun _ => v + ((γ - turnRate (fun _ => v) G x) / turnRate Z G x) • Z x) G x =
      turnRate (fun _ => v) G x +
        (γ - turnRate (fun _ => v) G x) / turnRate Z G x * turnRate Z G x :=
    turnRate_add_smul (fun _ => v) Z (fun _ => _) G x
  have h4 : rateAlong (fun _ => v) (fun y => (a y).im) x = α := congrArg Prod.fst hv
  have h5 : rateAlong (fun _ => v) (fun y => (b y).im) x = β := congrArg (fun p => p.2.1) hv
  simp only [h2, h3, h4, h5, (hr x ha hb).1, (hr x ha hb).2.1, mul_zero, add_zero,
    div_mul_cancel₀ _ h1.ne', add_sub_cancel]

end TurnsAlongLevel

end FurtherProofs.PropertyP
