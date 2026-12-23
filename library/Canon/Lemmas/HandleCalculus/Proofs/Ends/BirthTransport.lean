/-
An inserted birth carried along a path of functions on a four-manifold with standard ends.
-/
import Canon.Lemmas.HandleCalculus.Proofs.Ends.Stability
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Move
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.SliceCharts

/-!
# Carrying an inserted birth along a path

A birth may be contracted in its own chart.  When a family of tame Morse functions and a curve of
regular points in a chart are given, the family has coordinates about the points of the curve in
which each member is the regular model and which begin with the chart of a birth inserted at the
beginning; a small birth inserted in them is a tame path of Morse functions.

## Main definitions

* `HandleCalculus.BirthModel.flatChart`: the chart of one slice of fibred coordinates.

## Main results

* `HandleCalculus.Ends.AreMorseHomotopic.trans`: two paths joined;
* `HandleCalculus.IsBirth.areMorseHomotopic_contraction`: the contracted birth;
* `HandleCalculus.IsBirth.exists_transport`: the birth carried along the family and the curve.
-/

noncomputable section

open Set Filter Function Metric Real Canon
open HandleCalculus.BirthModel
open scoped Manifold ContDiff Topology

namespace HandleCalculus

namespace Ends.AreMorseHomotopic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M] {E : Ends n M} {f g h : M → ℝ}

/-- A tame Morse function is joined to itself. -/
theorem refl (hf : E.IsMorse f) : E.AreMorseHomotopic f f :=
  ⟨fun _ => f, .const hf.isMorse.1 hf.isTame, fun _ _ => hf.isMorse, rfl, rfl⟩

/-- Tame paths of Morse functions with a common end join. -/
theorem trans (hfg : E.AreMorseHomotopic f g) (hgh : E.AreMorseHomotopic g h) :
    E.AreMorseHomotopic f h := by
  obtain ⟨F, hF, hFm, hF0, hF1⟩ := hfg
  obtain ⟨G, hG, hGm, hG0, hG1⟩ := hgh
  have hF' := hF.comp ((smoothTransition.contDiff (n := ⊤)).comp (contDiff_const.mul contDiff_id) :
    ContDiff ℝ ∞ fun t : ℝ => smoothTransition (3 * t))
  have hG' := hG.comp ((smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.mul contDiff_id).sub contDiff_const) :
    ContDiff ℝ ∞ fun t : ℝ => smoothTransition (3 * t - 2))
  set H : ℝ → M → ℝ := fun t =>
    if t < 1 / 2 then F (smoothTransition (3 * t)) else G (smoothTransition (3 * t - 2))
  have hlt : ∀ t < 2 / 3, H t = F (smoothTransition (3 * t)) := fun t ht => by
    simp only [H]
    split_ifs with h2
    · rfl
    · rw [smoothTransition.one_of_one_le (x := 3 * t) (by linarith),
        smoothTransition.zero_of_nonpos (x := 3 * t - 2) (by linarith), hG0, hF1]
  have hgt : ∀ t, 1 / 3 < t → H t = G (smoothTransition (3 * t - 2)) := fun t ht => by
    simp only [H]
    split_ifs with h2
    · rw [smoothTransition.one_of_one_le (x := 3 * t) (by linarith),
        smoothTransition.zero_of_nonpos (x := 3 * t - 2) (by linarith), hG0, hF1]
    · rfl
  refine ⟨H, ⟨fun q => ?_, fun t => ?_, fun t => ?_⟩, fun t _ => ?_, ?_, ?_⟩
  · rcases lt_or_ge q.1 (1 / 2) with hq | hq
    · refine (hF'.contMDiff q).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (eventually_lt_nhds
        (show q.1 < 2 / 3 by linarith))] with w hw
      exact congrFun (hlt w.1 hw) w.2
    · refine (hG'.contMDiff q).congr_of_eventuallyEq ?_
      filter_upwards [continuousAt_fst.eventually (eventually_gt_nhds
        (show (1 / 3 : ℝ) < q.1 by linarith))] with w hw
      exact congrFun (hgt w.1 hw) w.2
  · simp only [H]
    split_ifs
    exacts [hF'.isTame t, hG'.isTame t]
  · rcases lt_or_ge t (1 / 2) with ht | ht
    · filter_upwards [hF'.eventually_pos t, tendsto_fst.eventually (eventually_lt_nhds
        (show t < 2 / 3 by linarith))] with q hq hq'
      rwa [hlt q.1 hq']
    · filter_upwards [hG'.eventually_pos t, tendsto_fst.eventually (eventually_gt_nhds
        (show (1 / 3 : ℝ) < t by linarith))] with q hq hq'
      rwa [hgt q.1 hq']
  · simp only [H]
    split_ifs
    exacts [hFm _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩,
      hGm _ ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩]
  · simp [H, hF0]
  · rw [show H 1 = G (smoothTransition (3 * 1 - 2)) from hgt 1 (by norm_num)]
    norm_num [hG1]

end Ends.AreMorseHomotopic

namespace BirthModel

/-- The origin of the box. -/
theorem zero_mem_shrinkBox {n : ℕ} : (0 : Space n) ∈ shrinkBox := by
  simp [shrinkBox, transSq]

/-- A function which is the regular model plus the change is the rescaled birth. -/
theorem flat_add_bump {n : ℕ} (s : Fin n → ℝ) (a c : ℝ) {k : ℝ} (hk : k ≠ 0) (y : Space n) :
    a * flat s y + c + bump s a 0 k y = a * k * height s 0 (dilate s 0 k y) + c := by
  rw [bump, flat_dilate]
  simp only [PiLp.zero_apply, mul_zero, sub_zero]
  field_simp
  ring

/-- The change vanishes after the contraction of a point outside the ball of radius `46`. -/
theorem exists_eq_contract_of_bump_ne_zero {n : ℕ} {s : Fin n → ℝ} {a k : ℝ} {y : Space n}
    (hs : ∀ i, s i ^ 2 = 1) (hk : 0 < k) (hk1 : k ≤ 1) (hb : bump s a 0 k y ≠ 0) :
    ‖dilate s 0 k y‖ ≤ 46 ∧ flatCoord s y = k • flatCoord s (dilate s 0 k y) := by
  refine ⟨(flatCoord_mem_of_bump_ne_zero hs zero_mem_shrinkBox hk hk1 hb).1, ?_⟩
  simp [dilate, smul_smul, hk.ne']

/-- The dilations of a chart stay in the atlas. -/
theorem transHomeomorph_dilation_mem_maximalAtlas {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M] [IsManifold (𝓡 (n + 1)) ∞ M]
    {e : OpenPartialHomeomorph M (Space n)} (he : e ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M)
    (s : Fin n → ℝ) (q : Space n) {k : ℝ} (hk : k ≠ 0) :
    e.transHomeomorph (dilation s q hk) ∈ IsManifold.maximalAtlas (𝓡 (n + 1)) ∞ M :=
  transHomeomorph_mem_maximalAtlas_of_contDiff he _
    ((contDiff_flatCoord_symm s).comp (((contDiff_flatCoord s).sub contDiff_const).const_smul k⁻¹))
    ((contDiff_flatCoord_symm s).comp (((contDiff_flatCoord s).const_smul k).add contDiff_const))

end BirthModel

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {E : Ends 4 M}
  {G G' : M → ℝ} {j : ℕ} {a c : ℝ} {ψ : OpenPartialHomeomorph M (Space 3)}

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The origin is in the target of the chart of a birth. -/
theorem IsBirth.zero_mem_target (h : IsBirth G G' j a c ψ) : (0 : Space 3) ∈ ψ.target :=
  h.closedBall_subset (mem_closedBall_self (by norm_num))

omit [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The constant of a birth is the old value at the centre. -/
theorem IsBirth.apply_center (h : IsBirth G G' j a c ψ) : G (ψ.symm 0) = c := by
  rw [h.eq_flat _ (ψ.map_target h.zero_mem_target), ψ.right_inv h.zero_mem_target]
  simp [flat, transForm]

/-- **An inserted birth contracts in its chart** along tame Morse functions. -/
theorem IsBirth.areMorseHomotopic_contraction (h : IsBirth G G' j a c ψ) (hG : E.IsMorse G)
    {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1) : E.AreMorseHomotopic G' fun x =>
      G x + ψ.source.indicator (fun x => bump (morseSign j) a 0 k (ψ x)) x := by
  set κ : ℝ → ℝ := fun t => 1 - smoothTransition t * (1 - k)
  have hκ0 : ∀ t, 0 < κ t := fun t => by
    simp only [κ]
    nlinarith [smoothTransition.nonneg t, smoothTransition.le_one t]
  have hκ1 : ∀ t, κ t ≤ 1 := fun t => by
    simp only [κ]
    nlinarith [smoothTransition.nonneg t]
  obtain ⟨hF, hout⟩ :=
    contMDiff_shrinkFamily (n := 3) (morseSign_sq j) h.mem_atlas h.closedBall_subset
    hG.isMorse.1 zero_mem_shrinkBox
    (show ContDiff ℝ ∞ κ from contDiff_const.sub (smoothTransition.contDiff.mul contDiff_const))
    hκ0 hκ1 (a := a)
  set H : ℝ → M → ℝ := fun t x =>
    G x + ψ.source.indicator (fun x => bump (morseSign j) a 0 (κ t) (ψ x)) x
  have heq : ∀ t, ∀ x ∈ ψ.source,
      H t x = a * κ t * height (morseSign j) 0 (dilate (morseSign j) 0 (κ t) (ψ x)) + c :=
    fun t x hx => by
      simp only [H, indicator_of_mem hx, h.eq_flat x hx, flat_add_bump _ _ _ (hκ0 t).ne']
  have hK : IsCompact (ψ.symm '' closedBall 0 128) :=
    (isCompact_closedBall _ _).image_of_continuousOn (ψ.continuousOn_symm.mono h.closedBall_subset)
  have hm : ∀ t, IsMorseFunction (𝓡 4) (H t) := fun t => by
    have hat := transHomeomorph_dilation_mem_maximalAtlas h.mem_atlas (morseSign j) (0 : Space 3)
      (hκ0 t).ne'
    have hs : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (H t) := hF.comp (contMDiff_const.prodMk contMDiff_id)
    have ho : ∀ x ∉ ψ.source, H t =ᶠ[𝓝 x] G := fun x hx =>
      (hout t x hx).mono fun x' hx' => by simp [H, hx']
    exact isMorseFunction_of_height (n := 3) (c := c) (morseSign_sq j)
      (mul_pos h.scale_pos (hκ0 t)).ne' hat hs hG.isMorse (heq t) ho
  refine ⟨H, (Ends.IsTameFamily.const hG.isMorse.1 hG.isTame).congr hF hK fun t x hx => ?_,
    fun t _ => hm t, funext fun x => ?_, funext fun x => by simp [H, κ, smoothTransition.one]⟩
  · simp only [H, add_eq_left, indicator_apply_eq_zero]
    intro hxs
    by_contra hb
    exact hx ⟨ψ x, mem_closedBall_zero_iff.2 (norm_le_of_flatCoord_mem_shrinkBox (morseSign_sq j)
      (flatCoord_mem_of_bump_ne_zero (morseSign_sq j) zero_mem_shrinkBox (hκ0 t) (hκ1 t) hb).2),
      ψ.left_inv hxs⟩
  · by_cases hx : x ∈ ψ.source
    · rw [heq 0 x hx, h.eq_height x hx]
      simp [κ, smoothTransition.zero, dilate_one]
    · simp [H, hx, h.eq_outside x hx]

/-- **Coordinates along a curve of regular points**: given coordinates about the first point with
first coordinate the first function normalised, a family of functions has, near the curve,
coordinates of that kind which begin with the given ones. -/
theorem BirthModel.exists_fibred_coords {T : Set (Space 3)} (hT : IsOpen T) {g : ℝ × Space 3 → ℝ}
    (hgs : ContDiffOn ℝ ∞ g (univ ×ˢ T)) {a c : ℝ} (ha : a ≠ 0)
    {d : OpenPartialHomeomorph (Space 3) (Space 3)} (hds : ContDiffOn ℝ ∞ d d.source)
    (hds' : ContDiffOn ℝ ∞ d.symm d.target) {z : ℝ → Space 3} (hz : ContDiff ℝ ∞ z)
    (hz0d : z 0 ∈ d.source) (hdz : d (z 0) = 0)
    (hd0 : ∀ y ∈ d.source, d y 0 = (g (0, y) - c) / a) (hzt : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ T)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun y => g (s, y)) (z s) ≠ 0) :
    ∃ Θ : OpenPartialHomeomorph (ℝ × Space 3) (ℝ × Space 3), (∀ q, (Θ q).1 = q.1) ∧
      ContDiffOn ℝ ∞ Θ Θ.source ∧ ContDiffOn ℝ ∞ Θ.symm Θ.target ∧ Θ.source ⊆ univ ×ˢ T ∧
      (∀ s ∈ Icc (0 : ℝ) 1, (s, z s) ∈ Θ.source ∧ Θ (s, z s) = (s, 0)) ∧
      (∀ q, (Θ q).2 0 = (g q - g (q.1, z q.1)) / a) ∧
      ∀ y, (0, y) ∈ Θ.source → y ∈ d.source ∧ (Θ (0, y)).2 = d y := by
  set A₀ := fderiv ℝ d (z 0)
  have hdd : HasFDerivAt d A₀ (z 0) :=
    ((hds.contDiffAt (d.open_source.mem_nhds hz0d)).differentiableAt (by simp)).hasFDerivAt
  have hA₀inj : Injective A₀ := by
    have hinv := ((hds'.contDiffAt (d.open_target.mem_nhds (d.map_source hz0d))).differentiableAt
      (by simp)).hasFDerivAt.comp (z 0) hdd
    have hid : d.symm ∘ d =ᶠ[𝓝 (z 0)] id :=
      eventually_of_mem (d.open_source.mem_nhds hz0d) fun y hy => d.left_inv hy
    have hu := (hinv.congr_of_eventuallyEq hid.symm).unique (hasFDerivAt_id (z 0))
    intro v w hvw
    have hv := DFunLike.congr_fun hu v
    have hw := DFunLike.congr_fun hu w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at hv hw
    rw [← hv, ← hw, hvw]
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  -- the covectors and their frames
  set ℓ : ℝ → Space 3 →L[ℝ] ℝ := fun s => a⁻¹ • fderiv ℝ (fun y => g (s, y)) (z s)
  set u : ℝ → Space 3 := fun s => WithLp.toLp 2 fun l => ℓ s (EuclideanSpace.single l 1)
  have hA₀0 : ∀ v, A₀ v 0 = ℓ 0 v := fun v => by
    have h1 := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (d (z 0)) (0 : Fin 4)).comp (z 0) hdd
    have h2 : HasFDerivAt (fun y => (g (0, y) - c) / a) (ℓ 0) (z 0) := by
      have := ((((hgs.contDiffAt ((isOpen_univ.prod hT).mem_nhds
        (x := ((0 : ℝ), z 0)) ⟨trivial, hzt 0 h01⟩)).comp (z 0)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt.sub_const
            c).const_smul a⁻¹
      exact this.congr_of_eventuallyEq (.of_forall fun y => by
        simp [smul_eq_mul, div_eq_inv_mul])
    exact DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq
      (eventually_of_mem (d.open_source.mem_nhds hz0d) hd0))) v
  have hune : ∀ s ∈ Icc (0 : ℝ) 1, u s ≠ 0 := fun s hs hu0 => hreg s hs <| by
    ext v
    have h1 := frame_apply_zero (ℓ s) v
    rw [show (WithLp.toLp 2 fun l => ℓ s (EuclideanSpace.single l 1)) = u s from rfl, hu0] at h1
    have h2 : ℓ s v = 0 := by rw [← h1]; simp [frame]
    simpa [ℓ, ha] using h2
  let T₀ : Space 3 ≃ₗ[ℝ] Space 3 :=
    LinearEquiv.ofInjectiveEndo (frameLinear (u 0)) (frame_injective (hune 0 h01))
  let A : ℝ → Space 3 →L[ℝ] Space 3 := fun s =>
    ((A₀ : Space 3 →ₗ[ℝ] Space 3) ∘ₗ T₀.symm.toLinearMap ∘ₗ
      frameLinear (u s)).toContinuousLinearMap
  have hAapp : ∀ s v, A s v = A₀ (T₀.symm (frame (u s) v)) := fun s v => rfl
  have hA0 : ∀ v, A 0 v = A₀ v := fun v => congrArg A₀ (T₀.symm_apply_apply v)
  have hAinj : ∀ s ∈ Icc (0 : ℝ) 1, Injective (A s) := fun s hs =>
    hA₀inj.comp (T₀.symm.injective.comp (frame_injective (hune s hs)))
  have hAfirst : ∀ s v, A s v 0 = ℓ s v := fun s v => by
    rw [hAapp, hA₀0, ← frame_apply_zero (ℓ 0)]
    show (T₀ (T₀.symm (frame (u s) v))) 0 = _
    rw [T₀.apply_symm_apply]
    exact frame_apply_zero (ℓ s) v
  -- the coordinates of the members
  set η : ℝ × Space 3 → Space 3 := fun q => WithLp.toLp 2 (Fin.cons
    ((g q - g (q.1, z q.1)) / a) fun i => d (q.2 - z q.1 + z 0) i.succ +
      (A q.1 (q.2 - z q.1) i.succ - A₀ (q.2 - z q.1) i.succ)) with hηdef
  set O : Set (ℝ × Space 3) :=
    {q | q.2 ∈ T ∧ q.2 - z q.1 + z 0 ∈ d.source ∧ z q.1 ∈ T}
  have hzc := hz.continuous
  have hO : IsOpen O := (hT.preimage continuous_snd).inter
    ((d.open_source.preimage ((continuous_snd.sub (hzc.comp continuous_fst)).add
      continuous_const)).inter (hT.preimage (hzc.comp continuous_fst)))
  have hη : ContDiffOn ℝ ∞ η O := by
    intro q hq
    refine ContDiffAt.contDiffWithinAt ?_
    have hgq : ∀ w : ℝ × Space 3, w.2 ∈ T → ContDiffAt ℝ ∞ g w := fun w hw =>
      hgs.contDiffAt ((isOpen_univ.prod hT).mem_nhds ⟨trivial, hw⟩)
    have hu : ContDiffAt ℝ ∞ u q.1 := contDiffAt_piLp' 2 fun l => by
      refine ((ContDiffAt.fderiv (f := fun s y => g (s, y)) (n := ∞)
        (hgq (q.1, z q.1) hq.2.2) hz.contDiffAt (le_refl _)).clm_apply
          (contDiffAt_const (c := EuclideanSpace.single l (1 : ℝ)))).const_smul a⁻¹
    have hv : ContDiffAt ℝ ∞ (fun w : ℝ × Space 3 => w.2 - z w.1) q :=
      contDiffAt_snd.sub (hz.contDiffAt.comp q contDiffAt_fst)
    have hA : ContDiffAt ℝ ∞ (fun w : ℝ × Space 3 => A w.1 (w.2 - z w.1)) q :=
      ((A₀ : Space 3 →ₗ[ℝ] Space 3) ∘ₗ
        T₀.symm.toLinearMap).toContinuousLinearMap.contDiff.contDiffAt.comp q
          (contDiff_frame.contDiffAt.comp q ((hu.comp q contDiffAt_fst).prodMk hv))
    have hd' : ContDiffAt ℝ ∞ (fun w : ℝ × Space 3 => d (w.2 - z w.1 + z 0)) q :=
      (hds.contDiffAt (d.open_source.mem_nhds hq.2.1)).comp q (hv.add contDiffAt_const)
    refine contDiffAt_piLp' 2 fun i => Fin.cases ?_ (fun i => ?_) i
    · simp only [η, Fin.cons_zero]
      exact ((hgq q hq.1).sub ((hgq (q.1, z q.1) hq.2.2).comp q
        (contDiffAt_fst.prodMk (hz.contDiffAt.comp q contDiffAt_fst)))).div_const a
    · simp only [η, Fin.cons_succ]
      exact ((contDiffAt_piLp 2).1 hd' i.succ).add (((contDiffAt_piLp 2).1 hA i.succ).sub
        ((contDiffAt_piLp 2).1 (A₀.contDiff.contDiffAt.comp q hv) i.succ))
  have hη0 : ∀ s, η (s, z s) = 0 := fun s => by
    ext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [η, hdz]
  have hηd : ∀ s ∈ Icc (0 : ℝ) 1, ∃ B : Space 3 →L[ℝ] Space 3,
      HasFDerivAt (fun y => η (s, y)) B (z s) ∧ Injective B := fun s hs => by
    refine ⟨A s, hasFDerivWithinAt_univ.1 ((hasFDerivWithinAt_piLp 2).2 fun i =>
      HasFDerivAt.hasFDerivWithinAt (Fin.cases ?_ (fun i => ?_) i)), hAinj s hs⟩
    · have h1 := ((((hgs.contDiffAt ((isOpen_univ.prod hT).mem_nhds
        (x := (s, z s)) ⟨trivial, hzt s hs⟩)).comp (z s)
          (contDiffAt_const.prodMk contDiffAt_id)).differentiableAt (by simp)).hasFDerivAt.sub_const
            (g (s, z s))).const_smul a⁻¹
      refine (h1.congr_of_eventuallyEq (.of_forall fun y => by
        simp [η, smul_eq_mul, div_eq_inv_mul])).congr_fderiv ?_
      ext v
      exact (hAfirst s v).symm
    · have hsub : HasFDerivAt (fun y : Space 3 => y - z s) (ContinuousLinearMap.id ℝ _) (z s) :=
        (hasFDerivAt_id (z s)).sub_const (z s)
      have hd1 : HasFDerivAt (fun y => d (y - z s + z 0)) A₀ (z s) := by
        have := HasFDerivAt.comp (g := d) (g' := A₀) (z s) (by simpa using hdd)
          (hsub.add_const (z 0))
        simpa [Function.comp_def] using this
      have hproj := fun y : Space 3 => PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 y i.succ
      have h2 := ((hproj _).comp (z s) hd1).add
        (((hproj _).comp (z s) ((A s).hasFDerivAt.comp (z s) hsub)).sub
          ((hproj _).comp (z s) (A₀.hasFDerivAt.comp (z s) hsub)))
      refine (h2.congr_of_eventuallyEq (.of_forall fun y => by simp [η])).congr_fderiv ?_
      ext v
      simp
  obtain ⟨Θ, hΘO, hΘapp, hΘmem, hΘs, hΘs'⟩ := exists_openPartialHomeomorph_fibred hO hη hzc
    (fun s hs => ⟨hzt s hs, by simpa using hz0d, hzt s hs⟩) hηd
  refine ⟨Θ, fun q => by rw [hΘapp], hΘs, hΘs', fun q hq => ⟨trivial, (hΘO hq).1⟩,
    fun s hs => ⟨hΘmem s hs, by rw [hΘapp, hη0]⟩, fun q => by rw [hΘapp]; simp [η],
    fun y hy => ?_⟩
  obtain ⟨-, hyd, -⟩ := hΘO hy
  simp only [sub_add_cancel] at hyd
  refine ⟨hyd, ?_⟩
  rw [hΘapp]
  ext i
  refine Fin.cases ?_ (fun i => ?_) i
  · have hc : g (0, z 0) = c := by
      have h := hd0 _ hz0d
      rw [hdz, PiLp.zero_apply, eq_comm, div_eq_zero_iff] at h
      linarith [h.resolve_right ha]
    simp only [η, Fin.cons_zero, hd0 _ hyd, hc]
  · simp only [η, Fin.cons_succ, sub_add_cancel, hA0, sub_self, add_zero]

omit [T2Space M] in
/-- The chart of the manifold in which the slice at `s` of fibred coordinates read in `e` gives
the straightened coordinates. -/
def BirthModel.flatChart (e : OpenPartialHomeomorph M (Space 3))
    (Θ : OpenPartialHomeomorph (ℝ × Space 3) (ℝ × Space 3)) (hΘ : ∀ q, (Θ q).1 = q.1)
    (σ : Fin 3 → ℝ) (s : ℝ) : OpenPartialHomeomorph M (Space 3) :=
  (e.trans (sliceChart Θ hΘ s)).transHomeomorph (flatCoord σ).symm

namespace BirthModel

variable {e : OpenPartialHomeomorph M (Space 3)}
  {Θ : OpenPartialHomeomorph (ℝ × Space 3) (ℝ × Space 3)} {hΘ : ∀ q, (Θ q).1 = q.1}
  {σ : Fin 3 → ℝ} {s : ℝ} {x : M}

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- The source of a chart of fibred coordinates. -/
theorem mem_flatChart_source :
    x ∈ (flatChart e Θ hΘ σ s).source ↔ x ∈ e.source ∧ (s, e x) ∈ Θ.source := Iff.rfl

omit [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] [T2Space M] in
/-- A chart of fibred coordinates in the straightened coordinates. -/
theorem flatCoord_flatChart : flatCoord σ (flatChart e Θ hΘ σ s x) = (Θ (s, e x)).2 :=
  (flatCoord σ).apply_symm_apply _

omit [T2Space M] in
/-- The charts of smooth fibred coordinates are in the atlas. -/
theorem flatChart_mem_maximalAtlas (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (h₁ : ContDiffOn ℝ ∞ Θ Θ.source) (h₂ : ContDiffOn ℝ ∞ Θ.symm Θ.target) :
    flatChart e Θ hΘ σ s ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M := by
  refine transHomeomorph_mem_maximalAtlas_of_contDiff ?_ _ (contDiff_flatCoord_symm σ)
    (contDiff_flatCoord σ)
  obtain ⟨g₁, g₂⟩ := contDiffOn_sliceChart hΘ h₁ h₂ s
  exact OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn _
    (g₁.contMDiffOn.comp ((contMDiffOn_of_mem_maximalAtlas he).mono inter_subset_left)
      fun x hx => hx.2)
    ((contMDiffOn_symm_of_mem_maximalAtlas he).comp (g₂.contMDiffOn.mono inter_subset_left)
      fun x hx => hx.2)

omit [IsManifold (𝓡 4) ∞ M] in
/-- **A small birth inserted along fibred coordinates** varies smoothly with the parameter, has
its support in one compact set and vanishes near the complement of each chart. -/
theorem contMDiffAt_bump_flatChart (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    (h₁ : ContDiffOn ℝ ∞ Θ Θ.source) (hsrc : Θ.source ⊆ univ ×ˢ e.target)
    (hσ : ∀ i, σ i ^ 2 = 1) (a : ℝ) {k : ℝ} (hk : 0 < k) (hk1 : k ≤ 1)
    (hsmall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : Space 3) 46,
      (s, k • flatCoord σ w) ∈ Θ.target) :
    let B : ℝ → M → ℝ := fun s =>
      (flatChart e Θ hΘ σ s).source.indicator fun x => bump σ a 0 k (flatChart e Θ hΘ σ s x)
    (∀ s ∈ Icc (0 : ℝ) 1, ∀ x, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry B) (s, x)) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ (flatChart e Θ hΘ σ s).source, ∀ᶠ y in 𝓝 x, B s y = 0) ∧
      ∃ K, IsCompact K ∧ ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ K, B s x = 0 := by
  intro B
  set S := flatCoord (n := 3) σ with hS
  set φ := flatChart e Θ hΘ σ
  set P : ℝ × Space 3 → M := fun q => e.symm (Θ.symm (q.1, k • S q.2)).2
  have hBne : ∀ s x, B s x ≠ 0 → x ∈ (φ s).source ∧ ∃ w : Space 3, ‖w‖ ≤ 46 ∧ P (s, w) = x := by
    intro s x hb
    obtain ⟨hxs, hb'⟩ := indicator_apply_ne_zero.1 hb
    obtain ⟨hw, hwe⟩ := exists_eq_contract_of_bump_ne_zero hσ hk hk1 hb'
    refine ⟨hxs, dilate σ 0 k (φ s x), hw, ?_⟩
    obtain ⟨hxe, hxΘ⟩ := mem_flatChart_source.1 hxs
    simp only [P]
    rw [← hS] at hwe
    rw [← hwe, hS, flatCoord_flatChart, show (s, (Θ (s, e x)).2) = Θ (s, e x) from
      Prod.ext (hΘ (s, e x)).symm rfl, Θ.left_inv hxΘ, e.left_inv hxe]
  have hPcont : ∀ J : Set ℝ, (∀ s ∈ J, ∀ w ∈ closedBall (0 : Space 3) 46,
      (s, k • S w) ∈ Θ.target) → ContinuousOn P (J ×ˢ closedBall 0 46) := fun J hJ =>
    e.continuousOn_symm.comp (continuous_snd.comp_continuousOn (Θ.continuousOn_symm.comp
      (by fun_prop) fun q hq => hJ q.1 hq.1 q.2 hq.2))
      fun q hq => (hsrc (Θ.map_target (hJ q.1 hq.1 q.2 hq.2))).2
  have hBzero : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ (φ s).source,
      ∀ᶠ q in 𝓝 (s, x), B q.1 q.2 = 0 := by
    intro s hs x hx
    have hU : ∀ᶠ s' in 𝓝 s, ∀ w ∈ closedBall (0 : Space 3) 46, (s', k • S w) ∈ Θ.target := by
      refine (isCompact_closedBall _ _).eventually_forall_of_forall_eventually
        (P := fun s' w => (s', k • S w) ∈ Θ.target) fun w hw => ?_
      have hc : Continuous fun q : ℝ × Space 3 => (q.1, k • S q.2) := by fun_prop
      exact (hc.tendsto (s, w)).eventually (Θ.open_target.mem_nhds (hsmall s hs w hw))
    obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hU
    have hK : IsCompact ((fun q => (q.1, P q)) '' closedBall s r ×ˢ closedBall (0 : Space 3) 46) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
        (continuousOn_fst.prodMk (hPcont _ fun _ hs' => hrU hs'))
    have hnot : (s, x) ∉
        (fun q => (q.1, P q)) '' closedBall s r ×ˢ closedBall (0 : Space 3) 46 := by
      rintro ⟨⟨s', w⟩, ⟨-, hw⟩, hsx⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hsx
      have hwT := hsmall s' hs w hw
      have hmem := Θ.map_target hwT
      refine hx (mem_flatChart_source.2 ⟨e.map_target (hsrc hmem).2, ?_⟩)
      simp only [P]
      rw [e.right_inv (hsrc hmem).2]
      have : (Θ.symm (s', k • S w)).1 = s' := by
        have h2 := hΘ (Θ.symm (s', k • S w))
        rw [Θ.right_inv hwT] at h2
        exact h2.symm
      convert hmem using 1
      exact Prod.ext this.symm rfl
    filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hnot,
      continuousAt_fst.eventually (closedBall_mem_nhds s hr)] with q hq hqs
    by_contra hb
    obtain ⟨-, w, hw, hwe⟩ := hBne q.1 q.2 hb
    exact hq ⟨(q.1, w), ⟨hqs, mem_closedBall_zero_iff.2 hw⟩, by simp [hwe]⟩
  have hBsmooth : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x,
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry B) (s, x) := by
    intro s hs x
    by_cases hx : x ∈ (φ s).source
    · obtain ⟨hxe, hxΘ⟩ := mem_flatChart_source.1 hx
      have hbump : ContDiff ℝ ∞ fun y : Space 3 => bump σ a 0 k (S.symm y) := by
        have h1 := contDiff_flatCoord σ
        have h2 := contDiff_flatCoord_symm σ
        have hd2 : ContDiff ℝ ∞ fun y : Space 3 => dilate σ 0 k (S.symm y) :=
          h2.comp (((h1.comp h2).sub contDiff_const).const_smul k⁻¹)
        exact contDiff_const.mul (((contDiff_height σ 0).comp hd2).sub
          ((contDiff_flat σ).comp hd2))
      have hmap : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ × Space 3) ∞
          (fun q : ℝ × M => (q.1, e q.2)) (s, x) :=
        contMDiffAt_fst.prodMk_space ((contMDiffAt_of_mem_maximalAtlas he hxe).comp (s, x)
          contMDiffAt_snd)
      refine (((hbump.contDiffAt.comp _ (contDiff_snd.contDiffAt.comp _ (h₁.contDiffAt
        (Θ.open_source.mem_nhds
        hxΘ)))).contMDiffAt.comp (s, x) hmap).congr_of_eventuallyEq ?_)
      filter_upwards [continuousAt_snd.eventually (e.open_source.mem_nhds hxe),
        hmap.continuousAt.eventually (Θ.open_source.mem_nhds hxΘ)] with q hq1 hq2
      simp only [uncurry, B, Function.comp_apply]
      rw [indicator_of_mem (show q.2 ∈ (φ q.1).source from ⟨hq1, hq2⟩)]
      rfl
    · exact (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq (hBzero s hs x hx)
  refine ⟨hBsmooth, fun s hs x hx =>
    ((Continuous.prodMk_right s).continuousAt.eventually (hBzero s hs x hx)),
    P '' Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space 3) 46,
    (isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn (hPcont _ hsmall),
    fun s hs x hx => ?_⟩
  by_contra hb
  obtain ⟨-, w, hw, hwe⟩ := hBne s x hb
  exact hx ⟨(s, w), ⟨hs, mem_closedBall_zero_iff.2 hw⟩, hwe⟩

end BirthModel

/-- **An inserted birth is carried along a family**: given tame Morse functions starting with the
old one and, in a chart, a curve of regular points of them starting at the centre, the new
function is joined by a tame path of Morse functions to the last one with a birth of as small a
scale as wanted inserted at the last point. -/
theorem IsBirth.exists_transport {F : ℝ → M → ℝ} (hF : E.IsTameFamily F)
    (hm : ∀ t ∈ Icc (0 : ℝ) 1, IsMorseFunction (𝓡 4) (F t)) (h : IsBirth (F 0) G' j a c ψ)
    {e : OpenPartialHomeomorph M (Space 3)} (he : e ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M)
    {z : ℝ → Space 3} (hz : ContDiff ℝ ∞ z) (hzt : ∀ s ∈ Icc (0 : ℝ) 1, z s ∈ e.target)
    (hz0 : e.symm (z 0) = ψ.symm 0)
    (hreg : ∀ s ∈ Icc (0 : ℝ) 1, fderiv ℝ (fun y => F s (e.symm y)) (z s) ≠ 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (h' : M → ℝ) (a' : ℝ) (ψ' : OpenPartialHomeomorph M (Space 3)),
      IsBirth (F 1) h' j a' (F 1 (e.symm (z 1))) ψ' ∧ a' ≤ ε ∧
      ψ'.symm 0 = e.symm (z 1) ∧ E.AreMorseHomotopic G' h' := by
  set σ : Fin 3 → ℝ := morseSign j
  have hσ : ∀ i, σ i ^ 2 = 1 := morseSign_sq j
  set S := flatCoord (n := 3) σ with hS
  have ha := h.scale_pos
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  set g : ℝ × Space 3 → ℝ := fun q => F q.1 (e.symm q.2) with hg
  have hgs : ContDiffOn ℝ ∞ g (univ ×ˢ e.target) := contDiffOn_familyInChart hF.contMDiff he
  -- the coordinates of the birth read in the chart
  set d : OpenPartialHomeomorph (Space 3) (Space 3) := e.symm.trans (ψ.transHomeomorph S)
  have hdapp : ∀ y, d y = S (ψ (e.symm y)) := fun y => rfl
  have hψS : ψ.transHomeomorph S ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
    transHomeomorph_mem_maximalAtlas_of_contDiff h.mem_atlas S (contDiff_flatCoord σ)
      (contDiff_flatCoord_symm σ)
  have hds : ContDiffOn ℝ ∞ d d.source := ((contMDiffOn_of_mem_maximalAtlas hψS).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas he).mono inter_subset_left)
      fun y hy => hy.2).contDiffOn
  have hds' : ContDiffOn ℝ ∞ d.symm d.target := ((contMDiffOn_of_mem_maximalAtlas he).comp
    ((contMDiffOn_symm_of_mem_maximalAtlas hψS).mono inter_subset_left)
      fun y hy => hy.2).contDiffOn
  have hp : ψ.symm 0 ∈ ψ.source := ψ.map_target h.zero_mem_target
  have hz0d : z 0 ∈ d.source := ⟨hzt 0 h01, show e.symm (z 0) ∈ ψ.source from hz0 ▸ hp⟩
  have hdz : d (z 0) = 0 := by
    rw [hdapp, hz0, ψ.right_inv h.zero_mem_target, flatCoord_zero]
  have hd0 : ∀ y ∈ d.source, d y 0 = (g (0, y) - c) / a := fun y hy => by
    rw [hdapp, flatCoord_apply_zero, hg]
    simp only
    rw [h.eq_flat (e.symm y) hy.2]
    field_simp
    ring
  obtain ⟨Θ, hΘ, hΘs, hΘs', hsrc, hctr, hfirst, hzero⟩ := exists_fibred_coords e.open_target hgs
    ha.ne' hds hds' hz hz0d hdz hd0 hzt hreg
  set φ : ℝ → OpenPartialHomeomorph M (Space 3) := flatChart e Θ hΘ σ
  set cs : ℝ → ℝ := fun s => g (s, z s)
  have hflat : ∀ s, ∀ x ∈ (φ s).source, F s x = a * flat σ (φ s x) + cs s := fun s x hx => by
    rw [← flatCoord_apply_zero, flatCoord_flatChart, hfirst]
    simp only [g, cs, e.left_inv (mem_flatChart_source.1 hx).1]
    field_simp
    ring
  -- the size of the births
  have hev : ∀ᶠ k in 𝓝 (0 : ℝ), ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ closedBall (0 : Space 3) 128,
      (q.1, k • S q.2) ∈ Θ.target := by
    refine (isCompact_Icc.prod (isCompact_closedBall _ _)).eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hc : Continuous fun w : ℝ × (ℝ × Space 3) => (w.2.1, w.1 • S w.2.2) := by fun_prop
    refine (hc.tendsto (0, q)).eventually (Θ.open_target.mem_nhds ?_)
    have := Θ.map_source (hctr q.1 hq.1).1
    rw [(hctr q.1 hq.1).2] at this
    simpa using this
  obtain ⟨k, ⟨⟨hkT, hk1⟩, hkε⟩, hk⟩ :=
    ((((hev.and (eventually_le_nhds (zero_lt_one' ℝ))).and
      (eventually_le_nhds (div_pos hε ha))).filter_mono nhdsWithin_le_nhds).and
        (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  replace hk : 0 < k := hk
  have hsmall : ∀ s ∈ Icc (0 : ℝ) 1, ∀ w ∈ closedBall (0 : Space 3) 46,
      (s, k • S w) ∈ Θ.target := fun s hs w hw =>
    hkT (s, w) ⟨hs, closedBall_subset_closedBall (by norm_num) hw⟩
  obtain ⟨hBsmooth, hBout, K, hK, hBK⟩ :=
    contMDiffAt_bump_flatChart (hΘ := hΘ) he hΘs hsrc hσ a hk hk1 hsmall
  set B : ℝ → M → ℝ := fun s => (φ s).source.indicator fun x => bump σ a 0 k (φ s x)
  -- the path
  set H : ℝ → M → ℝ := fun t x => F (smoothTransition t) x + B (smoothTransition t) x
  have hτ : ∀ t, smoothTransition t ∈ Icc (0 : ℝ) 1 := fun t =>
    ⟨smoothTransition.nonneg t, smoothTransition.le_one t⟩
  have hFτ := hF.comp smoothTransition.contDiff
  have hH : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 4)) 𝓘(ℝ, ℝ) ∞ (uncurry H) := fun q =>
    (hFτ.contMDiff q).add ((hBsmooth _ (hτ q.1) q.2).comp q
      (((smoothTransition.contDiff (n := ⊤)).contMDiff.comp contMDiff_fst).prodMk
        contMDiff_snd).contMDiffAt)
  have hHtame : E.IsTameFamily H := hFτ.congr hH hK fun t x hx => by
    simp [H, B, hBK _ (hτ t) x hx]
  have hHeq : ∀ s, ∀ x ∈ (φ s).source,
      F s x + B s x = a * k * height σ 0 (dilate σ 0 k (φ s x)) + cs s := fun s x hx => by
    simp only [B, indicator_of_mem hx, hflat s x hx, flat_add_bump _ _ _ hk.ne']
  have hout : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∉ (φ s).source,
      (fun x => F s x + B s x) =ᶠ[𝓝 x] F s := fun s hs x hx =>
    (hBout s hs x hx).mono fun y (hy : B s y = 0) => by simp [hy]
  have hHmorse : ∀ t, IsMorseFunction (𝓡 4) (H t) := fun t => by
    have hsm : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (H t) := hH.comp (contMDiff_const.prodMk contMDiff_id)
    set e' := (φ (smoothTransition t)).transHomeomorph (dilation σ (0 : Space 3) hk.ne') with he'
    have hat : e' ∈ IsManifold.maximalAtlas (𝓡 4) ∞ M :=
      transHomeomorph_dilation_mem_maximalAtlas (flatChart_mem_maximalAtlas he hΘs hΘs') σ
        (0 : Space 3) hk.ne'
    have hev' : ∀ x ∈ e'.source, H t x = a * k * height σ 0 (e' x) + cs (smoothTransition t) :=
      fun x hx => hHeq (smoothTransition t) x hx
    have hout' : ∀ x ∉ e'.source, H t =ᶠ[𝓝 x] F (smoothTransition t) := fun x hx =>
      hout _ (hτ t) x hx
    clear_value e' cs H
    exact isMorseFunction_of_height (n := 3) hσ (mul_pos ha hk).ne' hat hsm (hm _ (hτ t)) hev' hout'
  -- its beginning is the contracted birth
  have hstart : H 0 = fun x =>
      F 0 x + ψ.source.indicator (fun x => bump σ a 0 k (ψ x)) x := funext fun x => by
    simp only [H, smoothTransition.zero, add_right_inj]
    have key : ∀ y ∈ (φ 0).source, y ∈ ψ.source ∧ φ 0 y = ψ y := fun y hy => by
      obtain ⟨hye, hyΘ⟩ := mem_flatChart_source.1 hy
      obtain ⟨hyd, hval⟩ := hzero _ hyΘ
      refine ⟨by simpa [e.left_inv hye] using hyd.2, (flatCoord σ).injective ?_⟩
      rw [flatCoord_flatChart, hval, hdapp, e.left_inv hye]
    by_cases hx : x ∈ (φ 0).source
    · obtain ⟨hxψ, hxe⟩ := key x hx
      simp only [B, indicator_of_mem hx, indicator_of_mem hxψ, hxe]
    · simp only [B, indicator_of_notMem hx]
      symm
      by_contra hb
      obtain ⟨hxψ, hb'⟩ := indicator_apply_ne_zero.1 hb
      obtain ⟨hw, hwe⟩ := exists_eq_contract_of_bump_ne_zero hσ hk hk1 hb'
      have hT : (0, S (ψ x)) ∈ Θ.target :=
        hwe ▸ hsmall 0 h01 _ (mem_closedBall_zero_iff.2 hw)
      obtain ⟨hfst, hmem⟩ : (Θ.symm (0, S (ψ x))).1 = 0 ∧ Θ.symm (0, S (ψ x)) ∈ Θ.source := by
        have h2 := hΘ (Θ.symm (0, S (ψ x)))
        rw [Θ.right_inv hT] at h2
        exact ⟨h2.symm, Θ.map_target hT⟩
      set y := e.symm (Θ.symm (0, S (ψ x))).2
      have hy : (0, e y) = Θ.symm (0, S (ψ x)) := by
        rw [e.right_inv (hsrc hmem).2]
        exact Prod.ext hfst.symm rfl
      have hys : y ∈ (φ 0).source :=
        mem_flatChart_source.2 ⟨e.map_target (hsrc hmem).2, hy ▸ hmem⟩
      obtain ⟨hyψ, hye⟩ := key y hys
      refine hx (ψ.injOn hxψ hyψ ((flatCoord σ).injective ?_) ▸ hys)
      rw [← hye, flatCoord_flatChart, hy, Θ.right_inv hT]
  -- the birth at the end
  set ψ' := (φ 1).transHomeomorph (dilation σ 0 hk.ne') with hψ'
  have hc : ∀ w, S (contract σ 0 k w) = k • S w := fun w => by
    rw [contract, hS, Homeomorph.apply_symm_apply, smul_zero, add_zero]
  have hT0 : ∀ w ∈ closedBall (0 : Space 3) 128, w ∈ ψ'.target := fun w hw => by
    have hT := hkT (1, w) ⟨h1, hw⟩
    show S (contract σ 0 k w) ∈ (e.trans (sliceChart Θ hΘ 1)).target
    rw [hc]
    exact ⟨hT, (hsrc (Θ.map_target hT)).2⟩
  have hbirth : IsBirth (F 1) (H 1) j (a * k) (cs 1) ψ' := by
    refine ⟨h.le, mul_pos ha hk, ?_, hT0, fun x hx => ?_, fun x hx => ?_, fun x hx => ?_⟩
    · exact transHomeomorph_dilation_mem_maximalAtlas
        (flatChart_mem_maximalAtlas (hΘ := hΘ) he hΘs hΘs') σ 0 hk.ne'
    · show F 1 x = a * k * flat σ (dilate σ 0 k (φ 1 x)) + cs 1
      rw [hflat 1 x hx, flat_dilate]
      simp only [PiLp.zero_apply, mul_zero, sub_zero]
      field_simp [hk.ne']
    · simp only [H, smoothTransition.one]
      exact hHeq 1 x hx
    · simp only [H, smoothTransition.one]
      exact (hout 1 h1 x hx).self_of_nhds
  refine ⟨H 1, a * k, ψ', hbirth, ?_, ?_,
    .trans (h.areMorseHomotopic_contraction (hF.isMorse (hm 0 h01)) hk hk1)
      ⟨H, hHtame, fun t _ => hHmorse t, hstart, rfl⟩⟩
  · rw [mul_comm]
    exact (le_div_iff₀ ha).1 hkε
  · show e.symm (Θ.symm (1, S (contract σ 0 k 0))).2 = e.symm (z 1)
    rw [hc, flatCoord_zero, smul_zero, ← (hctr 1 h1).2, Θ.left_inv (hctr 1 h1).1]

end HandleCalculus
