/-
The side of a birth of indices one and two.
-/
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.AffinePosition
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.NewLevel
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.OvalLevel
import Canon.Lemmas.HandleCalculus.Proofs.GoodSide.BirthSide.Replace
import Canon.Lemmas.HandleCalculus.Proofs.Morse.Birth.Scaling
import Canon.Lemmas.HandleCalculus.Proofs.Morse.LevelIsotopy

/-!
# The side of a birth

At a birth of indices one and two off the tubes a good side is moved off the tubes to the negative
side of a function which in the chart is the last coordinate less `ε`.  Then the negative side of
the same function in the new level is a good side of the old tubes and of the radial tube over the
oval: in the old level its Morse function is affine in the height in the ball with a large
constant, the same function is put on the new level with a pit on the lower side, and the pit is
replaced by the function of the window tube, which an isotopy in the negative side carries to the
radial tube.

## Main results

* `HandleCalculus.BirthSide.exists_birthSide`: the side.
-/

noncomputable section

open Set Filter Function Metric Canon Canon.FlowHandle
open scoped Manifold ContDiff Topology

namespace HandleCalculus.BirthSide

open HandleCalculus.BirthModel Cerf

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] [T2Space M] {G G' : M → ℝ} {a₀ c₀ : ℝ}
  {ψ : OpenPartialHomeomorph M (Space 3)}

omit [IsManifold (𝓡 4) ∞ M] in
/-- A function of the coordinates of the chart vanishing outside a ball in it, extended by zero. -/
theorem contMDiff_indicator (hb : IsBirth G G' 1 a₀ c₀ ψ) {F : Space 3 → ℝ} (hF : ContDiff ℝ ∞ F)
    {r : ℝ} (hr : r ≤ 128) (h0 : ∀ p, r < ‖p‖ → F p = 0) :
    ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ (ψ.source.indicator fun x => F (ψ x)) :=
  (contMDiff_indicator_chart hb.mem_atlas (X := fun q => F q.2) (hF.comp contDiff_snd).contDiffOn
    (isCompact_closedBall 0 r) ((closedBall_subset_closedBall hr).trans hb.closedBall_subset)
    fun _ p _ hp => h0 p (lt_of_not_ge fun h => hp (mem_closedBall_zero_iff.2 h))).comp
      ((contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id)

variable [CompactSpace M] {X : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M} {h : M → ℝ}
  {N : ClosedOrientedManifold 3} {κ : N.carrier → M}

/-- A function on the old level which in the ball is affine in the last coordinate extends to
one on the manifold which is so in a smaller ball. -/
theorem exists_chart_extension [Nonempty N.carrier] (hb : IsBirth G G' 1 a₀ c₀ ψ)
    (hκ : Trisect.IsLevelCopy κ h) (hh : IsFlowCut X h) (hφ : IsFlowOf φ X) {u : N.carrier → ℝ}
    (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u) {b C : ℝ}
    (hu' : ∀ q, κ q ∈ ψ.source → ‖ψ (κ q)‖ < 122 → u q = b * ψ (κ q) 3 + C) :
    ∃ U : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ U ∧ (∀ q, U (κ q) = u q) ∧
      ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → U x = b * ψ x 3 + C := by
  obtain ⟨U₀, hU₀, hU₀κ⟩ := hκ.exists_extension hh hφ (u := fun _ => u) (hu.comp contMDiff_snd)
  let ρ : ContDiffBump (0 : Space 3) := ⟨121, 243 / 2, by norm_num, by norm_num⟩
  have hρ0 : ∀ p, (243 / 2 : ℝ) < ‖p‖ → ρ p = 0 := fun p hp =>
    ρ.zero_of_le_dist (by rw [dist_zero_right]; exact hp.le)
  set A := ψ.source.indicator fun x => ρ (ψ x) * (b * ψ x 3 + C)
  set χ := ψ.source.indicator fun x => ρ (ψ x)
  have hA : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ A :=
    contMDiff_indicator hb (F := fun p => ρ p * (b * p 3 + C))
      (ρ.contDiff.mul ((contDiff_const.mul (contDiff_piLp_apply 2)).add contDiff_const))
      (r := 243 / 2) (by norm_num) fun p hp => by rw [hρ0 p hp, zero_mul]
  have hχ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ χ :=
    contMDiff_indicator hb (F := ρ) ρ.contDiff (r := 243 / 2) (by norm_num) hρ0
  refine ⟨fun x => A x + (1 - χ x) * U₀ 0 x,
    hA.add ((contMDiff_const.sub hχ).mul (hU₀.comp (contMDiff_const.prodMk contMDiff_id))),
    fun q => ?_, fun x hx hn => ?_⟩
  · show A (κ q) + (1 - χ (κ q)) * U₀ 0 (κ q) = u q
    rw [hU₀κ]
    by_cases hq : κ q ∈ ψ.source
    · simp only [A, χ, indicator_of_mem hq]
      by_cases hρ : ρ (ψ (κ q)) = 0
      · rw [hρ]; ring
      · have hn : ‖ψ (κ q)‖ < 122 := by
          by_contra! hn
          exact hρ (hρ0 _ (by linarith))
        rw [hu' q hq hn]; ring
    · simp [A, χ, indicator_of_notMem hq]
  · have h1 : ρ (ψ x) = 1 := ρ.one_of_mem_closedBall (mem_closedBall_zero_iff.2 hn)
    simp [A, χ, indicator_of_mem hx, h1]

variable {Y : M → EuclideanSpace ℝ (Fin 4)} {a : ℝ} {h' : M → ℝ} {N' : ClosedOrientedManifold 3}
  {κ' : N'.carrier → M} {m : ℕ}

omit [T2Space M] [CompactSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] in
/-- The old tubes and a tube inside the chart make tubes. -/
theorem isTubes_append {S' : Fin m → ℝ × ℂ → N'.carrier} {T : ℝ × ℂ → N'.carrier}
    (hS' : IsTubes S') (hT : IsTubes fun _ : Fin 1 => T) (hoff : ∀ i p, κ' (S' i p) ∉ ψ.source)
    (hon : ∀ p, κ' (T p) ∈ ψ.source) : IsTubes (Fin.append S' fun _ : Fin 1 => T) where
  contMDiff := Fin.addCases (fun i => by simpa using hS'.contMDiff i)
    (fun i => by simpa using hT.contMDiff i)
  periodic := Fin.addCases (fun i => by simpa using hS'.periodic i)
    (fun i => by simpa using hT.periodic i)
  mfderiv_bijective := Fin.addCases
    (fun i => by rw [Fin.append_left]; exact hS'.mfderiv_bijective i)
    (fun i => by rw [Fin.append_right]; exact hT.mfderiv_bijective i)
  injective i j s t w w' := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        intro e
        rw [Fin.append_left, Fin.append_left] at e
        obtain ⟨h1, h2⟩ := hS'.injective i j s t w w' e
        exact ⟨by rw [h1], h2⟩
      | right j =>
        intro e
        rw [Fin.append_left, Fin.append_right] at e
        exact absurd (hon (t, w')) (e ▸ hoff i (s, w))
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        intro e
        rw [Fin.append_right, Fin.append_left] at e
        exact absurd (e ▸ hon (s, w)) (hoff j (t, w'))
      | right j =>
        intro e
        rw [Fin.append_right, Fin.append_right] at e
        obtain ⟨h1, h2⟩ := hT.injective i j s t w w' e
        exact ⟨by rw [h1], h2⟩

omit [CompactSpace M] in
/-- **The good side of the new level** for the window tube. -/
theorem exists_windowSide [Nonempty N.carrier] [Nonempty N'.carrier]
    (hb : IsBirth G G' 1 a₀ c₀ ψ) (hh : IsFlowCut X h) (hh' : IsFlowCut Y h') (ha : a ≠ 0)
    (hflat : ∀ x ∈ ψ.source, h x = a * flat (morseSign 1) (ψ x))
    (hheight : ∀ x ∈ ψ.source, h' x = a * height (morseSign 1) 0 (ψ x))
    (hout : ∀ x ∉ ψ.source, h' x = h x)
    (hκ : Trisect.IsLevelCopy κ h) (hκ' : Trisect.IsLevelCopy κ' h')
    {S : Fin m → ℝ × ℂ → N.carrier} {S' : Fin m → ℝ × ℂ → N'.carrier} (hS' : IsTubes S')
    (hSS' : ∀ i p, κ' (S' i p) = κ (S i p)) (hoff : ∀ i p, κ (S i p) ∉ ψ.source)
    {g : N.carrier → ℝ} (hg : IsTubeFun S (3 / 4) g)
    {T : ℝ × ℂ → N'.carrier} (hT : IsTubes fun _ : Fin 1 => T)
    (hTψ : ∀ p, κ' (T p) ∈ ψ.source ∧ ‖ψ (κ' (T p))‖ < 4 ∧ ψ (κ' (T p)) 3 < 0)
    (hTread : ∀ s w, ‖w‖ ≤ 2 →
      ψ (κ' (T (s, w))) = sideLift (-1) (ovalTube (s, ovalWindow (normalSwap w))))
    {κp : ℝ} (hκp : 0 ≤ κp) {B : ℝ} (hB : ∀ p, |pitShift κp p| ≤ B)
    (hpit : ∀ y : E3, coreHeight y < 0 → fderiv ℝ (pitHeight κp) y = 0 →
      y 2 = 0 ∧ ((y 0 < 1 / 2 ∧ |planeHeight y + 1 / 25| < 1 / 500) ∨
        ∃ d : Fin 3 → ℝ, d 0 ≠ 0 ∧ 0 < d 1 ∧ 0 < d 2 ∧
          ∀ u v, fderiv ℝ (fderiv ℝ (pitHeight κp)) y u v = ∑ l, d l * u l * v l))
    (hray : ∀ s w, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 →
      0 < fderiv ℝ (fun z => pitHeight κp (ovalTube (s, ovalWindow z))) w w)
    {FM νM : M → ℝ} {f k : N.carrier → ℝ} (hFM : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ FM)
    (hνM : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ νM) (hFMκ : ∀ q, FM (κ q) = f q)
    (hνMκ : ∀ q, νM (κ q) = k q) (hfm : IsMorseFunction (𝓡 3) f)
    (hf : ∀ x ∈ tubeDomain S (3 / 4), f =ᶠ[𝓝 x] g) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k)
    (hkN : ∀ x ∈ tubeDomain S (3 / 4), k x < 0)
    (hrise : ∀ x, k x = 0 → ∃ w : TangentSpace (𝓡 3) x,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f x w ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) k x w)
    (hiff : ∀ x, IsCriticalPoint (𝓡 3) f x → (k x < 0 ↔ IsLowCritical f x))
    {b c ε : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1) (hc : 4 + (17 / 4 + B) ≤ c)
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 4))
    (hFMin : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → FM x = b * ψ x 3 + (c - b * ε))
    (hνMin : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → νM x = ψ x 3 - ε) :
    (∀ q, νM (κ' q) = 0 → ¬IsCriticalPoint (𝓡 3) (fun z => νM (κ' z)) q) ∧
    ∀ g', IsTubeFun (Fin.append S' fun _ : Fin 1 => T) (3 / 4) g' →
      IsGoodSide g' (tubeDomain (Fin.append S' fun _ : Fin 1 => T) (3 / 4))
        {q | νM (κ' q) < 0} := by
  classical
  -- the two kinds of points of the new level
  set K := ψ.symm '' closedBall (0 : Space 3) 46
  have hK : IsClosed K := hb.isClosed_core
  have hKψ : K ⊆ ψ.source := hb.core_subset_source (by norm_num)
  have heq : ∀ x ∉ K, h' x = h x := fun x hx => by
    by_cases hxs : x ∈ ψ.source
    · rw [hheight x hxs, hflat x hxs, height_zero_eq_flat]
      have h46 : (46 : ℝ) ≤ ‖ψ x‖ := not_lt.1 fun hlt =>
        hx ⟨ψ x, mem_closedBall_zero_iff.2 hlt.le, ψ.left_inv hxs⟩
      nlinarith
    · exact hout x hxs
  obtain ⟨τ, hτ⟩ := exists_level_transfer hκ hh hκ' hK heq
  have hτS : ∀ i p, τ (S' i p) = S i p := fun i p => by
    have hq : κ' (S' i p) ∉ K := fun hx => hoff i p (hSS' i p ▸ hKψ hx)
    exact hκ.injective ((hτ _ hq).2.self_of_nhds.trans (hSS' i p))
  have hdich : ∀ q, κ' q ∈ ψ.source ∧ ‖ψ (κ' q)‖ < 121 ∨ κ' q ∉ K ∧
      (κ' q ∈ ψ.source → 121 ≤ ‖ψ (κ' q)‖) := fun q => by
    by_cases hq : κ' q ∈ ψ.source ∧ ‖ψ (κ' q)‖ < 121
    · exact .inl hq
    refine .inr ⟨?_, fun hqs => not_lt.1 fun hlt => hq ⟨hqs, hlt⟩⟩
    rintro ⟨p, hp, hpq⟩
    have hpt := hb.closedBall_subset (closedBall_subset_closedBall (by norm_num) hp)
    refine hq ⟨hpq ▸ ψ.map_target hpt, ?_⟩
    rw [← hpq, ψ.right_inv hpt]
    linarith [mem_closedBall_zero_iff.1 hp]
  -- the function with the pit
  have hΔ0 : ∀ p : Space 3, 5 < ‖p‖ → pitShift κp p = 0 := fun p hp => by
    by_contra hne
    nlinarith [(pitShift_support hne).2.2]
  set Δ := ψ.source.indicator fun x => b * pitShift κp (ψ x)
  have hΔ : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ Δ :=
    contMDiff_indicator hb (F := fun p => b * pitShift κp p)
      (contDiff_const.mul (contDiff_pitShift hκp)) (r := 5) (by norm_num)
      fun p hp => by rw [hΔ0 p hp, mul_zero]
  set F : N'.carrier → ℝ := fun q => FM (κ' q) + Δ (κ' q)
  set ν : N'.carrier → ℝ := fun q => νM (κ' q)
  have hFs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F :=
    (hFM.comp hκ'.contMDiff).add (hΔ.comp hκ'.contMDiff)
  have hνs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ν := hνM.comp hκ'.contMDiff
  have hκc : Continuous κ' := hκ'.contMDiff.continuous
  have hin : ∀ q, κ' q ∈ ψ.source → ‖ψ (κ' q)‖ < 121 →
      (F =ᶠ[𝓝 q] fun z => b * (ψ (κ' z) 3 + pitShift κp (ψ (κ' z))) + (c - b * ε)) ∧
        ν =ᶠ[𝓝 q] fun z => ψ (κ' z) 3 - ε := fun q hq hn => by
    have hev : ∀ᶠ z in 𝓝 q, κ' z ∈ ψ.source ∧ ‖ψ (κ' z)‖ < 121 :=
      hκc.continuousAt.eventually ((ψ.open_source.eventually_mem hq).and
        ((ψ.continuousAt hq).norm.eventually (eventually_lt_nhds hn)))
    refine ⟨hev.mono fun z hz => ?_, hev.mono fun z hz => hνMin _ hz.1 hz.2.le⟩
    simp only [F, Δ, indicator_of_mem hz.1, hFMin _ hz.1 hz.2.le]
    ring
  have hfar : ∀ q, κ' q ∉ K → (κ' q ∈ ψ.source → 121 ≤ ‖ψ (κ' q)‖) →
      F =ᶠ[𝓝 q] f ∘ τ ∧ ν =ᶠ[𝓝 q] k ∘ τ := fun q hq hq' => by
    have hΔe : ∀ᶠ z in 𝓝 q, Δ (κ' z) = 0 := by
      have h5 : IsClosed (ψ.symm '' closedBall (0 : Space 3) 5) :=
        ((isCompact_closedBall (0 : Space 3) 5).image_of_continuousOn (ψ.continuousOn_symm.mono
          ((closedBall_subset_closedBall (by norm_num)).trans hb.closedBall_subset))).isClosed
      have hq5 : κ' q ∉ ψ.symm '' closedBall (0 : Space 3) 5 := fun ⟨p, hp, hpq⟩ =>
        hq ⟨p, closedBall_subset_closedBall (by norm_num) hp, hpq⟩
      filter_upwards [hκc.continuousAt.eventually (h5.isOpen_compl.mem_nhds hq5)] with z hz
      by_cases hzs : κ' z ∈ ψ.source
      · simp only [Δ, indicator_of_mem hzs]
        rw [hΔ0 _ (lt_of_not_ge fun hle => hz ⟨_, mem_closedBall_zero_iff.2 hle,
          ψ.left_inv hzs⟩), mul_zero]
      · exact indicator_of_notMem hzs _
    constructor
    · filter_upwards [hΔe, (hτ q hq).2] with z h1 h2
      simp [F, h1, ← hFMκ, h2]
    · filter_upwards [(hτ q hq).2] with z h2
      simp [ν, ← hνMκ, h2]
  -- putting the model on the window
  set K₂ := T '' (univ ×ˢ closedBall (0 : ℂ) 2)
  have hνT : ∀ p, ν (T p) < 0 := fun p => by
    obtain ⟨h1, h2, h3⟩ := hTψ p
    show νM (κ' (T p)) < 0
    rw [hνMin _ h1 (by linarith)]
    linarith [hε.1]
  have hFT : ∀ p, F (T p) = b * (ψ (κ' (T p)) 3 + pitShift κp (ψ (κ' (T p)))) + (c - b * ε) :=
    fun p => (hin _ (hTψ p).1 (by linarith [(hTψ p).2.1])).1.eq_of_nhds
  have hFray : ∀ s w, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → 0 < fderiv ℝ (fun v => F (T (s, v))) w w :=
    fun s w hw1 hw2 => by
    set z := normalSwap w
    have hz : ‖z‖ = ‖w‖ := norm_normalSwap w
    set P : ℂ → ℝ := fun v => pitHeight κp (ovalTube (s, ovalWindow v))
    have hv2 : ‖ovalWindow z‖ ≤ 1 / 4 := norm_ovalWindow_le (by linarith)
    have hP0 : P z < 0 := by
      obtain ⟨-, hc', -⟩ := planeHeight_ovalTube (p := (s, ovalWindow z)) hv2
      have hre := (ovalWindow_apply z).1
      have := (abs_le.1 ((Complex.abs_re_le_norm z).trans (by linarith : ‖z‖ ≤ 2))).2
      have hch := pitChange_nonpos hκp (ovalTube (s, ovalWindow z))
      simp only [P, pitHeight]
      nlinarith
    have hPd : DifferentiableAt ℝ P z :=
      ((contDiff_pitHeight κp).contDiffAt.comp z
        ((contDiffAt_ovalTube (p := (s, ovalWindow z)) (by linarith : ‖ovalWindow z‖ < 1 / 2)).comp
          z (f := fun v => (s, ovalWindow v)) ((contDiffAt_const (c := s)).prodMk
            ((contDiff_const.add (contDiff_id.const_smul (1 / 80 : ℝ))).contDiffAt)))).differentiableAt
        (by simp)
    have hlin : ∀ u : ℂ, HasDerivAt (fun t : ℝ => u + t • u) u 0 := fun u => by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add u
    have hl := ((hPd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hlin z) (by simp)).neg.sqrt
      (by simpa using hP0.ne)).const_mul (-b) |>.add_const (c - b * ε)
    have hd : DifferentiableAt ℝ (fun v => F (T (s, v))) w :=
      (contMDiff_iff_contDiff.1 ((hFs.comp (hT.contMDiff 0)).comp
        ((contMDiff_const (c := s)).prodMk contMDiff_id))).differentiable (by simp) w
    have hl' := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) (hlin w) (by simp)
    have e : ∀ t ∈ Icc (-1 : ℝ) 0, ((fun v => F (T (s, v))) ∘ fun t : ℝ => w + t • w) t =
        -b * √(-P (z + t • z)) + (c - b * ε) := fun t ht => by
      have hn : ‖w + t • w‖ ≤ 2 := by
        rw [show w + t • w = (1 + t) • w by module, norm_smul,
          Real.norm_of_nonneg (by linarith [ht.1])]
        nlinarith [ht.2, norm_nonneg w]
      simp only [comp_apply]
      rw [hFT, hTread s _ hn, pitShift_sideLift, map_add, map_smul]
      show b * -√(-P (z + t • z)) + _ = _
      ring
    have h1 := (uniqueDiffOn_Icc (show (-1 : ℝ) < 0 by norm_num) 0
      (right_mem_Icc.2 (by norm_num))).eq_deriv _
      (hl'.hasDerivWithinAt.congr (fun t ht => (e t ht).symm) (e 0 (by simp)).symm)
      hl.hasDerivWithinAt
    rw [h1]
    have hpos := hray s z (hz.symm ▸ hw1) (hz.symm ▸ hw2)
    have hs : 0 < √(-P z) := Real.sqrt_pos.2 (by linarith)
    rw [show (-P ∘ fun t : ℝ => z + t • z) 0 = -P z by simp]
    rw [show -b * (-(fderiv ℝ P z z) / (2 * √(-P z))) = b * fderiv ℝ P z z / (2 * √(-P z)) by
      ring]
    positivity
  have hFle : ∀ s w, 1 ≤ ‖w‖ → ‖w‖ ≤ 2 → ‖w‖ ^ 2 - (3 / 4 : ℝ) ^ 2 ≤ F (T (s, w)) :=
    fun s w _ hw => by
    obtain ⟨h1, h2, -⟩ := hTψ (s, w)
    have h3 : -4 ≤ ψ (κ' (T (s, w))) 3 := by
      have h := (Real.norm_eq_abs _).symm.trans_le
        (PiLp.norm_apply_le (ψ (κ' (T (s, w)))) (3 : Fin 4))
      linarith [(abs_le.1 h).1]
    have h4 := (abs_le.1 (hB (ψ (κ' (T (s, w)))))).1
    have h5 : -(17 / 4 + B) ≤ b * (ψ (κ' (T (s, w))) 3 + pitShift κp (ψ (κ' (T (s, w))))) - b * ε := by
      have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
      nlinarith [mul_le_mul_of_nonneg_left
        (show -(17 / 4 + B) ≤ ψ (κ' (T (s, w))) 3 + pitShift κp (ψ (κ' (T (s, w)))) - ε by
          linarith [hε.2]) hb0.le]
    rw [hFT]
    nlinarith [norm_nonneg w]
  obtain ⟨F', hF's, hF'germ, hF'off, hF'crit⟩ :=
    exists_replaceTube hT (0 : Fin 1) (3 / 4) hFs hFray hFle
  -- the critical points
  have hcrit : ∀ q, IsCriticalPoint (𝓡 3) F' q →
      IsNondegenerateCriticalPoint (𝓡 3) F' q ∧ (ν q < 0 ↔ IsLowCritical F' q) := fun q hcq => by
    by_cases hq2 : q ∈ K₂
    · obtain ⟨⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := hq2
      obtain ⟨-, h1, h2⟩ := hF'crit s w (mem_closedBall_zero_iff.1 hw) hcq
      exact ⟨h1, iff_of_true (hνT _) h2⟩
    have hev := hF'off q hq2
    have hcq' := (isCriticalPoint_iff_of_eventuallyEq hev).1 hcq
    suffices IsNondegenerateCriticalPoint (𝓡 3) F q ∧ (ν q < 0 ↔ IsLowCritical F q) from
      ⟨this.1.congr_of_eventuallyEq hev, this.2.trans (isLowCritical_iff_of_eventuallyEq hev).symm⟩
    rcases hdich q with ⟨hqs, hqn⟩ | ⟨hqK, hqK'⟩
    · obtain ⟨hFe, hνe⟩ := hin q hqs hqn
      have hν0 : ν q = ψ (κ' q) 3 - ε := hνe.eq_of_nhds
      by_cases hlow : ψ (κ' q) 3 < 0 ∧ ‖ψ (κ' q)‖ ^ 2 < 1024
      · have hneg : ν q < 0 := by rw [hν0]; linarith [hlow.1, hε.1]
        rcases lower_critical hb ha hheight hκ' hh' hκp hpit hFs hqs hlow.2 hlow.1 hb0 hFe hcq'
          with ⟨s, w, hw, hp⟩ | ⟨h1, h2⟩
        · refine (hq2 ⟨(s, normalSwap w), ⟨trivial, mem_closedBall_zero_iff.2
            (by rw [norm_normalSwap]; linarith)⟩, hκ'.injective (ψ.injOn (hTψ _).1 hqs ?_)⟩).elim
          have hsw : normalSwap (normalSwap w) = w := Complex.ext
            ((normalSwap_apply _).1.trans (normalSwap_apply _).2)
            ((normalSwap_apply _).2.trans (normalSwap_apply _).1)
          rw [hTread s _ (by rw [norm_normalSwap]; linarith), hsw, hp]
        · exact ⟨h1, iff_of_true hneg h2⟩
      · have hzero : ∀ᶠ z in 𝓝 q, pitShift κp (ψ (κ' z)) = 0 := by
          have hc1 : ContinuousAt (fun z => ψ (κ' z)) q :=
            (ψ.continuousAt hqs).comp hκc.continuousAt
          rcases not_and_or.1 hlow with h3 | hn
          · filter_upwards [(((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).continuousAt).comp
              hc1).eventually (eventually_gt_nhds (show -3 / 100 < ψ (κ' q) 3 by
                linarith [not_lt.1 h3]))] with z hz
            exact pitShift_eq_zero fun h' => h'.2.not_gt hz
          · filter_upwards [hc1.norm.eventually (eventually_gt_nhds (show 5 < ‖ψ (κ' q)‖ by
              nlinarith [norm_nonneg (ψ (κ' q))]))] with z hz
            exact hΔ0 _ hz
        have hFe' : F =ᶠ[𝓝 q] fun z => b * ψ (κ' z) 3 + (c - b * ε) := by
          filter_upwards [hFe, hzero] with z h1 h2
          rw [h1, h2, add_zero]
        have hp3 : 0 ≤ ψ (κ' q) 3 := by
          obtain ⟨e0, e1, e2, e3⟩ :=
            eq_saddle_of_isCriticalPoint hb ha hheight hκ' hh' hqs hb0.ne' hFe' hcq'
          refine not_lt.1 fun hlt => hlow ⟨hlt, ?_⟩
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [Real.norm_eq_abs, sq_abs, e0, e1, e2, e3]
          norm_num
        obtain ⟨h1, h2, h3⟩ := upper_critical hb ha hheight hκ' hh' hFs hqs hb0 hFe' hcq' hp3
        exact ⟨h1, iff_of_false (by rw [hν0]; linarith [hε.2]) h2⟩
    · obtain ⟨hFe, hνe⟩ := hfar q hqK hqK'
      obtain ⟨h1, h2, h3⟩ := transfer_critical (hτ q hqK).1 hfm.1 hFe
      exact ⟨h2 (hfm.2 _ (h1.1 hcq')), by rw [hνe.eq_of_nhds]; exact (hiff _ (h1.1 hcq')).trans h3.symm⟩
  -- the rise at the zeros
  have hrise' : ∀ q, ν q = 0 → ∃ w : TangentSpace (𝓡 3) q,
      0 < differential (𝓡 3) 𝓘(ℝ, ℝ) F' q w ∧ 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) ν q w :=
    fun q hq0 => by
    have hq2 : q ∉ K₂ := by
      rintro ⟨p, -, rfl⟩
      exact (hνT p).ne hq0
    rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) F' q = differential (𝓡 3) 𝓘(ℝ, ℝ) F q from
      (hF'off q hq2).mfderiv_eq]
    rcases hdich q with ⟨hqs, hqn⟩ | ⟨hqK, hqK'⟩
    · obtain ⟨hFe, hνe⟩ := hin q hqs hqn
      have h3 : ψ (κ' q) 3 = ε := by
        have := hνe.eq_of_nhds
        rw [hq0] at this
        linarith
      have hnc : ¬IsCriticalPoint (𝓡 3) ν q := fun hc' => by
        obtain ⟨-, -, -, e3⟩ := eq_saddle_of_isCriticalPoint hb ha hheight hκ' hh' hqs
          (b := 1) (C := -ε) one_ne_zero
          (hνe.trans (Eventually.of_forall fun z => by simp [sub_eq_add_neg])) hc'
        rw [h3] at e3
        nlinarith [hε.1, hε.2]
      have hFν : F =ᶠ[𝓝 q] fun z => c + b * ν z := by
        have hz : ∀ᶠ z in 𝓝 q, -3 / 100 < ψ (κ' z) 3 :=
          (((PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) 3).continuousAt).comp
            ((ψ.continuousAt hqs).comp hκc.continuousAt)).eventually
              (eventually_gt_nhds (show -3 / 100 < ψ (κ' q) 3 by linarith [hε.1]))
        filter_upwards [hFe, hνe, hz] with z h1 h2 h4
        rw [h1, h2, pitShift_eq_zero fun h' => h'.2.not_gt h4]
        ring
      let D : E3 →L[ℝ] ℝ := differential (𝓡 3) 𝓘(ℝ, ℝ) ν q
      have hD : D ≠ 0 := fun e => hnc ⟨hνs.mdifferentiableAt (by simp), e⟩
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! hall
        exact hD (ContinuousLinearMap.ext hall)
      refine ⟨(D v • v : E3), ?_, ?_⟩
      · have hd : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℝ) F q (b • D) :=
          (((hasMFDerivAt_const c q).add
            ((hνs.mdifferentiableAt (by simp)).hasMFDerivAt.const_smul b)).congr_mfderiv
              (zero_add _)).congr_of_eventuallyEq hFν
        rw [show differential (𝓡 3) 𝓘(ℝ, ℝ) F q = _ from hd.mfderiv]
        show 0 < b * D (D v • v)
        rw [map_smul, smul_eq_mul]
        exact mul_pos hb0 (mul_self_pos.2 hv)
      · show 0 < D (D v • v)
        rw [map_smul, smul_eq_mul]
        exact mul_self_pos.2 hv
    · obtain ⟨hFe, hνe⟩ := hfar q hqK hqK'
      obtain ⟨w, h1, h2⟩ := hrise (τ q) (by rw [← hq0, hνe.eq_of_nhds]; rfl)
      obtain ⟨w', hw'⟩ := exists_tangent_of_transfer (hτ q hqK).1 w
      exact ⟨w', by rw [hw' f F hfm.1 hFe]; exact h1, by rw [hw' k ν hk hνe]; exact h2⟩
  refine ⟨fun q hq hc' => ?_, fun g' hg' => ?_⟩
  · obtain ⟨w, -, h2⟩ := hrise' q hq
    exact h2.ne' (DFunLike.congr_fun hc'.2 w)
  have hF'm : IsMorseFunction (𝓡 3) F' := ⟨hF's, fun q hq => (hcrit q hq).1⟩
  have hS'T := isTubes_append hS' hT (fun i p => hSS' i p ▸ hoff i p) fun p => (hTψ p).1
  refine ⟨F', hF'm, fun x hx => ?_,
    isSplittingSet_of_forall hF'm hνs hrise' (fun q hq => (hcrit q hq).2), fun x hx => ?_⟩
  · obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    have hw1 : ‖(s, w).2‖ < 1 := (mem_closedBall_zero_iff.1 hw).trans_lt (by norm_num)
    rw [EventuallyEq, ← map_nhds_tube hS'T l, eventually_map]
    induction l using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      have hqs : κ' (S' i (s, w)) ∉ ψ.source := hSS' i _ ▸ hoff i _
      have hq2 : S' i (s, w) ∉ K₂ := fun ⟨p, _, e⟩ => hqs (e ▸ (hTψ p).1)
      have hqK : κ' (S' i (s, w)) ∉ K := fun e => hqs (hKψ e)
      have hev : F' =ᶠ[𝓝 (S' i (s, w))] f ∘ τ :=
        (hF'off _ hq2).trans (hfar _ hqK fun e => absurd e hqs).1
      have hS'c := (hS'.contMDiff i).continuous.continuousAt (x := (s, w))
      have hτc : ContinuousAt τ (S' i (s, w)) := (hτ _ hqK).1.contMDiffAt.continuousAt
      filter_upwards [hS'c.eventually hev, (hτc.comp hS'c).eventually
        (show ∀ᶠ z in 𝓝 (τ (S' i (s, w))), f z = g z from hτS i (s, w) ▸
          hf _ (mem_iUnion.2 ⟨i, (s, w), ⟨trivial, hw⟩, rfl⟩)),
        (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw1] with p h1 h2 hp
      have h3 := hg'.eq_germ (Fin.castAdd 1 i) p.1 p.2 hp
      simp only [Fin.append_left, Prod.mk.eta] at h3
      simp only [comp_apply] at h2
      rw [h1, comp_apply, h2, hτS, ← Prod.mk.eta (p := p), hg.eq_germ i p.1 p.2 hp, ← h3]
    | right j =>
      simp only [Fin.append_right]
      filter_upwards [(isOpen_lt continuous_snd.norm continuous_const).mem_nhds hw1] with p hp
      have h3 := hg'.eq_germ (Fin.natAdd m j) p.1 p.2 hp
      simp only [Fin.append_right, Prod.mk.eta] at h3
      rw [h3, ← Prod.mk.eta (p := p), hF'germ p.1 p.2 hp.le]
  · obtain ⟨l, ⟨s, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    induction l using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      show νM (κ' (S' i (s, w))) < 0
      rw [hSS', hνMκ]
      exact hkN _ (mem_iUnion.2 ⟨i, (s, w), ⟨trivial, hw⟩, rfl⟩)
    | right j =>
      rw [Fin.append_right]
      exact hνT _

/-- **The side of a birth of indices one and two.** A good side of tubes off the chart is moved
off them to the negative side of a function which in the ball is the last coordinate less `ε`,
and in the new level the negative side of this function is a good side of the tubes and of every
radial tube over the oval of size `ε / 2`. -/
theorem exists_birthSide (hb : IsBirth G G' 1 a₀ c₀ ψ) (hh : IsFlowCut X h)
    (hφ : IsFlowOf φ X) (hh' : IsFlowCut Y h')
    (hread : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 110 →
      differential (𝓡 4) (𝓡 4) ψ x (Y x) = flowField (morseSign 1) (ψ x))
    (ha : 0 < a) (hflat : ∀ x ∈ ψ.source, h x = a * flat (morseSign 1) (ψ x))
    (hheight : ∀ x ∈ ψ.source, h' x = a * height (morseSign 1) 0 (ψ x))
    (hout : ∀ x ∉ ψ.source, h' x = h x) [ConnectedSpace N.carrier]
    (hκ : Trisect.IsLevelCopy κ h) (hκ' : Trisect.IsLevelCopy κ' h')
    {S : Fin m → ℝ × ℂ → N.carrier} {S' : Fin m → ℝ × ℂ → N'.carrier} (hS : IsTubes S)
    (hS' : IsTubes S') (hSS' : ∀ i p, κ' (S' i p) = κ (S i p))
    (hoff : ∀ i p, κ (S i p) ∉ ψ.source) {g : N.carrier → ℝ} (hg : IsTubeFun S (3 / 4) g)
    {U : Set N.carrier} (hU : IsGoodSide g (tubeDomain S (3 / 4)) U) {ε : ℝ}
    (hε : ε ∈ Ioc (0 : ℝ) (1 / 4)) :
    ∃ ν : M → ℝ, ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ ν ∧
      (∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → ν x = ψ x 3 - ε) ∧
      (∀ q, ν (κ q) = 0 → ¬IsCriticalPoint (𝓡 3) (fun z => ν (κ z)) q) ∧
      (∀ q, ν (κ' q) = 0 → ¬IsCriticalPoint (𝓡 3) (fun z => ν (κ' z)) q) ∧
      IsFlowMovableOff 3 (tubeDomain S (3 / 4)) U {q | ν (κ q) < 0} ∧
      IsGoodSide g (tubeDomain S (3 / 4)) {q | ν (κ q) < 0} ∧
      ∀ η : ℝ × ℂ → ℝ, ContDiff ℝ ∞ η → (∀ p, 0 < η p) →
        (∀ s w, η (s + 2 * Real.pi, w) = η (s, w)) →
        (∀ s w, 0 < rayDeriv (fun v => η (s, v)) w) → (∀ p, ‖η p • p.2‖ ≤ ε / 2) →
        ∀ T : ℝ × ℂ → N'.carrier, IsTubes (Fin.append S' fun _ : Fin 1 => T) →
          (∀ p, κ' (T p) = hb.radialTube η p) →
          ∀ g', IsTubeFun (Fin.append S' fun _ : Fin 1 => T) (3 / 4) g' →
            IsGoodSide g' (tubeDomain (Fin.append S' fun _ : Fin 1 => T) (3 / 4))
              {q | ν (κ' q) < 0} := by
  have : Nonempty N'.carrier := by
    have hp : (0 : Space 3) ∈ ψ.target := hb.closedBall_subset (by simp)
    have h0 : h' (ψ.symm 0) = 0 := by
      rw [hheight _ (ψ.map_target hp), ψ.right_inv hp]
      simp [height, transForm, coeff]
    exact ⟨(hκ'.range_eq.symm ▸ h0 : ψ.symm 0 ∈ range κ').choose⟩
  -- the constants of the pit and the window
  obtain ⟨κ₀, hκ₀, hpit⟩ := exists_pit_critical (η := 1 / 500) (by norm_num)
  obtain ⟨κ₁, hκ₁, hray⟩ := exists_rayDeriv_pos
  set κp := min κ₀ κ₁ / 2
  have hm : 0 < min κ₀ κ₁ := lt_min hκ₀ hκ₁
  have hκp : 0 < κp := by positivity
  have hκp₀ : κp ∈ Ioo 0 κ₀ :=
    ⟨hκp, by simp only [κp]; linarith [min_le_left κ₀ κ₁]⟩
  have hκp₁ : κp ∈ Ioo 0 κ₁ :=
    ⟨hκp, by simp only [κp]; linarith [min_le_right κ₀ κ₁]⟩
  obtain ⟨B, hB⟩ : ∃ B, ∀ p : Space 3, |pitShift κp p| ≤ B := by
    obtain ⟨B, hB⟩ := (contDiff_pitShift hκp.le).continuous.bounded_above_of_compact_support
      (HasCompactSupport.intro (isCompact_closedBall (0 : Space 3) 5) fun p hp => by
        by_contra hne
        exact hp (mem_closedBall_zero_iff.2 (by
          nlinarith [(pitShift_support hne).2.2, norm_nonneg p])))
    exact ⟨B, hB⟩
  -- the affine position in the old level
  obtain ⟨e, he, hesrc, he122, heval⟩ :=
    exists_flat_chart hκ hh hb.mem_atlas hb.closedBall_subset ha.ne' hflat
  have hgd : IsGoodDomain g (tubeDomain S (3 / 4)) := hg.isGoodDomain hS (by norm_num)
  have heN : Disjoint e.source (tubeDomain S (3 / 4)) := by
    rw [hesrc, disjoint_right]
    rintro x hx hxs
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    exact hoff i p hxs
  obtain ⟨f, k, b, c, hfm, hf, hk, hkN, hmv, hset, hb0, hb1, hc, hrise, hiff, hball⟩ :=
    hU.exists_affine_position hgd he heN he122 (ε := ε)
      (by rw [abs_of_pos hε.1]; linarith [hε.2]) (4 + (17 / 4 + B))
  have hball' : ∀ q, κ q ∈ ψ.source → ‖ψ (κ q)‖ < 122 →
      f q = b * ψ (κ q) 3 + (c - b * ε) ∧ k q = 1 * ψ (κ q) 3 + -ε := fun q hq hn => by
    have hqe : q ∈ e.source := hesrc ▸ hq
    have h2 : ‖e q‖ ≤ ‖ψ (κ q)‖ := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ (n := 3)]
      simp only [heval q hqe]
      linarith [sq_nonneg ‖ψ (κ q) 0‖])
    obtain ⟨h3, h4⟩ := hball q hqe (mem_closedBall_zero_iff.2 (by linarith))
    have h5 : e q 2 = ψ (κ q) 3 := heval q hqe 2
    exact ⟨by rw [h3, h5]; ring, by rw [h4, h5]; ring⟩
  obtain ⟨FM, hFM, hFMκ, hFMin⟩ :=
    exists_chart_extension hb hκ hh hφ hfm.1 fun q hq hn => (hball' q hq hn).1
  obtain ⟨νM, hνM, hνMκ, hνMin⟩ :=
    exists_chart_extension hb hκ hh hφ hk fun q hq hn => (hball' q hq hn).2
  have hνMin' : ∀ x ∈ ψ.source, ‖ψ x‖ ≤ 121 → νM x = ψ x 3 - ε := fun x hx hn => by
    rw [hνMin x hx hn]; ring
  have hset' : {q | νM (κ q) < 0} = {q | k q < 0} := by simp only [hνMκ]
  -- the window tube and its side
  obtain ⟨T₀, hT₀, hT₀lift, hT₀ψ, hT₀read⟩ := exists_windowTube hb hread hheight hκ' hh'
  obtain ⟨hreg', hside⟩ := exists_windowSide hb hh hh' ha.ne' hflat hheight hout hκ hκ' hS' hSS'
    hoff hg hT₀ hT₀ψ hT₀read hκp.le hB (hpit κp hκp₀) (hray κp hκp₁) hFM hνM hFMκ hνMκ hfm hf
    hk hkN hrise hiff hb0 hb1 hc hε hFMin hνMin'
  refine ⟨νM, hνM, hνMin', fun q hq hcq => ?_, hreg', hset' ▸ hmv,
    hset' ▸ ⟨f, hfm, hf, hset, fun x hx => hkN x hx⟩,
    fun η hη hpos hper hray' hle T hT hTlift g' hg' => ?_⟩
  · simp only [hνMκ] at hq hcq
    obtain ⟨w, -, h2⟩ := hrise q hq
    exact h2.ne' (DFunLike.congr_fun hcq.2 w)
  -- the isotopy inside the negative side
  obtain ⟨H, hHs, hHt, hHψ, hH0, hH1⟩ :=
    exists_windowFamily hb hread hheight hκ' hh' hε hη hpos hper hray' hle
  set W : Set N'.carrier :=
    κ' ⁻¹' (ψ.source ∩ ψ ⁻¹' ball (0 : Space 3) 121) ∩ {q | νM (κ' q) < 0}
  have hW : IsOpen W :=
    ((ψ.isOpen_inter_preimage isOpen_ball).preimage hκ'.contMDiff.continuous).inter
      (isOpen_lt (hνM.continuous.comp hκ'.contMDiff.continuous) continuous_const)
  obtain ⟨Φ, -, -, -, hΦW, σ, -, -, hσ1, -, hΦH⟩ :=
    exists_isotopy_tubes_within hHs hHt hW fun u _ i s w _ => by
      obtain rfl : i = 0 := Subsingleton.elim _ _
      obtain ⟨h1, h2, h3⟩ := hHψ u (s, w)
      refine ⟨⟨h1, mem_ball_zero_iff.2 (by linarith)⟩, ?_⟩
      show νM _ < 0
      rw [hνMin' _ h1 (by linarith)]
      linarith
  have hH0' : ∀ p, H 0 0 p = T₀ p := fun p => hκ'.injective ((hH0 p).trans (hT₀lift p).symm)
  have hH1' : ∀ p, H 1 0 p = T p := fun p => hκ'.injective ((hH1 p).trans (hTlift p).symm)
  have hΦT : ∀ l s w, ‖w‖ ≤ 1 → Φ 1 ((Fin.append S' fun _ : Fin 1 => T₀) l (s, w)) =
      (Fin.append S' fun _ : Fin 1 => T) l (s, w) := fun l s w hw => by
    induction l using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact hΦW 1 _ fun hmem => hoff i (s, w) (hSS' i (s, w) ▸ hmem.1.1)
    | right j =>
      simp only [Fin.append_right]
      rw [← hH0', ← hH1', hΦH 1 0 s w hw, hσ1]
  have hS'T₀ := isTubes_append hS' hT₀ (fun i p => hSS' i p ▸ hoff i p) fun p => (hT₀ψ p).1
  obtain ⟨g₀, hg₀⟩ := exists_isTubeFun hS'T₀ (ρ := 3 / 4) (by norm_num)
  have h := (hside g₀ hg₀).image_tubes hT hg₀ hg' (by norm_num) hΦT
  have himg : Φ 1 '' {q | νM (κ' q) < 0} = {q | νM (κ' q) < 0} := by
    have hstay : ∀ q, q ∈ W ↔ Φ 1 q ∈ W := fun q => ⟨fun hq => by_contra fun hn =>
      hn (((Φ 1).injective (hΦW 1 _ hn)).symm ▸ hq),
      fun hq => by_contra fun hn => hn (hΦW 1 q hn ▸ hq)⟩
    refine Subset.antisymm ?_ fun q hq => ?_
    · rintro _ ⟨q, hq, rfl⟩
      by_cases hqW : q ∈ W
      · exact ((hstay q).1 hqW).2
      · rwa [hΦW 1 q hqW]
    · refine ⟨(Φ 1).symm q, ?_, (Φ 1).apply_symm_apply q⟩
      by_cases hqW : q ∈ W
      · exact ((hstay _).2 (by rwa [(Φ 1).apply_symm_apply])).2
      · rwa [show (Φ 1).symm q = q by
          conv_lhs => rw [← hΦW 1 q hqW]
          exact (Φ 1).symm_apply_apply q]
  rwa [himg] at h

end HandleCalculus.BirthSide

end
