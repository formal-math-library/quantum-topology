/-
Families of paths round the loops of the slices of a product.
-/
import Canon.Lemmas.Analysis.SmoothClamp
import Canon.Lemmas.FurtherProofs.PropertyP.Ends.ProductPart
import Canon.Lemmas.FurtherProofs.PropertyP.Generic.PathFamily
import Canon.Lemmas.FurtherProofs.PropertyP.Loops.CoordinateLines

/-!
# Loops of the slices

On the product of an interval of times with a closed three-manifold the loops of a layer in the
slices are, near each point, the paths of a family.

## Main results

* `FurtherProofs.PropertyP.IsProductPart.exists_pathFamily`: the families of paths.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter Metric
open InstantonFloer (cylinderFrame)

noncomputable section

namespace FurtherProofs.PropertyP

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {G : Type*} [Group G] [MulAction G N] [MulAction G M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {q : G → ℍ[ℝ]} {f : Fin 3 → (y : N) → TangentSpace J y} {e : Fin 4 → (x : M) → TangentSpace I x}
  {S : Set ℝ} {τ : M → ℝ} {R : N → Matrix (Fin 4) (Fin 4) ℝ} {j : OpenPartialHomeomorph (ℝ × N) M}
  {c : F → N} {D : Set F} {b : Fin 3 → F} {k : Fin 3} {r : ℝ}

/-- The coordinates of a product part which come from coordinates of the slices. -/
private theorem mfderiv_product (h : IsProductPart G f e S τ R j)
    (hc : IsLoopCoordinates q f c D b k r) {t₀ : ℝ} {x₀ : F} {p : Fin 4 → ℝ} (ht : t₀ + p 0 ∈ S)
    (hx : x₀ + ∑ i : Fin 3, p i.succ • b i ∈ D) (l : Fin 4) :
    mfderiv 𝓘(ℝ, Fin 4 → ℝ) I
        (fun p : Fin 4 → ℝ => j (t₀ + p 0, c (x₀ + ∑ i : Fin 3, p i.succ • b i))) p
        (Pi.single l 1) =
      ∑ k, R (c (x₀ + ∑ i : Fin 3, p i.succ • b i)) l k •
        e k (j (t₀ + p 0, c (x₀ + ∑ i : Fin 3, p i.succ • b i))) := by
  set L : (Fin 4 → ℝ) →L[ℝ] F := ∑ i : Fin 3,
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i.succ).smulRight (b i) with hL
  have hLp : ∀ p, L p = ∑ i : Fin 3, p i.succ • b i := fun p => by simp [hL]
  have h1 : HasFDerivAt (fun p : Fin 4 → ℝ => t₀ + p 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0) p :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).hasFDerivAt.const_add t₀
  have h2 : HasFDerivAt (fun p : Fin 4 → ℝ => x₀ + ∑ i : Fin 3, p i.succ • b i) L p := by
    simp only [← hLp]
    exact L.hasFDerivAt.const_add x₀
  have h3 := (hc.isLocalDiffeomorphAt _ hx).mdifferentiableAt (by simp)
  have h4 := h1.hasMFDerivAt.prodMk (h3.hasMFDerivAt.comp p h2.hasMFDerivAt)
  have h5 := ((h.contMDiffAt (p := (t₀ + p 0, c (x₀ + ∑ i : Fin 3, p i.succ • b i)))
    ht).mdifferentiableAt (by simp)).hasMFDerivAt.comp p h4
  refine (congrArg (fun T : (Fin 4 → ℝ) →L[ℝ] E => T (Pi.single l 1)) h5.mfderiv).trans ?_
  refine Eq.trans ?_ (h.mfderiv_eq (t₀ + p 0, c (x₀ + ∑ i : Fin 3, p i.succ • b i)) l ht)
  refine congrArg (mfderiv (𝓘(ℝ, ℝ).prod J) I j _) ?_
  have h6 : L (Pi.single l 1) = Fin.cases (motive := fun _ => F) 0 b l := by
    rw [hLp]
    refine Fin.cases ?_ (fun i => ?_) l
    · simp
    · simp [Pi.single_apply]
  revert h6
  refine Fin.cases (fun h6 => ?_) (fun i h6 => ?_) l
  · refine Prod.ext (Pi.single_eq_same (M := fun _ : Fin 4 => ℝ) 0 1) ?_
    exact (congrArg (mfderiv 𝓘(ℝ, F) J c _) h6).trans (map_zero (mfderiv 𝓘(ℝ, F) J c _))
  · refine Prod.ext (Pi.single_eq_of_ne (M := fun _ : Fin 4 => ℝ) (Fin.succ_ne_zero i).symm 1) ?_
    exact (congrArg (mfderiv 𝓘(ℝ, F) J c _) h6).trans (hc.mfderiv_eq _ i hx)

/-- Where the coordinates of the slices are small, up to the direction of the loops. -/
private theorem exists_small [IsManifold J ∞ N] (h : IsProductPart G f e S τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (hc : IsLoopCoordinates q f c D b k r) {x₀ : F}
    (hx₀ : x₀ ∈ D) {t₀ : ℝ} (ht₀ : t₀ ∈ S) : ∃ δ > 0, (∀ s, |s| < δ → t₀ + s ∈ S) ∧
      (∀ v : Fin 3 → ℝ, (∀ i ≠ k, |v i| < δ) → x₀ + ∑ i, v i • b i ∈ D) ∧
      ∀ v w : Fin 3 → ℝ, (∀ i, |v i| < δ) → (∀ i, |w i| < δ) →
        c (x₀ + ∑ i, v i • b i) = c (x₀ + ∑ i, w i • b i) → v = w := by
  obtain ⟨Φ, hΦ, hcΦ⟩ := hc.isLocalDiffeomorphAt x₀ hx₀
  have h1 : ∀ᶠ s : ℝ in 𝓝 0, t₀ + s ∈ S := by
    have h2 : Tendsto (fun s : ℝ => (t₀ + s, c x₀)) (𝓝 0) (𝓝 (t₀, c x₀)) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    filter_upwards [h2 (j.open_source.mem_nhds (h.mem_source (p := (t₀, c x₀)) ht₀))] with s hs
    rw [mem_preimage, h.source_eq] at hs
    exact hs.1
  have h3 : ∀ᶠ v : Fin 3 → ℝ in 𝓝 0, x₀ + ∑ i, v i • b i ∈ D ∩ Φ.source := by
    have h2 : Tendsto (fun v : Fin 3 → ℝ => x₀ + ∑ i, v i • b i) (𝓝 0) (𝓝 x₀) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact h2 ((hc.isOpen.inter Φ.open_source).mem_nhds ⟨hx₀, hΦ⟩)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.1 h1
  obtain ⟨δ₂, hδ₂, h3⟩ := Metric.eventually_nhds_iff.1 h3
  have h4 : ∀ v : Fin 3 → ℝ, (∀ i, |v i| < min δ₁ δ₂) → x₀ + ∑ i, v i • b i ∈ D ∩ Φ.source :=
    fun v hv => h3 (by
      rw [dist_zero_right, pi_norm_lt_iff hδ₂]
      exact fun i => (hv i).trans_le (min_le_right _ _))
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun s hs => h1 (by
    rw [dist_zero_right]
    exact hs.trans_le (min_le_left _ _)), fun v hv => ?_, fun v w hv hw hvw => ?_⟩
  · have h5 := hc.add_mem _ (v k) (h4 (Function.update v k 0) fun i => ?_).1
    · have h6 : ∑ i, v i • b i = ∑ i, Function.update v k 0 i • b i + v k • b k := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k),
          ← Finset.add_sum_erase _ (fun i => Function.update v k 0 i • b i) (Finset.mem_univ k),
          Function.update_self, zero_smul, zero_add, add_comm]
        refine congrArg (· + v k • b k) (Finset.sum_congr rfl fun i hi => ?_)
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
      rwa [h6, ← add_assoc]
    · rcases eq_or_ne i k with rfl | hi
      · rw [Function.update_self, abs_zero]
        exact lt_min hδ₁ hδ₂
      · rw [Function.update_of_ne hi]
        exact hv i hi
  · refine hc.injective_sum hf hx₀
      (add_left_cancel (Φ.toPartialEquiv.injOn (h4 v hv).2 (h4 w hw).2 ?_))
    exact (hcΦ (h4 v hv).2).symm.trans (hvw.trans (hcΦ (h4 w hw).2))

/-- **The loops of the slices are a family of paths** near each point. -/
theorem IsProductPart.exists_pathFamily [IsManifold J ∞ N] [FiniteDimensional ℝ E']
    [BoundarylessManifold J N] [T2Space N] (h : IsProductPart G f e S τ R j)
    (hf : IsLocalFrameOn J E' ∞ f univ) (ht : IsTwist f q) (hc : IsLoopCoordinates q f c D b k r)
    {m : ℝ} (hm : m ≠ 0) {x₀ : F} (hx₀ : x₀ ∈ D) {g : G} (hg : c (x₀ + m • b k) = g • c x₀)
    {t₀ : ℝ} (ht₀ : t₀ ∈ S) : ∃ γ : PathFamily e G, γ.element = g ∧
      j (t₀, c x₀) ∈ γ.coord '' γ.box ∧ ∀ p ∈ γ.box, ∃ t ∈ S, ∃ x ∈ D, ∀ s,
        γ.point (s, p) = j (t, c (x + (m * s) • b k)) ∧
        ∀ i, γ.velocity i (s, p) = m * R (c (x + (m * s) • b k)) k.succ i := by
  obtain ⟨δ, hδ, hS, hD, hinj⟩ := exists_small h hf hc hx₀ ht₀
  obtain ⟨φ, hφ, -, hφ0, hφδ⟩ := SmoothReparam.exists_clamp (half_pos hδ) (half_lt_self hδ)
  set v : (Fin 4 → ℝ) → Fin 3 → ℝ := fun p i => if i = k then p i.succ else φ (p i.succ) with hv
  set Q : (Fin 4 → ℝ) → F := fun p => x₀ + ∑ i, v p i • b i with hQ
  set flat : Set (Fin 4 → ℝ) := {p | ∀ l ≠ k.succ, |p l| < δ / 2} with hflat
  set path : ℝ → Fin 4 → ℝ := fun s => (m * s) • Pi.single k.succ 1 with hpath
  have hQD : ∀ p, Q p ∈ D := fun p => hD _ fun i hi => by
    simp only [hv, hi, if_false]
    exact hφδ _
  have hφS : ∀ p : Fin 4 → ℝ, t₀ + φ (p 0) ∈ S := fun p => hS _ (hφδ _)
  have hflat0 : ∀ p ∈ flat, φ (p 0) = p 0 := fun p hp =>
    hφ0 _ (hp 0 (Fin.succ_ne_zero k).symm).le
  have hflatQ : ∀ p ∈ flat, Q p = x₀ + ∑ i : Fin 3, p i.succ • b i := fun p hp => by
    refine congrArg (x₀ + ·) (Finset.sum_congr rfl fun i _ => congrArg (· • b i) ?_)
    by_cases hi : i = k
    · simp only [hv, hi, if_true]
    · simp only [hv, hi, if_false]
      exact hφ0 _ (hp i.succ fun h => hi (Fin.succ_injective _ h)).le
  have hflato : IsOpen flat := by
    have h1 : flat = ⋂ l, ⋂ _ : l ≠ k.succ, {p | |p l| < δ / 2} := by
      ext p
      simp [hflat]
    rw [h1]
    exact isOpen_iInter_of_finite fun l => isOpen_iInter_of_finite fun _ =>
      isOpen_lt (by fun_prop) continuous_const
  have hadd : ∀ p ∈ flat, ∀ s, p + path s ∈ flat ∧ (p + path s) 0 = p 0 ∧
      Q (p + path s) = Q p + (m * s) • b k := fun p hp s => by
    have h1 : ∀ l ≠ k.succ, (p + path s) l = p l := fun l hl => by simp [hpath, hl]
    have h2 : p + path s ∈ flat := fun l hl => by
      rw [h1 l hl]
      exact hp l hl
    have h3 : ∀ i : Fin 3, (p + path s) i.succ = p i.succ + if i = k then m * s else 0 :=
      fun i => by simp [hpath, Pi.single_apply]
    refine ⟨h2, h1 0 (Fin.succ_ne_zero k).symm, ?_⟩
    rw [hflatQ _ h2, hflatQ p hp]
    simp only [h3, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, add_assoc]
  have hbox : closure (ball (0 : Fin 4 → ℝ) (δ / 4)) ⊆ flat := fun p hp l _ => by
    have h1 := mem_closedBall_zero_iff.1 (closure_ball_subset_closedBall hp)
    exact ((norm_le_pi_norm p l).trans h1).trans_lt (by linarith)
  have hball : ball (0 : Fin 4 → ℝ) (δ / 4) ⊆ flat := subset_closure.trans hbox
  have hvs : ∀ i, ContDiff ℝ ∞ fun p => v p i := fun i => by
    by_cases hi : i = k
    · simp only [hv, hi, if_true]
      exact contDiff_apply ℝ ℝ _
    · simp only [hv, hi, if_false]
      exact hφ.comp (contDiff_apply ℝ ℝ _)
  have hT : ContMDiff 𝓘(ℝ, Fin 4 → ℝ) J ∞ fun p => c (Q p) := fun p =>
    (hc.isLocalDiffeomorphAt _ (hQD p)).contMDiffAt.comp p (contDiff_const.add
      (ContDiff.sum fun i _ => (hvs i).smul contDiff_const)).contMDiff.contMDiffAt
  have hd : ∀ s, HasDerivAt path (m • Pi.single k.succ 1) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul m).smul_const (Pi.single k.succ (1 : ℝ) : Fin 4 → ℝ)
  have hsmall : ∀ p ∈ ball (0 : Fin 4 → ℝ) (δ / 4), ∀ l, |p l| < δ / 4 := fun p hp l =>
    (norm_le_pi_norm p l).trans_lt (mem_ball_zero_iff.1 hp)
  have hper : ∀ p ∈ ball (0 : Fin 4 → ℝ) (δ / 4), c (Q p + (m * 1) • b k) = g • c (Q p) := by
    intro p hp
    have h1 : ∀ s ∈ Ioo (-1 : ℝ) 2, x₀ + s • ∑ i : Fin 3, p i.succ • b i ∈ D := fun s hs => by
      rw [Finset.smul_sum]
      simp only [smul_smul]
      refine hD _ fun i _ => ?_
      rw [abs_mul]
      have h2 : |s| ≤ 2 := abs_le.2 ⟨by linarith [hs.1], hs.2.le⟩
      nlinarith [hsmall p hp i.succ, abs_nonneg (p i.succ), abs_nonneg s]
    have h2 := hc.smul_add_sum hf ht hg.symm h1 fun s hs => by
      rw [add_right_comm]
      exact hc.add_mem _ m (h1 s hs)
    rw [hflatQ p (hball hp), mul_one, h2, add_right_comm]
  refine ⟨{
    coord := fun p => j (t₀ + φ (p 0), c (Q p))
    matrix := fun p => R (c (Q p))
    domain := flat
    box := ball 0 (δ / 4)
    path := path
    element := g
    contMDiff_coord := fun p => (h.contMDiffAt (p := (t₀ + φ (p 0), c (Q p))) (hφS p)).comp p
      ((contDiff_const.add (hφ.comp (contDiff_apply ℝ ℝ _))).contMDiff.contMDiffAt.prodMk (hT p))
    contDiff_matrix := fun i l => ((h.contMDiff_turn i l).comp hT).contDiff
    det_matrix_ne_zero := fun p =>
      (Matrix.mem_specialOrthogonalGroup_iff.1 (h.turn_mem _)).2.trans_ne one_ne_zero
    isOpen_domain := hflato
    mfderiv_coord := fun {p} hp l => by
      have h1 : (fun p => j (t₀ + φ (p 0), c (Q p))) =ᶠ[𝓝 p]
          fun p => j (t₀ + p 0, c (x₀ + ∑ i : Fin 3, p i.succ • b i)) := by
        filter_upwards [hflato.mem_nhds hp] with y hy
        rw [hflat0 y hy, hflatQ y hy]
      have h2 := hφS p
      have h3 := hQD p
      rw [hflat0 p hp] at h2
      rw [hflatQ p hp] at h3
      rw [h1.mfderiv_eq]
      refine (mfderiv_product h hc h2 h3 l).trans ?_
      rw [hflat0 p hp, hflatQ p hp]
    isOpen_box := isOpen_ball
    isBounded_box := isBounded_ball
    contDiff_path := (contDiff_const.mul contDiff_id).smul contDiff_const
    path_zero := by simp [hpath]
    deriv_path_ne_zero := fun {s} _ h0 => hm (by
      rw [(hd s).deriv] at h0
      simpa using congrFun h0 k.succ)
    add_path_mem := fun hp _ _ => (hadd _ (hbox hp) _).1
    coord_add_path := fun {p} hp => by
      obtain ⟨-, h1, h2⟩ := hadd p (hball hp) 1
      rw [h1, h2, hper p hp]
      exact h.smul g _ _ (hφS p)
    injOn_coord := fun {s} _ p hp p' hp' hpp' => by
      obtain ⟨-, h1, h2⟩ := hadd p (hball hp) s
      obtain ⟨-, h1', h2'⟩ := hadd p' (hball hp') s
      simp only [h1, h2, h1', h2'] at hpp'
      have h3 := Prod.ext_iff.1 (j.injOn (h.mem_source (p := (_, _)) (hφS p))
        (h.mem_source (p := (_, _)) (hφS p')) hpp')
      have h4 := hc.smul_add 1 _ _ (-(m * s)) (hc.add_mem _ _ (hQD p)) (hc.add_mem _ _ (hQD p'))
        ((one_smul G _).trans h3.2)
      rw [one_smul, neg_smul, add_neg_cancel_right, add_neg_cancel_right, hflatQ p (hball hp),
        hflatQ p' (hball hp')] at h4
      have h5 := hinj _ _ (fun i => (hsmall p hp i.succ).trans (by linarith))
        (fun i => (hsmall p' hp' i.succ).trans (by linarith)) h4
      have h6 := add_left_cancel h3.1
      rw [hflat0 p (hball hp), hflat0 p' (hball hp')] at h6
      exact funext fun l => Fin.cases h6 (fun i => congrFun h5 i) l }, rfl, ?_, ?_⟩
  · refine ⟨0, mem_ball_self (by positivity), ?_⟩
    have h1 : (0 : Fin 4 → ℝ) ∈ flat := hball (mem_ball_self (by positivity))
    show j (t₀ + φ ((0 : Fin 4 → ℝ) 0), c (Q 0)) = _
    rw [hflat0 _ h1, hflatQ _ h1]
    simp
  · refine fun p hp => ⟨t₀ + φ (p 0), hφS p, Q p, hQD p, fun s => ?_⟩
    obtain ⟨-, h1, h2⟩ := hadd p (hball hp) s
    refine ⟨?_, fun i => ?_⟩
    · show j (t₀ + φ ((p + path s) 0), c (Q (p + path s))) = _
      rw [h1, h2]
    · show ∑ l, deriv path s l * R (c (Q (p + path s))) l i = _
      rw [(hd s).deriv, h2]
      simp [Pi.single_apply]

end FurtherProofs.PropertyP
