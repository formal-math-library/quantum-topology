/-
Trajectories that converge in Coulomb gauge converge after gauge transformations of the slice.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.GaugeLimit

/-!
# From the Coulomb gauge to gauge transformations of the slice

Let paths of fields, moved by gauge transformations `exp (i θ / 2) g` that depend on the time, be a
Cauchy sequence with all derivatives, together with the time components of their connections.  The
time components determine `θ` up to its value at one time, so the paths converge when they are
moved by the gauge transformation at this time.

## Main results

* `FurtherProofs.MonopoleKnot.supSize_le_of_eq_zero`: primitives in the time.
* `FurtherProofs.MonopoleKnot.exists_tendsToPath`: the limit of the paths.
-/

open scoped Manifold ContDiff ENNReal NNReal Topology Quaternion
open Set Manifold MeasureTheory Module Filter MonopoleFloer SeibergWitten
open InstantonFloer (cylinderFrame isLocalFrameOn_cylinderFrame)

noncomputable section

namespace FurtherProofs.MonopoleKnot

/-- A compact set of times and points lies over an interval. -/
theorem exists_subset_Icc_prod {Y : Type*} [TopologicalSpace Y] {a b s : ℝ} (hs : s ∈ Ioo a b)
    {K : Set (ℝ × Y)} (hK : IsCompact K) (hKab : K ⊆ Ioo a b ×ˢ univ) :
    ∃ a₁ b₁ : ℝ, a < a₁ ∧ b₁ < b ∧ s ∈ Icc a₁ b₁ ∧ K ⊆ Icc a₁ b₁ ×ˢ univ := by
  have hS : IsCompact (insert s (Prod.fst '' K)) := (hK.image continuous_fst).insert s
  have hS' : insert s (Prod.fst '' K) ⊆ Ioo a b :=
    insert_subset hs (image_subset_iff.2 fun p hp ↦ (hKab hp).1)
  obtain ⟨a₁, ha, ha'⟩ := hS.exists_isLeast (insert_nonempty _ _)
  obtain ⟨b₁, hb, hb'⟩ := hS.exists_isGreatest (insert_nonempty _ _)
  exact ⟨a₁, b₁, (hS' ha).1, (hS' hb).2, ⟨ha' (mem_insert _ _), hb' (mem_insert _ _)⟩, fun p hp ↦
    ⟨⟨ha' (mem_insert_of_mem _ (mem_image_of_mem _ hp)),
      hb' (mem_insert_of_mem _ (mem_image_of_mem _ hp))⟩, mem_univ _⟩⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
include he

/-- The functions `exp (i f)` of a Cauchy sequence are a Cauchy sequence. -/
theorem IsSupCauchy.expI {f : ℕ → ℝ × Y → ℝ}
    (hf : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (f n)) {K : Set (ℝ × Y)}
    (hK : IsCompact K) (h : ∀ k, IsSupCauchy (cylinderFrame e) K k f) (k : ℕ) :
    IsSupCauchy (cylinderFrame e) K k fun n p ↦ Complex.exp (f n p * Complex.I) := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hs (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ fun p ↦
      Complex.exp (f n p * Complex.I) :=
    (show ContDiff ℝ ∞ fun t : ℝ ↦ Complex.exp (t * Complex.I) from
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff (hf n)
  refine isSupCauchy_of_frameDeriv_eq hc hs hK linearPhase
    (fun n i ↦ contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hc i) (hf n))
    (fun n i p ↦ ?_) ?_ (fun k i ↦ (h (k + 1)).frameDeriv hc hf i) k
  · have h1 := frameDeriv_expI (e := fun _ ↦ cylinderFrame e i)
      ((hf n).mdifferentiableAt (x := p) (by simp)) 0
    refine h1.trans ?_
    rw [linearPhase_apply, Complex.real_smul, mul_left_comm, ← mul_assoc]
    rfl
  · refine tendsto_zero_of_le_mul ENNReal.one_ne_top (h 0) (Eventually.of_forall fun m ↦ ?_)
    rw [one_mul]
    exact iSup₂_mono fun p _ ↦ enorm_le_iff_norm_le.2 (norm_expI_sub_le _ _)

variable [T2Space Y] [CompactSpace Y]

/-- The derivatives in the time and along the slices commute. -/
theorem frameDeriv_cylinderFrame_comm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f) (i : Fin 3) :
    frameDeriv (cylinderFrame e) 0 (frameDeriv (cylinderFrame e) i.succ f) =
      frameDeriv (cylinderFrame e) i.succ (frameDeriv (cylinderFrame e) 0 f) := by
  have h := frameDeriv_frameDeriv_sub (isLocalFrameOn_cylinderFrame he) 0 i.succ hf
  simp only [PropertyP.structureFunction_cylinderFrame_eq_zero he (Or.inl rfl), zero_smul,
    Finset.sum_const_zero, sub_eq_zero] at h
  exact funext h

/-- **Primitives in the time.**  A function that vanishes at one time is bounded by its derivative
in the time. -/
theorem supSize_le_of_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {a b s : ℝ}
    (hs : s ∈ Icc a b) {f : ℝ × Y → V} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, V) ∞ f)
    (h0 : ∀ y, f (s, y) = 0) (k : ℕ) : supSize (cylinderFrame e) (Icc a b ×ˢ univ) k f ≤
      (ENNReal.ofReal (b - a) + k) *
        supSize (cylinderFrame e) (Icc a b ×ˢ univ) k (frameDeriv (cylinderFrame e) 0 f) := by
  induction k generalizing f with
  | zero =>
    set D := supSize (cylinderFrame e) (Icc a b ×ˢ univ) 0 (frameDeriv (cylinderFrame e) 0 f)
    have hc := isLocalFrameOn_cylinderFrame he
    have hD : D ≠ ⊤ := (supSize_lt_top hc (isCompact_Icc.prod isCompact_univ)
      (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hc 0) hf)).ne
    refine iSup₂_le fun p hp ↦ ?_
    have hfp : ContDiff ℝ ∞ fun t ↦ f (t, p.2) :=
      (hf.comp (contMDiff_id.prodMk contMDiff_const)).contDiff
    have h1 := (convex_Icc a b).norm_image_sub_le_of_norm_deriv_le (C := D.toReal)
      (f := fun t ↦ f (t, p.2)) (fun t _ ↦ (hfp.differentiable (by simp)) t) (fun t ht ↦ by
        rw [← toReal_enorm, ENNReal.toReal_le_toReal enorm_ne_top hD,
          ← PropertyP.frameDeriv_cylinderFrame_zero (f := e) (p := (t, p.2))
            (hf.mdifferentiableAt (by simp))]
        exact enorm_le_supSize (mk_mem_prod ht (mem_univ p.2))) hs hp.1
    rw [h0, sub_zero] at h1
    rw [Nat.cast_zero, add_zero, ← ofReal_norm, mul_comm, ← ENNReal.ofReal_toReal hD,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg]
    refine ENNReal.ofReal_le_ofReal (h1.trans (mul_le_mul_of_nonneg_left ?_
      ENNReal.toReal_nonneg))
    exact (Real.dist_le_of_mem_Icc hp.1 hs)
  | succ k ih =>
    have hd (i : Fin 4) := contMDiff_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn (isLocalFrameOn_cylinderFrame he) i) hf
    have h1 (i : Fin 3) := ih (hd i.succ) fun y ↦ by
      rw [PropertyP.frameDeriv_cylinderFrame_succ (hf.mdifferentiableAt (by simp))]
      simp only [h0]
      exact frameDeriv_fun_const e i 0 y
    simp only [frameDeriv_cylinderFrame_comm he hf] at h1
    rw [supSize_succ, supSize_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
    set A := supSize (cylinderFrame e) (Icc a b ×ˢ univ) k (frameDeriv (cylinderFrame e) 0 f)
    set c := ENNReal.ofReal (b - a) + k
    calc _ ≤ c * A + (A + ∑ i : Fin 3, c * supSize (cylinderFrame e) (Icc a b ×ˢ univ) k
          (frameDeriv (cylinderFrame e) i.succ (frameDeriv (cylinderFrame e) 0 f))) :=
          add_le_add (ih hf h0) (add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ h1 i))
      _ ≤ _ := by
        rw [← Finset.mul_sum, ← add_assoc, Nat.cast_succ, ← add_assoc (ENNReal.ofReal _), mul_add]
        exact add_le_add (by rw [add_mul _ 1 A, one_mul]) (mul_le_mul' le_self_add le_add_self)

variable [MeasurableSpace Y] [BorelSpace Y] {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Back to gauge transformations of `Y`.**  Paths that are a Cauchy sequence in gauges which
depend on the time converge after gauge transformations of the slice. -/
theorem exists_tendsToPath {a b : ℝ} {z : ℕ → ℝ → MonopoleFloer.Field Y}
    (hz : ∀ n, IsSmoothFamily (z n)) {g : ℕ → Y → ℂ} (hg : ∀ n, g n ∈ gaugeGroup Y)
    {θ : ℕ → ℝ → Y → ℝ}
    (hθ : ∀ n, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p : ℝ × Y => θ n p.1 p.2)
    (h : ∀ k, ∀ K ⊆ Ioo a b ×ˢ univ, IsCompact K →
      Tendsto (fun m : ℕ × ℕ => sobolevSize (cylinderFrame e) K k
        (slabField (phaseTime (θ m.1)) (turnPath he u (θ m.1) (g m.1) (z m.1)) -
          slabField (phaseTime (θ m.2)) (turnPath he u (θ m.2) (g m.2) (z m.2)))) atTop (𝓝 0))
    {a' b' : ℝ} (ha : a < a') (hab : a' ≤ b') (hb : b' < b) :
    ∃ w, IsSmoothFamily w ∧ TendsToPath e (Icc a' b')
      (fun n t => gaugeField he u (phaseTurn (θ n) (g n) a') (z n t)) w := by
  have hc := isLocalFrameOn_cylinderFrame he
  have hU : IsOpen (Ioo a b ×ˢ (univ : Set Y)) := isOpen_Ioo.prod isOpen_univ
  have hx (n : ℕ) := isSmoothFamily_turnPath he hu hu0 (hθ n) (hg n) (hz n)
  have hv (n : ℕ) := contMDiff_slabField (contMDiff_phaseTime he (hθ n)) (hx n)
  -- the functions are Cauchy sequences in the uniform norms
  have h1 (k : ℕ) (K : Set (ℝ × Y)) (hKU : K ⊆ Ioo a b ×ˢ univ) (hK : IsCompact K) :
      IsSupCauchy (cylinderFrame e) K k fun n ↦
        slabField (phaseTime (θ n)) (turnPath he u (θ n) (g n) (z n)) := by
    obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hU hKU
    exact isSupCauchy_of_sobolevSize hc hv hK hKL (h _ L hLU hL)
  -- the phases, relative to the first time
  set F : ℕ → ℝ × Y → ℝ := fun n p ↦ θ n a' p.2 - θ n p.1 p.2
  have hF (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ (F n) :=
    ((hθ n).comp (contMDiff_const.prodMk contMDiff_snd)).sub (hθ n)
  have hF0 (n : ℕ) : frameDeriv (cylinderFrame e) 0 (F n) = fun p ↦
      pairToTime (slabField (phaseTime (θ n)) (turnPath he u (θ n) (g n) (z n)) p) := by
    funext p
    rw [PropertyP.frameDeriv_cylinderFrame_zero ((hF n).mdifferentiableAt (by simp))]
    exact deriv_const_sub (θ n a' p.2)
  have h2 (k : ℕ) (K : Set (ℝ × Y)) (hKU : K ⊆ Ioo a b ×ˢ univ) (hK : IsCompact K) :
      IsSupCauchy (cylinderFrame e) K k F := by
    obtain ⟨a₁, b₁, ha₁, hb₁, hs, hK₁⟩ :=
      exists_subset_Icc_prod (s := a') ⟨ha, hab.trans_lt hb⟩ hK hKU
    have h3 := (h1 k _ (prod_mono_left (Icc_subset_Ioo ha₁ hb₁))
      (isCompact_Icc.prod isCompact_univ)).clm hc hv pairToTime
    refine IsSupClose.mono (tendsto_zero_of_le_mul (C := ENNReal.ofReal (b₁ - a₁) + k) (by simp) h3
      (Eventually.of_forall fun m ↦ ?_)) hK₁
    have h4 := supSize_le_of_eq_zero he hs ((hF m.1).sub (hF m.2)) (fun y ↦ by simp [F]) k
    have h5 := foldr_frameDeriv_sub hc (hF m.1) (hF m.2) [0]
    simp only [List.foldr_cons, List.foldr_nil, hF0] at h5
    exact h4.trans_eq (congrArg (_ * supSize _ _ k ·) h5)
  -- the gauge transformations from the Coulomb gauge back to temporal gauge
  set E : ℕ → ℝ × Y → ℂ := fun n p ↦ Complex.exp ((F n p / 2 : ℝ) * Complex.I)
  have hF2 (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ) ∞ fun p ↦ F n p / 2 :=
    (hF n).div_const 2
  have hE (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ (E n) :=
    (show ContDiff ℝ ∞ fun t : ℝ ↦ Complex.exp (t * Complex.I) from
      (Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).comp_contMDiff (hF2 n)
  have h3 (k : ℕ) (K : Set (ℝ × Y)) (hKU : K ⊆ Ioo a b ×ˢ univ) (hK : IsCompact K) :
      IsSupCauchy (cylinderFrame e) K k E := by
    refine IsSupCauchy.expI he hF2 hK (fun k ↦ ?_) k
    simpa [div_eq_inv_mul] using (h2 k K hKU hK).clm hc hF ((2 : ℝ)⁻¹ • .id ℝ ℝ)
  have hEg (n : ℕ) (t : ℝ) : (fun y ↦ E n (t, y)) ∈ gaugeGroup Y :=
    ⟨(hE n).comp (contMDiff_const.prodMk contMDiff_id), fun y ↦ norm_expI _⟩
  have hpath (n : ℕ) : (fun t ↦ gaugeField he u (phaseTurn (θ n) (g n) a') (z n t)) =
      fun t ↦ gaugeField he u (fun y ↦ E n (t, y)) (turnPath he u (θ n) (g n) (z n) t) := by
    funext t
    rw [turnPath, gaugeField_gaugeField hu0 (hEg n t) (phaseTurn_mem_gaugeGroup (hθ n) (hg n) t)]
    congr 1
    funext y
    simp only [phaseTurn, E, F]
    rw [mul_right_comm, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add, sub_div,
      add_sub_cancel]
  -- its transforms are Cauchy sequences
  have hN : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ →L[ℝ] ℍ[ℝ]) ∞ fun p : ℝ × Y ↦
      phaseFactor (direction he u p.2) :=
    (contMDiff_phaseFactor (contMDiff_direction he u hu hu0)).comp contMDiff_snd
  have hΦ (n : ℕ) := contMDiff_bilin (.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) hN (hE n)
  have hE' (n : ℕ) (i : Fin 4) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
      (frameDeriv (cylinderFrame e) i (E n)) :=
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn hc i) (hE n)
  set S : ℕ → ℝ × Y → Fin 3 → ℝ := fun n p i ↦
    imMul (E n p) (frameDeriv (cylinderFrame e) i.succ (E n) p)
  have hS (n : ℕ) : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ (S n) :=
    contMDiff_pi_space.2 fun i ↦ contMDiff_bilin imMul (hE n) (hE' n i.succ)
  set A : (Fin 3 → ℝ) × ℍ[ℝ] →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] :=
    .inl ℝ (Fin 3 → ℝ) ℍ[ℝ] ∘L .fst ℝ (Fin 3 → ℝ) ℍ[ℝ]
  set L : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ) × ℍ[ℝ] := (-2 : ℝ) • .inl ℝ (Fin 3 → ℝ) ℍ[ℝ]
  have hcyl (n : ℕ) : cylinderField (fun t ↦ gaugeField he u (phaseTurn (θ n) (g n) a') (z n t)) =
      fun p ↦ A (cylinderField (turnPath he u (θ n) (g n) (z n)) p) +
        mulSpinor (phaseFactor (direction he u p.2) (E n p))
          (cylinderField (turnPath he u (θ n) (g n) (z n)) p) + L (S n p) := by
    rw [hpath]
    funext p
    rw [cylinderField_gaugeField he fun t y ↦ E n (t, y)]
    have h5 : gaugeShift e (fun y ↦ E n (p.1, y)) p.2 = S n p := funext fun i ↦ by
      rw [gaugeShift_apply (hEg n p.1)]
      exact congrArg _ (PropertyP.frameDeriv_cylinderFrame_succ
        ((hE n).mdifferentiableAt (by simp)) i).symm
    rw [h5]
    rfl
  have h4 (k : ℕ) (K : Set (ℝ × Y)) (hKU : K ⊆ Ioo a b ×ˢ univ) (hK : IsCompact K) :
      IsSupCauchy (cylinderFrame e) K k fun n ↦
        cylinderField fun t ↦ gaugeField he u (phaseTurn (θ n) (g n) a') (z n t) := by
    have hX : IsSupCauchy (cylinderFrame e) K k fun n ↦
      cylinderField (turnPath he u (θ n) (g n) (z n)) := (h1 k K hKU hK).clm hc hv pairToField
    have hXs (n : ℕ) := contMDiff_cylinderField (hx n)
    have h5 := IsSupCauchy.bilin hc (fun _ ↦ hN) hK (.id ℝ (ℂ →L[ℝ] ℍ[ℝ])) hE
      (isSupClose_refl atTop fun _ ↦ _) (h3 k K hKU hK)
    have h6 := h5.bilin hc hΦ hK mulSpinor hXs hX
    have h7 : IsSupCauchy (cylinderFrame e) K k S := isSupCauchy_pi hc hS fun i ↦
      (h3 k K hKU hK).bilin hc hE hK imMul (fun n ↦ hE' n i.succ)
        ((h3 (k + 1) K hKU hK).frameDeriv hc hE i.succ)
    simp only [hcyl]
    exact ((hX.clm hc hXs A).add hc (fun n ↦ A.contMDiff.comp (hXs n)) (fun n ↦
      contMDiff_bilin mulSpinor (hΦ n) (hXs n)) h6).add hc (fun n ↦ (A.contMDiff.comp (hXs n)).add
        (contMDiff_bilin mulSpinor (hΦ n) (hXs n))) (fun n ↦ L.contMDiff.comp (hS n))
          (h7.clm hc hS L)
  have hr (n : ℕ) : IsSmoothFamily fun t ↦ gaugeField he u (phaseTurn (θ n) (g n) a') (z n t) :=
    isSmoothFamily_gaugeField he hu hu0 (hz n) (G := fun _ ↦ phaseTurn (θ n) (g n) a')
      ((phaseTurn_mem_gaugeGroup (hθ n) (hg n) a').1.comp contMDiff_snd)
        fun _ ↦ (phaseTurn_mem_gaugeGroup (hθ n) (hg n) a').2
  obtain ⟨G, hG, hlim⟩ := exists_limit_of_isSupCauchy hc (fun n ↦ contMDiff_cylinderField (hr n)) hU
    (isClosed_Icc.prod isClosed_univ) (prod_mono_left (Icc_subset_Ioo ha hb)) h4
  have hw : IsSmoothFamily fun t ↦ ((fun y ↦ (G (t, y)).1, fun y ↦ (G (t, y)).2) :
      MonopoleFloer.Field Y) :=
    ⟨(ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp hG,
      (ContinuousLinearMap.snd ℝ (Fin 3 → ℝ) ℍ[ℝ]).contMDiff.comp hG⟩
  exact ⟨_, hw, tendsToPath_of_isSupClose he hr hw fun c hc d hd k ↦
    hlim k _ (prod_mono_left (Icc_subset_Icc hc.1 hd.2)) (isCompact_Icc.prod isCompact_univ)⟩

end FurtherProofs.MonopoleKnot
