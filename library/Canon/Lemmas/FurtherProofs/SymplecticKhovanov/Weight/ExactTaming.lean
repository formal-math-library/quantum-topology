/-
Bounds for strips that are tamed off one point.
-/
import Canon.Lemmas.FloerAnalysis.CPT.BoundedStrip
import Canon.Lemmas.FloerAnalysis.REG.Removal.GradientDecay
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.Primitives
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.CutoffEnergy
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.Cutoffs
import Canon.Lemmas.FurtherProofs.SymplecticKhovanov.Weight.PartBounds

/-!
# Strips that are tamed off one point

On a part of a manifold let an exact form tame the structures.  Strips that lie in this part off a
small neighbourhood of one point have bounded energy there, uniformly in the point and the strip.
If their derivatives near the point are bounded, all their derivatives are, and so is the whole
energy.

## Main definitions

* `SeidelSmith.IsExactTaming T₀ T₁ J e θ g₀ g₁ K`: an exact form that tames on a compact set.

## Main results

* `SeidelSmith.IsExactTaming.exists_energy_le`: the energy off the point.
* `SeidelSmith.IsExactTaming.exists_isBoundedStrip`: bounds for the whole strip.
-/

open Set Metric HeegaardFloer FloerAnalysis MeasureTheory
open scoped Manifold ContDiff Topology ENNReal

noncomputable section

namespace SeidelSmith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X] {W V : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {T₀ T₁ K : Set X}
  {J : EndomorphismPath 𝓘(ℝ, E) X} {e : X → W} {θ : W → W →L[ℝ] ℝ} {g₀ g₁ : W → ℝ}

/-- Read by the map `e`, the one-form `θ` tames the structures `J` on the compact set `K`, and it
restricts to the two subsets as the differentials of `g₀` and `g₁`. -/
structure IsExactTaming (T₀ T₁ : Set X) (J : EndomorphismPath 𝓘(ℝ, E) X) (e : X → W)
    (θ : W → W →L[ℝ] ℝ) (g₀ g₁ : W → ℝ) (K : Set X) : Prop where
  contMDiff : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e
  contDiff_form : ContDiff ℝ ∞ θ
  contDiff_zero : ContDiff ℝ ∞ g₀
  contDiff_one : ContDiff ℝ ∞ g₁
  isPrimitiveOn_zero : IsPrimitiveOn θ g₀ (e '' T₀)
  isPrimitiveOn_one : IsPrimitiveOn θ g₁ (e '' T₁)
  isCompact : IsCompact K
  taming_pos : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ K, ∀ a : TangentSpace 𝓘(ℝ, E) x, a ≠ 0 →
    0 < taming e θ (J s x) a

namespace IsExactTaming

variable (h : IsExactTaming T₀ T₁ J e θ g₀ g₁ K)

include h

omit [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Further coordinates do not matter. -/
theorem prodMk {f : X → V} (hf : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ f) :
    IsExactTaming T₀ T₁ J (fun x => (e x, f x)) (formOnFst θ V) (g₀ ∘ Prod.fst) (g₁ ∘ Prod.fst)
      K := by
  have hp {g : W → ℝ} {T : Set X} (hg : ContDiff ℝ ∞ g) (hT : IsPrimitiveOn θ g (e '' T)) :
      IsPrimitiveOn (formOnFst θ V) (g ∘ Prod.fst) ((fun x => (e x, f x)) '' T) := by
    rintro _ ⟨x, hx, rfl⟩ w hw
    have h1 : w.1 ∈ tangentConeAt ℝ (e '' T) (e x) :=
      tangentConeAt_mono (by rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩; exact mem_image_of_mem e hy)
        ((hasFDerivWithinAt_fst (𝕜 := ℝ) (p := (e x, f x))).mapsTo_tangent_cone hw)
    rw [((hg.differentiable (by simp) (e x)).hasFDerivAt.comp (e x, f x) hasFDerivAt_fst).fderiv]
    exact hT _ (mem_image_of_mem e hx) _ h1
  refine ⟨h.contMDiff.prodMk_space hf, (h.contDiff_form.comp contDiff_fst).clm_comp contDiff_const,
    h.contDiff_zero.comp contDiff_fst, h.contDiff_one.comp contDiff_fst,
    hp h.contDiff_zero h.isPrimitiveOn_zero, hp h.contDiff_one h.isPrimitiveOn_one, h.isCompact,
    fun s hs x hx a ha => ?_⟩
  have hd := fun a : TangentSpace 𝓘(ℝ, E) x => derivAt_prodMk
    ((h.contMDiff x).mdifferentiableAt (by simp)) ((hf x).mdifferentiableAt (by simp)) a
  rw [taming, curl_formOnFst (h.contDiff_form.of_le (by simp)), hd, hd]
  exact h.taming_pos s hs x hx a ha

variable [FiniteDimensional ℝ E] (hJ : IsAlmostComplexPath 𝓘(ℝ, E) J)

include hJ

/-- **The energy off one point** is bounded, uniformly in the point, the radius and the strip. -/
theorem exists_energy_le : ∃ A : ℝ, 0 ≤ A ∧ ∀ ε > 0, ∀ b v,
    IsStripSolution T₀ T₁ (fun z => J z.1) (closedBall b ε)ᶜ v →
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, z ∉ closedBall b ε → v z ∈ K) →
      ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ \ ball b (2 * ε), ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2) ≤
        ENNReal.ofReal A := by
  obtain ⟨C, hC, hCJ⟩ := exists_taming_le h.contMDiff (h.contDiff_form.of_le (by simp)) hJ
    h.isCompact h.taming_pos
  obtain ⟨A, hA, hmain⟩ := exists_cutoff_energy_le h.contMDiff (h.contDiff_form.of_le (by simp))
    (h.contDiff_zero.of_le (by simp)) (h.contDiff_one.of_le (by simp)) h.isPrimitiveOn_zero
    h.isPrimitiveOn_one h.isCompact hC
  obtain ⟨M, hM, hheight⟩ := exists_isCutoff_height
  obtain ⟨N, hN, hpoint⟩ := exists_isCutoff_point
  set B : ℝ≥0∞ := ENNReal.ofReal A * (2 * M + 2 * N) with hB
  have hBt : B ≠ ⊤ := by finiteness
  refine ⟨B.toReal, ENNReal.toReal_nonneg, fun ε hε b v hv hvK => ?_⟩
  rw [ENNReal.ofReal_toReal hBt]
  obtain ⟨χ, hχ, hχ0, hχ1⟩ := hpoint b ε hε
  set S : ℕ → Set (ℝ × ℝ) := fun m =>
    (Ioo (0 : ℝ) 1 ×ˢ univ \ ball b (2 * ε)) ∩ {z | |z.2| ≤ m + 1} with hS
  have hSu : (Ioo (0 : ℝ) 1 ×ˢ univ \ ball b (2 * ε)) = ⋃ m, S m := by
    refine subset_antisymm (fun z hz => ?_) (iUnion_subset fun m => inter_subset_left)
    obtain ⟨m, hm⟩ := exists_nat_ge |z.2|
    exact mem_iUnion.2 ⟨m, hz, show |z.2| ≤ (m : ℝ) + 1 by linarith⟩
  have hmono : Monotone S := fun i j hij => inter_subset_inter_right _ fun z hz => by
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact (show |z.2| ≤ (i : ℝ) + 1 from hz).trans (by linarith)
  rw [hSu, setLIntegral_iUnion_of_directed _ hmono.directed_le]
  refine iSup_le fun m => ?_
  obtain ⟨η, hη, hη1, hη0⟩ := hheight (m + 1) (by linarith [m.cast_nonneg (α := ℝ)])
  have hms : MeasurableSet (S m) := ((measurableSet_Ioo.prod .univ).diff measurableSet_ball).inter
    (measurableSet_le continuous_snd.abs.measurable measurable_const)
  have hsupp : tsupport (η * χ) ⊆ (closedBall b ε)ᶜ := by
    have h1 : tsupport (η * χ) ⊆ (ball b (3 / 2 * ε))ᶜ :=
      closure_minimal (fun z hz hzb => hz (by simp [hχ0 z (ball_subset_closedBall hzb)]))
        isOpen_ball.isClosed_compl
    exact h1.trans (compl_subset_compl.2 (closedBall_subset_ball (by linarith)))
  calc ∫⁻ z in S m, ENNReal.ofReal (‖fderiv ℝ (e ∘ v) z‖ ^ 2)
      = ∫⁻ z in S m, ENNReal.ofReal ((η * χ) z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) :=
        setLIntegral_congr_fun hms fun z hz => by simp [hη1 z hz.2, hχ1 z hz.1.2]
    _ ≤ ∫⁻ z in Ioo (0 : ℝ) 1 ×ˢ univ,
          ENNReal.ofReal ((η * χ) z ^ 2 * ‖fderiv ℝ (e ∘ v) z‖ ^ 2) :=
        lintegral_mono_set fun z hz => hz.1.1
    _ ≤ _ := hmain hv (fun z hz a => hJ.1 z.1 hz.1 _ a) (fun z hz => hvK z hz.1 hz.2)
        (fun z hz a => hCJ z.1 hz.1.1 _ (hvK z hz.1 hz.2) a) (hη.mul hχ) (L := 2 * (m + 1))
        (fun z hz => by simp [hη0 z hz]) (inter_subset_left.trans hsupp)

/-- **Bounds for the whole strip**, if the derivatives near the point are bounded. -/
theorem exists_isBoundedStrip {ε : ℝ} (hε : 0 < ε) {f : X → V}
    (hT : IsStripTarget (E := E) T₀ T₁ f)
    (hJ' : IsStructureFamily T₀ T₁ fun (_ : Unit) z => J z.1) {K' : Set X} (hK' : IsCompact K')
    (B : ℝ) : ∃ A : ℝ, 0 ≤ A ∧ ∃ C : ℕ → ℝ, ∀ b v,
      IsStripSolution T₀ T₁ (fun z => J z.1) univ v →
      (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, v z ∈ K' ∧ (z ∉ closedBall b ε → v z ∈ K)) →
      (∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ, z ∈ closedBall b (4 * ε) → ‖fderiv ℝ (f ∘ v) z‖ ≤ B) →
        IsBoundedStrip T₀ T₁ f J A C v := by
  have h' := h.prodMk hT.contMDiff
  set F : X → W × V := fun x => (e x, f x)
  let ι := {p : (ℝ × ℝ) × (ℝ × ℝ → X) // IsStripSolution T₀ T₁ (fun z => J z.1) univ p.2 ∧
    (∀ z ∈ Icc (0 : ℝ) 1 ×ˢ univ, p.2 z ∈ K' ∧ (z ∉ closedBall p.1 ε → p.2 z ∈ K)) ∧
    ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ univ, z ∈ closedBall p.1 (4 * ε) → ‖fderiv ℝ (f ∘ p.2) z‖ ≤ B}
  have hle (i : ι) (z : ℝ × ℝ) (hz : z ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ)) :
      ENNReal.ofReal (‖fderiv ℝ (f ∘ i.1.2) z‖ ^ 2) ≤
        ENNReal.ofReal (‖fderiv ℝ (F ∘ i.1.2) z‖ ^ 2) := by
    have h1 : DifferentiableAt ℝ (F ∘ i.1.2) z := MDifferentiableAt.differentiableAt
      (((h'.contMDiff _).mdifferentiableAt (by simp)).comp z
        (i.2.1.mdifferentiableAt ⟨trivial, hz⟩))
    have h2 : fderiv ℝ (f ∘ i.1.2) z = (ContinuousLinearMap.snd ℝ W V).comp
        (fderiv ℝ (F ∘ i.1.2) z) := (hasFDerivAt_snd.comp z h1.hasFDerivAt).fderiv
    refine ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) ?_ 2)
    rw [h2]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_snd_le ℝ W V))
  have hsol (i : ι) : IsStripSolution T₀ T₁ (fun z => J z.1) (closedBall i.1.1 ε)ᶜ i.1.2 :=
    i.2.1.mono isClosed_closedBall.isOpen_compl (subset_univ _)
  -- the energy of squares near the point
  have hnear (i : ι) {z : ℝ × ℝ} {s : ℝ} (hs : closedBall z s ⊆ closedBall i.1.1 (4 * ε)) :
      ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
        ENNReal.ofReal (‖fderiv ℝ (f ∘ i.1.2) w‖ ^ 2) ≤
          ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (2 * s) ^ 2 := by
    have hm : MeasurableSet (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s) :=
      (measurableSet_Ioo.prod .univ).inter measurableSet_closedBall
    have hvol : volume (closedBall z s) = ENNReal.ofReal (2 * s) ^ 2 := by
      rw [← closedBall_prod_same, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_closedBall,
        Real.volume_closedBall, sq]
    calc ∫⁻ w in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s,
          ENNReal.ofReal (‖fderiv ℝ (f ∘ i.1.2) w‖ ^ 2)
        ≤ ∫⁻ _ in Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s, ENNReal.ofReal (B ^ 2) :=
          setLIntegral_mono' hm fun w hw => ENNReal.ofReal_le_ofReal
            (pow_le_pow_left₀ (norm_nonneg _) (i.2.2.2 w hw.1 (hs hw.2)) 2)
      _ = ENNReal.ofReal (B ^ 2) * volume (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall z s) :=
          setLIntegral_const _ _
      _ ≤ _ := by
          rw [← hvol]
          gcongr
          exact inter_subset_right
  obtain ⟨C₀, hC₀, hCJ⟩ := exists_taming_le h'.contMDiff (h'.contDiff_form.of_le (by simp)) hJ
    h'.isCompact h'.taming_pos
  choose C hC using exists_deriv_bound_of_small_energy (D := fun _ : ι => univ)
    (v := fun i : ι => i.1.2) hT (hJ'.comp fun _ : ι => ()) (fun i => i.2.1) hK'
    (fun i z hz => (i.2.2.1 z hz.2).1) (fun η hη => by
      obtain ⟨r₀, hr₀, hsmall⟩ := exists_small_energy_on_parts h'.contMDiff
        (h'.contDiff_form.of_le (by simp)) (h'.contDiff_zero.of_le (WithTop.coe_le_coe.2 le_top))
        (h'.contDiff_one.of_le (WithTop.coe_le_coe.2 le_top)) h'.isPrimitiveOn_zero
        h'.isPrimitiveOn_one (J := fun (_ : ι) z => J z.1) (fun i z hz x a => hJ.1 z.1 hz.1 x a)
        h'.isCompact hC₀ (fun i z hz x hx a => hCJ z.1 hz.1 x hx a) hsol
        (fun i z hz => (i.2.2.1 z hz.2).2 hz.1) hη hε
      have hB : 0 < 2 * (|B| + 1) := by positivity
      refine ⟨min r₀ (min ε (√η / (2 * (|B| + 1)))), by positivity, fun i z hz s hs _ => ?_⟩
      have hs1 := hs.trans (min_le_left _ _)
      have hs2 := hs.trans ((min_le_right _ _).trans (min_le_left _ _))
      have hs3 := hs.trans ((min_le_right _ _).trans (min_le_right _ _))
      by_cases hzb : z ∈ closedBall i.1.1 (3 * ε)
      · refine (hnear i (closedBall_subset_closedBall' (by
          linarith [mem_closedBall.1 hzb]))).trans ?_
        rcases le_total s 0 with h0 | h0
        · rw [ENNReal.ofReal_of_nonpos (by linarith : 2 * s ≤ 0)]
          simp
        rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (sq_nonneg B), ← mul_pow,
          ← sq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * s)]
        refine ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (by positivity) ?_ 2).trans_eq
          (Real.sq_sqrt hη.le))
        rw [le_div_iff₀ hB] at hs3
        nlinarith [abs_nonneg B]
      · refine (setLIntegral_mono' ((measurableSet_Ioo.prod .univ).inter measurableSet_closedBall)
          fun w hw => hle i w hw.1).trans (hsmall i z hz (fun w hw hwb => hzb ?_) s hs1)
        rw [mem_closedBall] at hw hwb ⊢
        linarith [dist_triangle_left z i.1.1 w]) one_pos
  obtain ⟨A, hA, henergy⟩ := h'.exists_energy_le hJ
  refine ⟨A + B ^ 2 * (8 * ε) ^ 2, by positivity, C, fun b v hv hvK hvB => ?_⟩
  let i : ι := ⟨(b, v), hv, hvK, hvB⟩
  refine ⟨hv, ?_, fun k z hz => hC k i z hz (subset_univ _)⟩
  have hS : Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ) ⊆ (Ioo (0 : ℝ) 1 ×ˢ univ \ ball b (2 * ε)) ∪
      (Ioo (0 : ℝ) 1 ×ˢ univ ∩ closedBall b (4 * ε)) := fun z hz => by
    by_cases hzb : z ∈ ball b (2 * ε)
    · exact .inr ⟨hz, (ball_subset_closedBall.trans
        (closedBall_subset_closedBall (by linarith))) hzb⟩
    · exact .inl ⟨hz, hzb⟩
  refine (lintegral_mono_set hS).trans ((lintegral_union_le _ _ _).trans ?_)
  have h8 : ENNReal.ofReal (B ^ 2 * (8 * ε) ^ 2) =
      ENNReal.ofReal (B ^ 2) * ENNReal.ofReal (2 * (4 * ε)) ^ 2 := by
    rw [ENNReal.ofReal_mul (sq_nonneg B), ← ENNReal.ofReal_pow (by positivity)]
    ring_nf
  rw [ENNReal.ofReal_add hA (by positivity), h8]
  refine add_le_add ?_ (hnear i subset_rfl)
  exact (setLIntegral_mono' ((measurableSet_Ioo.prod .univ).diff measurableSet_ball)
    fun w hw => hle i w hw.1).trans (henergy ε hε b v (hsol i) fun z hz => (hvK z hz).2)

end IsExactTaming

end SeidelSmith
