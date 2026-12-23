/-
A slab in the window of a sheet on a piece is a product.
-/
import Canon.Lemmas.FloerLinks.Detection.Doubled.Slope
import Canon.Lemmas.FloerLinks.Detection.Proofs.Doubled.Frames
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabModelPiece
import Canon.Lemmas.FloerLinks.Detection.Proofs.Lattice.Splitting.SlabProduct

/-!
# A slab in the window is a product

With the facts of the window round a slab and a multiple of the height of the piece as height, all
doubled maps up to four times the width are sheets, and the height of the slab has frames against
the cut along the two outer copies.  The multiple is so large that off the edge the side of the
sheet decides the suture function of this cut.

## Main results

* `FloerLinks.Lattice.isCompact_slabWindow`
* `FloerLinks.Lattice.isProductAt_of_slabWindow`
-/

noncomputable section

open Set Function Filter Topology Canon.Sutured FloerLinks.Detection
open Grid.Cubical (Plane)
open Canon (SphereThree)
open scoped Manifold ContDiff

namespace FloerLinks.Lattice

variable {P : Piece SphereThree} {φ : SphereThree → ℂ} {g : Space → ℂ} {δ : ℝ} {O : Set Space}

/-- The window round a slab is compact. -/
theorem isCompact_slabWindow (hφ : P.IsSheet φ) (hδ : 0 < δ) (hδ₁ : 4 * δ < 1)
    (hpole : P.height SphereThree.northPole ≠ 0) (hO : IsOpen O)
    (hsub : ∀ y, 0 ≤ P.height (Canon.toSphereThree y) → y ∈ O) (hg : ContDiffOn ℝ ∞ g O)
    (heq : ∀ y, 0 ≤ P.height (Canon.toSphereThree y) → φ (Canon.toSphereThree y) = g y)
    (hfar : ∃ r, ∀ y, 0 ≤ P.height (Canon.toSphereThree y) → r < ‖y‖ → 9 * δ ≤ ‖g y - 1‖) :
    IsCompact (slabWindow g δ P.height) := by
  have hc := hφ.contMDiff.continuous
  set K : Set SphereThree := P.side ∩ ({x | 0 ≤ (φ x).re} ∩ {x | |(φ x).im| ≤ 4 * δ})
  have hK : IsCompact K := P.isCompact_side.inter_right
    ((isClosed_le continuous_const (Complex.continuous_re.comp hc)).inter
      (isClosed_le (Complex.continuous_im.comp hc).abs continuous_const))
  have hmem : ∀ x ∈ K, ∃ y ∈ slabWindow g δ P.height, Canon.toSphereThree y = x :=
    fun x ⟨h₁, h₂, h₃⟩ => by
      obtain ⟨y, hy, e, -⟩ :=
        exists_mem_slabWindow hφ hδ hδ₁ hpole hO hsub hg heq hfar h₁ h₂ h₃
      exact ⟨y, hy, e⟩
  have he : Canon.toSphereThree ⁻¹' K = slabWindow g δ P.height := Set.ext fun y => by
    refine ⟨fun h => ?_, fun ⟨h₁, h₂, h₃⟩ => ?_⟩
    · obtain ⟨z, hz, e⟩ := hmem _ h
      rwa [← Canon.isOpenEmbedding_toSphereThree.injective e]
    · refine ⟨h₁, ?_, ?_⟩
      · show 0 ≤ (φ (Canon.toSphereThree y)).re
        rw [heq y h₁]
        exact h₂.le
      · show |(φ (Canon.toSphereThree y)).im| ≤ 4 * δ
        rw [heq y h₁]
        exact h₃
  exact he ▸ Canon.isOpenEmbedding_toSphereThree.isEmbedding.isInducing.isCompact_preimage' hK
    fun x hx => let ⟨y, _, e⟩ := hmem x hx; ⟨y, e⟩

/-- A continuous function positive at the points of a compact set where a nonnegative one vanishes
is positive where that one is small. -/
theorem exists_pos_of_pos_at_zero {K : Set Space} (hK : IsCompact K) {H A : Space → ℝ}
    (hH : Continuous H) (hA : ContinuousOn A K) (h0 : ∀ y ∈ K, 0 ≤ H y)
    (hpos : ∀ y ∈ K, H y = 0 → 0 < A y) : ∃ η > (0 : ℝ), ∀ y ∈ K, H y < η → 0 < A y := by
  have hS : IsCompact (K ∩ A ⁻¹' Iic 0) := hK.of_isClosed_subset
    (hA.preimage_isClosed_of_isClosed hK.isClosed isClosed_Iic) inter_subset_left
  obtain ⟨η, hη, hmin⟩ := hS.exists_forall_le' hH.continuousOn fun y hy =>
    (h0 y hy.1).lt_of_ne' fun h => (hpos y hy.1 h).not_ge hy.2
  exact ⟨η, hη, fun y hy hlt => not_le.1 fun h => (hmin y ⟨hy, h⟩).not_gt hlt⟩

/-- **A slab in the window of a sheet is a product.** -/
theorem isProductAt_of_slabWindow {N : ℕ} {κ : ℝ} {L : Layout} {c : Grid.Cubical.Vertex}
    (hf : P.filled = ∅) (hφ : P.IsSheet φ) (e : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree)
    {H : SphereThree → ℝ} (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H)
    (hreg : ∀ x, H x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) H x ≠ 0)
    (hside : e '' P.side = {x | 0 ≤ H x}) (hpole : H SphereThree.northPole ≠ 0)
    (hδ : 0 < δ) (hδ₁ : 8 * δ ≤ 1) (hO : IsOpen O)
    (hsub : ∀ y, 0 ≤ H (Canon.toSphereThree y) → y ∈ O) (hg : ContDiffOn ℝ ∞ g O)
    (heq : ∀ y, 0 ≤ H (Canon.toSphereThree y) → φ (e.symm (Canon.toSphereThree y)) = g y)
    (hfar : ∃ r, ∀ y, 0 ≤ H (Canon.toSphereThree y) → r < ‖y‖ → 9 * δ ≤ ‖g y - 1‖)
    {u : SphereThree → ℝ} (hu : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ u)
    (hu0 : ∀ x, u x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) u x ≠ 0)
    (hupole : u SphereThree.northPole < 0)
    (hwin : IsSlabWindow g δ H (fun x => P.sign (e.symm x)) u fun y b => IsPureAt N κ L y b)
    {x₀ : SphereThree} (hx₀ : 0 ≤ u x₀)
    (hroundedSide : roundedSide N κ L.sheets c = connectedComponentIn {x | 0 ≤ u x} x₀)
    (hedge : frontier (roundedSide N κ L.sheets c) =
      connectedComponentIn {x | 0 ≤ u x} x₀ ∩ {x | u x = 0}) :
    IsProductAt N κ L c := by
  set π : Space → SphereThree := Canon.toSphereThree
  set φ' : SphereThree → ℂ := φ ∘ e.symm
  set T : SphereThree → ℝ := fun x => P.sign (e.symm x)
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ T := P.contMDiff_sign.comp e.symm.contMDiff
  have hπ : ContMDiff (𝓡 3) (𝓡 3) ∞ π := Canon.contMDiff_toSphereThree
  have hΔ : 0 < 4 * δ := by linarith
  have hΔ₁ : 4 * δ < 1 := by linarith
  have hΔsq : (4 * δ) ^ 2 ≤ 1 := pow_le_one₀ hΔ.le hΔ₁.le
  -- the piece with unit clamp and unit multiple gives the facts in space
  obtain ⟨σ₁, hσ₁⟩ := exists_isClamp one_pos
  obtain ⟨P₀, hP₀H, -, -, hP₀sheet⟩ :=
    exists_modelPiece hf e hH hreg hside hσ₁ le_rfl one_pos
  have hH₀ : P₀.height = H := by simpa using hP₀H
  have hφ₀ : P₀.IsSheet φ' := hP₀sheet hφ
  have hwindow : ∀ x, 0 ≤ H x → 0 ≤ (φ' x).re → |(φ' x).im| ≤ 4 * δ →
      ∃ y ∈ slabWindow g δ H, π y = x ∧ φ' x = g y ∧ ∀ w : Space,
        mvfderiv (𝓡 3) (fun z => (φ' z).im) x (pushForward y w) =
          fderiv ℝ (fun z => (g z).im) y w := fun x h₁ h₂ h₃ => by
    have := exists_mem_slabWindow hφ₀ hδ hΔ₁ (by rwa [hH₀]) hO (by rwa [hH₀]) hg
      (by rw [hH₀]; exact heq) (by rwa [hH₀]) (by rwa [hH₀]) h₂ h₃
    rwa [hH₀] at this
  set W := slabWindow g δ H
  have hW : IsCompact W := by
    have := isCompact_slabWindow hφ₀ hδ hΔ₁ (by rwa [hH₀]) hO (by rwa [hH₀]) hg
      (by rw [hH₀]; exact heq) (by rwa [hH₀])
    rwa [hH₀] at this
  set Hs : Space → ℝ := fun y => H (π y)
  have hHs : ContDiff ℝ ∞ Hs := (hH.comp hπ).contDiff
  have hTs : ContDiff ℝ ∞ fun y => T (π y) := (hT.comp hπ).contDiff
  set F : Space → ℝ := fun y => (φ' (π y)).im
  have hI : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ' z).im :=
    Complex.imCLM.contDiff.contMDiff.comp hφ₀.contMDiff
  have hF : ContDiff ℝ ∞ F := (hI.comp hπ).contDiff
  have hgF : ∀ y ∈ W, F y = (g y).im := fun y hy =>
    congrArg Complex.im (heq y hy.1)
  have hdF : ∀ y ∈ W, fderiv ℝ F y = fderiv ℝ (fun z => (g z).im) y := fun y hy => by
    refine ContinuousLinearMap.ext fun w => ?_
    obtain ⟨z, -, hz, -, hd⟩ := hwindow (π y) hy.1
      (by show 0 ≤ (φ (e.symm (π y))).re; rw [heq y hy.1]; exact hy.2.1.le)
      (by show |F y| ≤ _; rw [hgF y hy]; exact hy.2.2)
    obtain rfl := Canon.isOpenEmbedding_toSphereThree.injective hz
    exact ((spaceDeriv_eq hI z w).trans (hd w) :)
  have hmove : ∀ y ∈ W, ∃ Z, spaceDeriv H y Z = 0 ∧ fderiv ℝ F y Z ≠ 0 := fun y hy => by
    obtain ⟨Z, h₁, h₂⟩ := hwin.regular y hy
    exact ⟨Z, h₁, by rwa [hdF y hy]⟩
  have hdH : ∀ y, Hs y = 0 → ∃ v, spaceDeriv H y v ≠ 0 := fun y h => by
    by_contra! hz
    refine hreg _ h (ContinuousLinearMap.ext fun v => ?_)
    obtain ⟨w, rfl⟩ := exists_pushForward_eq y v
    exact (spaceDeriv_eq hH y w).symm.trans (hz w)
  -- the direction of the axes and where the height grows enough along it
  have : Fintype Plane := ⟨planes, mem_planes⟩
  set axes : Space → Space := fun y => ∑ p : Plane, spaceDeriv H y
    (EuclideanSpace.single (axisIndex p) 1) • EuclideanSpace.single (axisIndex p) 1
  have hdHc : Continuous fun y => spaceDeriv H y := hHs.continuous_fderiv (by simp)
  have hdFc : Continuous fun y => fderiv ℝ F y := hF.continuous_fderiv (by simp)
  have haxes : Continuous axes := continuous_finsetSum _ fun p _ =>
    (hdHc.clm_apply continuous_const).smul continuous_const
  have haxes0 : ∀ y, Hs y = 0 → 0 < spaceDeriv H y (axes y) := fun y h => by
    simp only [axes, map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_pos' (fun p _ => mul_self_nonneg _) ?_
    by_contra! hz
    obtain ⟨v, hv⟩ := hdH y h
    refine hv ?_
    have hall : ∀ i : Fin 3, spaceDeriv H y (EuclideanSpace.single i 1) = 0 := fun i => by
      obtain ⟨p, rfl⟩ : ∃ p, axisIndex p = i := by
        fin_cases i
        exacts [⟨.xz, rfl⟩, ⟨.yz, rfl⟩, ⟨.xy, rfl⟩]
      exact mul_self_eq_zero.1 (le_antisymm (hz p (Finset.mem_univ p)) (mul_self_nonneg _))
    rw [← (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v]
    simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, hall, smul_zero,
      Finset.sum_const_zero]
  have haxesU : ∀ y ∈ W, 0 ≤ spaceDeriv u y (axes y) := fun y hy => by
    simp only [axes, map_sum, map_smul, smul_eq_mul]
    exact Finset.sum_nonneg fun p _ => hwin.follows y hy p
  set K : Set Space := W ∩ {y | |F y| ≤ 3 * δ}
  have hK : IsCompact K := hW.inter_right (isClosed_le hF.continuous.abs continuous_const)
  have hK' : ∀ y ∈ K, |F y| < |4 * δ| := fun y hy => by
    rw [abs_of_pos hΔ]
    linarith [show |F y| ≤ 3 * δ from hy.2]
  have hGd : ∀ f, |f| < |4 * δ| → ContinuousAt (deriv (doubledGauge (4 * δ))) f ∧
      ContinuousAt (deriv (doubledSlope (4 * δ))) f := fun f =>
    continuousAt_deriv_doubled hΔ.ne' hΔsq
  have hGc := continuous_doubledGauge hΔ.ne'
  have hSc : ∀ f, |f| < |4 * δ| → ContinuousAt (doubledSlope (4 * δ)) f := fun f hf =>
    (continuousOn_doubledSlope hΔsq).continuousAt
      ((isOpen_lt continuous_abs continuous_const).mem_nhds hf)
  have hslope : ∀ f, |f| < |4 * δ| → f ≠ 0 → 0 < f * doubledSlope (4 * δ) f := fun f =>
    mul_doubledSlope_pos hΔsq
  have hgauge : ∀ f, |f| < 4 * δ → 0 < doubledGauge (4 * δ) f := fun f hf =>
    (doubledGauge_bounds hΔ hΔsq hf).1
  set A₁ : Space → ℝ := fun y => doubledGauge (4 * δ) (F y) * spaceDeriv H y (axes y) +
    Hs y * (fderiv ℝ F y (axes y) * deriv (doubledGauge (4 * δ)) (F y))
  set A₂ : Space → ℝ := fun y => F y * (doubledSlope (4 * δ) (F y) * spaceDeriv H y (axes y) +
    Hs y * (fderiv ℝ F y (axes y) * deriv (doubledSlope (4 * δ)) (F y)))
  obtain ⟨η₀, hη₀, hη₀'⟩ := exists_pos_of_pos_at_zero hW hHs.continuous
    (A := fun y => spaceDeriv H y (axes y)) (hdHc.clm_apply haxes).continuousOn
    (fun y hy => hy.1) fun y _ h => haxes0 y h
  obtain ⟨η₁, hη₁, hη₁'⟩ := exists_pos_of_pos_at_zero hK hHs.continuous (A := A₁)
    (fun y hy => (((hGc.comp hF.continuous).mul (hdHc.clm_apply haxes)).continuousAt.add
      (hHs.continuous.continuousAt.mul ((hdFc.clm_apply haxes).continuousAt.mul
        (ContinuousAt.comp (f := F) (hGd _ (hK' y hy)).1
          hF.continuous.continuousAt)))).continuousWithinAt)
    (fun y hy => hy.1.1) fun y hy h => by
      simp only [A₁, h, zero_mul, add_zero]
      exact mul_pos (hgauge _ ((hK' y hy).trans_eq (abs_of_pos hΔ))) (haxes0 y h)
  obtain ⟨η₂, hη₂, hη₂'⟩ := exists_pos_of_pos_at_zero
    (hK.inter_right (isClosed_le continuous_const hF.continuous.abs : IsClosed {y | δ / 4 ≤ |F y|}))
    hHs.continuous (A := A₂)
    (fun y hy => (hF.continuous.continuousAt.mul
      (((ContinuousAt.comp (f := F) (hSc _ (hK' y hy.1)) hF.continuous.continuousAt).mul
          (hdHc.clm_apply haxes).continuousAt).add
        (hHs.continuous.continuousAt.mul ((hdFc.clm_apply haxes).continuousAt.mul
          (ContinuousAt.comp (f := F) (hGd _ (hK' y hy.1)).2
            hF.continuous.continuousAt))))).continuousWithinAt)
    (fun y hy => hy.1.1.1) fun y hy h => by
      simp only [A₂, h, zero_mul, add_zero, ← mul_assoc]
      refine mul_pos (hslope _ (hK' y hy.1) fun h0 => ?_) (haxes0 y h)
      have : δ / 4 ≤ |F y| := hy.2
      rw [h0, abs_zero] at this
      linarith
  -- the open set where the map is straight
  set V : Set Space := interior {z | z ∈ W → ∃ X X', 0 ≤ spaceDeriv u z X ∧
    0 < spaceDeriv H z X ∧ fderiv ℝ F z X = 0 ∧ spaceDeriv u z X' = 0 ∧ spaceDeriv H z X' = 0 ∧
    fderiv ℝ F z X' = 0 ∧ 0 < spaceDeriv T z X'}
  have hV : ∀ y ∈ W, Hs y = 0 → T (π y) = 0 → y ∈ V := fun y hy h₁ h₂ => by
    refine mem_interior_iff_mem_nhds.2 ((hwin.straight y hy h₁ h₂).mono fun z hz hzW => ?_)
    obtain ⟨X, X', h⟩ := hz hzW
    exact ⟨X, X', by rwa [hdF z hzW]⟩
  obtain ⟨m, hm, hm'⟩ := (hW.diff isOpen_interior (t := V)).exists_forall_le'
    (f := fun y => Hs y + |T (π y)|) (hHs.continuous.add hTs.continuous.abs).continuousOn
    (a := 0) fun y hy => (add_nonneg hy.1.1 (abs_nonneg _)).lt_of_ne' fun h => by
      obtain ⟨h₁, h₂⟩ := (add_eq_zero_iff_of_nonneg hy.1.1 (abs_nonneg _)).1 h
      exact hy.2 (hV y hy.1 h₁ (abs_eq_zero.1 h₂))
  set a := min (m / 2) 1
  have ha : 0 < a := lt_min (half_pos hm) one_pos
  obtain ⟨σ, hσ⟩ := exists_isClamp ha
  obtain ⟨ηs, hηs, hsigns⟩ := hwin.signs
  set η := min (min (min η₀ η₁) (min η₂ (m / 2))) ηs
  have hη : 0 < η := lt_min (lt_min (lt_min hη₀ hη₁) (lt_min hη₂ (half_pos hm))) hηs
  -- how large the multiple is
  set s₀ := doubledSlope (4 * δ) (δ / 4)
  have hs₀ : 0 < s₀ := pos_of_mul_pos_right (hslope (δ / 4)
    (by rw [abs_of_pos hΔ, abs_of_pos (by linarith)]; linarith) (by positivity)) (by linarith)
  have hsle : ∀ f, δ / 4 ≤ |f| → |f| < 4 * δ → s₀ ≤ |doubledSlope (4 * δ) f| := fun f =>
    le_abs_doubledSlope hΔsq (by linarith)
  set Λ := 5 / (η * s₀)
  have hΛ : 0 < Λ := div_pos (by norm_num) (mul_pos hη hs₀)
  have hΛη : 4 < Λ * η * s₀ := by
    rw [show Λ * η * s₀ = 5 by simp only [Λ]; field_simp]
    norm_num
  obtain ⟨P₁, hP₁H, hP₁T, hf₁, hP₁sheet⟩ :=
    exists_modelPiece hf e hH hreg hside hσ (min_le_right _ _) hΛ
  have hφ' : P₁.IsSheet φ' := hP₁sheet hφ
  have hI₁ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun z => (φ' z).im := hI
  have h4 : (0 : ℝ) < 4 / a := div_pos four_pos ha
  have hpos₁ : ∀ x, 0 ≤ P₁.height x ↔ 0 ≤ H x := fun x => by
    rw [hP₁H]
    exact mul_nonneg_iff_of_pos_left hΛ
  have hdP : ∀ y w, mvfderiv (𝓡 3) P₁.height (π y) (pushForward y w) = Λ * spaceDeriv H y w := by
    intro y w
    rw [← spaceDeriv_eq P₁.isCompactSide.contMDiff, hP₁H]
    exact DFunLike.congr_fun ((hHs.differentiable (by simp) y).hasFDerivAt.const_mul Λ).fderiv w
  have hdT : ∀ y w, mvfderiv (𝓡 3) P₁.sign (π y) (pushForward y w) =
      4 / a * (deriv σ (T (π y)) * spaceDeriv T y w) := by
    intro y w
    rw [← spaceDeriv_eq P₁.contMDiff_sign, hP₁T]
    exact DFunLike.congr_fun (((hσ.contDiff.differentiable (by simp) _).hasDerivAt
      |>.comp_hasFDerivAt y (hTs.differentiable (by simp) y).hasFDerivAt).const_mul
        (4 / a)).fderiv w
  have hdu : ∀ y w, mvfderiv (𝓡 3) u (π y) (pushForward y w) = spaceDeriv u y w := fun y w =>
    (spaceDeriv_eq hu y w).symm
  have hdI : ∀ y w, mvfderiv (𝓡 3) (fun z => (φ' z).im) (π y) (pushForward y w) =
      fderiv ℝ F y w := fun y w => (spaceDeriv_eq hI y w).symm
  have hstraight : ∀ y ∈ W, Hs y < η → |T (π y)| < a → y ∈ V := fun y hy h₁ h₂ => by
    by_contra hn
    have := hm' y ⟨hy, hn⟩
    have : η ≤ m / 2 :=
      (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
    linarith [min_le_left (m / 2) 1, show a = min (m / 2) 1 from rfl]
  -- every smaller width gives a sheet
  have hsheets : ∀ d ∈ Ioc 0 (4 * δ), P₁.IsSheet (doubledMap d ∘ φ') := fun d hd => by
    have hd₁ : d ^ 2 < 1 := pow_lt_one₀ hd.1.le (hd.2.trans_lt hΔ₁) two_ne_zero
    have hin : ∀ x, 0 ≤ P₁.height x → (φ' x).re = doubledEnd d → ∃ y ∈ W, π y = x :=
      fun x hx hre => by
      have hn := hφ'.norm_eq_one x hx
      have hd' : |(φ' x).im| = d := by
        have h : (φ' x).re * (φ' x).re + (φ' x).im * (φ' x).im = 1 := by
          rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hn, one_pow]
        rw [← Real.sqrt_sq hd.1.le, ← Real.sqrt_sq_eq_abs]
        congr 1
        have : (φ' x).re * (φ' x).re = 1 - d ^ 2 := by
          rw [hre, doubledEnd, Real.mul_self_sqrt (by linarith)]
        linarith
      obtain ⟨y, hy, hyx, -⟩ := hwindow x ((hpos₁ x).1 hx) (hre ▸ doubledEnd_nonneg d)
        (hd'.trans_le hd.2)
      exact ⟨y, hy, hyx⟩
    have hmd : ∀ {G : SphereThree → ℝ}, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G → ∀ x,
        MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G x := fun hG x => (hG x).mdifferentiableAt (by simp)
    refine isSheet_doubled hφ' hf₁ hd.1.ne' hd₁ (fun x hx hre => ?_) (fun x hx hre => ?_)
      fun x hx hs hre => ?_
    · obtain ⟨y, hy, rfl⟩ := hin x hx hre
      obtain ⟨Z, -, hZ⟩ := hmove y hy
      exact ⟨pushForward y Z, by rwa [hdI]⟩
    · obtain ⟨y, hy, rfl⟩ := hin x hx.ge hre
      obtain ⟨Z, hZH, hZ⟩ := hmove y hy
      have hy0 : Hs y = 0 := (mul_eq_zero_iff_left hΛ.ne').1 (by simpa [hP₁H] using hx)
      obtain ⟨v, hv⟩ := hdH y hy0
      refine (Canon.surjective_mfderiv_pair_iff (hmd P₁.isCompactSide.contMDiff _)
        (hmd hI _)).2 fun p q => ?_
      set s := p / (Λ * spaceDeriv H y v)
      set t := (q - s * fderiv ℝ F y v) / fderiv ℝ F y Z
      refine ⟨pushForward y (s • v + t • Z), ?_, ?_⟩
      · rw [hdP, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hZH]
        simp only [s]
        field_simp
        ring
      · rw [hdI, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        simp only [t]
        field_simp
        ring
    · obtain ⟨y, hy, rfl⟩ := hin x hx.ge hre
      obtain ⟨Z, hZH, hZ⟩ := hmove y hy
      have hy0 : Hs y = 0 := (mul_eq_zero_iff_left hΛ.ne').1 (by simpa [hP₁H] using hx)
      have hT0 : T (π y) = 0 :=
        (hσ.sign_iff _).2.1 ((mul_eq_zero_iff_left h4.ne').1 (by simpa [hP₁T] using hs))
      obtain ⟨X, X', -, hX, hXF, -, hX'H, hX'F, hX'T⟩ := interior_subset (hV y hy hy0 hT0) hy
      have hσ0 : deriv σ (T (π y)) = 1 := by rw [hT0, hσ.deriv_of_zero]
      intro w
      obtain ⟨p, q, r⟩ := (w : ℝ × ℝ × ℝ)
      set i := p / (Λ * spaceDeriv H y X)
      set k := r / fderiv ℝ F y Z
      set j := (q / (4 / a) - i * spaceDeriv T y X - k * spaceDeriv T y Z) / spaceDeriv T y X'
      refine ⟨pushForward y (i • X + j • X' + k • Z), (mfderiv_pair_apply
        (hmd P₁.isCompactSide.contMDiff _)
        ((hmd P₁.contMDiff_sign _).prodMk_space (hmd hI _)) _).trans (Prod.ext ?_
          ((mfderiv_pair_apply (hmd P₁.contMDiff_sign _) (hmd hI _) _).trans (Prod.ext ?_ ?_)))⟩
      · show mvfderiv (𝓡 3) P₁.height (π y) _ = p
        simp only [hdP, map_add, map_smul, smul_eq_mul, hX'H, hZH, mul_zero, add_zero, i]
        field_simp
      · show mvfderiv (𝓡 3) P₁.sign (π y) _ = q
        simp only [hdT, hσ0, one_mul, map_add, map_smul, smul_eq_mul, j]
        field_simp
        ring
      · show mvfderiv (𝓡 3) (fun z => (φ' z).im) (π y) _ = r
        simp only [hdI, map_add, map_smul, smul_eq_mul, hXF, hX'F, mul_zero, zero_add, k]
        field_simp
  obtain ⟨ε₀, hε₀, hcar⟩ := exists_forall_isLoopCarrier_of_sheets hφ' hf₁
    (δ := 4 * δ) ⟨hΔ, by linarith⟩ hsheets
  have hψ := hsheets (4 * δ) ⟨hΔ, le_rfl⟩
  have hdw : ∀ x ∈ doubledWindow P₁ φ' (4 * δ), ∃ y ∈ W, π y = x ∧ φ' x = g y :=
    fun x ⟨h₁, h₂, h₃⟩ => by
    obtain ⟨y, hy, hyx, hgy, -⟩ := hwindow x ((hpos₁ x).1 h₁) h₂.le h₃.le
    exact ⟨y, hy, hyx, hgy⟩
  have hslab : ∀ x, 0 ≤ u x → ∃ y, π y = x ∧ 0 ≤ Hs y ∧ 0 < (g y).re ∧ |(g y).im| ≤ 2 * δ ∧
      (0 < u x → 0 < Hs y) := fun x hx => by
    obtain ⟨y, rfl⟩ : x ∈ range π := by
      rw [Canon.range_toSphereThree]
      intro h
      rw [show x = SphereThree.northPole from h] at hx
      linarith
    exact ⟨y, rfl, hwin.slab y hx⟩
  have hwin' : ∀ x, 0 ≤ u x → x ∈ doubledWindow P₁ φ' (4 * δ) := fun x hx => by
    obtain ⟨y, rfl, hy, hre, him, -⟩ := hslab x hx
    refine ⟨(hpos₁ _).2 hy, ?_, ?_⟩
    · show 0 < (φ (e.symm (π y))).re
      rwa [heq y hy]
    · show |(φ (e.symm (π y))).im| < 4 * δ
      rw [heq y hy]
      linarith
  have hηH : ∀ {y}, P₁.height (π y) < Λ * η → Hs y < η := fun {y} h => by
    rw [hP₁H] at h
    exact lt_of_mul_lt_mul_left h hΛ.le
  have hSbound : ∀ x, |P₁.sign x| ≤ 4 := fun x => by
    rw [hP₁T, abs_mul, abs_of_pos h4]
    refine (mul_le_mul_of_nonneg_left (hσ.bound _) h4.le).trans ?_
    rw [div_mul_cancel₀ _ ha.ne']
  obtain ⟨ε₁, hε₁, hframes⟩ := exists_width_of_window (u := u) (c₀ := δ / 4) (c := 2 * δ)
    (η := Λ * η) (ρ := 1) hφ' hψ hΔ hΔsq (by linarith) (by linarith) (by linarith)
    (mul_pos hΛ hη) one_pos (fun x hx => ⟨(hwin' x hx.ge).1, hwin' x hx.ge⟩)
    (fun x _ hx => by
      obtain ⟨y, rfl, hy, -, him, -⟩ := hslab x hx.le
      show |(φ (e.symm (π y))).im| ≤ _
      rwa [heq y hy])
    (fun x hx hux hHx => by
      obtain ⟨y, hy, rfl, hgy⟩ := hdw x hx
      have hy0 : 0 < Hs y := pos_of_mul_pos_right (by simpa [hP₁H] using hHx) hΛ.le
      obtain ⟨hf0, Z, hZu, hZH, hZ⟩ := hwin.band y hy hux hy0
      refine ⟨by rwa [hgy], pushForward y Z, by rwa [hdu], by rw [hdP, hZH, mul_zero], ?_⟩
      rwa [hdI, hdF y hy, hgy])
    (fun x hx hHx => by
      obtain ⟨y, hy, rfl, hgy⟩ := hdw x hx
      have hlt := hηH hHx
      have hFg : (φ' (π y)).im = F y := rfl
      have hη₀y := hη₀' y hy (hlt.trans_le ((min_le_left _ _).trans
        ((min_le_left _ _).trans (min_le_left _ _))))
      by_cases hflat : |F y| ≤ 3 * δ
      · have hη₁y := hη₁' y ⟨hy, hflat⟩ (hlt.trans_le ((min_le_left _ _).trans
          ((min_le_left _ _).trans (min_le_right _ _))))
        refine ⟨pushForward y (axes y), by rw [hdu]; exact haxesU y hy,
          by rw [hdP]; exact mul_pos hΛ hη₀y, ?_, fun hc => ?_⟩
        · rw [hdP, hdI, hP₁H, hFg]
          show 0 < doubledGauge (4 * δ) (F y) * (Λ * _) + Λ * Hs y * _
          simp only [A₁] at hη₁y
          linarith [mul_pos hΛ hη₁y]
        · have h := hη₂' y ⟨⟨hy, hflat⟩, hc⟩ (hlt.trans_le ((min_le_left _ _).trans
            ((min_le_right _ _).trans (min_le_left _ _))))
          rw [hdP, hdI, hP₁H, hFg]
          show 0 < F y * (doubledSlope (4 * δ) (F y) * (Λ * _) + Λ * Hs y * _)
          simp only [A₂] at h
          linarith [mul_pos hΛ h]
      · push Not at hflat
        have hsmallF : |F y| < |4 * δ| := hx.2.2.trans_eq (abs_of_pos hΔ).symm
        have hstill := hwin.still y hy (by rw [← hgF y hy]; linarith)
        obtain ⟨Z, hZH, hZ⟩ := hmove y hy
        obtain ⟨v, hv⟩ : ∃ v, 0 < spaceDeriv H y v := ⟨_, hη₀y⟩
        set v' := v - (fderiv ℝ F y v / fderiv ℝ F y Z) • Z
        have hv'H : spaceDeriv H y v' = spaceDeriv H y v := by
          simp [v', hZH]
        have hv'F : fderiv ℝ F y v' = 0 := by
          simp only [v', map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hZ, sub_self]
        refine ⟨pushForward y v', by rw [hdu, hstill]; rfl, by rw [hdP, hv'H]; exact mul_pos hΛ hv,
          ?_, fun _ => ?_⟩
        · rw [hdP, hdI, hv'F, hv'H, zero_mul, mul_zero, add_zero]
          exact mul_pos (hgauge _ hx.2.2) (mul_pos hΛ hv)
        · rw [hdP, hdI, hv'F, hv'H, zero_mul, mul_zero, add_zero, ← mul_assoc, hFg]
          refine mul_pos (hslope _ hsmallF fun h => ?_) (mul_pos hΛ hv)
          rw [h, abs_zero] at hflat
          linarith)
    (fun x hx hHx => by
      obtain ⟨y, hy, rfl, hgy⟩ := hdw x hx
      rcases le_or_gt a |T (π y)| with hbig | hlow
      · refine .inl ⟨ContinuousLinearMap.ext fun v => ?_, ?_⟩
        · obtain ⟨w, rfl⟩ := exists_pushForward_eq y v
          rw [hdT, hσ.deriv_zero _ hbig, zero_mul, mul_zero]
          rfl
        · rw [hP₁T, abs_mul, abs_of_pos h4]
          have := mul_le_mul_of_nonneg_left (hσ.half_le_abs hbig) h4.le
          rw [show 4 / a * (a / 2) = 2 by field_simp; norm_num] at this
          exact le_trans one_le_two this
      · obtain ⟨X, X', hXu, hX, hXF, hX'u, hX'H, hX'F, hX'T⟩ :=
          interior_subset (hstraight y hy (hηH hHx) hlow) hy
        exact .inr ⟨pushForward y X, pushForward y X', by rwa [hdu],
          by rw [hdP]; exact mul_pos hΛ hX, by rw [hdI, hXF], by rw [hdu, hX'u],
          by rw [hdP, hX'H, mul_zero], by rw [hdI, hX'F],
          by rw [hdT]; exact mul_pos h4 (mul_pos (hσ.deriv_pos _ hlow) hX'T)⟩)
    (fun x hx hc => (hSbound x).trans_lt <| hΛη.trans_le <|
      mul_le_mul_of_nonneg_left (hsle _ hc hx.2.2) (mul_pos hΛ hη).le)
  set ε := min ε₀ ε₁
  obtain ⟨hadm, hcarrier⟩ := hcar ε ⟨lt_min hε₀ hε₁, min_le_left _ _⟩
  obtain ⟨hraise, hframe⟩ := hframes ε (min_le_right _ _)
  -- the suture function on the edge of the slab
  have hsign : ∀ y b, π y ∈ frontier (roundedSide N κ L.sheets c) → IsPureAt N κ L y b →
      if b = true then P₁.cutSign (doubledMap (4 * δ) ∘ φ') (π y) < 0
      else 0 < P₁.cutSign (doubledMap (4 * δ) ∘ φ') (π y) := fun y b hy hb => by
    have huy : u (π y) = 0 := (hedge.le hy).2
    have hyW := hwin' _ huy.ge
    have hy0 : 0 ≤ Hs y := (hpos₁ _).1 hyW.1
    rw [(cut_eq_of_mem_window hφ'.norm_eq_one hΔ hΔsq (P' := P₁) hyW).2]
    have hG := hgauge _ hyW.2.2
    obtain ⟨hup, hlow⟩ := hsigns y b huy hb
    have hF' : (φ' (π y)).im = (g y).im := congrArg Complex.im (heq y hy0)
    set f := (φ' (π y)).im
    set s := doubledSlope (4 * δ) f
    rw [hP₁H, hP₁T]
    set t := 4 / a * σ (T (π y))
    show if b = true then doubledGauge (4 * δ) f * (t + Λ * Hs y * s) < 0
      else 0 < doubledGauge (4 * δ) f * (t + Λ * Hs y * s)
    have ht : |t| ≤ 4 := by have := hSbound (π y); rwa [hP₁T] at this
    have hfs : ∀ {f : ℝ}, |f| < 4 * δ →
        (0 < f → 0 < doubledSlope (4 * δ) f) ∧ (f < 0 → doubledSlope (4 * δ) f < 0) :=
      fun {f} hf => ⟨fun h => pos_of_mul_pos_right
        (hslope f (hf.trans_eq (abs_of_pos hΔ).symm) h.ne') h.le,
        fun h => neg_of_mul_pos_right (hslope f (hf.trans_eq (abs_of_pos hΔ).symm) h.ne) h.le⟩
    have hside_t : Hs y < η → if b = true then t < 0 else 0 < t := fun h => by
      have := hlow (h.trans_le (min_le_right _ _))
      obtain ⟨hσ₁, hσ₂⟩ := hσ.sign_iff (T (π y))
      cases b
      · exact mul_pos h4 (hσ₁.2 this)
      · exact mul_neg_of_pos_of_neg h4 (lt_of_le_of_ne (not_lt.1 fun h' => (hσ₁.1 h').not_gt this)
          fun h' => (hσ₂.1 h').not_lt this)
    rcases eq_or_lt_of_le hy0 with h0 | h0
    · have := hside_t (by rw [← h0]; exact hη)
      rw [← h0, mul_zero, zero_mul, add_zero]
      cases b
      exacts [mul_pos hG this, mul_neg_of_pos_of_neg hG this]
    obtain ⟨hfbig, hfside⟩ := hup h0
    rw [← hF'] at hfbig hfside
    rcases lt_or_ge (Hs y) η with hlt | hge
    · have := hside_t hlt
      cases b
      · exact mul_pos hG (add_pos this (mul_pos (mul_pos hΛ h0) ((hfs hyW.2.2).1 hfside)))
      · exact mul_neg_of_pos_of_neg hG (add_neg this
          (mul_neg_of_pos_of_neg (mul_pos hΛ h0) ((hfs hyW.2.2).2 hfside)))
    · have hbig : 4 < Λ * Hs y * |s| := hΛη.trans_le (mul_le_mul
        (mul_le_mul_of_nonneg_left hge hΛ.le) (hsle f hfbig hyW.2.2) hs₀.le (mul_pos hΛ h0).le)
      obtain ⟨ht₁, ht₂⟩ := abs_le.1 ht
      cases b
      · rw [abs_of_pos ((hfs hyW.2.2).1 hfside)] at hbig
        exact mul_pos hG (by linarith)
      · rw [abs_of_neg ((hfs hyW.2.2).2 hfside)] at hbig
        exact mul_neg_of_pos_of_neg hG (by linarith)
  exact isProductAt_of_window hφ' hΔ hΔ₁ hψ hadm hcarrier hu hu0 hwin'
    (fun x hx => by
      obtain ⟨y, rfl, -, -, -, hy⟩ := hslab x hx.le
      rw [hP₁H]
      exact mul_pos hΛ (hy hx))
    hraise hframe hx₀ hroundedSide hedge (fun y hy hb => hsign y true hy hb)
    fun y hy hb => hsign y false hy hb

end FloerLinks.Lattice

end
