import Canon.Bordism.Morse
import Canon.Lemmas.Bordism.CollarGerm
import Canon.Lemmas.Bordism.Proofs.ConnectedHandles.Height
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Bordism.MorseNormalise
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.FiberwiseCritical
import Canon.Lemmas.FurtherProofs.DInvariant.Proofs.Manifold.ShearGeneric

/-!
# Collared adapted Morse functions

An adapted Morse function grows at a positive rate along the half lines of the two collars near
the ends.  Rescaled there and blended with the collar coordinates, it becomes a collared height
with the same critical points and the same indices.

## Main results

* `FurtherProofs.DInvariant.FloerTheory.NegativeDefinite.exists_collared_adapted`: the collared
  function. -/

noncomputable section

open Set Function Filter Manifold FurtherProofs.DInvariant.Manifold

open scoped Manifold ContDiff Topology

namespace FurtherProofs.DInvariant.FloerTheory.NegativeDefinite

variable {m : ℕ} {M N X : BordismB.ClosedOrientedManifold m} {W : BordismB M N}
  {ι : EuclideanHalfSpace 1 × X.carrier → W.carrier}

/-- The unit vector along the half line. -/
@[reducible] private def unitDir : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) :=
  (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), 0)

/-- The derivative along a half line, at positive coordinate. -/
private theorem hasDerivAt_line {φ : EuclideanHalfSpace 1 × X.carrier → ℝ} {s : ℝ} (hs : 0 < s)
    {y : X.carrier} (hd : MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ (halfLineMk s, y)) :
    HasDerivAt (fun t => φ (halfLineMk t, y))
      (mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ (halfLineMk s, y) (unitDir (m := m))) s := by
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) := (PiLp.equivOfUnique 2 ℝ fun _ : Fin 1 => ℝ).symm
  have hγ : HasMFDerivAt 𝓘(ℝ) ((𝓡∂ 1).prod (𝓡 m))
      (fun t : ℝ => ((halfLineMk t, y) : EuclideanHalfSpace 1 × X.carrier)) s
      (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m))) :=
    (hasMFDerivAt_halfLineMk hs).prodMk (hasMFDerivAt_const y s)
  let A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ (halfLineMk s, y)
  have hA : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ (halfLineMk s, y) A := hd.hasMFDerivAt
  have h : HasFDerivAt (fun t => φ (halfLineMk t, y))
      (A.comp (L.prod (0 : ℝ →L[ℝ] EuclideanSpace ℝ (Fin m)))) s :=
    (HasMFDerivAt.comp (g := φ) s hA hγ).hasFDerivAt
  have hL : L 1 = EuclideanSpace.single (0 : Fin 1) (1 : ℝ) := equivOfUnique_symm_eq_single 1
  refine h.hasDerivAt.congr_deriv ?_
  show A (L 1, 0) = A (unitDir (m := m))
  rw [hL]

/-- A point of a collar where the derivative along the half line is non-zero is not critical. -/
private theorem not_crit_of_line (hι : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ ι)
    {f : W.carrier → ℝ} {y : X.carrier} {s d : ℝ} (hs : 0 < s) (hd0 : d ≠ 0)
    (hd : HasDerivAt (fun t => f (ι (halfLineMk t, y))) d s) :
    ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f (ι (halfLineMk s, y)) := by
  rintro ⟨hf, h0⟩
  have hc : HasMFDerivAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) (f ∘ ι) (halfLineMk s, y)
      ((mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (ι (halfLineMk s, y))).comp
        (mfderiv ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ι (halfLineMk s, y))) :=
    hf.hasMFDerivAt.comp _ ((hι _).contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  refine hd0 (hd.unique ?_)
  have h := hasDerivAt_line hs hc.mdifferentiableAt
  rw [hc.mfderiv, h0] at h
  exact h

/-- A non-negative function which vanishes on an end and has no critical point there grows at a
positive rate along the half lines near the end. -/
private theorem exists_growth (hι : IsLocalDiffeomorph ((𝓡∂ 1).prod (𝓡 m)) (𝓡∂ (m + 1)) ∞ ι)
    {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) (hnn : ∀ x, 0 ≤ f x)
    (h0 : ∀ y, f (ι (halfLineMk 0, y)) = 0)
    (hcrit : ∀ y, ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f (ι (halfLineMk 0, y))) :
    ∃ δ κ : ℝ, 0 < δ ∧ 0 < κ ∧ ∀ y, ∀ s ∈ Ioo 0 δ, κ * s ≤ f (ι (halfLineMk s, y)) ∧
      ∃ d, κ ≤ d ∧ HasDerivAt (fun t => f (ι (halfLineMk t, y))) d s := by
  let φ : EuclideanHalfSpace 1 × X.carrier → ℝ := f ∘ ι
  have hφ : ContMDiff ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) ∞ φ := hf.comp hι.contMDiff
  have hφd : ∀ q, MDifferentiableAt ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ q := fun q =>
    (hφ q).mdifferentiableAt (by simp)
  let D : EuclideanHalfSpace 1 × X.carrier → ℝ := fun q =>
    mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ q (unitDir (m := m))
  have hD : Continuous D := by
    have hzero : Continuous fun q : EuclideanHalfSpace 1 × X.carrier =>
        Bundle.zeroSection (EuclideanSpace ℝ (Fin m)) (TangentSpace (𝓡 m)) q.2 :=
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 m) : X.carrier → Type _)
        (IB := 𝓡 m) (n := 0)).continuous.comp continuous_snd
    exact (continuous_mfderiv_apply_of_contMDiff (hφ.of_le (by simp))).comp
      ((contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
        (((tangentBundleModelSpaceHomeomorph (𝓡∂ 1)).symm.continuous.comp
          (continuous_fst.prodMk (continuous_const (y := EuclideanSpace.single 0 1)))).prodMk
            hzero))
  have hline : ∀ y, ∀ {s}, 0 < s →
      HasDerivAt (fun t => f (ι (halfLineMk t, y))) (D (halfLineMk s, y)) s :=
    fun y {s} hs => hasDerivAt_line hs (hφd _)
  have hcont : ∀ y, Continuous fun t => f (ι (halfLineMk t, y)) := fun y =>
    hφ.continuous.comp (continuous_halfLineMk.prodMk continuous_const)
  -- the value at `s` is `s` times a derivative in between
  have hmvt : ∀ y, ∀ {s}, 0 < s → ∃ u ∈ Ioo 0 s,
      f (ι (halfLineMk s, y)) = D (halfLineMk u, y) * s := fun y s hs => by
    obtain ⟨u, hu, e⟩ := exists_hasDerivAt_eq_slope _ (fun t => D (halfLineMk t, y)) hs
      (hcont y).continuousOn fun t ht => hline y ht.1
    exact ⟨u, hu, by rw [e, h0, sub_zero, sub_zero, div_mul_cancel₀ _ hs.ne']⟩
  -- at the end the derivative is positive
  have hend : ∀ y, 0 < D (halfLineMk 0, y) := fun y => by
    refine lt_of_le_of_ne ?_ fun hz => ?_
    · by_contra! hneg
      obtain ⟨u, hu, hsub⟩ := Metric.eventually_nhds_iff.1
        (((hD.comp (continuous_halfLineMk.prodMk continuous_const)).continuousAt
          (x := (0 : ℝ))).eventually (gt_mem_nhds hneg))
      obtain ⟨t, ht, e⟩ := hmvt y (half_pos hu)
      have h1 := hsub (y := t) (by rw [Real.dist_eq, sub_zero, abs_of_pos ht.1]; linarith [ht.2])
      have h2 := hnn (ι (halfLineMk (u / 2), y))
      rw [e] at h2
      exact absurd h2 (not_le.2 (mul_neg_of_neg_of_pos h1 (half_pos hu)))
    · apply hcrit y
      let q : EuclideanHalfSpace 1 × X.carrier := (halfLineMk 0, y)
      let A : EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin m) →L[ℝ] ℝ :=
        mfderiv ((𝓡∂ 1).prod (𝓡 m)) 𝓘(ℝ, ℝ) φ q
      have htan : ∀ u, A (0, u) = 0 := fun u => by
        have hj : HasMFDerivAt (𝓡 m) ((𝓡∂ 1).prod (𝓡 m))
            (fun z : X.carrier => ((halfLineMk 0, z) : EuclideanHalfSpace 1 × X.carrier)) y
            ((0 : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin 1)).prod
              (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin m)))) :=
          (hasMFDerivAt_const (halfLineMk 0) y).prodMk (hasMFDerivAt_id y)
        have h := HasMFDerivAt.comp (g := φ) y (hφd q).hasMFDerivAt hj
        rw [show (φ ∘ fun z : X.carrier => ((halfLineMk 0, z) :
          EuclideanHalfSpace 1 × X.carrier)) = fun _ => (0 : ℝ) from funext h0] at h
        have h' := h.mfderiv
        rw [mfderiv_const] at h'
        exact (DFunLike.congr_fun h' u).symm
      have hA : ∀ v, A v = 0 := fun v => by
        have hv : v = v.1 0 • (unitDir (m := m)) + (0, v.2) := by
          refine Prod.ext ?_ (by simp)
          ext i
          rw [Subsingleton.elim i 0]
          simp
        rw [hv, map_add, map_smul, htan, show A (unitDir (m := m)) = 0 from hz.symm, smul_zero,
          add_zero]
      have hfd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f (ι q) :=
        (hf _).mdifferentiableAt (by simp)
      refine ⟨hfd, ContinuousLinearMap.ext fun w => ?_⟩
      obtain ⟨v, rfl⟩ := ((hι q).mfderivToContinuousLinearEquiv (by simp)).surjective w
      have h := DFunLike.congr_fun
        (mfderiv_comp q hfd ((hι q).contMDiffAt.mdifferentiableAt (by simp))) v
      exact h.symm.trans (hA v)
  obtain ⟨c, hc, hcle⟩ := isCompact_univ.exists_forall_le'
    (hD.comp (continuous_const.prodMk continuous_id)).continuousOn fun y _ => hend y
  obtain ⟨δ, hδ, hδD⟩ := exists_forall_halfLineCoord_lt_mem (O := {q | c / 2 < D q})
    (isOpen_lt continuous_const hD)
    fun y => (half_lt_self hc).trans_le (hcle y (mem_univ y))
  have hrate : ∀ y, ∀ {t}, 0 < t → t < δ → c / 2 < D (halfLineMk t, y) := fun y t ht ht' =>
    hδD (halfLineMk t, y) ((halfLineCoord_mk_of_nonneg ht.le).trans_lt ht')
  refine ⟨δ, c / 2, hδ, half_pos hc, fun y s hs => ⟨?_, _, (hrate y hs.1 hs.2).le, hline y hs.1⟩⟩
  obtain ⟨u, hu, e⟩ := hmvt y hs.1
  rw [e]
  exact mul_le_mul_of_nonneg_right (hrate y hu.1 (hu.2.trans hs.2)).le hs.1.le

/-- A step from the coordinate to a faster growing function increases. -/
private theorem exists_deriv_blend {θ α : ℝ → ℝ} {a b s d : ℝ} (hab : a < b)
    (hθ : Differentiable ℝ θ) (hθ' : ∀ t, 0 < deriv θ t) (hα : HasDerivAt α d s) (hd : 0 < d)
    (hge : s ≤ θ (α s)) :
    ∃ d', 0 < d' ∧ HasDerivAt (fun t => SmoothReparam.step a b t * θ (α t) +
      (1 - SmoothReparam.step a b t) * t) d' s := by
  have hσ := SmoothReparam.hasDerivAt_step a b s
  refine ⟨_, ?_, (hσ.mul ((hθ (α s)).hasDerivAt.comp s hα)).add
    ((hσ.const_sub 1).mul (hasDerivAt_id s))⟩
  have h1 := SmoothReparam.step_nonneg a b s
  have h2 := SmoothReparam.step_le_one a b s
  have h3 : 0 ≤ deriv (SmoothReparam.step a b) s * (θ (α s) - s) :=
    mul_nonneg (SmoothReparam.deriv_step_nonneg hab s) (sub_nonneg.2 hge)
  have h4 : 0 < deriv θ (α s) * d := mul_pos (hθ' _) hd
  simp only [comp_apply]
  rcases eq_or_lt_of_le h1 with h | h
  · rw [← h]; linarith
  · have h5 := mul_pos h h4
    nlinarith

/-- An increasing change of values keeps the critical points. -/
private theorem isCriticalPoint_comp_iff {θ : ℝ → ℝ} (hθ : Differentiable ℝ θ)
    (hθ' : ∀ t, 0 < deriv θ t) {f : W.carrier → ℝ}
    (hf : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ f) {x : W.carrier} :
    Manifold.IsCriticalPoint (𝓡∂ (m + 1)) (θ ∘ f) x ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x := by
  have hfd : MDifferentiableAt (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x := (hf x).mdifferentiableAt (by simp)
  have hθd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ (f x) := (hθ (f x)).mdifferentiableAt
  let A : EuclideanSpace ℝ (Fin (m + 1)) →L[ℝ] ℝ := mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) f x
  have h : mfderiv (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) (θ ∘ f) x = deriv θ (f x) • A := by
    rw [mfderiv_comp x hθd hfd, mfderiv_eq_fderiv]
    refine ContinuousLinearMap.ext fun v => ?_
    show fderiv ℝ θ (f x) (A v) = deriv θ (f x) * A v
    rw [fderiv_eq_smul_deriv, smul_eq_mul, mul_comm]
  constructor
  · rintro ⟨-, h0⟩
    exact ⟨hfd, (smul_eq_zero.1 (h.symm.trans h0)).resolve_left (hθ' _).ne'⟩
  · rintro ⟨-, h0⟩
    exact ⟨hθd.comp x hfd, by rw [h, show A = 0 from h0, smul_zero]; rfl⟩

/-- Equal germs have the same critical points. -/
private theorem isCriticalPoint_congr {f g : W.carrier → ℝ} {x : W.carrier} (h : f =ᶠ[𝓝 x] g) :
    Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x ↔ Manifold.IsCriticalPoint (𝓡∂ (m + 1)) g x :=
  ⟨fun ⟨hd, h0⟩ => ⟨hd.congr_of_eventuallyEq h.symm, h.symm.mfderiv_eq.trans h0⟩,
    fun ⟨hd, h0⟩ => ⟨hd.congr_of_eventuallyEq h, h.mfderiv_eq.trans h0⟩⟩

/-- **Collared adapted Morse functions.**  Near the ends an adapted Morse function can be made the
collar coordinate without changing its critical points or their indices. -/
theorem exists_collared_adapted {M N : BordismB.ClosedOrientedManifold m} (W : BordismB M N)
    (F : BordismB.AdaptedMorseFunction W) :
    ∃ (G : BordismB.AdaptedMorseFunction W) (d : ℝ), BordismB.IsCollaredHeight W G.toFun d ∧
      (∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) G.toFun x ↔
        Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x) ∧
      ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) F.toFun x →
        morseIndexB (𝓡∂ (m + 1)) G.toFun x = morseIndexB (𝓡∂ (m + 1)) F.toFun x := by
  let f := F.toFun
  have hfs := F.contMDiff_toFun
  have hmk0 : halfLineCoord (halfLineMk 0) = 0 := halfLineCoord_mk_of_nonneg le_rfl
  have hbd : ∀ {x}, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x →
      x ∉ (𝓡∂ (m + 1)).boundary W.carrier := fun hx =>
    ((𝓡∂ (m + 1)).isInteriorPoint_iff_not_isBoundaryPoint _).1 (F.isInteriorPoint _ hx)
  have hf0 : ∀ y, f (W.inCollar (halfLineMk 0, y)) = 0 := fun y =>
    F.preimage_zero.ge ⟨(halfLineMk 0, y), hmk0, rfl⟩
  have hf1 : ∀ y, f (W.outCollar (halfLineMk 0, y)) = 1 := fun y =>
    F.preimage_one.ge ⟨(halfLineMk 0, y), hmk0, rfl⟩
  have hf' : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ fun x => 1 - f x := contMDiff_const.sub hfs
  obtain ⟨δ₀, κ₀, hδ₀, hκ₀, hg₀⟩ := exists_growth W.isLocalDiffeomorph_inCollar hfs
    (fun x => (F.mem_Icc x).1) hf0 fun y hc => hbd hc <| by
      rw [W.boundary_eq]; exact Or.inl ⟨_, hmk0, rfl⟩
  obtain ⟨δ₁, κ₁, hδ₁, hκ₁, hg₁⟩ := exists_growth W.isLocalDiffeomorph_outCollar hf'
    (fun x => by linarith [(F.mem_Icc x).2]) (fun y => by rw [hf1, sub_self]) fun y hc => by
      have hb : W.outCollar (halfLineMk 0, y) ∈ (𝓡∂ (m + 1)).boundary W.carrier := by
        rw [W.boundary_eq]; exact Or.inr ⟨_, hmk0, rfl⟩
      refine hbd (x := W.outCollar (halfLineMk 0, y)) ?_ hb
      have h := (isCriticalPoint_comp_iff (θ := fun t => t - 1) (by fun_prop)
        (fun t => by simp) hf').2 hc
      rw [show (fun t => t - 1) ∘ (fun x => 1 - f x) = -f from funext fun x => by simp] at h
      exact ⟨(hfs _).mdifferentiableAt (by simp), neg_eq_zero.1 (by rw [← mfderiv_neg]; exact h.2)⟩
  -- a margin for the critical values
  set δ := min δ₀ δ₁
  have hδ : 0 < δ := lt_min hδ₀ hδ₁
  have hpos : ∀ x, x ∉ (𝓡∂ (m + 1)).boundary W.carrier → f x ∈ Ioo (0 : ℝ) 1 := fun x hx => by
    rw [W.boundary_eq, ← F.preimage_zero, ← F.preimage_one] at hx
    exact ⟨(F.mem_Icc x).1.lt_of_ne fun e => hx (Or.inl e.symm),
      (F.mem_Icc x).2.lt_of_ne fun e => hx (Or.inr e)⟩
  have hstrip : ∀ x ∈ W.collarNhd δ, ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x := by
    rintro x (⟨⟨p, y⟩, hp : halfLineCoord p < δ, rfl⟩ | ⟨⟨p, y⟩, hp : halfLineCoord p < δ, rfl⟩)
      hc
    all_goals
      rcases eq_or_lt_of_le (halfLineCoord_nonneg p) with h | h
    · exact hbd hc (by rw [W.boundary_eq]; exact Or.inl ⟨_, h.symm, rfl⟩)
    · obtain ⟨-, d, hd, hd'⟩ := hg₀ y _ ⟨h, hp.trans_le (min_le_left _ _)⟩
      exact not_crit_of_line W.isLocalDiffeomorph_inCollar h (hκ₀.trans_le hd).ne' hd'
        (by rwa [halfLineMk_coord])
    · exact hbd hc (by rw [W.boundary_eq]; exact Or.inr ⟨_, h.symm, rfl⟩)
    · obtain ⟨-, d, hd, hd'⟩ := hg₁ y _ ⟨h, hp.trans_le (min_le_right _ _)⟩
      have hd'' := hd'.const_sub 1
      simp only [sub_sub_cancel] at hd''
      exact not_crit_of_line W.isLocalDiffeomorph_outCollar h
        (neg_ne_zero.2 (hκ₁.trans_le hd).ne') hd'' (by rwa [halfLineMk_coord])
  obtain ⟨μ, hμ, hμle⟩ := (W.isOpen_collarNhd δ).isClosed_compl.isCompact.exists_forall_le'
    (hfs.continuous.min (continuous_const.sub hfs.continuous)).continuousOn (a := (0 : ℝ))
    fun x hx => by
      obtain ⟨h0, h1⟩ := hpos x fun hb => hx (W.boundary_subset_collarNhd hδ hb)
      exact lt_min h0 (sub_pos.2 h1)
  -- the change of values
  set u := min (μ / 2) (1 / 4)
  have hu : 0 < u := lt_min (half_pos hμ) (by norm_num)
  have hu4 : u ≤ 1 / 4 := min_le_right _ _
  set κ := min κ₀ κ₁
  have hκ : 0 < κ := lt_min hκ₀ hκ₁
  set a := min (u / 2) (κ * u / 2)
  have ha : 0 < a := lt_min (half_pos hu) (by positivity)
  have haκ : 1 / κ * a + 0 < 1 * u + 0 := by
    have : 1 / κ * a ≤ 1 / κ * (κ * u / 2) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
    rw [show 1 / κ * (κ * u / 2) = u / 2 by field_simp] at this
    linarith
  have hau : a < u := (min_le_left _ _).trans_lt (half_lt_self hu)
  obtain ⟨θ₀, hθ₀, hθ₀', hθa, hθu⟩ := SmoothReparam.exists_contDiff_deriv_pos_eq_affine hau
    (one_div_pos.2 hκ) one_pos haκ
  simp only [one_mul, add_zero] at hθa hθu
  set θ : ℝ → ℝ := fun t => θ₀ t + (1 - θ₀ (1 - t)) - t
  have hθs : ContDiff ℝ ∞ θ := (hθ₀.add (contDiff_const.sub
    (hθ₀.comp (contDiff_const.sub contDiff_id)))).sub contDiff_id
  have hθd : Differentiable ℝ θ := hθs.differentiable (by simp)
  have hlow : ∀ t, t ≤ 1 - u → θ t = θ₀ t := fun t ht => by
    simp only [θ, hθu (1 - t) (by linarith)]; ring
  have hmid : ∀ t, u ≤ t → t ≤ 1 - u → θ t = t := fun t h h' => (hlow t h').trans (hθu t h)
  have hsymm : ∀ t, θ (1 - t) = 1 - θ t := fun t => by simp only [θ, sub_sub_cancel]; ring
  have hθ' : ∀ t, 0 < deriv θ t := fun t => by
    rcases lt_or_ge t (1 - u) with h | h
    · have e : θ =ᶠ[𝓝 t] θ₀ := by
        filter_upwards [gt_mem_nhds h] with v hv using hlow v hv.le
      rw [e.deriv_eq]; exact hθ₀' t
    · have e : θ =ᶠ[𝓝 t] fun v => 1 - θ₀ (1 - v) := by
        filter_upwards [lt_mem_nhds (show u < t by linarith)] with v hv
        simp only [θ, hθu v hv.le]; ring
      have hd : HasDerivAt (fun v => 1 - θ₀ (1 - v)) (-(deriv θ₀ (1 - t) * -1)) t :=
        (((hθ₀.differentiable (by simp)) (1 - t)).hasDerivAt.comp t
          ((hasDerivAt_id t).const_sub 1)).const_sub 1
      rw [e.deriv_eq, hd.deriv]
      linarith [hθ₀' (1 - t)]
  have hmono : StrictMono θ := strictMono_of_deriv_pos hθ'
  have hθ0 : θ 0 = 0 := by rw [hlow 0 (by linarith), hθa 0 ha.le, mul_zero]
  have hθ1 : θ 1 = 1 := by simpa [hθ0] using hsymm 0
  -- the widths
  have hcont : ∀ {X : BordismB.ClosedOrientedManifold m}
      {ι : EuclideanHalfSpace 1 × X.carrier → W.carrier} (g : W.carrier → ℝ), Continuous ι →
      Continuous g → (∀ y, g (ι (halfLineMk 0, y)) = 0) →
      ∃ ε > 0, ∀ p, halfLineCoord p.1 < ε → g (ι p) < a := fun g hι hg h =>
    exists_forall_halfLineCoord_lt_mem (O := {p | g _ < a})
      (isOpen_lt (hg.comp hι) continuous_const) fun y => by
        show g _ < a
        rw [h]
        exact ha
  obtain ⟨ε₀, hε₀, hsmall₀⟩ := hcont f W.continuous_inCollar hfs.continuous hf0
  obtain ⟨ε₁, hε₁, hsmall₁⟩ := hcont (fun x => 1 - f x) W.continuous_outCollar hf'.continuous
    fun y => by rw [hf1, sub_self]
  set c := min (min δ (1 / 8)) (min ε₀ ε₁)
  have hc : 0 < c := lt_min (lt_min hδ (by norm_num)) (lt_min hε₀ hε₁)
  have hcδ : c ≤ δ := (min_le_left _ _).trans (min_le_left _ _)
  have hc8 : c ≤ 1 / 8 := (min_le_left _ _).trans (min_le_right _ _)
  set s₂ := c / 2
  set s₃ := c / 4
  have h32 : s₃ < s₂ := by simp only [s₂, s₃]; linarith
  have hs₃ : 0 < s₃ := by positivity
  have hs₂c : s₂ < c := half_lt_self hc
  set σ := SmoothReparam.step s₃ s₂
  have hσs : ContDiff ℝ ∞ σ := SmoothReparam.contDiff_step _ _
  have hσ1 : ∀ t, s₂ ≤ t → σ t = 1 := fun t ht => SmoothReparam.step_of_ge h32 ht
  have hB : ∀ t, s₂ ≤ t → 1 - σ t = 0 := fun t ht => by rw [hσ1 t ht, sub_self]
  have hA : ∀ t, s₂ ≤ t → (1 - σ t) * t = 0 := fun t ht => by rw [hB t ht, zero_mul]
  -- the function
  let G : W.carrier → ℝ := fun x =>
    (1 - collarFun W.inCollar (fun t => 1 - σ t) x - collarFun W.outCollar (fun t => 1 - σ t) x) *
      θ (f x) + collarFun W.inCollar (fun t => (1 - σ t) * t) x +
      (collarFun W.outCollar (fun t => 1 - σ t) x -
        collarFun W.outCollar (fun t => (1 - σ t) * t) x)
  have hBs : ContDiff ℝ ∞ fun t => 1 - σ t := contDiff_const.sub hσs
  have hAs : ContDiff ℝ ∞ fun t => (1 - σ t) * t := hBs.mul contDiff_id
  have hGs : ContMDiff (𝓡∂ (m + 1)) 𝓘(ℝ, ℝ) ∞ G :=
    (((contMDiff_const.sub (contMDiff_collarFun W.isLocalDiffeomorph_inCollar W.injective_inCollar
      hBs hB)).sub (contMDiff_collarFun W.isLocalDiffeomorph_outCollar W.injective_outCollar
      hBs hB)).mul (hθs.contMDiff.comp hfs)).add
      (contMDiff_collarFun W.isLocalDiffeomorph_inCollar W.injective_inCollar hAs hA) |>.add
      ((contMDiff_collarFun W.isLocalDiffeomorph_outCollar W.injective_outCollar hBs hB).sub
        (contMDiff_collarFun W.isLocalDiffeomorph_outCollar W.injective_outCollar hAs hA))
  have hnoout : ∀ p, W.inCollar p ∉ range W.outCollar := fun p ⟨q, e⟩ =>
    W.inCollar_ne_outCollar _ _ e.symm
  have hnoin : ∀ p, W.outCollar p ∉ range W.inCollar := fun p ⟨q, e⟩ =>
    W.inCollar_ne_outCollar _ _ e
  have hGin : ∀ p, G (W.inCollar p) = σ (halfLineCoord p.1) * θ (f (W.inCollar p)) +
      (1 - σ (halfLineCoord p.1)) * halfLineCoord p.1 := fun p => by
    simp only [G, collarFun_apply W.injective_inCollar, collarFun_of_notMem_range (hnoout p)]
    ring
  have hGout : ∀ p, G (W.outCollar p) = 1 - (σ (halfLineCoord p.1) *
      θ (1 - f (W.outCollar p)) + (1 - σ (halfLineCoord p.1)) * halfLineCoord p.1) := fun p => by
    simp only [G, collarFun_apply W.injective_outCollar, collarFun_of_notMem_range (hnoin p),
      hsymm]
    ring
  have hGoff : ∀ x ∉ W.closedCollarNhd s₂, G =ᶠ[𝓝 x] θ ∘ f := fun x hx => by
    filter_upwards [(W.isClosed_closedCollarNhd s₂).isOpen_compl.mem_nhds hx] with v hv
    have hv' := not_or.1 hv
    simp only [G, collarFun_of_notMem_image W.injective_inCollar hB hv'.1,
      collarFun_of_notMem_image W.injective_outCollar hB hv'.2,
      collarFun_of_notMem_image W.injective_inCollar hA hv'.1,
      collarFun_of_notMem_image W.injective_outCollar hA hv'.2, comp_apply]
    ring
  have hnear : ∀ p : EuclideanHalfSpace 1 × M.carrier, halfLineCoord p.1 < s₃ →
      G (W.inCollar p) = 0 + halfLineCoord p.1 := fun p hp => by
    rw [hGin, show σ (halfLineCoord p.1) = 0 from SmoothReparam.step_of_le h32 hp.le]
    ring
  have hnear' : ∀ p : EuclideanHalfSpace 1 × N.carrier, halfLineCoord p.1 < s₃ →
      G (W.outCollar p) = 1 - halfLineCoord p.1 := fun p hp => by
    rw [hGout, show σ (halfLineCoord p.1) = 0 from SmoothReparam.step_of_le h32 hp.le]
    ring
  -- along a half line of a strip the blend increases and lies between the ends
  have hkey : ∀ {α : ℝ → ℝ} {s d : ℝ}, 0 < s → s < c → κ * s ≤ α s → α s < a →
      HasDerivAt α d s → 0 < d →
      σ s * θ (α s) + (1 - σ s) * s ∈ Ioo (0 : ℝ) 1 ∧
      ∃ d', 0 < d' ∧ HasDerivAt (fun t => σ t * θ (α t) + (1 - σ t) * t) d' s := by
    intro α s d hs hsc hge hlt hα hd
    have e : θ (α s) = 1 / κ * α s := by
      rw [hlow _ (by linarith), hθa _ hlt.le]
    have h1 : s ≤ θ (α s) := by
      rw [e, div_mul_eq_mul_div, one_mul, le_div_iff₀ hκ]; linarith
    have h2 : θ (α s) < 1 := by rw [e]; linarith [mul_lt_mul_of_pos_left hlt (one_div_pos.2 hκ)]
    refine ⟨⟨?_, ?_⟩, exists_deriv_blend h32 hθd hθ' hα hd h1⟩
    · have := mul_le_mul_of_nonneg_left h1 (SmoothReparam.step_nonneg s₃ s₂ s)
      nlinarith
    · nlinarith [SmoothReparam.step_nonneg s₃ s₂ s, SmoothReparam.step_le_one s₃ s₂ s]
  have hline : ∀ x ∈ W.collarNhd c, ¬Manifold.IsCriticalPoint (𝓡∂ (m + 1)) G x ∧
      (x ∉ W.collarNhd s₃ → G x ∈ Ioo (0 : ℝ) 1) := by
    intro x hx
    by_cases h3 : x ∈ W.collarNhd s₃
    · exact ⟨W.not_isCriticalPoint_of_mem_collarNhd (a := 0) (b := 1) hnear hnear' h3,
        fun h => absurd h3 h⟩
    rcases hx with ⟨⟨p, y⟩, hp : halfLineCoord p < c, rfl⟩ |
      ⟨⟨p, y⟩, hp : halfLineCoord p < c, rfl⟩
    all_goals have hsp : 0 < halfLineCoord p := hs₃.trans_le (not_lt.1 fun h => h3 ?_)
    rotate_left
    · exact Or.inl ⟨(p, y), h, rfl⟩
    rotate_left
    · exact Or.inr ⟨(p, y), h, rfl⟩
    · obtain ⟨hge, d, hd, hα⟩ := hg₀ y _ ⟨hsp, hp.trans_le (hcδ.trans (min_le_left _ _))⟩
      have hsm := hsmall₀ (halfLineMk (halfLineCoord p), y)
        (by rw [halfLineMk_coord]; exact hp.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      obtain ⟨hI, d', hd', hG⟩ := hkey hsp hp
        ((mul_le_mul_of_nonneg_right (min_le_left _ _) hsp.le).trans hge) hsm hα
        (hκ₀.trans_le hd)
      rw [halfLineMk_coord] at hI
      refine ⟨fun hcr => not_crit_of_line W.isLocalDiffeomorph_inCollar hsp hd'.ne'
        (hG.congr_of_eventuallyEq ?_) (by rwa [halfLineMk_coord]), fun _ => by rwa [hGin]⟩
      filter_upwards [lt_mem_nhds hsp] with t ht
      rw [hGin, halfLineCoord_mk_of_nonneg ht.le]
    · obtain ⟨hge, d, hd, hα⟩ := hg₁ y _ ⟨hsp, hp.trans_le (hcδ.trans (min_le_right _ _))⟩
      have hsm := hsmall₁ (halfLineMk (halfLineCoord p), y)
        (by rw [halfLineMk_coord]; exact hp.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      obtain ⟨hI, d', hd', hG⟩ := hkey hsp hp
        ((mul_le_mul_of_nonneg_right (min_le_right _ _) hsp.le).trans hge) hsm hα
        (hκ₁.trans_le hd)
      rw [halfLineMk_coord] at hI
      refine ⟨fun hcr => not_crit_of_line W.isLocalDiffeomorph_outCollar hsp
        (neg_ne_zero.2 hd'.ne') ((hG.const_sub 1).congr_of_eventuallyEq ?_)
        (by rwa [halfLineMk_coord]), fun _ => ?_⟩
      · filter_upwards [lt_mem_nhds hsp] with t ht
        rw [hGout, halfLineCoord_mk_of_nonneg ht.le]
      · rw [hGout]
        exact ⟨by linarith [hI.2], by linarith [hI.1]⟩
  have hfar : ∀ x ∉ W.collarNhd c, G =ᶠ[𝓝 x] θ ∘ f := fun x hx =>
    hGoff x fun h => hx (W.closedCollarNhd_subset_collarNhd hs₂c h)
  have hmono' : W.collarNhd c ⊆ W.collarNhd δ := union_subset_union
    (image_mono fun p hp => lt_of_lt_of_le hp hcδ) (image_mono fun p hp => lt_of_lt_of_le hp hcδ)
  have hiff : ∀ x, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) G x ↔
      Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x := fun x => by
    by_cases hx : x ∈ W.collarNhd c
    · exact iff_of_false (hline x hx).1 (hstrip x (hmono' hx))
    · exact (isCriticalPoint_congr (hfar x hx)).trans (isCriticalPoint_comp_iff hθd hθ' hfs)
  have hgerm : ∀ {x}, Manifold.IsCriticalPoint (𝓡∂ (m + 1)) f x → G =ᶠ[𝓝 x] f := fun {x} hx => by
    have hxδ : x ∉ W.collarNhd δ := fun h => hstrip x h hx
    have h1 : μ ≤ min (f x) (1 - f x) := hμle x hxδ
    refine (hfar x fun h => hxδ (hmono' h)).trans ?_
    have hu2 : u < μ := (min_le_left _ _).trans_lt (half_lt_self hμ)
    filter_upwards [hfs.continuous.continuousAt.eventually (isOpen_Ioo.mem_nhds
      (show f x ∈ Ioo u (1 - u) from ⟨by linarith [min_le_left (f x) (1 - f x)],
        by linarith [min_le_right (f x) (1 - f x)]⟩))] with v hv
    exact hmid _ hv.1.le hv.2.le
  -- the collared height
  obtain ⟨ν, hν, hνle⟩ := (W.isOpen_collarNhd s₃).isClosed_compl.isCompact.exists_forall_le'
    (hGs.continuous.min (continuous_const.sub hGs.continuous)).continuousOn (a := (0 : ℝ))
    fun x hx => by
      have hI : G x ∈ Ioo (0 : ℝ) 1 := by
        by_cases hxc : x ∈ W.collarNhd c
        · exact (hline x hxc).2 hx
        rw [(hfar x hxc).eq_of_nhds]
        obtain ⟨h0, h1⟩ := hpos x fun hb => hx (W.boundary_subset_collarNhd hs₃ hb)
        exact ⟨hθ0 ▸ hmono h0, hθ1 ▸ hmono h1⟩
      exact lt_min hI.1 (sub_pos.2 hI.2)
  have hH : BordismB.IsCollaredHeight W G (min s₃ ν) := by
    refine ⟨lt_min hs₃ hν, (min_le_left _ _).trans (by simp only [s₃]; linarith),
      fun p hp => (hnear p (hp.trans_le (min_le_left _ _))).trans (zero_add _),
      fun p hp => hnear' p (hp.trans_le (min_le_left _ _)), fun x hx => ?_⟩
    have hs8 : s₃ ≤ 1 / 8 := h32.le.trans (hs₂c.le.trans hc8)
    by_cases h3 : x ∈ W.collarNhd s₃
    · rcases h3 with ⟨p, hp : halfLineCoord p.1 < s₃, rfl⟩ | ⟨p, hp : halfLineCoord p.1 < s₃, rfl⟩
      · have : min s₃ ν ≤ halfLineCoord p.1 := not_lt.1 fun h => hx (Or.inl ⟨p, h, rfl⟩)
        rw [hnear p hp]
        exact ⟨by linarith, by linarith [min_le_left s₃ ν]⟩
      · have : min s₃ ν ≤ halfLineCoord p.1 := not_lt.1 fun h => hx (Or.inr ⟨p, h, rfl⟩)
        rw [hnear' p hp]
        exact ⟨by linarith [min_le_left s₃ ν], by linarith⟩
    · have h : ν ≤ min (G x) (1 - G x) := hνle x h3
      exact ⟨by linarith [min_le_right s₃ ν, min_le_left (G x) (1 - G x)],
        by linarith [min_le_right s₃ ν, min_le_right (G x) (1 - G x)]⟩
  have hG0 : G ⁻¹' {0} = W.inCollar '' {p | p.1.1 0 = 0} := Subset.antisymm
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hH.exists_inCollar (x := x) ((show G x = 0 from hx).trans_lt hH.pos)
      exact ⟨p, hp.trans hx, rfl⟩)
    (by
      rintro _ ⟨p, hp : p.1.1 0 = 0, rfl⟩
      exact (hH.inCollar p (hp.trans_lt hH.pos)).trans hp)
  have hG1 : G ⁻¹' {1} = W.outCollar '' {p | p.1.1 0 = 0} := Subset.antisymm
    (fun x hx => by
      obtain ⟨p, hp, rfl⟩ := hH.exists_outCollar (x := x)
        (by rw [show G x = 1 from hx]; linarith [hH.pos])
      exact ⟨p, hp.trans (by rw [show G (W.outCollar p) = 1 from hx, sub_self]), rfl⟩)
    (by
      rintro _ ⟨p, hp : p.1.1 0 = 0, rfl⟩
      exact (hH.outCollar p (hp.trans_lt hH.pos)).trans (by rw [hp, sub_zero]))
  refine ⟨⟨G, hGs, hG0, hG1, hH.mem_unitInterval, fun x hx => ?_,
    fun x hx => F.isInteriorPoint x ((hiff x).1 hx), fun x hx y hy e => ?_⟩, _, hH, hiff,
    fun x hx => morseIndex_congr_of_eventuallyEq (hgerm hx)⟩
  · exact (isNondegenerateCriticalPoint_congr_of_eventuallyEq (hgerm ((hiff x).1 hx))).2
      (F.nondegenerate x ((hiff x).1 hx))
  · rw [(hgerm ((hiff x).1 hx)).eq_of_nhds, (hgerm ((hiff y).1 hy)).eq_of_nhds] at e
    exact F.injOn ((hiff x).1 hx) ((hiff y).1 hy) e

end FurtherProofs.DInvariant.FloerTheory.NegativeDefinite
