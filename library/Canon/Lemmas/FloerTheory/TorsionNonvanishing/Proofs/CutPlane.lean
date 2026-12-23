/-
A surface cut along attaching circles as a punctured plane, with the senses of the sides.
-/
import Canon.Lemmas.FloerAnalysis.MOV.PlaneGerms
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.LevelDiffeo
import Canon.Lemmas.FloerAnalysis.MOV.Proofs.PlaneModel

/-!
# The plane of a cut surface and the senses of its sides

A surface of genus `g` cut along a system of `g` circles is a punctured plane in which the sides
of bands about the circles are polar coordinates about punctures and infinity.  The two sides of
a circle run round their punctures in opposite senses, as the chart has one orientation and the
band another on the whole of their connected domains.

## Main definitions

* `FloerTheory.TorsionNonvanishing.CutPlane γ E`: such a plane with the sides in the arrangement
  `E`.

## Main results

* `FloerTheory.TorsionNonvanishing.mul_det_pos`: the sign of a Jacobian is constant on a connected
  set.
* `FloerTheory.TorsionNonvanishing.exists_cutPlane`: the plane.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff Real

noncomputable section

namespace FloerTheory.TorsionNonvanishing

open FloerAnalysis

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]

/-- An immersion of a preconnected open set has Jacobians of one sign. -/
theorem mul_det_pos {f : ℂ → S} {U : Set ℂ} (hU : IsOpen U) (hc : IsPreconnected U)
    (hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f U)
    (hi : ∀ x ∈ U, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x)) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) :
    0 < (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f x : ℂ →L[ℝ] ℂ).det *
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f y : ℂ →L[ℝ] ℂ).det := by
  set J : ℂ → ℝ := fun z => (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).det with hJ
  have hs : ∀ z ∈ U, ∀ᶠ w in 𝓝 z, ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f w := fun z hz =>
    eventually_of_mem (hU.mem_nhds hz) fun w hw => hf.contMDiffAt (hU.mem_nhds hw)
  have hP : IsOpen (U ∩ {z | 0 < J z}) := isOpen_iff_mem_nhds.2 fun z hz =>
    inter_mem (hU.mem_nhds hz.1) (eventually_det_mfderiv_pos (hs z hz.1) hz.2)
  have hN : IsOpen (U ∩ {z | J z < 0}) := isOpen_iff_mem_nhds.2 fun z hz =>
    inter_mem (hU.mem_nhds hz.1) (MOV.eventually_det_mfderiv_neg (hs z hz.1) hz.2)
  have hne : ∀ z ∈ U, J z ≠ 0 := fun z hz h0 => by
    have hlt := LinearMap.bot_lt_ker_of_det_eq_zero h0
    rw [LinearMap.ker_eq_bot.2] at hlt
    · exact lt_irrefl _ hlt
    · exact hi z hz
  rcases hc.subset_or_subset hP hN
    (disjoint_left.2 fun z h h' => lt_asymm (show 0 < J z from h.2) (show J z < 0 from h'.2))
    (fun z hz => (hne z hz).lt_or_gt.symm.imp (⟨hz, ·⟩) (⟨hz, ·⟩)) with h | h
  · exact mul_pos (h hx).2 (h hy).2
  · exact mul_pos_of_neg_of_neg (h hx).2 (h hy).2

/-- The side of a band. -/
def sideSign (b : Bool) : ℝ :=
  bif b then 1 else -1

/-- The determinant of a linear map of the plane from the images of `1` and `i`. -/
theorem det_eq_of_apply (L : ℂ →L[ℝ] ℂ) :
    L.det = (L 1).re * (L Complex.I).im - (L 1).im * (L Complex.I).re := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]
  ring

variable {g N : ℕ}

/-- A punctured plane model of a surface cut along circles `γ`, with bands about the circles and
the sides at the ends given by `E`. -/
structure CutPlane (γ : Fin g → Circle → S) (E : Fin g × Bool ≃ Option (Fin N)) where
  /-- The chart. -/
  toFun : ℂ → S
  /-- The bands, of period `2 π`. -/
  band : Fin g → ℝ × ℝ → S
  /-- The sense in which each side runs round its end. -/
  sign : Fin g × Bool → ℤˣ
  /-- The width of the sides. -/
  radius : ℝ
  radius_pos : 0 < radius
  radius_le : radius ≤ 1 / 4
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ toFun (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ
  injective_mfderiv : ∀ z ∈ (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ,
    Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) toFun z)
  injOn : InjOn toFun (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ
  image_compl : toFun '' (range fun l : Fin N => ((l : ℕ) : ℂ))ᶜ = (⋃ i, range (γ i))ᶜ
  continuous_band : ∀ i, Continuous (band i)
  isOpenMap_band : ∀ i, IsOpenMap (band i)
  periodic_band : ∀ i r, Periodic (fun θ => band i (θ, r)) (2 * π)
  range_core : ∀ i, range (fun θ => band i (θ, 0)) = range (γ i)
  injective_core : ∀ i θ θ', band i (θ, 0) = band i (θ', 0) → ∃ m : ℤ, θ' = θ + m * (2 * π)
  toFun_end : ∀ k l, E k = some l → ∀ θ r : ℝ, 0 < r → r < radius →
    toFun (((l : ℕ) : ℂ) + r * Complex.exp ((((sign k : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
      band k.1 (θ, sideSign k.2 * r)
  exists_toFun_infty : ∀ k, E k = none → ∀ θ r : ℝ, 0 < r → r < radius →
    ∃ z : ℂ, ‖z‖ = r⁻¹ ∧ toFun z = band k.1 (θ, sideSign k.2 * r)
  exists_isSmoothEnd : ∀ k l, E k = some l → ∃ A,
    IsSmoothEnd 𝓘(ℝ, ℂ) toFun ((l : ℕ) : ℂ) 0 A radius ∧ A '' sphere 0 1 = range (γ k.1)
  sign_false : ∀ i l l', E (i, true) = some l → E (i, false) = some l' →
    sign (i, false) = -sign (i, true)

/-- **The plane of a cut surface.** -/
theorem exists_cutPlane [CompactSpace S] {avoid : Set S} {γ : Fin g → Circle → S}
    (hS : _root_.Surface.IsOfType S g 0 0) (hγ : MOV.IsSystem avoid γ)
    (E : Fin g × Bool ≃ Option (Fin N)) : Nonempty (CutPlane γ E) := by
  classical
  have h2π : (2 * π : ℝ) ≠ 0 := by positivity
  obtain ⟨T, d, hconn, hcard⟩ := MOV.exists_closedSurface_diffeomorph S hS
  obtain ⟨b, hb, hbd, hc', hcompl⟩ := MOV.exists_bands d hγ.isSmoothEmbedding hγ.disjoint
  have hconnc : IsConnected (Canon.coreCompl b) := by
    refine ⟨?_, hcompl ▸ hγ.isPreconnected_compl.image _ d.continuous.continuousOn⟩
    by_cases hn : Nonempty (Fin g)
    · exact ⟨_, Canon.apply_mem_coreCompl hb hbd hn.some (q := (0, 1)) one_ne_zero⟩
    · obtain ⟨x⟩ : Nonempty T.carrier := ConnectedSpace.toNonempty
      exact ⟨x, fun i => absurd ⟨i⟩ hn⟩
  obtain ⟨M, hM⟩ := Canon.exists_planarModel hb hbd hconnc hcard E
  set P : Set ℂ := range fun l : Fin N => ((l : ℕ) : ℂ) with hPdef
  have hP : Canon.AxisPunctures.complement N = Pᶜ := by
    ext z; simp [P, Canon.AxisPunctures.complement, eq_comm]
  have hPf : P.Finite := finite_range _
  have hPo : IsOpen Pᶜ := hPf.isClosed.isOpen_compl
  set f : ℂ → S := d.symm ∘ M.toFun with hfdef
  have hf : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f Pᶜ :=
    hP ▸ d.symm.contMDiff.comp_contMDiffOn M.contMDiffOn_toFun
  have hcs : ∀ y ∈ (⋃ i, range (γ i))ᶜ, d y ∈ Canon.coreCompl b := fun y hy =>
    hcompl ▸ mem_image_of_mem d hy
  have hg : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (M.invFun ∘ d) (⋃ i, range (γ i))ᶜ :=
    M.contMDiffOn_invFun.comp d.contMDiff.contMDiffOn hcs
  have hmap : MapsTo f Pᶜ (⋃ i, range (γ i))ᶜ := fun z hz => by
    have := M.mapsTo_toFun (hP.symm ▸ hz)
    rw [hcompl] at this
    obtain ⟨y, hy, hye⟩ := this
    simpa [f, ← hye] using hy
  have hleft : ∀ z ∈ Pᶜ, M.invFun (d (f z)) = z := fun z hz => by
    simp [f, M.leftInvOn (hP.symm ▸ hz)]
  have hcl : IsClosed (⋃ i, range (γ i)) := isClosed_iUnion_of_finite fun i =>
    (isCompact_range (hγ.isSmoothEmbedding i).isEmbedding.continuous).isClosed
  have hfi : ∀ z ∈ Pᶜ, Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z) := fun z hz => by
    have h1 : (M.invFun ∘ d) ∘ f =ᶠ[𝓝 z] id :=
      eventually_of_mem (hPo.mem_nhds hz) hleft
    have h2 := h1.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℂ))
    rw [mfderiv_comp z
      ((hg.contMDiffAt (hcl.isOpen_compl.mem_nhds (hmap hz))).mdifferentiableAt (by simp))
      ((hf.contMDiffAt (hPo.mem_nhds hz)).mdifferentiableAt (by simp)), mfderiv_id] at h2
    intro u v huv
    exact (DFunLike.congr_fun h2 u).symm.trans
      ((congrArg (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (M.invFun ∘ d) (f z)) huv).trans
        (DFunLike.congr_fun h2 v))
  set e : Fin g → ℝ × ℝ → S := fun i p => d.symm (b i (p.1 / (2 * π), p.2)) with hedef
  have hside : ∀ b' r, (sideSign b' * r : ℝ) = Canon.coreSide b' * r := fun b' r => by
    cases b' <;> simp [sideSign, Canon.coreSide]
  have hrad : M.radius ≤ 1 / 4 := by
    have h := M.radius_le
    have := M.radius_pos
    have : (0 : ℝ) ≤ N := N.cast_nonneg
    nlinarith
  have hend : ∀ k l, E k = some l → ∀ θ r : ℝ, 0 < r → r < M.radius →
      f (((l : ℕ) : ℂ) + r * Complex.exp ((((M.sign k : ℤ) : ℝ) * θ : ℝ) * Complex.I)) =
        e k.1 (θ, sideSign k.2 * r) := by
    intro k l hk θ r hr hr'
    have h := M.toFun_endPoint k r (θ / (2 * π)) hr hr'
    rw [hM, hk] at h
    simp only [f, e, comp_apply, hside, ← h, Canon.AxisPunctures.endPoint]
    congr 5
    push_cast
    field_simp
  -- one Jacobian sign for the chart and one for each band
  have hsign : ∀ i l l', E (i, true) = some l → E (i, false) = some l' →
      M.sign (i, false) = -M.sign (i, true) := by
    intro i l l' hl hl'
    set L : ℂ →L[ℝ] ℝ × ℝ :=
      ((2 * π)⁻¹ • Complex.reCLM).prod Complex.imCLM with hL
    set B : ℂ → S := fun w => d.symm (b i (L w)) with hB
    have hBd : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ B :=
      d.symm.contMDiff.comp ((hb i).contMDiff.comp L.contDiff.contMDiff)
    have hBe : ∀ w, B w = e i (w.re, w.im) := fun w => by
      simp [B, e, L, div_eq_inv_mul]
    have hLi : Injective L := fun u v huv => by
      have h1 := congrArg Prod.fst huv
      have h2 := congrArg Prod.snd huv
      simp only [L, ContinuousLinearMap.prod_apply, smul_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul] at h1 h2
      exact Complex.ext (mul_left_cancel₀ (inv_ne_zero h2π) h1) h2
    have hBi : ∀ w ∈ (univ : Set ℂ), Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B w) := fun w _ => by
      have hbL : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 2) (fun w => b i (L w)) w :=
        ((hb i).contMDiff.comp L.contDiff.contMDiff).mdifferentiableAt (by simp)
      rw [show B = d.symm ∘ (fun w => b i (L w)) from rfl,
        mfderiv_comp w ((d.symm.contMDiff _).mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0)) hbL,
        show (fun w => b i (L w)) = b i ∘ L from rfl,
        mfderiv_comp w ((hb i).contMDiff.mdifferentiableAt (by simp : (∞ : ℕ∞ω) ≠ 0))
          ((L.contDiff (n := ∞)).contMDiff.mdifferentiableAt (by simp)), mfderiv_eq_fderiv,
        L.fderiv]
      exact ((d.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
        (((hb i).bijective_mfderiv _).1.comp hLi)
    obtain ⟨r, hr, hr'⟩ := exists_between M.radius_pos
    -- the two sides
    have key : ∀ b' m, E (i, b') = some m → ∃ z ∈ Pᶜ, ∃ w : ℂ,
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) f z : ℂ →L[ℝ] ℂ).det * (-(((M.sign (i, b') : ℤ) : ℝ)) * r) =
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) B w : ℂ →L[ℝ] ℂ).det * sideSign b' := by
      intro b' m hm
      set s : ℝ := ((M.sign (i, b') : ℤ) : ℝ)
      set Φ : ℂ → ℂ := fun w => ((m : ℕ) : ℂ) +
        (w.im : ℂ) * Complex.exp ((s * w.re : ℝ) * Complex.I) with hΦ
      set D : ℂ →L[ℝ] ℂ :=
        Complex.reCLM.smulRight (1 : ℂ) + (sideSign b' • Complex.imCLM).smulRight Complex.I with hD
      set w₀ : ℂ := (r : ℂ) * Complex.I with hw₀
      have hwre : w₀.re = 0 := by simp [w₀]
      have hwim : w₀.im = r := by simp [w₀]
      have heq : f ∘ Φ =ᶠ[𝓝 w₀] B ∘ D := by
        have hnear : ∀ᶠ w in 𝓝 w₀, 0 < w.im ∧ w.im < M.radius :=
          Complex.continuous_im.continuousAt.eventually
            (Ioo_mem_nhds (hwim.symm ▸ hr) (hwim.symm ▸ hr'))
        filter_upwards [hnear] with w hw
        rw [comp_apply, comp_apply, hBe, hΦ, hend (i, b') m hm w.re w.im hw.1 hw.2]
        simp [D]
      set A : ℂ →L[ℝ] ℂ := (s • Complex.reCLM).smulRight Complex.I with hA
      have hΦA : Φ = fun w => ((m : ℕ) : ℂ) +
          (Complex.imCLM.smulRight (1 : ℂ)) w * Complex.exp (A w) := by
        funext w
        simp [Φ, A, Complex.real_smul]
      have hA0 : A w₀ = 0 := by simp [A, hwre]
      obtain ⟨D', hΦd, hD'⟩ : ∃ D' : ℂ →L[ℝ] ℂ, HasFDerivAt Φ D' w₀ ∧ D'.det = -s * r := by
        refine ⟨_, hΦA ▸ (((Complex.imCLM.smulRight (1 : ℂ)).hasFDerivAt.mul
          A.hasFDerivAt.cexp).const_add _), ?_⟩
        rw [det_eq_of_apply]
        simp [A, hA0, hwim, mul_comm]
      have hΦ0 : Φ w₀ = ((m : ℕ) : ℂ) + (r : ℂ) := by simp [Φ, hwim, hwre]
      have hz : Φ w₀ ∈ Pᶜ := by
        rw [hΦ0]
        rintro ⟨l₁, hl₁⟩
        have h1 := congrArg Complex.re hl₁
        simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re] at h1
        have h2 : (((l₁ : ℕ) : ℤ) - (m : ℕ) : ℤ) = 0 := by
          have h3 : |((((l₁ : ℕ) : ℤ) - (m : ℕ) : ℤ) : ℝ)| < 1 := by
            push_cast
            rw [h1, add_sub_cancel_left, abs_of_pos hr]
            linarith
          exact Int.abs_lt_one_iff.1 (by exact_mod_cast h3)
        have h4 : ((l₁ : ℕ) : ℝ) = (m : ℕ) := by exact_mod_cast sub_eq_zero.1 h2
        linarith
      refine ⟨Φ w₀, hz, D w₀, ?_⟩
      have h1 := det_mfderiv_comp (g := f) (f := Φ) (x := w₀)
        ((hf.contMDiffAt (hPo.mem_nhds hz)).mdifferentiableAt (by simp))
        hΦd.differentiableAt.mdifferentiableAt
      have h2 := det_mfderiv_comp (g := B) (f := D) (x := w₀)
        (hBd.mdifferentiableAt (by simp)) D.differentiableAt.mdifferentiableAt
      rw [heq.mfderiv_eq, mfderiv_eq_fderiv, hΦd.fderiv] at h1
      rw [mfderiv_eq_fderiv, D.fderiv] at h2
      rw [show -s * r = D'.det from hD'.symm, show sideSign b' = D.det from ?_]
      · exact h1.symm.trans h2
      · rw [det_eq_of_apply]
        simp [D]
    obtain ⟨z, hz, w, hT⟩ := key true l hl
    obtain ⟨z', hz', w', hF⟩ := key false l' hl'
    have hc : IsPreconnected Pᶜ := Set.compl_eq_univ_sdiff P ▸
      Manifold.isPreconnected_diff_finite (I := 𝓘(ℝ, ℂ))
        (Module.one_lt_rank_of_one_lt_finrank (one_lt_two.trans_eq
          Complex.finrank_real_complex.symm)) isOpen_univ isPreconnected_univ
        (fun x _ => BoundarylessManifold.isInteriorPoint) hPf
    have hfz := mul_det_pos hPo hc hf hfi hz hz'
    have hBw := mul_det_pos isOpen_univ isPreconnected_univ hBd.contMDiffOn hBi
      (mem_univ w) (mem_univ w')
    have hprod := congrArg₂ (· * ·) hT hF
    rcases Int.units_eq_one_or (M.sign (i, true)) with h | h <;>
      rcases Int.units_eq_one_or (M.sign (i, false)) with h' | h' <;>
      simp only [h, h', sideSign, cond_true, cond_false, Units.val_one, Units.val_neg, Int.cast_neg,
        Int.cast_one, neg_neg] at hprod ⊢ <;>
      nlinarith [mul_pos hfz (mul_pos hr hr)]
  have hper : ∀ i r, Periodic (fun θ => e i (θ, r)) (2 * π) := fun i r θ => by
    simp only [e, add_div, div_self h2π, (hb i).periodic]
  have hinv : InjOn f Pᶜ := fun z hz z' hz' h => by
    rw [← hleft z hz, h, hleft z' hz']
  refine ⟨⟨f, e, M.sign, M.radius, M.radius_pos, hrad, hf, hfi, hinv, ?_, fun i => ?_, fun i => ?_,
    hper, fun i => ?_, fun i θ θ' h => ?_, hend, fun k hk θ r hr hr' => ?_, fun k l hk => ?_,
    hsign⟩⟩
  · refine (mapsTo_iff_image_subset.1 hmap).antisymm fun y hy =>
      ⟨M.invFun (d y), hP ▸ M.mapsTo_invFun (hcs y hy), ?_⟩
    simp [f, M.rightInvOn (hcs y hy)]
  · exact d.symm.continuous.comp ((hb i).contMDiff.continuous.comp (by fun_prop))
  · exact d.toHomeomorph.symm.isOpenMap.comp
      ((Manifold.isOpenMap_of_bijective_mfderiv ((hb i).contMDiff.of_le (by simp))
        (hb i).bijective_mfderiv).comp
        ((Homeomorph.mulRight₀ (2 * π)⁻¹ (inv_ne_zero h2π)).prodCongr
          (Homeomorph.refl ℝ)).isOpenMap)
  · rw [← hc' i]
    exact (show Surjective fun θ : ℝ => θ / (2 * π) from fun t => ⟨t * (2 * π), by field_simp⟩)
      |>.range_comp (fun t => d.symm (b i (t, 0)))
  · obtain ⟨m, hm⟩ := ((hb i).injective_mod _ _ (d.symm.injective h)).2
    exact ⟨m, by field_simp at hm; linarith⟩
  · refine ⟨Canon.AxisPunctures.endPoint (M.endEquiv k) r
      ((M.sign k : ℤ) * (θ / (2 * π))), ?_, ?_⟩
    · rw [hM, hk, Canon.AxisPunctures.endPoint, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 hr.le)]
    · simp [f, e, M.toFun_endPoint _ _ _ hr hr', hside]
  · obtain ⟨i, b'⟩ := k
    have hσ : (M.sign (i, b') : ℤ) * (M.sign (i, b') : ℤ) = 1 := by
      rcases Int.units_eq_one_or (M.sign (i, b')) with h | h <;> simp [h]
    have hinj : ∀ q, Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (d.symm ∘ b i) q) := fun q => by
      rw [mfderiv_comp q (d.symm.mdifferentiable (by simp) _)
        ((hb i).contMDiff.mdifferentiableAt (by simp))]
      exact ((d.symm.isLocalDiffeomorph _).bijective_mfderiv (by simp)).1.comp
        ((hb i).bijective_mfderiv q).1
    obtain ⟨A, hA, hAr⟩ := MOV.exists_isSmoothEnd_of_band (f := f) (p := ((l : ℕ) : ℂ))
      (d.symm.contMDiff.comp (hb i).contMDiff) hinj
      (fun t s => congrArg d.symm ((hb i).periodic t s))
      (fun t t' h => ((hb i).injective_mod _ _ (d.symm.injective h)).2) hσ
      (Canon.coreSide_mul_self b') M.radius_pos (by linarith) fun r t hr hrρ => by
        have h := M.toFun_endPoint (i, b') r t hr hrρ
        simp only [f, comp_apply, ← h, hM, hk, Canon.AxisPunctures.endPoint]
    exact ⟨A, hA, hAr.trans (hc' i)⟩

end FloerTheory.TorsionNonvanishing
