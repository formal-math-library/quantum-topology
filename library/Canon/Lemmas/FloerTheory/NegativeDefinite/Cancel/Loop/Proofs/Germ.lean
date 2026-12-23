/-
The germ in the upper end of the plane across the unstable space of a saddle.
-/
import Canon.Lemmas.FloerTheory.NegativeDefinite.Cancel.Loop.Proofs.Directions
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# The germ of the plane across a direction

In a linear chart at a zero of index one let the point `(0, ρ, 0, 0)` lead up to the upper end.
The points met there by the orbits through the plane `(t, ρ, re w, im w)` give coordinates
`(t, w)` about the point met by its orbit.

## Main definitions

* `FloerTheory.NegativeDefinite.planePoint ρ x`: the point of the plane.

## Main results

* `FloerTheory.NegativeDefinite.exists_germ`: the coordinates.
-/

noncomputable section

open Set Function Filter Canon
open scoped Manifold ContDiff Topology

namespace FloerTheory.NegativeDefinite

/-- The point `(t, ρ, re w, im w)`. -/
def planePoint (ρ : ℝ) (x : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) :=
  !₂[x.1, ρ, x.2.re, x.2.im]

/-- The points of the plane depend smoothly on the coordinates. -/
theorem contDiff_planePoint (ρ : ℝ) : ContDiff ℝ ∞ (planePoint ρ) := by
  refine (contDiff_piLp 2).2 fun l => ?_
  fin_cases l <;> simp only [planePoint]
  · simpa using contDiff_fst (𝕜 := ℝ) (E := ℝ) (F := ℂ)
  · simpa using contDiff_const (c := ρ)
  · simpa [comp_def] using Complex.reCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))
  · simpa [comp_def] using Complex.imCLM.contDiff.comp (contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ))

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) D]
  [IsManifold (𝓡 4) ∞ D] [T2Space D] {L : Type*} [TopologicalSpace L]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) L] [Nonempty L] {f : D → ℝ}
  {X : D → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → D → D} {O : Set D}
  {b c : ℝ} {jN : L → D}

/-- The orbits through the plane across a direction leading up give coordinates of the upper
end. -/
theorem exists_germ (hφ : IsFlowOf φ X) (hf : IsMorseFunction (𝓡 4) f) (hX : IsGradientLike f X)
    (hband : HandleCalculus.IsHeightBand 4 f O b c) (hjN : Injective jN)
    (hrN : range jN = {x ∈ closure O | f x = c})
    (hlN : IsLocalDiffeomorph (𝓘(ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ jN))
    {p : D} {χ : OpenPartialHomeomorph D (EuclideanSpace ℝ (Fin 4))} (hχ : IsLinearChart X p 1 χ)
    {r ρ : ℝ} (hbox : coordBox r ⊆ χ.target ∩ χ.symm ⁻¹' O) (hρ : 0 < ρ) (hρr : ρ < r)
    (hreach : χ.symm (planePoint ρ 0) ∈ range (orbitMap φ jN)) :
    ∃ P : ℝ × ℂ → L, (∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P x) ∧
      (∀ᶠ x in 𝓝 0, Bijective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P x)) ∧
      (∃ U ∈ 𝓝 (0 : ℝ × ℂ), InjOn P U) ∧
      ∀ᶠ x in 𝓝 0, planePoint ρ x ∈ χ.target ∧ planePoint ρ x ∈ coordBox r ∧
        ∃ s, 0 < s ∧ φ s (χ.symm (planePoint ρ x)) = jN (P x) := by
  set E := orbitMap φ jN
  have hinj : Injective E := injective_orbitMap hφ hf hX hband (.inr rfl) hrN hjN
  have hinv : ContinuousOn (invFun E) (range E) :=
    hlN.isOpenMap.continuousOn_range_of_leftInverse (leftInverse_invFun hinj)
  have hU : IsOpen (range E) := hlN.isOpenMap.isOpen_range
  have hr : 0 < r := hρ.trans hρr
  have hevbox : ∀ᶠ x : ℝ × ℂ in 𝓝 0, planePoint ρ x ∈ coordBox r := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℂ) hr] with x hx
    simp only [mem_ball_zero_iff, Prod.norm_def, max_lt_iff] at hx
    intro l
    fin_cases l
    · simpa [planePoint] using hx.1.le
    · simpa [planePoint, abs_of_pos hρ] using hρr.le
    · simpa [planePoint] using (Complex.abs_re_le_norm x.2).trans hx.2.le
    · simpa [planePoint] using (Complex.abs_im_le_norm x.2).trans hx.2.le
  have h0box := hevbox.self_of_nhds
  set z : ℝ × ℂ → D := fun x => χ.symm (planePoint ρ x) with hz
  have hzsm : ∀ x, planePoint ρ x ∈ χ.target → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 4) ∞ z x :=
    fun x hx => ((contMDiffOn_symm_of_mem_maximalAtlas hχ.mem_atlas).contMDiffAt
      (χ.open_target.mem_nhds hx)).comp x (contDiff_planePoint ρ).contMDiff.contMDiffAt
  have hzc : ContinuousAt z 0 := (hzsm 0 (hbox h0box).1).continuousAt
  have hev : ∀ᶠ x in 𝓝 0, planePoint ρ x ∈ coordBox r ∧ z x ∈ range E :=
    hevbox.and (hzc.eventually (hU.eventually_mem hreach))
  set P : ℝ × ℂ → L := fun x => levelPoint φ jN (z x)
  set σ : ℝ × ℂ → ℝ := fun x => (invFun E (z x)).1
  have heq : ∀ x, z x ∈ range E → z x = φ (σ x) (jN (P x)) := fun x hx => (invFun_eq hx).symm
  have hPsm : ∀ᶠ x in 𝓝 0, ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ P x := hev.mono fun x hx =>
    (contMDiffAt_levelPoint hφ hf hX hband (.inr rfl) hrN hjN hlN hx.2).comp x
      (hzsm x (hbox hx.1).1)
  -- the plane is met again along the orbits
  set σ₀ := σ 0
  set F : EuclideanSpace ℝ (Fin 4) → ℝ × ℂ := fun Y =>
    (Y 0 * Y 1 / ρ, (ρ / Y 1) • ((Y 2 : ℂ) + (Y 3 : ℂ) * Complex.I))
  set Q : L → ℝ × ℂ := fun y => F (χ (φ σ₀ (jN y)))
  have h1 : ContMDiff (𝓡 3) (𝓡 4) ∞ fun y => φ σ₀ (jN y) :=
    hlN.contMDiff.comp (contMDiff_const.prodMk contMDiff_id)
  have hP0 : ContinuousAt P 0 := hPsm.self_of_nhds.continuousAt
  have hz0 : φ σ₀ (jN (P 0)) = χ.symm (planePoint ρ 0) := (heq 0 hreach).symm
  have hQ : ∀ᶠ y in 𝓝 (P 0), MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Q y := by
    have hmem : φ σ₀ (jN (P 0)) ∈ χ.source := hz0 ▸ χ.map_target (hbox h0box).1
    have hc1 : ContinuousAt (fun y => χ (φ σ₀ (jN y)) 1) (P 0) :=
      (PiLp.continuous_apply 2 _ 1).continuousAt.comp
        (ContinuousAt.comp (g := χ) (f := fun y => φ σ₀ (jN y)) (χ.continuousAt hmem)
          h1.continuous.continuousAt)
    have hne : χ (φ σ₀ (jN (P 0))) 1 ≠ 0 := by
      rw [hz0, χ.right_inv (hbox h0box).1]
      simp [planePoint, hρ.ne']
    filter_upwards [h1.continuous.continuousAt.eventually (χ.open_source.eventually_mem hmem),
      hc1.eventually (eventually_ne_nhds hne)] with y hy hy1
    have hp : ∀ l : Fin 4, ContDiff ℝ ∞ fun Y : EuclideanSpace ℝ (Fin 4) => Y l :=
      fun l => (EuclideanSpace.proj l : EuclideanSpace ℝ (Fin 4) →L[ℝ] ℝ).contDiff
    have h2 : ContDiffAt ℝ ∞ F (χ (φ σ₀ (jN y))) :=
      ((((hp 0).mul (hp 1)).div_const ρ).contDiffAt).prodMk
        ((contDiffAt_const.div (hp 1).contDiffAt hy1).smul
          (((Complex.ofRealCLM.contDiff.comp (hp 2)).add
            ((Complex.ofRealCLM.contDiff.comp (hp 3)).mul contDiff_const)).contDiffAt))
    have h3 : ContMDiffAt (𝓡 3) (𝓡 4) ∞ (fun y => χ (φ σ₀ (jN y))) y :=
      ContMDiffAt.comp (g := χ) y (contMDiffAt_of_mem_maximalAtlas hχ.mem_atlas hy) h1.contMDiffAt
    exact (ContMDiffAt.comp (g := F) y h2.contMDiffAt h3).mdifferentiableAt (by simp)
  have hσc : ContinuousAt σ 0 := continuous_fst.continuousAt.comp (ContinuousAt.comp
    (g := invFun E) (f := z) ((hinv _ hreach).continuousAt (hU.mem_nhds hreach)) hzc)
  have hQP : ∀ᶠ x in 𝓝 0, Q (P x) = x := by
    have hc : ContinuousAt (fun x => linFlow 1 (σ₀ - σ x) (planePoint ρ x)) 0 :=
      (contDiff_linFlow (i := 1)).continuous.continuousAt.comp
        ((continuousAt_const.sub hσc).prodMk (contDiff_planePoint ρ).continuous.continuousAt)
    have hnb : coordBox r ∈ 𝓝 (linFlow 1 (σ₀ - σ 0) (planePoint ρ 0)) := by
      rw [show σ₀ - σ 0 = 0 from sub_self _, linFlow_zero]
      refine mem_of_superset ((isOpen_iInter_of_finite fun l : Fin 4 =>
        isOpen_lt (by fun_prop : Continuous fun Y : EuclideanSpace ℝ (Fin 4) => |Y l|)
          continuous_const).mem_nhds (mem_iInter.2 fun l => ?_))
        fun Y hY l => (mem_iInter.1 hY l : |Y l| < r).le
      fin_cases l <;> simp [planePoint, abs_of_pos hρ, hρr, hr]
    filter_upwards [hev, hc.preimage_mem_nhds hnb] with x hx hlx
    have hflow := hχ.flow_symm hφ hX.1 (fun Y hY => (hbox hY).1) hx.1 hlx
    show F (χ (φ σ₀ (jN (P x)))) = x
    rw [show φ σ₀ (jN (P x)) = φ (σ₀ - σ x) (z x) by rw [heq x hx.2, ← hφ.map_add, sub_add_cancel],
      hz, hflow, χ.right_inv (hbox hlx).1]
    set u := σ₀ - σ x
    have hlin : linFlow 1 u (planePoint ρ x) =
        !₂[x.1 / Real.exp u, Real.exp u * ρ, Real.exp u * x.2.re, Real.exp u * x.2.im] := by
      ext l
      fin_cases l <;> simp [planePoint, morseSign, Real.exp_neg, div_eq_inv_mul]
    show F (linFlow 1 u (planePoint ρ x)) = x
    rw [hlin]
    have he := (Real.exp_pos u).ne'
    generalize Real.exp u = e at he
    refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
      simp [F, -Complex.ofReal_div, -Complex.ofReal_mul] <;> field_simp
  refine ⟨P, hPsm, ?_, ?_, hev.mono fun x hx => ⟨(hbox hx.1).1, hx.1, -σ x, ?_, ?_⟩⟩
  · obtain ⟨U, hU, hUo, h0U⟩ := eventually_nhds_iff.1 hQP
    filter_upwards [hPsm, hUo.mem_nhds h0U, hP0.eventually hQ] with x hx hxU hxQ
    have hd : mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (id : ℝ × ℂ → ℝ × ℂ) x =
        (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Q (P x)).comp (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P x) := by
      rw [← mfderiv_comp x hxQ (hx.mdifferentiableAt (by simp))]
      exact (EventuallyEq.mfderiv_eq (f₁ := Q ∘ P) (f := id)
        (eventually_of_mem (hUo.mem_nhds hxU) hU)).symm
    rw [mfderiv_id] at hd
    have hinj' : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P x) := fun u v huv =>
      (DFunLike.congr_fun hd u).trans ((congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) Q (P x)) huv).trans
        (DFunLike.congr_fun hd v).symm)
    have : FiniteDimensional ℝ (TangentSpace 𝓘(ℝ, ℝ × ℂ) x) :=
      inferInstanceAs (FiniteDimensional ℝ (ℝ × ℂ))
    have : FiniteDimensional ℝ (TangentSpace (𝓡 3) (P x)) :=
      inferInstanceAs (FiniteDimensional ℝ (EuclideanSpace ℝ (Fin 3)))
    exact ⟨hinj', (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) P x).toLinearMap) (by
        show Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))
        simp [Module.finrank_prod, Complex.finrank_real_complex])).1 hinj'⟩
  · exact ⟨_, hQP, fun x hx y hy h => by rw [← hx, h]; exact hy⟩
  · rw [neg_pos]
    by_contra hle
    rw [not_lt] at hle
    have hy : jN (P x) ∈ {x ∈ closure O | f x = c} := hrN ▸ mem_range_self (P x)
    have h := hX.monotone_height hφ hf.1 (jN (P x)) hle
    simp only [hφ.map_zero, hy.2, ← heq x hx.2] at h
    exact absurd (hband.mem_Ioo _ (hbox hx.1).2).2 h.not_gt
  · show φ (-σ x) (z x) = _
    rw [heq x hx.2, hφ.neg_apply]

end FloerTheory.NegativeDefinite
