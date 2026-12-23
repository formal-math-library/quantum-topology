/-
A sheet turned by a generic small angle.
-/
import Canon.Bridge.Proofs.Sutured.Hierarchy.General.GeneralTurn
import Canon.Lemmas.Manifold.RegularValue

/-!
# A sheet turned by a generic angle

Turned by almost every small angle a sheet crosses another one transversally, also on the edge of
the piece. At a bad angle the differential of the turn is a combination of the differentials of the
other sheet map and of the height. With the coefficients as new variables this is a critical point
of a single function, so the bad angles form a null set.

## Main results

* `FurtherTheorems.ZeroSurgery.volume_image_critical_onLevels_eq_zero`
* `FurtherTheorems.ZeroSurgery.exists_isTransversePair_turnedMap`
-/

noncomputable section

open Set Filter Function Topology MeasureTheory Canon Canon.Sutured
open scoped Manifold ContDiff Real

namespace FurtherTheorems.ZeroSurgery

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] [SigmaCompactSpace N]

/-- The values of a function at the common zeros of two others at which its differential vanishes
along the common kernel of theirs form a null set. -/
theorem volume_image_critical_onLevels_eq_zero {q b h : N → ℝ}
    (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h) :
    volume (q '' {x | b x = 0 ∧ h x = 0 ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) b x v = 0 → mvfderiv (𝓡 3) h x v = 0 → mvfderiv (𝓡 3) q x v = 0}) = 0 := by
  let Q : N × ℝ × ℝ → ℝ := fun p => q p.1 - (p.2.1 * b p.1 + p.2.2 * h p.1)
  have hfst : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ × ℝ)) (𝓡 3) ∞ (Prod.fst : N × ℝ × ℝ → N) :=
    contMDiff_fst
  have hsnd : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (Prod.snd : N × ℝ × ℝ → ℝ × ℝ) :=
    contMDiff_snd
  have hQ : ContMDiff ((𝓡 3).prod 𝓘(ℝ, ℝ × ℝ)) 𝓘(ℝ, ℝ) ∞ Q :=
    (hq.comp hfst).sub (((contDiff_fst.contMDiff.comp hsnd).mul (hb.comp hfst)).add
      ((contDiff_snd.contMDiff.comp hsnd).mul (hh.comp hfst)))
  refine measure_mono_null ?_ (Manifold.volume_image_setOf_mfderiv_eq_zero
    (fun _ => BoundarylessManifold.isInteriorPoint) hQ)
  rintro _ ⟨x, ⟨hx, hx', hk⟩, rfl⟩
  obtain ⟨l, m, hlm⟩ : ∃ l m : ℝ, ∀ v : EuclideanSpace ℝ (Fin 3),
      mvfderiv (𝓡 3) q x v = l * mvfderiv (𝓡 3) b x v + m * mvfderiv (𝓡 3) h x v := by
    let L (f : N → ℝ) : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ :=
      (mvfderiv (𝓡 3) f x : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).toLinearMap
    have hL := mem_span_of_iInf_ker_le_ker (L := ![L b, L h]) (K := L q) fun v hv => by
      rw [Submodule.mem_iInf] at hv
      exact hk v (hv 0) (hv 1)
    rw [Matrix.range_cons_cons_empty] at hL
    obtain ⟨l, m, hlm⟩ := Submodule.mem_span_pair.1 hL
    exact ⟨l, m, fun v => (LinearMap.congr_fun hlm v).symm⟩
  refine ⟨(x, l, m), ContinuousLinearMap.ext fun w => ?_, by simp [Q, hx, hx']⟩
  have hd {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x :=
    hf.mdifferentiableAt (by simp)
  have hc (c : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun _ : N => c := contMDiff_const
  have h1 : mvfderiv (𝓡 3) (q - ((fun _ => l) * b + (fun _ => m) * h)) x w.1 = 0 := by
    rw [mvfderiv_sub (hd hq) (hd (((hc l).mul hb).add ((hc m).mul hh))),
      mvfderiv_add (hd ((hc l).mul hb)) (hd ((hc m).mul hh)), mvfderiv_mul (hd (hc l)) (hd hb),
      mvfderiv_mul (hd (hc m)) (hd hh)]
    rw [hx, hx', zero_smul, zero_smul, add_zero, add_zero]
    exact sub_eq_zero.2 (hlm w.1)
  have h2 : (fun r : ℝ × ℝ => Q (x, r)) = fun _ => q x := funext fun r => by simp [Q, hx, hx']
  rw [mfderiv_prod_eq_add_apply (hQ.mdifferentiableAt (by simp)), h2, mfderiv_const]
  exact (add_zero _).trans h1

/-- Turned by a generic small angle a sheet crosses a given one transversally, also on the edge. -/
theorem exists_isTransversePair_turnedMap [T2Space N] {P : Piece N} {φ ψ : N → ℂ}
    (hψ : P.IsSheet ψ) (hφ : P.IsSheet φ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η ∈ Ioo 0 ε, P.IsTransversePair (turnedMap ψ η) φ ∧
      Nonempty (P.sheet ψ ≃ₜ P.sheet (turnedMap ψ η)) := by
  obtain ⟨η₁, hη₁, -, hturn⟩ := hψ.exists_turnedMap
  have hre : Continuous fun x => (ψ x).re := Complex.continuous_re.comp hψ.contMDiff.continuous
  -- a smooth function that is the turn near one
  let G : N → ℝ := fun x => Real.smoothTransition (4 * (ψ x).re - 1) * turn (ψ x)
  have hG : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G := fun x => by
    rcases lt_or_ge (ψ x).re (1 / 4) with h | h
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hre.continuousAt.eventually_lt_const h] with y hy
      show Real.smoothTransition _ * _ = _
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
    · refine ContMDiffAt.mul ?_ ((contDiffAt_turn (Complex.mem_slitPlane_iff.2
        (.inl (by linarith)))).contMDiffAt.comp x (hψ.contMDiff x))
      exact (Real.smoothTransition.contDiff.comp ((contDiff_const.mul
        Complex.reCLM.contDiff).sub contDiff_const)).contMDiff.comp hψ.contMDiff x
  have hGe {x : N} (hx : 1 / 2 < (ψ x).re) : G =ᶠ[𝓝 x] fun y => turn (ψ y) := by
    filter_upwards [hre.continuousAt.eventually_const_lt hx] with y hy
    show Real.smoothTransition _ * _ = _
    rw [Real.smoothTransition.one_of_one_le (by linarith), one_mul]
  -- the bad angles
  let Z (h : N → ℝ) : Set ℝ := G '' {x | (φ x).im = 0 ∧ h x = 0 ∧ ∀ v : EuclideanSpace ℝ (Fin 3),
    mvfderiv (𝓡 3) (fun y => (φ y).im) x v = 0 → mvfderiv (𝓡 3) h x v = 0 →
      mvfderiv (𝓡 3) G x v = 0}
  obtain ⟨η, ⟨hη, hηε⟩, hηZ⟩ : ∃ η ∈ Ioo 0 (min ε (min η₁ (1 / 8))), η ∉ Z 0 ∪ Z P.height := by
    by_contra! hall
    have h0 := measure_mono_null hall (measure_union_null
      (volume_image_critical_onLevels_eq_zero hG hφ.contMDiff_im contMDiff_const)
      (volume_image_critical_onLevels_eq_zero hG hφ.contMDiff_im P.isCompactSide.contMDiff))
    rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero, sub_zero] at h0
    exact (lt_min hε (lt_min hη₁ (by norm_num))).not_ge h0
  simp only [lt_min_iff] at hηε
  obtain ⟨hηε, hη1, hη8⟩ := hηε
  obtain ⟨hs, he⟩ := hturn η (by rwa [abs_of_pos hη])
  have hd {f : N → ℝ} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (x : N) :
    MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x := hf.mdifferentiableAt (by simp)
  -- a direction along the other levels in which the turned map moves
  have key {h : N → ℝ} (hh : η ∉ Z h) {x : N} (h1 : turnedMap ψ η x = 1) (h2 : φ x = 1)
      (h3 : h x = 0) : ∃ v : TangentSpace (𝓡 3) x, mvfderiv (𝓡 3) (fun y => (φ y).im) x v = 0 ∧
        mvfderiv (𝓡 3) h x v = 0 ∧ mvfderiv (𝓡 3) (fun y => (turnedMap ψ η y).im) x v ≠ 0 := by
    have h4 := turnedMap_eq_one_iff.1 h1
    have h5 : 1 / 2 < (ψ x).re := by
      rw [h4, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
      have h5 : 0 < 2 * π * η := by positivity
      have h6 : 2 * π * η < 1 := by nlinarith [Real.pi_lt_d2]
      exact lt_of_lt_of_le (by nlinarith) Real.one_sub_sq_div_two_le_cos
    have h6 : G x = η := (hGe h5).eq_of_nhds.trans ((congrArg turn h4).trans
      (turn_exp (by rw [abs_of_pos hη]; linarith)))
    by_contra! hall
    refine hh ⟨x, ⟨by simp [h2], h3, fun v hv hv' => ?_⟩, h6⟩
    have h7 := hall v hv hv'
    have h8 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      (hasMFDerivAt_im_turnedMap hψ.contMDiff (by rw [abs_of_pos hη]; linarith) h1).mfderiv
    have h9 := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L v)
      ((hGe h5).mfderiv_eq (I := 𝓡 3) (I' := 𝓘(ℝ, ℝ)))
    exact h9.trans ((mul_eq_zero.1 (h8.symm.trans h7)).resolve_left Real.two_pi_pos.ne')
  refine ⟨η, ⟨hη, hηε⟩, Piece.IsTransversePair.symm ⟨hφ, hs, fun x hx => ?_, fun x hx => ?_⟩, he⟩
  · obtain ⟨v, h1, -, h2⟩ := key (fun h => hηZ (.inl h)) hx.2.2 hx.1.2 rfl
    exact surjective_mfderiv_pair (hd hφ.contMDiff_im x) (hd hs.contMDiff_im x)
      (hφ.regular x hx.1.1 hx.1.2) h1 h2
  · obtain ⟨v, h1, h2, h3⟩ := key (fun h => hηZ (.inr h)) hx.2.2 hx.1.2 hx.1.1
    rintro ⟨⟨α, β⟩, γ⟩
    obtain ⟨u, hu⟩ := hφ.transverse x hx.1.1 hx.1.2 (γ, α)
    have hh := hd P.isCompactSide.contMDiff x
    obtain ⟨h4, h5⟩ := Prod.ext_iff.1
      ((mfderiv_pair_apply hh (hd hφ.contMDiff_im x) u).symm.trans hu)
    let D (f : N → ℝ) := mvfderiv (𝓡 3) f x
    let a := fun y => (turnedMap ψ η y).im
    let w := u + ((β - D a u) / D a v) • v
    have hD (f : N → ℝ) : D f w = D f u + (β - D a u) / D a v * D f v := by
      rw [map_add, map_smul, smul_eq_mul]
    refine ⟨w, (mfderiv_pair_apply ((hd hφ.contMDiff_im x).prodMk_space
      (hd hs.contMDiff_im x)) hh _).trans (Prod.ext ((mfderiv_pair_apply (hd hφ.contMDiff_im x)
        (hd hs.contMDiff_im x) _).trans (Prod.ext ((hD _).trans ?_) ((hD _).trans ?_)))
          ((hD _).trans ?_))⟩
    · rw [show D _ v = 0 from h1, mul_zero, add_zero]
      exact h5
    · rw [div_mul_cancel₀ _ h3, add_sub_cancel]
    · rw [show D _ v = 0 from h2, mul_zero, add_zero]
      exact h4

end FurtherTheorems.ZeroSurgery

end
