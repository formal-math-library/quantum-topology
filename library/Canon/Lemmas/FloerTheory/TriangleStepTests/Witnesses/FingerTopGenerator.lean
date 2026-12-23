/-
The top generators of a circle of the Clifford torus and its finger.
-/
import Canon.FloerAnalysis.Naturality.TopGenerator
import Canon.Lemmas.FloerTheory.TriangleStepTests.Witnesses.FingerTriangle.LowerCount
import Canon.Lemmas.FloerAnalysis.CLS.Representative
import Canon.Lemmas.HeegaardFloer.ComplexStructurePath
import Canon.Lemmas.HeegaardFloer.Conjugation.TopGenerator
import Canon.Models.FloerAnalysis.SineBigonGrading

/-!
# Top generators of the finger moves

The meridian and the sine wave over it, the basepoint at the angles `(π, π)`, have the crossing
at the angle `0` as their top generator for the complex structure.  Two antiholomorphic maps
carry them to the longitude and its finger, in this order, and that crossing to the angle `π / 2`
on the longitude; the exchange of the angles carries these to the finger of the meridian and the
meridian.

## Main results

* `FloerTheory.FingerTriangle.isTopGenerator_finger`: the top generator of the longitude and its
  finger.
* `FloerTheory.FingerTriangle.isTopGenerator_finger'`: that of the finger of the meridian and the
  meridian.
-/

open scoped Manifold ContDiff Real Topology
open Set Filter HeegaardFloer HeegaardFloer.Conjugation FloerAnalysis
open FloerAnalysis.CliffordFinger TorusSphereMaps
open FloerAnalysis.SineBigon (Gen wave outerPoint upperGen lowerGen crossingHeight mem_range_flat
  mem_range_wave)

noncomputable section

namespace FloerTheory.FingerTriangle

/-! ### The sine wave -/

/-- The basepoint at the angles `(π, π)`. -/
def antipode : AngleTorus := AngleTorus.mk (Circle.exp π) (Circle.exp π)

/-- The points of second angle `π` are off both curves. -/
theorem notMem_of_snd_eq {q : AngleTorus} (hq : q.2 = Circle.exp π) (k : Fin 1) :
    q ∉ range (TorusSlopes.flat k) ∪ range (wave 1 k) := by
  rintro (h | h)
  · refine GenusOneDiagrams.exp_ne_exp Real.pi_ne_zero ?_
      ((hq.symm.trans (mem_range_flat.1 h)).trans Circle.exp_zero.symm)
    rw [sub_zero, abs_of_pos Real.pi_pos]
    linarith [Real.pi_pos]
  · have h' := hq.symm.trans (mem_range_wave.1 h)
    have hb := (Complex.abs_im_le_norm _).trans_eq (Circle.norm_coe q.1)
    obtain ⟨h1, h2⟩ := abs_le.1 hb
    refine GenusOneDiagrams.exp_ne_exp ?_ ?_ h'
    · linarith [Real.pi_gt_three]
    · rw [abs_of_pos (by linarith [Real.pi_gt_three])]
      linarith [Real.pi_gt_three]

/-- The band of second angle `π` joins the two basepoints off both curves. -/
theorem antipode_mem_component :
    antipode ∈ connectedComponentIn
      (⋃ k, range (TorusSlopes.flat k) ∪ range (wave 1 k))ᶜ outerPoint := by
  have hc : IsPreconnected (range fun t : ℝ => AngleTorus.mk (Circle.exp t) (Circle.exp π)) :=
    isPreconnected_range (AngleTorus.continuous_mk Circle.exp.continuous continuous_const)
  refine hc.subset_connectedComponentIn ⟨0, ?_⟩ ?_ ⟨π, rfl⟩
  · exact Prod.ext Circle.exp_zero rfl
  · rintro _ ⟨t, rfl⟩ h
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact notMem_of_snd_eq rfl k hk

/-- The curves are closed. -/
theorem isClosed_flat_wave :
    (∀ k, IsClosed (range (TorusSlopes.flat k))) ∧ ∀ k, IsClosed (range (wave 1 k)) :=
  ⟨fun _ => (isCompact_range (AngleTorus.continuous_mk continuous_id continuous_const)).isClosed,
    fun _ => (isCompact_range (AngleTorus.continuous_mk continuous_id
      (Circle.exp.continuous.comp (continuous_const.mul
        (Complex.continuous_im.comp continuous_subtype_val))))).isClosed⟩

/-- The two basepoints have the same multiplicity in every class. -/
theorem hasClassMultiplicity_antipode_iff {x y : SymmetricProductSpace AngleTorus 1}
    (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat)) (torus (range ∘ wave 1)) x y) (n : ℤ) :
    HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1)
        antipode φ n ↔
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1)
        outerPoint φ n := by
  have hoff : ∀ q : AngleTorus, q.2 = Circle.exp π →
      q ∉ ⋃ k, range (TorusSlopes.flat k) ∪ range (wave 1 k) := fun q hq h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact notMem_of_snd_eq hq k hk
  refine ⟨fun h => CLS.hasClassMultiplicity_of_mem_connectedComponentIn isClosed_flat_wave.1
      isClosed_flat_wave.2 (hoff _ rfl) ?_ h,
    fun h => CLS.hasClassMultiplicity_of_mem_connectedComponentIn isClosed_flat_wave.1
      isClosed_flat_wave.2 (hoff _ rfl) antipode_mem_component h⟩
  rw [← connectedComponentIn_eq antipode_mem_component]
  exact mem_connectedComponentIn (hoff _ rfl)

/-- For the complex structure and the basepoint at `(π, π)` the crossing at the angle `0` is the
top generator. -/
theorem isTopGenerator_wave :
    IsTopGenerator (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode
      StandardDisk.smulI
      (Finsupp.single (upperGen, ⟨0, Set.self_mem_Iic⟩) 1) := by
  classical
  have hm : ∀ (y y' : Gen) (φ : WhitneyClass (torus (range ∘ TorusSlopes.flat))
      (torus (range ∘ wave 1)) y.1 y'.1) (n : ℤ),
      HasClassMultiplicity SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1)
        antipode φ n → n = 0 := fun y y' φ n h =>
    SineBigon.multiplicity_outerPoint_eq_zero y y' φ ((hasClassMultiplicity_antipode_iff φ n).1 h)
  have htor : ∀ y : Gen,
      IsTorsionGenerator (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode y :=
    fun y φ μ n hμ hn => by
      rw [(SineBigon.isMaslovIndex_iff_height y y φ μ).1 hμ, hm y y φ n hn]
      simp
  have hd : nonPositiveDifferential (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode
      StandardDisk.smulI = 0 := by
    have hc : ∀ (x y : Gen) (n : ℤ),
        levelCount SymmetricProductSpace.mk (range ∘ TorusSlopes.flat) (range ∘ wave 1) antipode
          StandardDisk.smulI x.1 y.1 n = 0 := by
      intro x y n
      refine Eq.trans ?_ (SineBigon.levelCount_eq_zero x y n)
      unfold levelCount
      refine if_congr Iff.rfl rfl (congrArg (diskCount _ _ _ _ x.1 y.1) (funext fun φ =>
        propext (and_congr Iff.rfl (forall_congr' fun k =>
          iff_congr (hasClassMultiplicity_antipode_iff φ k) Iff.rfl))))
    refine Finsupp.lhom_ext fun p r => ?_
    rw [nonPositiveDifferential, levelDifferential, Finsupp.linearCombination_single]
    simp [hc]
  refine ⟨fun y y' _ _ => ?_, crossingHeight, 1, fun y y' _ _ φ μ n hμ hn => ?_, fun p hp => ?_,
    by simp [hd], ?_, fun θ' hhom _ => ?_, fun e' θ' he' hhom _ => ?_⟩
  · obtain ⟨φ, μ, n, hμ, hn⟩ := SineBigon.exists_class_outerPoint y y'
    exact ⟨φ, μ, n, hμ, (hasClassMultiplicity_antipode_iff φ n).2 hn⟩
  · rw [(SineBigon.isMaslovIndex_iff_height y y' φ μ).1 hμ, hm y y' φ n hn]
    ring
  · rw [Finsupp.support_single _ one_ne_zero, Finset.mem_singleton] at hp
    subst hp
    exact ⟨htor _, by simp⟩
  · rw [hd, LinearMap.range_zero, Submodule.mem_bot, Finsupp.single_eq_zero]
    exact one_ne_zero
  · have hsupp : θ'.support ⊆ {(upperGen, ⟨0, Set.self_mem_Iic⟩)} := fun p hp => by
      have h1 := (hhom p hp).2
      have hi : (p.2 : ℤ) ≤ 0 := p.2.2
      rcases SineBigon.eq_upperGen_or_eq_lowerGen p.1 with h | h <;> rw [h] at h1 <;> simp at h1
      · exact Finset.mem_singleton.2 (Prod.ext h (Subtype.ext (show (p.2 : ℤ) = 0 by omega)))
      · omega
    obtain ⟨r, rfl⟩ := Finsupp.support_subset_singleton'.1 hsupp
    rcases (by decide : ∀ r : ZMod 2, r = 0 ∨ r = 1) r with rfl | rfl <;> simp
  · have : θ' = 0 := Finsupp.support_eq_empty.1 (Finset.eq_empty_iff_forall_notMem.2
      fun p hp => by
        have h1 := (hhom p hp).2
        have hi : (p.2 : ℤ) ≤ 0 := p.2.2
        rcases SineBigon.eq_upperGen_or_eq_lowerGen p.1 with h | h <;> rw [h] at h1 <;>
          simp at h1 <;> omega)
    rw [this]
    exact zero_mem _

/-! ### Two antiholomorphic maps -/

/-- The exchange `(x, y) ↦ (y + π, x)` of the torus. -/
def shiftedSwap : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk (Circle.exp π * q.2) q.1
  invFun q := AngleTorus.mk q.2 ((Circle.exp π)⁻¹ * q.1)
  left_inv q := Prod.ext rfl (inv_mul_cancel_left (Circle.exp π) q.2)
  right_inv q := Prod.ext (mul_inv_cancel_left (Circle.exp π) q.1) rfl
  continuous_toFun :=
    AngleTorus.continuous_mk (continuous_const.mul AngleTorus.continuous_snd)
      AngleTorus.continuous_fst
  continuous_invFun :=
    AngleTorus.continuous_mk AngleTorus.continuous_snd
      (continuous_const.mul AngleTorus.continuous_fst)

/-- The reflection `(x, y) ↦ (x, π / 2 - y)` of the torus. -/
def heightFlip : AngleTorus ≃ₜ AngleTorus where
  toFun q := AngleTorus.mk q.1 (Circle.exp (π / 2) * q.2⁻¹)
  invFun q := AngleTorus.mk q.1 (Circle.exp (π / 2) * q.2⁻¹)
  left_inv q := Prod.ext rfl (by
    show Circle.exp (π / 2) * (Circle.exp (π / 2) * q.2⁻¹)⁻¹ = q.2
    rw [mul_inv, inv_inv, mul_inv_cancel_left])
  right_inv q := Prod.ext rfl (by
    show Circle.exp (π / 2) * (Circle.exp (π / 2) * q.2⁻¹)⁻¹ = q.2
    rw [mul_inv, inv_inv, mul_inv_cancel_left])
  continuous_toFun := AngleTorus.continuous_mk AngleTorus.continuous_fst
    (continuous_const.mul AngleTorus.continuous_snd.inv)
  continuous_invFun := AngleTorus.continuous_mk AngleTorus.continuous_fst
    (continuous_const.mul AngleTorus.continuous_snd.inv)

/-- A homeomorphism that is `z ↦ c conj z` in the charts, `c` not zero, is antiholomorphic. -/
theorem isAntiBiholomorphic_of_isChartLinear {F : AngleTorus ≃ₜ AngleTorus} {c : ℂ} (hc : c ≠ 0)
    (h : TorusSymmetries.IsChartLinear F (c • (Complex.conjCLE : ℂ →L[ℝ] ℂ))) :
    IsAntiBiholomorphic F := by
  have hd : ∀ p v, surfaceDeriv F p v = c * (starRingEnd ℂ) v := fun p v =>
    congrArg (fun L : ℂ →L[ℝ] ℂ => L v) (h.mfderiv_eq p)
  refine ⟨⟨h.contMDiff, fun p v => ?_⟩, fun p a b hab => ?_⟩
  · show surfaceDeriv F p (Complex.I * v) = -(Complex.I * surfaceDeriv F p v)
    rw [hd, hd, map_mul, Complex.conj_I]
    ring
  · exact star_injective (R := ℂ)
      (mul_left_cancel₀ hc (((hd p a).symm.trans hab).trans (hd p b)))

/-- Both maps are antiholomorphic. -/
theorem isAntiBiholomorphic_shiftedSwap_heightFlip :
    IsAntiBiholomorphic shiftedSwap ∧ IsAntiBiholomorphic heightFlip := by
  refine ⟨isAntiBiholomorphic_of_isChartLinear Complex.I_ne_zero
    ⟨shiftedSwap.continuous, fun p w hw => ?_⟩,
    isAntiBiholomorphic_of_isChartLinear one_ne_zero
      ⟨heightFlip.continuous, fun p w hw => ?_⟩⟩
  · obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
    rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
    change ((AngleTorus.angleChart (Circle.exp π * p.2)
          (Circle.exp π * (p.2 * Circle.exp w.im)) : ℝ) : ℂ) +
      ((AngleTorus.angleChart p.1 (p.1 * Circle.exp w.re) : ℝ) : ℂ) * Complex.I = _
    rw [← mul_assoc, AngleTorus.angleChart_mul_exp _ h2.1 h2.2,
      AngleTorus.angleChart_mul_exp _ h1.1 h1.2]
    apply Complex.ext <;> simp
  · obtain ⟨h1, h2⟩ := TorusSymmetries.mem_Ioo_of_mem_target hw
    rw [AngleTorus.chart_symm_apply, AngleTorus.chart_apply]
    change ((AngleTorus.angleChart p.1 (p.1 * Circle.exp w.re) : ℝ) : ℂ) +
      ((AngleTorus.angleChart (Circle.exp (π / 2) * p.2⁻¹)
        (Circle.exp (π / 2) * (p.2 * Circle.exp w.im)⁻¹) : ℝ) : ℂ) * Complex.I = _
    rw [AngleTorus.angleChart_mul_exp _ h1.1 h1.2, mul_inv, ← Circle.exp_neg, ← mul_assoc,
      AngleTorus.angleChart_mul_exp _ (by linarith [h2.2]) (by linarith [h2.1])]
    apply Complex.ext <;> simp

/-- The composite of the two maps carries the meridian to the longitude and the wave to the
finger. -/
theorem image_flat_wave (k : Fin 1) :
    heightFlip '' (shiftedSwap '' range (TorusSlopes.flat k)) = range (upperCircle k) ∧
      heightFlip '' (shiftedSwap '' range (wave 1 k)) = range (finger k) := by
  have hsurj : Function.Surjective fun u : Circle => Circle.exp (π / 2) * u⁻¹ := fun v =>
    ⟨(Circle.exp (π / 2))⁻¹⁻¹ * v⁻¹, by simp⟩
  constructor
  · rw [← range_comp, ← range_comp, ← hsurj.range_comp (upperCircle k)]
    refine congrArg range (funext fun u => Prod.ext ?_ rfl)
    exact mul_one (Circle.exp π)
  · rw [← range_comp, ← range_comp, ← hsurj.range_comp (finger k)]
    refine congrArg range (funext fun u => Prod.ext ?_ rfl)
    show Circle.exp π * Circle.exp (1 * (u : ℂ).im) =
      Circle.exp (fingerHeight 1 ((Circle.exp (π / 2) * u⁻¹ : Circle) : ℂ))
    rw [← Circle.exp_add, fingerHeight, one_mul, one_mul]
    congr 2
    simp [Circle.coe_exp]

/-- The complex structure is carried to the conjugate of itself. -/
theorem intertwinesConjugate_smulI {F : AngleTorus ≃ₜ AngleTorus}
    (hF : IsAntiBiholomorphic F) :
    IntertwinesConjugate (symDiffeomorph hF 1)
      StandardDisk.smulI
      StandardDisk.smulI :=
  fun _ _ p v => symDeriv_smul_I hF p v

/-- The top generator with one corner is carried to one with the image corner. -/
theorem isTopGenerator_single_conj {h : AngleTorus ≃ₜ AngleTorus}
    {a b a' b' : Fin 1 → Set AngleTorus} (H : IsConjugateCurves h a b a' b') {z z' : AngleTorus}
    (hz : h z = z') {y : ↥(torus a ∩ torus b)} {y' : ↥(torus a' ∩ torus b')}
    (hy : symHomeomorph h 1 y.1 = y'.1)
    (hθ : IsTopGenerator a b z StandardDisk.smulI
      (Finsupp.single (y, ⟨0, Set.self_mem_Iic⟩) 1)) :
    IsTopGenerator a' b' z' StandardDisk.smulI
      (Finsupp.single (y', ⟨0, Set.self_mem_Iic⟩) 1) := by
  subst hz
  have hJ : IsAlmostComplexPath 𝓘(ℝ, Fin 1 → ℂ)
      (StandardDisk.smulI : ℝ → ∀ x : SymmetricProductSpace AngleTorus 1,
        TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin 1 → ℂ) x) :=
    ComplexStructurePath.isAlmostComplexPath_smul_I
  have := isTopGenerator_conj H z hJ hJ (intertwinesConjugate_smulI H.anti) hθ
  rw [IsConjugateCurves.chainMap, Finsupp.domLCongr_single, Equiv.prodCongr_apply,
    Prod.map_apply, Equiv.refl_apply] at this
  rwa [show H.generatorEquiv y = y' from Subtype.ext hy] at this

/-- **The top generator of the longitude and its finger** for the complex structure and the
point outside their bigons is their crossing at the angle `π / 2`, at the level `0`. -/
theorem isTopGenerator_finger
    (h : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger)) :
    IsTopGenerator (range ∘ upperCircle) (range ∘ finger) point
      (complexStructurePath (SymmetricProductSpace AngleTorus 1))
      (Finsupp.single (⟨thetaCorner, h⟩, ⟨0, Set.self_mem_Iic⟩) 1) := by
  obtain ⟨hS, hT⟩ := isAntiBiholomorphic_shiftedSwap_heightFlip
  have H₁ : IsConjugateCurves shiftedSwap (range ∘ TorusSlopes.flat) (range ∘ wave 1)
      (fun k => shiftedSwap '' range (wave 1 k))
      (fun k => shiftedSwap '' range (TorusSlopes.flat k)) :=
    ⟨hS, ⟨Equiv.refl _, fun _ => rfl⟩, ⟨Equiv.refl _, fun _ => rfl⟩, isClosed_flat_wave.1,
      isClosed_flat_wave.2, fun i j e => absurd (Subsingleton.elim i j) e,
      fun i j e => absurd (Subsingleton.elim i j) e⟩
  have H₂ : IsConjugateCurves heightFlip (fun k => shiftedSwap '' range (wave 1 k))
      (fun k => shiftedSwap '' range (TorusSlopes.flat k)) (range ∘ upperCircle)
      (range ∘ finger) :=
    ⟨hT, ⟨Equiv.refl _, fun k => (image_flat_wave k).1.symm⟩,
      ⟨Equiv.refl _, fun k => (image_flat_wave k).2.symm⟩,
      fun k => shiftedSwap.isClosed_image.2 (isClosed_flat_wave.2 k),
      fun k => shiftedSwap.isClosed_image.2 (isClosed_flat_wave.1 k),
      fun i j e => absurd (Subsingleton.elim (α := Fin 1) i j) e,
      fun i j e => absurd (Subsingleton.elim (α := Fin 1) i j) e⟩
  refine isTopGenerator_single_conj H₂ ?_ ?_
    (isTopGenerator_single_conj H₁ rfl (y' := H₁.generatorEquiv upperGen) rfl isTopGenerator_wave)
  · refine Prod.ext ?_ ?_
    · show Circle.exp π * Circle.exp π = 1
      rw [← Circle.exp_add, ← two_mul, Circle.exp_two_pi]
    · show Circle.exp (π / 2) * (Circle.exp π)⁻¹ = Circle.exp (-(π / 2))
      rw [← Circle.exp_neg, ← Circle.exp_add]
      congr 1
      ring
  · show symHomeomorph heightFlip 1 (symHomeomorph shiftedSwap 1 upperGen.1) = thetaCorner
    refine (congrArg _ (symHomeomorph_mk _ _)).trans ((symHomeomorph_mk _ _).trans ?_)
    refine congrArg SymmetricProductSpace.mk (funext fun _ => Prod.ext ?_ ?_)
    · exact mul_one (Circle.exp π)
    · show Circle.exp (π / 2) * (Circle.exp 0)⁻¹ = Circle.exp (π / 2)
      rw [Circle.exp_zero, inv_one, mul_one]

/-- **The top generator of the finger of the meridian and the meridian** for the complex
structure and the exchanged point is the exchanged crossing, at the level `0`. -/
theorem isTopGenerator_finger'
    (h : lowerThetaCorner ∈ torus (range ∘ finger') ∩ torus (range ∘ lowerCircle)) :
    IsTopGenerator (range ∘ finger') (range ∘ lowerCircle) (swap point)
      (complexStructurePath (SymmetricProductSpace AngleTorus 1))
      (Finsupp.single (⟨lowerThetaCorner, h⟩, ⟨0, Set.self_mem_Iic⟩) 1) := by
  have H : IsConjugateCurves swap.toHomeomorph (range ∘ upperCircle) (range ∘ finger)
      (range ∘ finger') (range ∘ lowerCircle) :=
    ⟨isAntiBiholomorphic_swap, ⟨Equiv.refl _, fun k => range_comp swap (finger k)⟩,
      ⟨Equiv.refl _, fun k => (congrArg range (funext fun u => rfl :
        lowerCircle k = swap ∘ upperCircle k)).trans (range_comp _ _)⟩,
      fun k => (isCompact_range (isCurveFamily_upper.continuous k)).isClosed,
      fun k => (isCompact_range (isCurveFamily_finger.continuous k)).isClosed,
      isCurveFamily_upper.disjoint, isCurveFamily_finger.disjoint⟩
  have hθ : thetaCorner ∈ torus (range ∘ upperCircle) ∩ torus (range ∘ finger) :=
    (H.symHomeomorph_mem_iff thetaCorner).2 ((symHomeomorph_single _).symm ▸ h)
  exact isTopGenerator_single_conj H rfl (y' := ⟨lowerThetaCorner, h⟩) (symHomeomorph_single _)
    (isTopGenerator_finger hθ)

end FloerTheory.FingerTriangle

end
