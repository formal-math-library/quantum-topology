/-
The field of the loop of turns and whole rotations.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.Turn.DoubleGauge

/-!
# The field of the loop of turns and rotations

Whole turns across the strip, the turn, the rotation between the origin and the upper end of the
dual height, the double turn there, whole turns again and the turn back compose to the reading in
one field of the first component.  In each end the angles of its three factors cancel, so it is a
change of frame without winding.

## Main definitions

* `FloerTheory.RectangleSigns.loopField`: the field.

## Main results

* `FloerTheory.RectangleSigns.isStripChange_loopField`: **it is a change of frame**.
-/

open Complex (equivRealProdCLM)
open Set Filter HeegaardFloer SingularInstanton FloerAnalysis FloerAnalysis.Orientation
open scoped Real ContDiff Topology

noncomputable section

namespace FloerTheory.RectangleSigns

variable {d : ℕ} {h H : ℝ} {n : ℤ} {i j : Fin 4}
  {Z Z₁ Z₂ : ℝ × ℝ → RealLinearMaps d} {F F₁ F₂ : ℝ → RealLinearMaps d}

/-- In the coordinate of the end `j` a field tends, with its derivative, to a field of the
abscissa. -/
def HasEndProfile (j : Fin 4) (Z : ℝ × ℝ → RealLinearMaps d) (F : ℝ → RealLinearMaps d) :
    Prop :=
  Differentiable ℝ F ∧ ∀ s ∈ Icc (0 : ℝ) 1,
    (∀ᶠ w in rectangleEndNhds j s, w ∈ strip ∧ DifferentiableWithinAt ℝ Z strip w) ∧
    Tendsto Z (rectangleEndNhds j s) (𝓝 (F s)) ∧
    Tendsto (fderivWithin ℝ Z strip) (rectangleEndNhds j s)
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv F s)))

/-- A field given deep in the end with the limits of a rotation has the profile of the rotation. -/
theorem hasEndProfile_of_tendsto {m : ℤ} (hZ : ∃ U : Set ℝ, IsOpen U ∧ U ∈ rectangleEndFilter j ∧
      (∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, DifferentiableWithinAt ℝ Z strip w) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, Tendsto Z (rectangleEndNhds j s) (𝓝 (zeroRotation d m s)) ∧
        Tendsto (fderivWithin ℝ Z strip) (rectangleEndNhds j s)
          (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (deriv (zeroRotation d m) s)))) :
    HasEndProfile j Z (zeroRotation d m) := by
  obtain ⟨U, -, hU, hd, ht⟩ := hZ
  refine ⟨(TR.contDiff_endRotation _ (n := 1)).differentiable (by simp),
    fun s hs => ⟨?_, ht s hs⟩⟩
  filter_upwards [(prod_mem_prod self_mem_nhdsWithin hU :
    Icc (0 : ℝ) 1 ×ˢ U ∈ rectangleEndNhds j s)] with w hw
  exact ⟨⟨hw.1, trivial⟩, hd w hw⟩

/-- The product rule at a limit, in any normed algebra. -/
theorem tendsto_fderivWithin_mul_fst {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    {l : Filter (ℝ × ℝ)} {S : Set (ℝ × ℝ)} (hS : UniqueDiffOn ℝ S) {f g : ℝ × ℝ → A}
    {a b p q : A}
    (he : ∀ᶠ w in l, w ∈ S ∧ DifferentiableWithinAt ℝ f S w ∧ DifferentiableWithinAt ℝ g S w)
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b))
    (hf' : Tendsto (fderivWithin ℝ f S) l (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p)))
    (hg' : Tendsto (fderivWithin ℝ g S) l (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight q))) :
    Tendsto (fderivWithin ℝ (fun w => f w * g w) S) l
      (𝓝 ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p * b + a * q))) := by
  set C := ContinuousLinearMap.mul ℝ A
  have h5 := ((((C.precompR (ℝ × ℝ)).continuous₂.tendsto _).comp (hf.prodMk_nhds hg')).add
    (((C.precompL (ℝ × ℝ)).continuous₂.tendsto _).comp (hf'.prodMk_nhds hg)))
  simp only [Function.comp_def, Function.uncurry_apply_pair] at h5
  have e : (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (p * b + a * q) =
      C.precompR (ℝ × ℝ) a ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight q) +
        C.precompL (ℝ × ℝ) ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight p) b :=
    ContinuousLinearMap.ext fun u => by simp [C, add_comm]
  rw [e]
  refine h5.congr' (he.mono fun w hw => ?_)
  exact ((C.hasFDerivWithinAt_of_bilinear hw.2.1.hasFDerivWithinAt
    hw.2.2.hasFDerivWithinAt).fderivWithin (hS w hw.1)).symm

/-- Profiles multiply. -/
theorem HasEndProfile.mul (h₁ : HasEndProfile j Z₁ F₁) (h₂ : HasEndProfile j Z₂ F₂) :
    HasEndProfile j (fun w => Z₁ w * Z₂ w) fun s => F₁ s * F₂ s := by
  refine ⟨h₁.1.mul h₂.1, fun s hs => ?_⟩
  obtain ⟨he₁, hv₁, hd₁⟩ := h₁.2 s hs
  obtain ⟨he₂, hv₂, hd₂⟩ := h₂.2 s hs
  have he := he₁.and he₂
  refine ⟨he.mono fun w hw => ⟨hw.1.1, hw.1.2.mul hw.2.2⟩, hv₁.mul hv₂, ?_⟩
  rw [show deriv (fun s => F₁ s * F₂ s) s = deriv F₁ s * F₂ s + F₁ s * deriv F₂ s from
      deriv_mul (h₁.1 s) (h₂.1 s)]
  exact tendsto_fderivWithin_mul_fst ((uniqueDiffOn_Icc zero_lt_one).prod uniqueDiffOn_univ)
    (he.mono fun w hw => ⟨hw.1.1, hw.1.2, hw.2.2⟩) hv₁ hv₂ hd₁ hd₂

/-- **A profile read along a map of the coordinates** that tends, with its derivative, to an affine
map of the abscissas. -/
theorem HasEndProfile.comp (hZ : HasEndProfile i Z F) {Q : ℝ × ℝ → ℝ × ℝ} {U : Set ℝ} {a c : ℝ}
    (hUo : IsOpen U) (hU : U ∈ rectangleEndFilter j)
    (hQm : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, (Q w).1 ∈ Icc (0 : ℝ) 1)
    (he : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Z₁ w = Z (Q w))
    (hQs : ContDiffOn ℝ ∞ Q (Icc (0 : ℝ) 1 ×ˢ U))
    (hac : ∀ t ∈ Icc (0 : ℝ) 1, a * t + c ∈ Icc (0 : ℝ) 1)
    (hQ : ∀ s ∈ Icc (0 : ℝ) 1,
      Tendsto Q (rectangleEndNhds j s) (rectangleEndNhds i (a * s + c)) ∧
      Tendsto (fderivWithin ℝ Q strip) (rectangleEndNhds j s) (𝓝 (planeMul (a : ℂ)))) :
    HasEndProfile j Z₁ fun s => F (a * s + c) := by
  refine ⟨hZ.1.comp ((differentiable_id.const_mul a).add_const c), fun s hs => ?_⟩
  obtain ⟨hQt, hQd⟩ := hQ s hs
  obtain ⟨hev, hv, hd⟩ := hZ.2 _ (hac s hs)
  have hm : ∀ᶠ w in rectangleEndNhds j s, w ∈ Icc (0 : ℝ) 1 ×ˢ U :=
    prod_mem_prod self_mem_nhdsWithin hU
  have hn : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Icc (0 : ℝ) 1 ×ˢ U ∈ 𝓝[strip] w := fun w hw =>
    mem_of_superset (inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds
      ((hUo.preimage continuous_snd).mem_nhds hw.2))) fun u hu => ⟨hu.1.1, hu.2⟩
  obtain ⟨hcd, hct⟩ := tendsto_fderivWithin_comp hQt hd hQd (by
    filter_upwards [hm, hQt.eventually hev] with w hw hw'
    exact ⟨⟨hw.1, trivial⟩,
      (hQs.differentiableOn (by simp) w hw).mono_of_mem_nhdsWithin (hn w hw), hw'.2,
      eventually_of_mem (hn w hw) fun u hu => ⟨hQm u hu, trivial⟩⟩)
  have hcongr : ∀ w ∈ Icc (0 : ℝ) 1 ×ˢ U, Z₁ =ᶠ[𝓝[strip] w] fun u => Z (Q u) := fun w hw =>
    eventually_of_mem (hn w hw) he
  refine ⟨?_, (hv.comp hQt).congr' (hm.mono fun w hw => (he w hw).symm), ?_⟩
  · filter_upwards [hm, hcd] with w hw hw'
    exact ⟨⟨hw.1, trivial⟩, hw'.congr_of_eventuallyEq (hcongr w hw) (he w hw)⟩
  · rw [show deriv (fun s => F (a * s + c)) s = a • deriv F (a * s + c) from
      ((hZ.1 _).hasDerivAt.scomp s (((hasDerivAt_id s).const_mul a).add_const c)).deriv.trans
        (by simp)]
    refine (hct.congr' (hm.mono fun w hw =>
      ((hcongr w hw).fderivWithin_eq (he w hw)).symm)).trans (le_of_eq (congrArg 𝓝 ?_))
    refine ContinuousLinearMap.ext fun u => ?_
    simp [planeMul_apply, smul_smul, mul_comm]

variable (d) in
/-- The composite field of the loop at the height `h`. -/
def loopField (n : ℤ) (h : ℝ) (y : ℝ × ℝ) : RealLinearMaps d :=
  rotationField d n y *
    cornerRotation d n (holoMap (doubleTurn (dualHeight h)) (holoMap (turnStrip h) y)) *
    rotationField d n (holoMap (turnStrip h) y)

/-- The rotations by an abscissa and by the complementary one cancel. -/
theorem zeroRotation_mul_one_sub (n : ℤ) (s : ℝ) :
    zeroRotation d n s * zeroRotation d n (1 - s) = 1 ∧
      zeroRotation d n (1 - s) * zeroRotation d n s = 1 := by
  have e : zeroRotation d n (1 - s) = zeroRotation d (-n) s := by
    have := zeroRotation_one_sub (d := d) (-n) s
    rwa [neg_neg] at this
  rw [e]
  exact ⟨(zeroRotation_neg_mul n s).2, (zeroRotation_neg_mul n s).1⟩

/-- The field tends to the identity in each end. -/
theorem hasEndProfile_loopField (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ dualHeight h) (n : ℤ) (j : Fin 4) :
    HasEndProfile j (fun w => loopField d n h (rectangleEndLine h j w)) fun _ => 1 := by
  have hh0 := pos_of_fifth_le hh
  have hk0 := pos_of_fifth_le hh'
  have hac : ∀ (i : Fin 4), ∀ t ∈ Icc (0 : ℝ) 1,
      turnEndSign i * t + turnEndConst i ∈ Icc (0 : ℝ) 1 ∧
        doubleEndSign i * t + doubleEndConst i ∈ Icc (0 : ℝ) 1 := fun i t ht => by
    fin_cases i <;> simp [turnEndSign, turnEndConst, doubleEndSign, doubleEndConst] <;>
      refine ⟨?_, ?_⟩ <;> (try constructor) <;> linarith [ht.1, ht.2]
  have h₁ : HasEndProfile j (fun w => rotationField d n (rectangleEndLine h j w))
      (zeroRotation d (![n, 0, 0, n] j)) :=
    hasEndProfile_of_tendsto (tendsto_rotationField_end hh n j)
  obtain ⟨U, hUo, hU, hl, hQs, hQ⟩ := exists_turnEndMap_chart hh0 j
  have h₃ : HasEndProfile j
      (fun w => rotationField d n (holoMap (turnStrip h) (rectangleEndLine h j w)))
      (fun s => zeroRotation d (![n, 0, 0, n] (j + 1)) (turnEndSign j * s + turnEndConst j)) :=
    (hasEndProfile_of_tendsto (tendsto_rotationField_end hh' n (j + 1))).comp hUo hU
      (fun w hw => (hl w hw).1) (fun w hw => congrArg (rotationField d n) (hl w hw).2) hQs
      (fun t ht => (hac j t ht).1) hQ
  obtain ⟨Q, V, hVo, hV, hlV, hQVs, hQV⟩ := exists_doubleTurnEndMap_chart hk0 (j + 1)
  have hC : HasEndProfile (j + 1) (fun w => cornerRotation d n
      (holoMap (doubleTurn (dualHeight h)) (rectangleEndLine (dualHeight h) (j + 1) w)))
      (fun s => zeroRotation d (![0, n, 0, n] (j + 1 + 2))
        (doubleEndSign (j + 1) * s + doubleEndConst (j + 1))) :=
    (hasEndProfile_of_tendsto (tendsto_cornerRotation_end hh' n (j + 1 + 2))).comp hVo hV
      (fun w hw => (hlV w hw).1) (fun w hw => congrArg (cornerRotation d n) (hlV w hw).2) hQVs
      (fun t ht => (hac (j + 1) t ht).2) hQV
  have h₂ : HasEndProfile j (fun w => cornerRotation d n
      (holoMap (doubleTurn (dualHeight h)) (holoMap (turnStrip h) (rectangleEndLine h j w))))
      (fun s => zeroRotation d (![0, n, 0, n] (j + 1 + 2))
        (doubleEndSign (j + 1) * (turnEndSign j * s + turnEndConst j) + doubleEndConst (j + 1))) :=
    hC.comp hUo hU (fun w hw => (hl w hw).1)
      (fun w hw => congrArg (fun x => cornerRotation d n (holoMap (doubleTurn (dualHeight h)) x))
        (hl w hw).2) hQs (fun t ht => (hac j t ht).1) hQ
  have hm := (h₁.mul h₂).mul h₃
  have hF : (fun s => zeroRotation d (![n, 0, 0, n] j) s *
      zeroRotation d (![0, n, 0, n] (j + 1 + 2))
        (doubleEndSign (j + 1) * (turnEndSign j * s + turnEndConst j) + doubleEndConst (j + 1)) *
      zeroRotation d (![n, 0, 0, n] (j + 1)) (turnEndSign j * s + turnEndConst j)) =
        fun _ => 1 := by
    funext s
    fin_cases j <;>
      simp [turnEndSign, turnEndConst, doubleEndSign, doubleEndConst, zeroRotation_zero,
        neg_add_eq_sub, zeroRotation_mul_one_sub]
  rw [← hF]
  exact hm

/-- **The loop field is a change of frame.** -/
theorem isStripChange_loopField (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ dualHeight h) (n : ℤ) :
    IsStripChange ({0, h} : Finset ℝ) (loopField d n h) := by
  have hh0 := pos_of_fifth_le hh
  have hk0 := pos_of_fifth_le hh'
  have hend : ∀ j, IsChangeEnd (rectangleEndFilter j)
      fun w => loopField d n h (rectangleEndLine h j w) := fun j s hs => by
    obtain ⟨-, hv, hd⟩ := (hasEndProfile_loopField hh hh' n j).2 s hs
    refine ⟨hv, ?_⟩
    rwa [deriv_const', show (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (0 : RealLinearMaps d) = 0
      by ext <;> simp] at hd
  have hτ : MapsTo (holoMap (turnStrip h)) (Punctured.puncturedStrip ({0, h} : Finset ℝ))
      (Punctured.puncturedStrip ({0, dualHeight h} : Finset ℝ)) :=
    mapsTo_turnStrip_puncturedStrip hh0
  have hsub : ∀ x ∈ Punctured.puncturedStrip ({0, h} : Finset ℝ),
      holoMap (doubleTurn (dualHeight h)) (holoMap (turnStrip h) x) ∈ triangleStrip := fun x hx =>
    (mem_triangleStrip_of_rectangleStrip (rectangleStrip_eq (dualHeight h) ▸
      mapsTo_doubleTurn_puncturedStrip hk0 (hτ hx))).1
  have hs : ∀ k : ℝ, ContDiffOn ℝ ∞ (holoMap (turnStrip k))
      (Punctured.puncturedStrip ({0, k} : Finset ℝ)) := fun k => by
    obtain ⟨O, g, -, hO, hg, hge⟩ := exists_extension_turnStrip k
    exact (hg.mono hO).congr fun p hp => (hge hp).symm
  have hδ : ContDiffOn ℝ ∞ (holoMap (doubleTurn (dualHeight h)))
      (Punctured.puncturedStrip ({0, dualHeight h} : Finset ℝ)) :=
    ((hs _).comp (hs _) (mapsTo_turnStrip_puncturedStrip hk0)).congr
      fun p _ => holoMap_doubleTurn _ p
  refine
    { contDiffOn := ((contDiff_rotationField d n).contDiffOn.mul
        ((contDiffOn_cornerRotation n).comp (hδ.comp (hs h) hτ) hsub)).mul
          ((contDiff_rotationField d n).comp_contDiffOn (hs h))
      commute := fun x _ => ⟨((isUnit_zeroRotation _ _).mul (isUnit_zeroRotation _ _)).mul
          (isUnit_zeroRotation _ _),
        ((commute_endRotation _ _).mul_left (commute_endRotation _ _)).mul_left
          (commute_endRotation _ _)⟩
      edge := fun x hx he => ?_
      top := hend 3
      bot := hend 0
      corner := fun c hc => ?_ }
  · have e₁ : rotationField d n x = 1 := zeroRotation_edge n he
    have e₂ : cornerRotation d n
        (holoMap (doubleTurn (dualHeight h)) (holoMap (turnStrip h) x)) = 1 :=
      cornerRotation_edge n (hsub x hx) (doubleTurn_edge _ (turnStrip_edge h he))
    have e₃ : rotationField d n (holoMap (turnStrip h) x) = 1 :=
      zeroRotation_edge n (turnStrip_edge h he)
    rw [loopField, e₁, e₂, e₃, one_mul, one_mul]
  · rcases Finset.mem_insert.1 hc with rfl | hc
    · exact hend 1
    · obtain rfl := Finset.mem_singleton.1 hc
      exact hend 2

/-- The loop field is an invertible gauge. -/
theorem isInvertibleGauge_loopField (hh : 1 / 5 ≤ h) (hh' : 1 / 5 ≤ dualHeight h) (n : ℤ) :
    IsInvertibleGauge h (loopField d n h) := by
  obtain ⟨h₁, h₂⟩ := (isStripChange_loopField (d := d) hh hh' n).isScaledGauge (isSpaced_pair hh)
  exact ⟨h₁, h₂, fun x hx => ((isStripChange_loopField hh hh' n).commute x
    (Punctured.openStrip_subset_puncturedStrip hx)).1⟩

end FloerTheory.RectangleSigns

end
