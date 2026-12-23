/-
A twist along a knot of the surgery framed by zero changes the degree by the winding of the knot.
-/
import Canon.Lemmas.EulerStructure.ZeroSurgery.MeridianWinding
import Canon.Lemmas.FurtherTheory.ChargeChern.Pairing
import Canon.Lemmas.FurtherTheory.ChargeChern.ParallelTwist
import Canon.Lemmas.FloerAnalysis.SpinClass.SpinorLift

/-!
# Twists and windings in the surgery framed by zero

In the manifold obtained by the surgery framed by `0` along the great circle a twist along any
knot raises the degree on the meridian sphere by the number of turns along the knot of the angle
of the second coordinate.  The knot is first moved off the core of the new solid torus, and then
carried back to the 3-sphere, where both numbers are its linking number with the great circle.

## Main results

* `FurtherTheory.ChargeChern.exists_pullTube`: a tube carried back to the 3-sphere.
* `FurtherTheory.ChargeChern.windingHom_eq_of_winds`: the class of a map to the circle on a loop.
* `FurtherTheory.ChargeChern.hasSphereDegree_add_winding`: the change of the degree.
-/

open scoped Manifold ContDiff Topology ComplexConjugate
open Set Metric Filter PoleDegree SmoothEulerStructure AlgebraicTopology

noncomputable section

namespace FurtherTheory.ChargeChern

open Knot.SphereTube Manifold3.ChargeDetermined Manifold3.UnknotSurgery Manifold3.ZeroSurgery
  Manifold3.IsChargeStructure

/-- The 3-sphere. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
  {K l : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- Two disjoint knots are a link of two components. -/
theorem exists_linkPair (l g : Knot.Link (𝓡 3) S3 1) (hd : ∀ s t, l 0 s ≠ g 0 t) :
    ∃ P : Knot.Link (𝓡 3) S3 2, (∀ t, P 0 t = l 0 t) ∧ ∀ t, P 1 t = g 0 t := by
  refine ⟨{ toFun := ![l 0, g 0]
            contMDiff' := Fin.forall_fin_two.2 ⟨l.contMDiff' 0, g.contMDiff' 0⟩
            periodic' := Fin.forall_fin_two.2 ⟨l.periodic' 0, g.periodic' 0⟩
            mfderiv_ne_zero' := Fin.forall_fin_two.2 ⟨l.mfderiv_ne_zero' 0, g.mfderiv_ne_zero' 0⟩
            injective' := fun i j s t h => ?_ }, fun _ => rfl, fun _ => rfl⟩
  have hc : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide
  rcases hc i with rfl | rfl <;> rcases hc j with rfl | rfl
  · exact ⟨rfl, (l.injective' 0 0 s t h).2⟩
  · exact absurd h (hd s t)
  · exact absurd h.symm (hd t s)
  · exact ⟨rfl, (g.injective' 0 0 s t h).2⟩

/-- **A tube carried back to the 3-sphere.**  A tube off the new core is the image of a tube off
the great circle. -/
theorem exists_pullTube
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (hT' : IsNewTube φ T') (V : Knot.Tube l) (hoff : ∀ p s, V 0 p ≠ K 0 s) :
    ∃ (lS : Knot.Link (𝓡 3) S3 1) (VS : Knot.Tube lS),
      (∀ p, VS 0 p ∈ greatCircle.complement) ∧ ∀ p, φ (VS 0 p) = V 0 p := by
  obtain ⟨-, -, -, -, -, hemb, -⟩ := id hφ
  have hr := range_eq_complement hφ hT'
  have hmem : ∀ p, V 0 p ∈ range (fun y : greatCircle.complement => φ y) := fun p => by
    rw [hr, SetLike.mem_coe, Knot.Link.mem_complement]
    intro i t e
    obtain rfl := Subsingleton.elim i 0
    exact hoff p t e.symm
  choose Y hY' using hmem
  have hY : ∀ p, φ (Y p : S3) = V 0 p := hY'
  have hYc : Continuous Y := hemb.isInducing.continuous_iff.2 <|
    (V.continuous 0).congr fun p => (hY p).symm
  set G : ℝ × ℂ → S3 := fun p => (Y p : S3) with hGdef
  have hsm : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ G := by
    intro p
    obtain ⟨Φ, hpΦ, hΦ⟩ := Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (n := ∞) (by simp)
      (f := φ) (x := G p) BoundarylessManifold.isInteriorPoint
      (Filter.eventually_of_mem (greatCircle.complement.isOpen.mem_nhds (Y p).2)
        fun y hy => contMDiffAt hφ hy) (bijective_mfderiv hφ (Y p).2)
    have hVt : V 0 p ∈ Φ.target := by
      rw [← hY p, show φ (Y p : S3) = Φ (Y p : S3) from hΦ hpΦ]
      exact Φ.map_source hpΦ
    refine ((Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hVt)).comp p
      (V.contMDiff_self 0 p)).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_subtype_val.comp hYc).continuousAt
      (Φ.open_source.mem_nhds hpΦ)] with q hq
    show G q = Φ.symm (V 0 q)
    rw [← hY q, show φ (Y q : S3) = Φ (G q) from hΦ hq]
    exact (Φ.left_inv hq).symm
  have hcomp : V 0 = φ ∘ G := funext fun p => (hY p).symm
  have hinj : ∀ p, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) G p) := by
    intro p a b hab
    refine V.mfderiv_self_injective 0 p ?_
    rw [hcomp, mfderiv_comp p ((contMDiffAt hφ (Y p).2).mdifferentiableAt (by simp))
      ((hsm p).mdifferentiableAt (by simp))]
    exact congrArg (mfderiv (𝓡 3) (𝓡 3) φ (G p)) hab
  obtain ⟨lS, VS, hVS⟩ := Knot.Tube.exists_of_family (fun _ : Fin 1 => G)
    (fun _ => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hsm)
    (fun _ t w => congrArg Subtype.val (hemb.injective <| by
      show φ (Y _ : S3) = φ (Y _ : S3)
      rw [hY, hY, V.periodic]))
    (fun _ p => by rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]; exact hinj p)
    fun i j s t w w' h => by
      have h' : V 0 (s, w) = V 0 (t, w') := by
        rw [← hY, ← hY, show Y (s, w) = Y (t, w') from Subtype.ext h]
      exact ⟨Subsingleton.elim i j, (V.injective h').2⟩
  exact ⟨lS, VS, fun p => by rw [hVS]; exact (Y p).2, fun p => by rw [hVS]; exact hY p⟩

omit [T2Space M] in
/-- A twist carried back to the 3-sphere is a twist. -/
theorem isTwistOn_pullBack
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    {lS : Knot.Link (𝓡 3) S3 1} {VS : Knot.Tube lS} {V : Knot.Tube l}
    (hmem : ∀ p, VS 0 p ∈ greatCircle.complement) (hVS : ∀ p, φ (VS 0 p) = V 0 p)
    (h : IsTwistOn univ V u v) :
    IsTwistOn (greatCircle.complement : Set S3) VS (pullBack φ u) (pullBack φ v) := by
  obtain ⟨-, -, -, -, -, hemb, -⟩ := id hφ
  refine ⟨?_, fun t w hw => ?_, fun x hx hn => ?_⟩
  · rw [greatCircle.complement.isOpen.interior_eq]
    rintro x hx
    obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    exact hmem p
  · have hcomp : V 0 = φ ∘ VS 0 := funext fun p => (hVS p).symm
    have hd : ∀ a : ℝ × ℂ, (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (V 0) (t, w) a :
        EuclideanSpace ℝ (Fin 3)) = mfderiv (𝓡 3) (𝓡 3) φ (VS 0 (t, w))
          (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (VS 0) (t, w) a) := fun a => by
      rw [hcomp, mfderiv_comp (t, w) ((contMDiffAt hφ (hmem _)).mdifferentiableAt (by simp))
        ((VS.contMDiff 0).mdifferentiableAt (by simp))]
      rfl
    obtain ⟨e1, e2⟩ := h.2.1 t w hw
    rw [← hVS] at e1 e2
    exact ⟨pullBack_of_eq (bijective_mfderiv hφ (hmem _)) (e1.trans (hd _)),
      pullBack_of_eq (bijective_mfderiv hφ (hmem _)) (e2.trans (hd _))⟩
  · have hn' : φ x ∉ V.closedTube := fun hm => by
      obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm
      obtain rfl := Subsingleton.elim i 0
      rw [← hVS] at e
      exact hn (mem_iUnion.2 ⟨0, p, hp, congrArg Subtype.val
        (hemb.injective (a₁ := ⟨VS 0 p, hmem p⟩) (a₂ := ⟨x, hx⟩) e)⟩)
    simp only [pullBack]
    rw [h.2.2 _ (mem_univ _) hn']

/-- The new meridian disc of radius `δ` has a small second coordinate. -/
theorem norm_wCoord_newTube {δ : ℝ} (t a : ℝ) (h : Real.exp a ≤ δ) :
    ‖wCoord (tube 0 0 (t, Complex.exp (a : ℂ)) : EuclideanSpace ℝ (Fin 4))‖ ≤
      δ / Real.sqrt (1 + δ ^ 2) := by
  have h0 : 0 < Real.exp a := Real.exp_pos a
  have hδ : 0 < δ := h0.trans_le h
  show ‖wCoord (tubeFun 0 _)‖ ≤ _
  rw [wCoord_tubeFun, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (rho_pos _).le)]
  have hn : ‖Complex.exp (a : ℂ)‖ = Real.exp a := by simp [Complex.norm_exp]
  have ht : ‖twist 0 (t, Complex.exp (a : ℂ))‖ = Real.exp a := by
    rw [← hn]
    simp [twist]
  rw [ht, rho, hn, ← div_eq_inv_mul,
    div_le_div_iff₀ (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_pos.2 (by positivity))]
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  rw [← sq, ← sq, mul_pow, mul_pow δ (Real.sqrt _), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity)]
  nlinarith [mul_le_mul h h h0.le hδ.le]

/-- The class of a map to the circle takes on a loop the number of turns of the map along it. -/
theorem windingHom_eq_of_winds {X : Type} [TopologicalSpace X] {F : X → ℂ}
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) →+ ℤ} (hα : IsWindingHom F α)
    {γ : C(stdSimplex ℝ (Fin 2), X)} {g : ℝ → X}
    (hγ : ∀ s, γ s = g (2 * Real.pi * (s : Fin 2 → ℝ) 1)) (hg : g (2 * Real.pi) = g 0) {n : ℤ}
    (h : Winds (fun θ => F (g θ)) n) :
    α (cycleClass ℤ (singularChainComplexB ℤ X) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ)) = n := by
  obtain ⟨ℓ, hℓ, he, hn⟩ := h
  let Θ : C(stdSimplex ℝ (Fin 2), ℝ) :=
    ⟨fun s => (ℓ (2 * Real.pi * (s : Fin 2 → ℝ) 1)).im / (2 * Real.pi),
      (Complex.continuous_im.comp (hℓ.comp (continuous_const.mul
        ((continuous_apply 1).comp continuous_subtype_val)))).div_const _⟩
  have hre : ∀ θ, (ℓ θ).re = 0 := fun θ => by
    have := congrArg norm (he θ)
    rwa [Complex.norm_exp, hα.2.1, Real.exp_eq_one_iff] at this
  have h1 := hα.2.2 γ Θ (by rw [hγ, hγ]; simpa [stdSimplex.vertex] using hg.symm) fun s => by
    rw [hγ]
    refine (he _).symm.trans (congrArg Complex.exp ?_)
    have e := Complex.re_add_im (ℓ (2 * Real.pi * (s : Fin 2 → ℝ) 1))
    rw [hre, Complex.ofReal_zero, zero_add] at e
    refine e.symm.trans ?_
    simp only [Θ, ContinuousMap.coe_mk]
    push_cast
    field_simp
  have h2 := congrArg Complex.im hn
  simp [Θ, stdSimplex.vertex, ← sub_div] at h1 h2
  rw [h2] at h1
  field_simp at h1
  exact_mod_cast h1

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {φ : S3 → M}
  {K l : Knot.Link (𝓡 3) M 1} {T' : Knot.Tube K} {u v : ∀ x : M, TangentSpace (𝓡 3) x}

/-- **A twist along a knot raises the degree by the winding of the knot.** -/
theorem hasSphereDegree_add_winding
    (hφ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) (tube 0) 0 1 o φ)
    (hT' : IsNewTube φ T') {f : C(M, Circle)}
    (hf : ∀ y ∈ greatCircle.complement,
      (f (φ y) : ℂ) = phase (wCoord (y : EuclideanSpace ℝ (Fin 4))))
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of M)) →+ ℤ}
    (hα : IsWindingHom (fun x => (f x : ℂ)) α) {V : Knot.Tube l}
    {γ : C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ s, γ s = l 0 (2 * Real.pi * (s : Fin 2 → ℝ) 1))
    (hu : IsRelativeVectorField (𝓡 3) u) (hv : IsRelativeVectorField (𝓡 3) v)
    (h : IsTwistOn univ V u v) {d : ℤ} (hd : HasSphereDegree φ T' 1 u d) :
    HasSphereDegree φ T' 1 v (d + α (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ))) := by
  obtain ⟨z, S, hz, hS, hzK⟩ := exists_parallel_off V K
  obtain ⟨l', V', hV'⟩ := V.exists_offset (fun _ => z) (fun _ => S) fun _ => zero_le_one.trans hS
  obtain ⟨v', hv', hvv, htw⟩ := exists_twist_parallel h hv hz hS fun t w => hV' 0 t w
  obtain ⟨lS₀, VS₀, hmem₀, hVS₀⟩ := exists_pullTube hφ hT' V'
    (fun p s => by rw [show p = (p.1, p.2) from rfl, hV']; exact hzK _ _ s)
  have hr₀ : ∀ θ (r : ℝ), φ (VS₀ 0 (θ, (r : ℂ))) = V 0 (θ, z + Knot.radialShrink S r) :=
    fun θ r => by rw [hVS₀, hV']
  -- an orientation preserving tube
  obtain ⟨VS, hor, hmem, hVStw, hr, hcl⟩ : ∃ VS : Knot.Tube lS₀,
      VS.PreservesOrientation (Manifold.sphereOrientation 3) ∧
      (∀ p, VS 0 p ∈ greatCircle.complement) ∧
      IsTwistOn (greatCircle.complement : Set S3) VS (pullBack φ u) (pullBack φ v') ∧
      (∀ θ (r : ℝ), φ (VS 0 (θ, (r : ℂ))) = V 0 (θ, z + Knot.radialShrink S r)) ∧
      ∀ {q : ℝ × ℂ}, q.2 ∈ closedBall (0 : ℂ) 1 → VS₀ 0 q ∈ VS.closedTube := by
    have htw₀ := isTwistOn_pullBack hφ hmem₀ hVS₀ htw
    rcases VS₀.preserves_or_preserves_neg 0 (Manifold.sphereOrientation 3)
      Manifold3.stdOrientationRealComplex with h' | h'
    · exact ⟨VS₀, fun i => by rw [Subsingleton.elim i 0]; exact h', hmem₀, htw₀, hr₀,
        fun {q} hq => mem_iUnion.2 ⟨0, q, ⟨mem_univ _, hq⟩, rfl⟩⟩
    · refine ⟨VS₀.conj, fun i => ?_, fun p => ?_, isTwistOn_conj htw₀, fun θ r => ?_,
        fun {q} hq => mem_iUnion.2 ⟨0, (q.1, conj q.2), ⟨mem_univ _, by simpa using hq⟩,
          by simp⟩⟩
      · rw [Subsingleton.elim i 0]
        have := Knot.Tube.conj_preserves_neg h'
        rwa [Manifold.Orientation.neg_neg] at this
      · exact hmem₀ _
      · show φ (VS₀ 0 (θ, conj (r : ℂ))) = _
        rw [Complex.conj_ofReal]
        exact hr₀ θ r
  -- the distance from the great circle
  have hwc : Continuous fun x : S3 => wCoord x :=
    contDiff_wCoord.continuous.comp continuous_subtype_val
  obtain ⟨p₀, -, hp₀⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod
    (isCompact_closedBall (0 : ℂ) 1)).exists_isMinOn
    ⟨(0, 0), ⟨le_rfl, Real.two_pi_pos.le⟩, by simp⟩
    (f := fun p : ℝ × ℂ => ‖wCoord (VS 0 p : EuclideanSpace ℝ (Fin 4))‖)
    ((hwc.comp (VS.continuous 0)).norm).continuousOn
  set m := ‖wCoord (VS 0 p₀ : EuclideanSpace ℝ (Fin 4))‖
  have hm : 0 < m := norm_pos_iff.2 ((mem_complement_greatCircle _).1 (hmem p₀))
  set δ := min 1 (m / 2)
  have hδ : δ ∈ Ioc (0 : ℝ) 1 := ⟨lt_min one_pos (by positivity), min_le_left _ _⟩
  have hδm : δ / Real.sqrt (1 + δ ^ 2) < m := by
    refine lt_of_le_of_lt (div_le_self hδ.1.le (Real.one_le_sqrt.2 ?_))
      ((min_le_right _ _).trans_lt (half_lt_self hm))
    nlinarith [sq_nonneg δ]
  have hfar : ∀ x ∈ VS.closedTube, δ / Real.sqrt (1 + δ ^ 2) < ‖wCoord x‖ := by
    intro x hx
    obtain ⟨i, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩ := mem_iUnion.1 hx
    obtain rfl := Subsingleton.elim i 0
    have hper : Function.Periodic (fun t => VS 0 (t, w)) (2 * Real.pi) :=
      fun t => VS.periodic 0 t w
    obtain ⟨t', ht', e⟩ : ∃ t' ∈ Icc (0 : ℝ) (0 + 2 * Real.pi), VS 0 (t', w) = VS 0 (t, w) := by
      have hI := toIcoMod_mem_Ico Real.two_pi_pos 0 t
      exact ⟨_, ⟨hI.1, hI.2.le⟩, by simp only [toIcoMod]; exact hper.sub_zsmul_eq _⟩
    rw [← e]
    exact hδm.trans_le (hp₀ (a := (t', w)) ⟨by simpa using ht', hw⟩)
  -- the new meridian disc of radius `δ`
  have hcore : ∀ w : ℂ, ‖w‖ ≤ δ → v' (T' 0 (0, w)) = u (T' 0 (0, w)) := by
    intro w hw
    refine htw.2.2 _ (mem_univ _) fun hm' => ?_
    obtain ⟨i, p, hp, e⟩ := mem_iUnion.1 hm'
    obtain rfl := Subsingleton.elim i 0
    rcases eq_or_ne w 0 with rfl | hw0
    · rw [T'.core, show p = (p.1, p.2) from rfl, hV'] at e
      exact hzK _ _ _ e
    obtain ⟨a, θ, hae⟩ := Manifold3.SurgeryData.exists_exp_eq hw0
    rw [← hae, hT'] at e
    have ha : Real.exp a ≤ δ := by
      rw [← hae] at hw
      simpa [Complex.norm_exp] using hw
    have hyc : tube 0 0 (-θ, Complex.exp ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) ∈
        greatCircle.complement := (tube 0).mem_complement 0 _ (Complex.exp_ne_zero _)
    obtain ⟨-, -, -, -, -, hemb, -⟩ := id hφ
    obtain ⟨q, hq, hqe⟩ : ∃ q : ℝ × ℂ, q.2 ∈ closedBall (0 : ℂ) 1 ∧ φ (VS₀ 0 q) = V' 0 p :=
      ⟨p, hp.2, hVS₀ p⟩
    have heq : VS₀ 0 q = tube 0 0 (-θ, Complex.exp ((a : ℂ) + ((0 : ℝ) : ℂ) * Complex.I)) :=
      congrArg Subtype.val (hemb.injective (a₁ := ⟨VS₀ 0 q, hmem₀ q⟩) (a₂ := ⟨_, hyc⟩)
        (hqe.trans e))
    have hlt := hfar _ (hcl hq)
    rw [heq] at hlt
    simp only [Complex.ofReal_zero, zero_mul, add_zero] at hlt
    exact absurd hlt (not_lt.2 (norm_wCoord_newTube _ _ ha))
  -- the link
  obtain ⟨P, hP0, hP1⟩ := exists_linkPair lS₀ greatCircle fun s t e => by
    have hsm := hmem (s, 0)
    rw [VS.core, Knot.Link.mem_complement] at hsm
    exact hsm 0 t e.symm
  -- the degree
  obtain ⟨d', hd'⟩ := exists_hasSphereDegree hφ hT' hv' le_rfl
  have hlink := degree_sub_eq_linking hφ hT' hu hv' hor hδ hfar hVStw hcore hP0 hP1 hd hd'
  have hwinds := winds_wCoord_eq_linking hor hδ.1 hfar hP0 hP1
  -- the turns along the knot
  set r : ℝ := (Real.sqrt 2)⁻¹
  have hg0 : ∀ θ, wCoord (VS 0 (θ, (r : ℂ)) : EuclideanSpace ℝ (Fin 4)) ≠ 0 := fun θ =>
    (mem_complement_greatCircle _).1 (hmem _)
  have hphase : Winds (fun θ => phase (wCoord (VS 0 (θ, (r : ℂ)) : EuclideanSpace ℝ (Fin 4))))
      (P.sphereLinkingNumber 0 1) := by
    have hgc : Continuous fun θ => wCoord (VS 0 (θ, (r : ℂ)) : EuclideanSpace ℝ (Fin 4)) :=
      hwc.comp ((VS.continuous 0).comp (continuous_id.prodMk continuous_const))
    have hpos := winds_of_pos (g := fun θ => ‖wCoord (VS 0 (θ, (r : ℂ)) : EuclideanSpace ℝ
        (Fin 4))‖⁻¹) (hgc.norm.inv₀ fun θ => norm_ne_zero_iff.2 (hg0 θ))
      (fun θ => inv_pos.2 (norm_pos_iff.2 (hg0 θ))) (by
        have := VS.periodic 0 0 (r : ℂ)
        rw [zero_add] at this
        simp only [this])
    have := hwinds.mul hpos
    rw [add_zero] at this
    refine (congrArg (fun g => Winds g _) (funext fun θ => ?_)).mp this
    simp only [phase, div_eq_mul_inv, Complex.ofReal_inv, r]
  set c : ℂ := z + Knot.radialShrink S r
  have hG : Continuous (Function.uncurry fun τ θ : ℝ =>
      ((f (V 0 (θ, (1 - τ) • c))) : ℂ)) :=
    continuous_subtype_val.comp (f.continuous.comp ((V.continuous 0).comp
      (continuous_snd.prodMk ((continuous_const.sub continuous_fst).smul continuous_const))))
  have hγwinds : Winds (fun θ => ((f (l 0 θ)) : ℂ)) (P.sphereLinkingNumber 0 1) := by
    have := FloerAnalysis.SpinClass.winds_of_homotopy hG.continuousOn
      (fun τ _ θ => Circle.coe_ne_zero _) (fun τ _ θ => by simp only [V.periodic])
      (n := P.sphereLinkingNumber 0 1)
      (by
        refine (congrArg (fun g => Winds g _) (funext fun θ => ?_)).mp hphase
        rw [sub_zero, one_smul, ← hf _ (hmem _), hr])
    refine (congrArg (fun g => Winds g _) (funext fun θ => ?_)).mp this
    rw [sub_self, zero_smul, V.core]
  have hval : α (cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 γ)) = P.sphereLinkingNumber 0 1 :=
    windingHom_eq_of_winds hα hγ (by simpa using l.periodic' 0 0) hγwinds
  rw [hval, show d + P.sphereLinkingNumber 0 1 = d' by omega]
  exact HasSphereDegree.congr hφ hT' le_rfl hvv.symm hv' hd'

end FurtherTheory.ChargeChern
