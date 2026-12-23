import Canon.Bridge.Proofs.Knot.SeifertFramed
import Canon.Knot.PeripheralPair
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.PreferredFraming
import Canon.Other.Proofs.Lemmas.Knot.Tube.Comparison

/-!
# Peripheral pairs of a knot: tubes with a boundary point, and any base point

`Canon.IsTube.IsPeripheralPair` says that two classes at a point of the boundary torus of a tube of
the 3-sphere are the meridian and the preferred longitude of the tube.  `Knot.IsPeripheralPair` is
the official notion for a smooth knot at any base point of its complement; it goes through some
zero-framed smooth tube and a path.

For every orientation-preserving tube whose core runs along the knot, the official pairs are those
to which the paths in the complement take the pair of the tube.  The proof compares two tubes about
one core: after the turns that make them Seifert framed, their boundary tori are homotopic in the
complement of the core.

## Main results

* `Published3.Links.exists_path_of_isPeripheralPair`: two pairs of one directed knot are conjugate.
* `Published3.Links.isPeripheralPair_agreement`
-/

noncomputable section

open Topology Canon
open scoped Manifold ContDiff

namespace Published3.Links

variable {τ τ' : SolidTorus → SphereThree}

/-- The boundary tori of two orientation-preserving Seifert-framed tubes about one parametrised
core are homotopic in the complement of the core. -/
theorem homotopic_torusToCompl (hτ : IsTube τ) (hτ' : IsTube τ')
    (ho : IsOrientationPreservingTube τ) (ho' : IsOrientationPreservingTube τ')
    (hS : IsSeifertFramed τ) (hS' : IsSeifertFramed τ')
    (hcore : ∀ z, τ' (SolidTorus.core z) = τ (SolidTorus.core z))
    (hK : tubeCore τ' = tubeCore τ) :
    ((tubeComplCongr hK).comp hτ'.torusToCompl).Homotopic hτ.torusToCompl := by
  obtain ⟨f, hf, hfτ⟩ := id hτ
  obtain ⟨f', hf', hfτ'⟩ := id hτ'
  have hc : ∀ z : Circle, f' (z, 0) = f (z, 0) := fun z =>
    (hfτ' (SolidTorus.core z)).symm.trans ((hcore z).trans (hfτ (SolidTorus.core z)))
  obtain ⟨ε₀, hε₀, G, hfG, hG⟩ := exists_tubeTransition hf hf' (by simp [hc])
  obtain ⟨ε, hε, hε1, hεε₀, hG1⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε ≤ ε₀ ∧
      ∀ z w, ‖w‖ ≤ ε → ‖(G (z, w)).2‖ ≤ 1 := by
    have hO : IsOpen {p : Circle × ℂ | ‖(G p).2‖ < 1} := isOpen_lt (by fun_prop) (by fun_prop)
    obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
      (isCompact_singleton (x := (0 : ℂ))) hO (by
        rintro ⟨z, w⟩ ⟨-, rfl⟩
        simp [(hG z 0).2 rfl])
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
    refine ⟨min (δ / 2) (min 1 ε₀), by positivity, by simp, by simp, fun z w hw => ?_⟩
    have hw' : ‖w‖ < δ := (hw.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    exact le_of_lt (huv ⟨hu (Set.mem_univ z), hball (mem_ball_zero_iff.2 hw')⟩)
  have hfG' : ∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w) := fun z w hw => hfG z w (hw.trans hεε₀)
  obtain ⟨a, -, ⟨θ, hθ⟩, hM⟩ :=
    transition_degrees hτ hτ' ho ho' hS hS' hK hfτ hfτ' hε hε1 hfG' hG1 hG
  have hz : ∀ z, (G (z, 0)).1 = z := fun z => by
    have h := hfG z 0 (by simpa using hε₀.le)
    rw [hc] at h
    exact congrArg Prod.fst (hf.injective h)
  obtain rfl : a = 1 := by
    refine Circle.eq_of_homotopic_zpow (f := ⟨fun z => z ^ a, continuous_zpow a⟩)
      (g := ContinuousMap.id Circle) (fun _ => rfl) (fun z => (zpow_one z).symm) ?_
    exact ⟨⟨⟨fun x => Circle.exp ((x.1 : ℝ) * θ x.2) * x.2 ^ a, by fun_prop⟩,
      fun z => by simp, fun z => by simp [← hθ, hz]⟩⟩
  have hid : torusMatrixMap 1 0 0 1 = ContinuousMap.id Torus :=
    ContinuousMap.ext fun p => by simp [torusMatrixMap, torusCharacter]
  rw [hid] at hM
  exact (homotopic_torusToCompl_comp hτ hτ' hK hf hf' hfτ hfτ' hε hfG' hG).trans
    ((ContinuousMap.Homotopic.refl hτ.torusToCompl).comp hM)

/-- An orientation-preserving tube turned `k` times about its core is one about the same
parametrised core, whose boundary torus is that of the first tube after `(z, w) ↦ (z, z ^ k w)`. -/
private theorem exists_turned_tube (ho : IsOrientationPreservingTube τ) (k : ℤ) :
    ∃ σ : SolidTorus → SphereThree, IsOrientationPreservingTube σ ∧
      (∀ z, σ (SolidTorus.core z) = τ (SolidTorus.core z)) ∧
      ∀ q : Torus, σ (SolidTorus.boundaryMap q) =
        τ (SolidTorus.boundaryMap (torusMatrixMap 1 0 k 1 q)) := by
  let g (k : ℤ) : C(Circle × ℂ, Circle × ℂ) :=
    ⟨fun x => (x.1, ((x.1 ^ k : Circle) : ℂ) * x.2), continuous_fst.prodMk
      ((continuous_subtype_val.comp ((continuous_zpow (G := Circle) k).comp continuous_fst)).mul
        continuous_snd)⟩
  have hg : ∀ k x, g (-k) (g k x) = x := fun k x => Prod.ext rfl <| by
    change ((x.1 ^ (-k) : Circle) : ℂ) * (((x.1 ^ k : Circle) : ℂ) * x.2) = x.2
    rw [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero, Circle.coe_one,
      one_mul]
  let e : Circle × ℂ ≃ₜ Circle × ℂ :=
    ⟨⟨g k, g (-k), hg k, fun x => by simpa using hg (-k) x⟩, (g k).continuous, (g (-k)).continuous⟩
  have hn : ∀ x : SolidTorus, ((x.1 ^ k : Circle) : ℂ) * x.2 ∈ Metric.closedBall (0 : ℂ) 1 :=
    fun x => mem_closedBall_zero_iff.2 (by
      rw [norm_mul, Circle.norm_coe, one_mul]
      exact mem_closedBall_zero_iff.1 x.2.2)
  refine ⟨fun x => τ (x.1, ⟨_, hn x⟩), ho.comp_lift (g := e) (G := axisTurn fun θ => k * θ)
    e.isOpenEmbedding (contDiff_axisTurn (by fun_prop)) (fun u => ?_) (fun u => ?_)
    fun f hf x => hf _, fun z => congrArg τ (Prod.ext rfl (Subtype.ext (mul_zero _))), fun q => ?_⟩
  · rw [circlePlane_axisTurn, Circle.exp_intCast_mul]
    rfl
  · rw [det_fderiv_axisTurn (by fun_prop)]
    exact one_pos
  · refine congrArg τ (Prod.ext ?_ (Subtype.ext ?_)) <;>
      simp [torusMatrixMap, torusCharacter, SolidTorus.boundaryMap]

/-- The class of the loop `z ↦ F (p * (z ^ b, z ^ a))` of a map of the torus. -/
private def loopClass {Y : Type*} [TopologicalSpace Y] (F : C(Torus, Y)) (p : Torus) (a b : ℤ) :
    FundamentalGroup Y (F p) :=
  FundamentalGroup.mapOfEq
    ((F.comp (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp (torusCurve a b))
    (congrArg F (by simp [torusCurve, ← Prod.one_eq_mk])) (FundamentalGroup.fromPath ⟦circlePath⟧)

/-- A continuous map takes the loops of a map of the torus to those of the composite. -/
private theorem loopClass_comp {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    (c : C(Y, Z)) (F : C(Torus, Y)) (p : Torus) (a b : ℤ) :
    loopClass (c.comp F) p a b = FundamentalGroup.map c (F p) (loopClass F p a b) := by
  have h1 : ((F.comp (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp (torusCurve a b)) 1 =
      F p := congrArg F (by simp [torusCurve, ← Prod.one_eq_mk])
  have h := mapOfEq_comp c
    ((F.comp (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp (torusCurve a b)) h1 rfl
    (congrArg c h1) (FundamentalGroup.fromPath ⟦circlePath⟧)
  exact h.symm.trans
    ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _))

/-- If two maps of the torus are homotopic after `k` and `k'` turns, then a path takes the loops
`(1, 0)` and `(k, 1)` of the first to the loops `(1, 0)` and `(k', 1)` of the second. -/
private theorem exists_path_loopClass {Y : Type*} [TopologicalSpace Y] {F F' : C(Torus, Y)}
    {k k' : ℤ} (h : (F.comp (torusMatrixMap 1 0 k 1)).Homotopic
      (F'.comp (torusMatrixMap 1 0 k' 1))) (p p' : Torus) :
    ∃ γ : Path (F p) (F' p'),
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (loopClass F p 1 0) =
        loopClass F' p' 1 0 ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ (loopClass F p k 1) =
        loopClass F' p' k' 1 := by
  let L (p : Torus) : C(Torus, Torus) := ⟨(p * ·), continuous_const_mul p⟩
  have hL : ∀ (F : C(Torus, Y)) (k : ℤ) (p : Torus),
      ((F.comp (L p)).comp (torusMatrixMap 1 0 k 1)).Homotopic
        (F.comp (torusMatrixMap 1 0 k 1)) := fun F k p => by
    obtain ⟨γ⟩ : Joined p 1 := PathConnectedSpace.joined p 1
    exact ⟨⟨⟨fun x => F (γ x.1 * torusMatrixMap 1 0 k 1 x.2), by fun_prop⟩,
      fun x => by simp [L], fun x => by simp⟩⟩
  have hone : ∀ (F : C(Torus, Y)) (k : ℤ) (p : Torus),
      ((F.comp (L p)).comp (torusMatrixMap 1 0 k 1)) 1 = F p := fun F k p =>
    congrArg F (by simp [L, torusMatrixMap_one])
  obtain ⟨γ, hγ⟩ := exists_mulEquiv_of_homotopic ((hL F k p).trans (h.trans (hL F' k' p').symm))
    (hone F k p) (hone F' k' p')
  have hclass : ∀ (F : C(Torus, Y)) (k : ℤ) (p : Torus) (i j : ℤ),
      FundamentalGroup.mapOfEq ((F.comp (L p)).comp (torusMatrixMap 1 0 k 1)) (hone F k p)
        (torusBaseClass i j) = loopClass F p (k * j + i) j := fun F k p i j => by
    have e : ((F.comp (L p)).comp (torusMatrixMap 1 0 k 1)).comp (torusCurve i j) =
        (F.comp (L p)).comp (torusCurve (k * j + i) j) := ContinuousMap.ext fun z =>
      congrArg (F.comp (L p)) (by
        simp [torusCurve, torusMatrixMap, torusCharacter, zpow_add, zpow_mul, mul_comm k])
    have h1 : torusCurve i j 1 = 1 := by simp [torusCurve, Prod.ext_iff]
    refine (mapOfEq_comp ((F.comp (L p)).comp (torusMatrixMap 1 0 k 1)) (torusCurve i j) h1
      (hone F k p) ((congrArg _ h1).trans (hone F k p)) _).trans ?_
    exact mapOfEq_congr e _ _ _
  have h10 := hγ (torusBaseClass 1 0)
  have h01 := hγ (torusBaseClass 0 1)
  rw [hclass, hclass] at h10 h01
  rw [mul_zero, zero_add, mul_zero, zero_add] at h10
  rw [mul_one, add_zero, mul_one, add_zero] at h01
  exact ⟨γ, h10, h01⟩

/-- The push-off of framing `k` of a tube is null-homologous at one point of the boundary torus
exactly when it is so at the point `(1, 1)`. -/
theorem isNullHomologous_peripheralClass_iff (hτ : IsTube τ) (p : Torus) (k : ℤ) :
    IsNullHomologous (hτ.peripheralClass p k 1) ↔
      IsNullHomologousCurve (hτ.torusToCompl.comp (torusCurve k 1)) := by
  obtain ⟨γ⟩ : Joined p 1 := PathConnectedSpace.joined p 1
  have h : (((ContinuousMap.mk hτ.torusBasePoint hτ.torusToCompl.continuous).comp
      (ContinuousMap.mk (p * ·) (continuous_const_mul p))).comp (torusCurve k 1)).Homotopic
        (hτ.torusToCompl.comp (torusCurve k 1)) :=
    ⟨⟨⟨fun x => hτ.torusToCompl (γ x.1 * torusCurve k 1 x.2), by fun_prop⟩,
      fun x => by simp; rfl, fun x => by simp⟩⟩
  exact (isNullHomologous_mapOfEq_iff _).trans ⟨fun hk => hk.of_homotopic h,
    fun hk => hk.of_homotopic h.symm⟩

/-- An orientation-preserving tube with a null-homologous push-off of framing `k` is Seifert framed
after `k` turns about its core. -/
private theorem exists_seifertFramed {hτ : IsTube τ} (ho : IsOrientationPreservingTube τ)
    {p : Torus} {k : ℤ} (hk : IsNullHomologous (hτ.peripheralClass p k 1)) :
    ∃ σ : SolidTorus → SphereThree, IsTube σ ∧ IsOrientationPreservingTube σ ∧ IsSeifertFramed σ ∧
      (∀ z, σ (SolidTorus.core z) = τ (SolidTorus.core z)) ∧
      ∀ q : Torus, σ (SolidTorus.boundaryMap q) =
        τ (SolidTorus.boundaryMap (torusMatrixMap 1 0 k 1 q)) := by
  obtain ⟨σ, hσo, hc, hb⟩ := exists_turned_tube ho k
  refine ⟨σ, hσo.isTube, hσo, ⟨hσo.isTube, ?_⟩, hc, hb⟩
  have hK : tubeCore τ = tubeCore σ := congrArg Set.range (funext fun z => (hc z).symm)
  convert ((isNullHomologous_peripheralClass_iff hτ p k).1 hk).comp (tubeComplCongr hK) using 1
  refine ContinuousMap.ext fun z => Subtype.ext ((hb (z, 1)).trans ?_)
  simp [torusMatrixMap, torusCharacter, torusCurve, tubeComplCongr, IsTube.torusToCompl]

/-- **Two peripheral pairs of one directed knot are conjugate.** Let two orientation-preserving
tubes of the 3-sphere have the same parametrised core.  A path in the complement of the core takes
the meridian and the preferred longitude on the boundary torus of the first tube to those on the
boundary torus of the second. -/
theorem exists_path_of_isPeripheralPair {hτ : IsTube τ} {hτ' : IsTube τ'} {p p' : Torus}
    {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)}
    {μ' ℓ' : FundamentalGroup ↥(tubeCore τ')ᶜ (hτ'.torusBasePoint p')}
    (h : hτ.IsPeripheralPair p μ ℓ) (h' : hτ'.IsPeripheralPair p' μ' ℓ')
    (hcore : ∀ z, τ' (SolidTorus.core z) = τ (SolidTorus.core z))
    (hK : tubeCore τ' = tubeCore τ) :
    ∃ γ : Path (hτ.torusBasePoint p) (tubeComplCongr hK (hτ'.torusBasePoint p')),
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ μ =
        FundamentalGroup.map (tubeComplCongr hK) _ μ' ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ ℓ =
        FundamentalGroup.map (tubeComplCongr hK) _ ℓ' := by
  obtain ⟨ho, rfl, k, rfl, hk⟩ := h
  obtain ⟨ho', rfl, k', rfl, hk'⟩ := h'
  obtain ⟨σ, hσ, hσo, hσS, hσc, hσb⟩ := exists_seifertFramed ho hk
  obtain ⟨σ', hσ', hσo', hσS', hσc', hσb'⟩ := exists_seifertFramed ho' hk'
  have hKσ : tubeCore σ = tubeCore τ := congrArg Set.range (funext hσc)
  have hKσ' : tubeCore σ' = tubeCore σ := congrArg Set.range <| funext fun z =>
    (hσc' z).trans ((hcore z).trans (hσc z).symm)
  have h := ((ContinuousMap.Homotopic.refl (tubeComplCongr hKσ)).comp (homotopic_torusToCompl hσ hσ'
    hσo hσo' hσS hσS' (fun z => (hσc' z).trans ((hcore z).trans (hσc z).symm)) hKσ')).symm
  have e : (tubeComplCongr hKσ).comp hσ.torusToCompl =
      hτ.torusToCompl.comp (torusMatrixMap 1 0 k 1) :=
    ContinuousMap.ext fun q => Subtype.ext (hσb q)
  have e' : (tubeComplCongr hKσ).comp ((tubeComplCongr hKσ').comp hσ'.torusToCompl) =
      ((tubeComplCongr hK).comp hτ'.torusToCompl).comp (torusMatrixMap 1 0 k' 1) :=
    ContinuousMap.ext fun q => Subtype.ext (hσb' q)
  rw [e, e'] at h
  obtain ⟨γ, h10, hk1⟩ := exists_path_loopClass h p p'
  exact ⟨γ, h10.trans (loopClass_comp _ hτ'.torusToCompl p' 1 0),
    hk1.trans (loopClass_comp _ hτ'.torusToCompl p' k' 1)⟩

/-! ### The official peripheral pairs -/

section Official

variable {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- A tube whose core runs along a knot has the image of the knot as its core. -/
theorem tubeCore_eq_carrier (h : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) :
    tubeCore τ = K.carrier := by
  rw [← Knot.Tube.range_eq_carrier]
  ext x
  constructor
  · rintro ⟨z, rfl⟩
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    exact ⟨t, (h t).symm⟩
  · rintro ⟨t, rfl⟩
    exact ⟨Circle.exp t, h t⟩

/-- For a tube whose core runs along a knot, the complement of the core is the complement of the
knot: the identity map between the two. -/
def complementMap (h : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) :
    C(↥(tubeCore τ)ᶜ, K.complement) :=
  ⟨fun y => ⟨y, fun hy => y.2 ((tubeCore_eq_carrier h).superset hy)⟩, by fun_prop⟩

/-- The core of the solid torus of a smooth tube runs along the knot. -/
theorem solidTorus_core_exp (T : Knot.Tube K) (t : ℝ) :
    T.solidTorus (SolidTorus.core (Circle.exp t)) = K 0 t :=
  (T.circleTube_exp 0 t 0).trans (T.core 0 t)

/-- The classes on the boundary torus of the solid torus of a smooth tube are those of the tube. -/
theorem mapOfEq_peripheralClass_solidTorus (T : Knot.Tube K)
    (hb : complementMap (solidTorus_core_exp T) (T.isTube_solidTorus.torusBasePoint 1) =
      T.basePoint 0) (a b : ℤ) :
    FundamentalGroup.mapOfEq (complementMap (solidTorus_core_exp T)) hb
        (T.isTube_solidTorus.peripheralClass 1 a b) =
      FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (T.torusLoop 0 a b)) := by
  have hb' : ((complementMap (solidTorus_core_exp T)).comp
      (((ContinuousMap.mk T.isTube_solidTorus.torusBasePoint
        T.isTube_solidTorus.torusToCompl.continuous).comp
        (ContinuousMap.mk ((1 : Torus) * ·) (continuous_const_mul 1))).comp (torusCurve a b))) 1 =
      T.basePoint 0 := by
    rw [← hb]
    simp [torusCurve, ← Prod.one_eq_mk]
    rfl
  refine (mapOfEq_comp (complementMap (solidTorus_core_exp T)) _ _ _ hb' _).trans ?_
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun u => Subtype.ext ?_))
  change T.circleTube 0 (1 * Circle.exp (2 * Real.pi * u) ^ b,
    ((1 * Circle.exp (2 * Real.pi * u) ^ a : Circle) : ℂ)) = T 0 (_, _)
  rw [one_mul, one_mul, ← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, T.circleTube_exp,
    Circle.coe_exp]
  push_cast
  rfl

/-- Along a zero-framed orientation-preserving smooth tube of a knot, a path in the complement
takes the peripheral pair of any other tube that runs along the knot to the meridian and the
parallel. -/
theorem exists_path_meridianClass (T : Knot.Tube K) (h0 : T.IsZeroFramed)
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {hτ : IsTube τ} {p : Torus}
    {μ ℓ : FundamentalGroup ↥(tubeCore τ)ᶜ (hτ.torusBasePoint p)} (h : hτ.IsPeripheralPair p μ ℓ)
    (hK : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) :
    ∃ γ : Path (complementMap hK (hτ.torusBasePoint p)) (T.basePoint 0),
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (complementMap hK) _ μ) = T.meridianClass 0 ∧
      FundamentalGroup.fundamentalGroupMulEquivOfPath γ
        (FundamentalGroup.map (complementMap hK) _ ℓ) = T.parallelClass 0 := by
  have hb : complementMap (solidTorus_core_exp T) (T.isTube_solidTorus.torusBasePoint 1) =
      T.basePoint 0 := Subtype.ext (by
    change T 0 (Complex.arg ((1 : Circle) : ℂ), ((1 : Circle) : ℂ)) = T 0 (0, 1)
    simp)
  have hS : IsNullHomologousCurve (T.isTube_solidTorus.torusToCompl.comp (torusCurve 0 1)) := by
    obtain ⟨h', h⟩ := T.isSeifertFramed_solidTorus h0 hT
    have e : h'.longitudeLoop = T.isTube_solidTorus.torusToCompl.comp (torusCurve 0 1) :=
      ContinuousMap.ext fun z => congrArg T.isTube_solidTorus.torusToCompl
        (show ((z, 1) : Torus) = torusCurve 0 1 z by simp [torusCurve])
    exact e ▸ h
  have h' : T.isTube_solidTorus.IsPeripheralPair 1 (T.isTube_solidTorus.peripheralClass 1 1 0)
      (T.isTube_solidTorus.peripheralClass 1 0 1) :=
    ⟨T.isOrientationPreservingTube_solidTorus hT, rfl, 0, rfl,
      (isNullHomologous_peripheralClass_iff _ _ 0).2 hS⟩
  have hcore : ∀ z, T.solidTorus (SolidTorus.core z) = τ (SolidTorus.core z) := fun z => by
    obtain ⟨t, rfl⟩ : ∃ t, Circle.exp t = z := ⟨_, Circle.exp_arg z⟩
    rw [solidTorus_core_exp, hK]
  obtain ⟨γ, hμ, hℓ⟩ := exists_path_of_isPeripheralPair h h' hcore
    (congrArg Set.range (funext hcore))
  have key : ∀ y (hy : complementMap (solidTorus_core_exp T)
      (T.isTube_solidTorus.torusBasePoint 1) = y),
      ∃ γ : Path (complementMap hK (hτ.torusBasePoint p)) y,
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (complementMap hK) _ μ) =
            FundamentalGroup.mapOfEq (complementMap (solidTorus_core_exp T)) hy
              (T.isTube_solidTorus.peripheralClass 1 1 0) ∧
        FundamentalGroup.fundamentalGroupMulEquivOfPath γ
          (FundamentalGroup.map (complementMap hK) _ ℓ) =
            FundamentalGroup.mapOfEq (complementMap (solidTorus_core_exp T)) hy
              (T.isTube_solidTorus.peripheralClass 1 0 1) := by
    rintro _ rfl
    have hmap : ∀ g : FundamentalGroup ↥(tubeCore T.solidTorus)ᶜ
        (T.isTube_solidTorus.torusBasePoint 1), FundamentalGroup.map (complementMap hK) _
          (FundamentalGroup.map (tubeComplCongr (congrArg Set.range (funext hcore))) _ g) =
        FundamentalGroup.mapOfEq (complementMap (solidTorus_core_exp T)) rfl g := fun g =>
      (fundamentalGroup_map_comp _ _ g).symm.trans
        ((FundamentalGroup.mapOfEq_apply _ _ _).trans (Path.Homotopic.Quotient.cast_rfl_rfl _)).symm
    exact ⟨γ.map (complementMap hK).continuous,
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath (complementMap hK) γ μ).symm.trans
        ((congrArg _ hμ).trans (hmap _)),
      (FundamentalGroup.map_fundamentalGroupMulEquivOfPath (complementMap hK) γ ℓ).symm.trans
        ((congrArg _ hℓ).trans (hmap _))⟩
  obtain ⟨δ, h1, h2⟩ := key _ hb
  exact ⟨δ, h1.trans (mapOfEq_peripheralClass_solidTorus T hb 1 0),
    h2.trans (mapOfEq_peripheralClass_solidTorus T hb 0 1)⟩

/-- **Peripheral pairs.** Let `K` be a smooth knot of the 3-sphere, `τ` an orientation-preserving
tube whose core runs along `K`, and `p` a point of its boundary torus.  The peripheral pairs of `K`
in the sense of `Knot.IsPeripheralPair`, at any base point, are the pairs to which paths in the
complement take the meridian and the preferred longitude of `τ` at `p`. -/
theorem isPeripheralPair_agreement {hτ : IsTube τ} (ho : IsOrientationPreservingTube τ)
    (hK : ∀ t : ℝ, τ (SolidTorus.core (Circle.exp t)) = K 0 t) (p : Torus) {x : K.complement}
    (μ ℓ : FundamentalGroup K.complement x) :
    Knot.IsPeripheralPair K μ ℓ ↔
      ∃ μ₀ ℓ₀, hτ.IsPeripheralPair p μ₀ ℓ₀ ∧
        ∃ γ : Path (complementMap hK (hτ.torusBasePoint p)) x,
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.map (complementMap hK) _ μ₀) = μ ∧
          FundamentalGroup.fundamentalGroupMulEquivOfPath γ
            (FundamentalGroup.map (complementMap hK) _ ℓ₀) = ℓ := by
  constructor
  · rintro ⟨T, h0, hT, γ, rfl, rfl⟩
    obtain ⟨μ₀, ℓ₀, h⟩ : ∃ μ₀ ℓ₀, hτ.IsPeripheralPair p μ₀ ℓ₀ := by
      obtain ⟨k, hk⟩ := hτ.exists_isNullHomologousCurve_torusCurve
      exact ⟨_, _, ho, rfl, k, rfl, (isNullHomologous_peripheralClass_iff hτ p k).2 hk⟩
    obtain ⟨δ, hμ, hℓ⟩ := exists_path_meridianClass T h0 hT h hK
    refine ⟨μ₀, ℓ₀, h, δ.trans γ, ?_, ?_⟩
    · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hμ]
    · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, hℓ]
  · rintro ⟨μ₀, ℓ₀, h, γ, rfl, rfl⟩
    obtain ⟨T, h0, hT, -⟩ := Knot.Tube.exists_isZeroFramed_preservesOrientation_sphere K isOpen_univ
      (Set.subset_univ _)
    obtain ⟨δ, hμ, hℓ⟩ := exists_path_meridianClass T h0 hT h hK
    refine ⟨T, h0, hT, δ.symm.trans γ, ?_, ?_⟩
    · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← hμ,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]
    · rw [FundamentalGroup.fundamentalGroupMulEquivOfPath_trans, ← hℓ,
        FundamentalGroup.fundamentalGroupMulEquivOfPath_symm_apply]

end Official

end Published3.Links
