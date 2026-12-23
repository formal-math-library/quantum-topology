import Canon.Lemmas.FurtherTheory.ChargeChern.MeridianRelations
import Canon.Lemmas.FurtherTheory.ChargeChern.SurgeryFormula
import Canon.Lemmas.Knot.CurveLoop
import Canon.Lemmas.Knot.PeripheralLoops
import Canon.Lemmas.Knot.TubeChange
import Canon.Lemmas.Manifold3.SurgeryLinkingHomology
import Canon.Lemmas.FurtherTheorems.SurgeryNumber.FillingTube

/-!
# The Chern class of a structure glued over a rational surgery

A spinᶜ structure of a rational surgery on a knot is glued from one of the exterior and one of the
new solid torus.  Its Chern class is the sum of theirs, a multiple of the new core, of which the
meridian of the knot is a multiple as well.

## Main results

* `FurtherTheorems.SurgeryNumber.homologyAction_fillingTube`: the Chern class of a glued structure.
* `FurtherTheorems.SurgeryNumber.exists_isEulerChernClass_fillingTube`: it is `k μ + j C`.
* `FurtherTheorems.SurgeryNumber.cycleClass_meridian_fillingTube`: the meridian `μ` is `r C`.
* `FurtherTheorems.SurgeryNumber.zsmul_eq_zero_of_isSurgeryMap`
-/

open AlgebraicTopology FurtherTheory FurtherTheory.ChargeChern Manifold3.IsChargeStructure Set
open Knot.Tube SmoothEulerStructure
open scoped ContDiff Manifold Topology

noncomputable section

namespace FurtherTheorems.SurgeryNumber

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {U : Knot.Tube K}
  {m r : ℤ} {ψ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M}
  {C : Knot.Link (𝓡 3) M 1} {V : Knot.Tube C} {x y : ℤ}

omit [IsManifold (𝓡 3) ∞ M] in
theorem planeCollar_eq_turnedCollar : planeCollar V 0 1 (-1) 0 = turnedCollar V 0 := by
  funext i p
  refine congrArg (fun q => V i (polarMap 1 (1 / 2) q)) ?_
  simp [planeMap_apply, turnMap_apply]

/-- **The Chern class of a gluing along one torus** is the sum of those of the exterior and of the
solid torus. -/
theorem homologyAction_of_isGluedField [T2Space M] [CompactSpace M]
    [TopologicalSpace.MetrizableSpace M] [PathConnectedSpace M] {C : Knot.Link (𝓡 3) M 1}
    {V : Knot.Tube C} {l l' : Knot.Link (𝓡 3) M 1} {W : Knot.Tube l} {W' : Knot.Tube l'}
    {u u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : HasChernClassOn (range (turnedCollar V 0)) V.exterior W u)
    (hu₀ : ∀ x ∈ V.exterior, u x = u₀ x)
    (hu₁ : HasChernClassOn {innerCollar V 0} (solidTorus V 0) W' u₁) (hgl : IsGluedField V u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) {γ γ' : C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hγ' : ∀ x, γ' x = l' 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    IsEulerChernClass.HomologyAction
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) +
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ'))
      (SmoothEulerStructure.mk (fun x => -G x) hG.neg) (SmoothEulerStructure.mk G hG) := by
  let a : Option (Fin 1) → ∀ x : M, TangentSpace (𝓡 3) x := fun i => i.elim u fun _ => u₁
  have key : ∀ i : Option (Fin 1), ∃ (c : Knot.Link (𝓡 3) M 1) (T : Knot.Tube c)
      (δ : C(stdSimplex ℝ (Fin 2), M)), HasChernClassOn (tubeCollar V 0 i) (tubePiece V i) T (a i) ∧
        (∀ x, δ x = c 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) ∧ δ = i.elim γ fun _ => γ' := by
    rintro (_ | j)
    · exact ⟨l, W, γ, hu, hγ, rfl⟩
    · obtain rfl := Subsingleton.elim j 0
      exact ⟨l', W', γ', hu₁, hγ', rfl⟩
  choose c T δ hT hδ hδ' using key
  have hw := isWall_tube V V.isPreconnected_exterior 0
  have hrel : ∀ i, IsRelativeOn (tubeCollar V 0 i) (tubePiece V i) (a i) := fun i => by
    obtain ⟨ū, ⟨u', hu', -⟩, -⟩ := hT i
    exact hu'.1
  obtain ⟨g, hg, -⟩ := hw.exists_isCut hrel isOpen_univ (subset_univ _)
  have hg' := isRelativeVectorField_glue hw.toIsPieces hg (isPieceField_of_isRelativeOn hrel)
    (hw.continuous_turn.comp (Continuous.prodMk_right 0))
  have hhom := homologous_glue_of_isGluedField hgl hG (a := a) hu₀ (fun _ => rfl) (by simp) hg hg'
  have hact := hw.homologyAction_glue hT hδ (fun _ => rfl) hg hg'
  rw [show SmoothEulerStructure.mk G hG = SmoothEulerStructure.mk _ hg' from
    Quotient.sound hhom, show SmoothEulerStructure.mk _ hG.neg = SmoothEulerStructure.mk _ hg'.neg
    from Quotient.sound hhom.neg]
  have hsum : ∀ {A : Type} [AddCommGroup A] (f : C(stdSimplex ℝ (Fin 2), M) → A),
      ∑ i, f (δ i) = f γ + f γ' := fun f => by
    rw [Fintype.sum_option, Fin.sum_univ_one, hδ', hδ']
    rfl
  exact Eq.subst (motive := fun h => IsEulerChernClass.HomologyAction h _ _)
    (hsum fun η => cycleClass ℤ (singularChainComplexB ℤ M) 1
      (singularChainComplexB.ofSimplex ℤ 1 η)) hact

/-- **The Chern class of a glued structure** is the sum of the classes of its parts. -/
theorem homologyAction_fillingTube
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I))))
    {l : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1} {W : Knot.Tube l}
    {u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    (hu : HasChernClassOn (range fun i => collar U i 1) U.exterior W u)
    {l' : Knot.Link (𝓡 3) M 1} {W' : Knot.Tube l'} {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu₀ : ∀ y ∈ U.exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y))
    (hu₁ : HasChernClassOn {innerCollar V 0} (solidTorus V 0) W' u₁) (hgl : IsGluedField V u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) {γ γ' : C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = ψ (l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)))
    (hγ' : ∀ x, γ' x = l' 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    IsEulerChernClass.HomologyAction
      (cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) +
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ'))
      (SmoothEulerStructure.mk (fun x => -G x) hG.neg) (SmoothEulerStructure.mk G hG) := by
  have := hψ.1
  have : SimplyConnectedSpace (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  obtain ⟨hc, hm⟩ := hψ.compactSpace_and_metrizableSpace
  have hpc : PathConnectedSpace M := hψ.isOrientedDehnSurgery.pathConnectedSpace
  have hemb := isOpenEmbeddingOn_of_isSurgeryMap hψ
  obtain ⟨l', V', hl', hV'⟩ := hemb.hasChernClassOn_carried (isCollarImage_fillingTube hd h)
    U.exterior_subset_coe_complement U.isPreconnected_exterior hu
  rw [image_exterior_fillingTube hψ hd h] at hV'
  have hd' : (r : ℝ) * x - m * y = 1 := by exact_mod_cast hd
  have hV'' := hasChernClassOn_planeCollar V (a' := 0) (b' := 1) (c' := -1) (d' := 0)
    (by
      have : -(m : ℝ) * y - ((r : ℤ) : ℝ) * -x = 1 := by push_cast; linarith
      rw [this]
      exact one_ne_zero) (by norm_num) hV'
  rw [planeCollar_eq_turnedCollar] at hV''
  refine homologyAction_of_isGluedField hV'' (fun x hx => ?_) hu₁ hgl hG
    (fun x => (hγ x).trans (hl' _).symm) hγ'
  rw [← image_exterior_fillingTube hψ hd h] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  exact (hemb.carried_apply u (U.exterior_subset_coe_complement hy)).trans (hu₀ y hy).symm

/-- A closed curve run `n` times has `n` times the class. -/
theorem cycleClass_turn_zsmul {X : Type} [TopologicalSpace X] {f : ℝ → X} (hf : Continuous f)
    (hper : Function.Periodic f (2 * Real.pi)) (n : ℤ) {γ γ' : C(stdSimplex ℝ (Fin 2), X)}
    (hγ : ∀ x, γ x = f (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hγ' : ∀ x, γ' x = f (n * (2 * Real.pi * (x : Fin 2 → ℝ) 1))) :
    cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ') =
      n • cycleClass ℤ (singularChainComplexB ℤ X) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) := by
  obtain ⟨c, hc⟩ : ∃ c : C(Circle, X), ∀ t, c (Circle.exp t) = f t :=
    ⟨Knot.curveLoop f hf hper, Knot.curveLoop_exp f hf hper⟩
  obtain rfl : γ = c.comp Circle.loopSimplex :=
    ContinuousMap.ext fun x => (hγ x).trans (hc _).symm
  obtain rfl : γ' = (c.comp (Circle.zpowMap n)).comp Circle.loopSimplex := by
    ext x
    refine (hγ' x).trans ((hc _).symm.trans (congrArg c ?_))
    exact Circle.exp_intCast_mul _ n
  have hcyc := Circle.isCycle_comp_loopSimplex ℤ (ContinuousMap.id Circle)
  rw [ContinuousMap.id_comp] at hcyc
  rw [ContinuousMap.comp_assoc, ← singularChainComplexB.map_ofSimplex,
    ← homologyMap_cycleClass ℤ _ 1 _ (Circle.isCycle_comp_loopSimplex ℤ (Circle.zpowMap n)),
    ← singularChainComplexB.map_ofSimplex, ← homologyMap_cycleClass ℤ _ 1 _ hcyc,
    ← singularChainComplexB.map_ofSimplex, ← homologyMap_cycleClass ℤ _ 1 _ hcyc, ← map_zsmul]
  exact congrArg _ (Hurewicz.circle_zpow_map (coeffEquiv.{0} ℤ) n _)

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A knot in a solid torus** is as many times the core as it runs around. -/
theorem cycleClass_winding {l : Knot.Link (𝓡 3) M 1} {s : ℝ → ℝ} {w : ℝ → ℂ} (hs : Continuous s)
    (hw : Continuous w) {k : ℤ}
    (h : ∀ t, l 0 t = V 0 (s t, w t) ∧ s (t + 2 * Real.pi) = s t + k * (2 * Real.pi))
    {γ κ : C(stdSimplex ℝ (Fin 2), M)}
    (hγ : ∀ x, γ x = l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1))
    (hκ : ∀ x, κ x = C 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 γ) =
      k • cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 κ) := by
  have hC := (C.contMDiff 0).continuous
  let ρ : C(stdSimplex ℝ (Fin 2), M) := ⟨fun z => C 0 (k * (2 * Real.pi * (z : Fin 2 → ℝ) 1)),
    hC.comp (continuous_const.mul
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))⟩
  rw [← cycleClass_turn_zsmul hC (C.periodic 0) k hκ (γ' := ρ) fun _ => rfl]
  refine cycleClass_eq_of_homotopy (g := fun p => V 0 ((1 - p.1 : ℝ) * s p.2 + p.1 * (k * p.2),
      ((1 - (p.1 : ℝ) : ℝ) : ℂ) * w p.2))
    ((V.contMDiff 0).continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop)))
    (fun τ t => ?_) (fun z => ?_) fun z => ?_
  · have hwt : w (t + 2 * Real.pi) = w t := by
      have h1 := l.periodic 0 t
      rw [(h _).1, (h t).1] at h1
      exact (V.injective h1).2.1
    refine (congrArg (V 0) (Prod.ext ?_ ?_)).trans (V.apply_add_int_mul 0 _ k _)
    · show (1 - (τ : ℝ)) * s (t + 2 * Real.pi) + τ * (k * (t + 2 * Real.pi)) =
        (1 - (τ : ℝ)) * s t + τ * (k * t) + k * (2 * Real.pi)
      rw [(h t).2]
      ring
    · exact congrArg (((1 - (τ : ℝ) : ℝ) : ℂ) * ·) hwt
  · simp [hγ, (h _).1]
  · show C 0 _ = _
    rw [← V.core]
    simp

/-- The distinguished structure has the Chern class of a knot which runs `-1` times around. -/
theorem exists_knot_of_isDistinguishedField {u : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu : IsDistinguishedField V 0 u) :
    ∃ (l : Knot.Link (𝓡 3) M 1) (W : Knot.Tube l) (s : ℝ → ℝ) (w : ℝ → ℂ),
      Continuous s ∧ Continuous w ∧ (∀ t, l 0 t = V 0 (s t, w t) ∧
        s (t + 2 * Real.pi) = s t + ((-1 : ℤ) : ℝ) * (2 * Real.pi)) ∧
      HasChernClassOn {innerCollar V 0} (solidTorus V 0) W u := by
  obtain ⟨c, l, W, hW, hu⟩ := hu
  refine ⟨l, W, fun t => -t, 0, continuous_neg, continuous_const, fun t => ⟨?_, ?_⟩, hu⟩
  · rw [← W.core, hW]
    simp
  · push_cast
    ring

omit [IsManifold (𝓡 3) ∞ M] in
/-- **The meridian is `r` times the new core.** -/
theorem cycleClass_meridian_fillingTube (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I))))
    {μ κ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ x, μ x = ψ (U 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))))
    (hκ : ∀ x, κ x = C 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 μ) =
      r • cycleClass ℤ (singularChainComplexB ℤ M) 1
        (singularChainComplexB.ofSimplex ℤ 1 κ) := by
  have hC := (C.contMDiff 0).continuous
  let ρ : C(stdSimplex ℝ (Fin 2), M) := ⟨fun z => C 0 ((r : ℝ) *
    (2 * Real.pi * (z : Fin 2 → ℝ) 1)), hC.comp (continuous_const.mul
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))⟩
  rw [← cycleClass_turn_zsmul hC (C.periodic 0) r hκ (γ' := ρ) fun _ => rfl]
  refine cycleClass_eq_of_homotopy (g := fun p => V 0 ((r : ℤ) * p.2, ((1 - (p.1 : ℝ) : ℝ) : ℂ) *
      Complex.exp (((y * p.2 : ℝ) : ℂ) * Complex.I)))
    ((V.contMDiff 0).continuous.comp (Continuous.prodMk (by fun_prop) (by fun_prop)))
    (fun s t => ?_) (fun z => ?_) fun z => ?_
  · show V 0 ((r : ℤ) * (t + 2 * Real.pi), _) = V 0 ((r : ℤ) * t, _)
    rw [mul_add, V.apply_add_int_mul, show ((y * (t + 2 * Real.pi) : ℝ) : ℂ) * Complex.I =
        ((y * t : ℝ) : ℂ) * Complex.I + (y : ℂ) * (2 * Real.pi * Complex.I)
      by push_cast; ring, Complex.exp_periodic.int_mul y _]
  · have h' := apply_fillingTube hd h 0 0 (2 * Real.pi * (z : Fin 2 → ℝ) 1)
    rw [hμ, Circle.coe_exp]
    simpa using h'
  · show C 0 _ = _
    rw [← V.core]
    simp

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
open FundamentalGroup in
/-- **The meridian** does not depend on the tube of the knot, as long as it preserves the
orientation. -/
theorem cycleClass_meridian_eq {T : Knot.Tube K}
    (hU : U.PreservesOrientation (Manifold.sphereOrientation 3))
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3))
    (hψ : ContinuousOn ψ K.complement) {μ ν : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ x, μ x = ψ (U 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))))
    (hν : ∀ x, ν x = ψ (T 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) :
    cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 μ) =
      cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 ν) := by
  let f : C(K.complement, M) :=
    ⟨fun y => ψ y, hψ.comp_continuous continuous_subtype_val fun y => y.2⟩
  have hloop : ∀ (W : Knot.Tube K) (η : C(stdSimplex ℝ (Fin 2), M)),
      (∀ x, η x = ψ (W 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) →
      ∃ c : C(Circle, K.complement), (f.comp c).comp Circle.loopSimplex = η ∧ RepresentsLoop
        (fromPath (Path.Homotopic.Quotient.mk (W.torusLoop 0 1 0))) c := by
    intro W η hη
    obtain ⟨c, hc⟩ := exists_circleMap (W.torusLoop 0 1 0)
    refine ⟨c, ContinuousMap.ext fun x => ?_, representsLoop_fromPath _ c hc⟩
    refine (congrArg (fun y : K.complement => ψ y)
      (hc (stdSimplexHomeomorphUnitInterval x))).trans ?_
    rw [W.coe_torusLoop_one_zero, hη, Circle.coe_exp]
    push_cast
    rfl
  obtain ⟨c, hc, hcr⟩ := hloop U μ hμ
  obtain ⟨d, hd, hdr⟩ := hloop T ν hν
  obtain ⟨k, γ, hγ, -⟩ := T.exists_path_meridian_parallel U hT hU 0 (T.torusLoop 0 1 0)
    (T.torusLoop 0 0 1) (U.torusLoop 0 1 0) (U.torusLoop 0 0 1) (T.coe_torusLoop_one_zero 0)
    (T.coe_torusLoop_zero_one 0) (U.coe_torusLoop_one_zero 0) (U.coe_torusLoop_zero_one 0)
  have h := (representsLoop_mulEquivOfPath_iff γ).2 hcr
  rw [hγ] at h
  rw [← hc, ← hd, ← symm_loopChain, ← symm_loopChain, cycleClass_loopChain (h.map f),
    cycleClass_loopChain (hdr.map f)]

/-- The first homology of a rational surgery is killed by the numerator. -/
theorem zsmul_eq_zero_of_isSurgeryMap
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (h : (singularChainComplexB ℤ M).homology 1) :
    (m + r * (U.corePair 0).sphereLinkingNumber 0 1) • h = 0 := by
  have := pathConnectedSpace_of_isSurgeryMap hψ
  obtain ⟨x⟩ : Nonempty M := inferInstance
  obtain ⟨e⟩ :=
    hψ.isOrientedDehnSurgery.nonempty_abelianization_mulEquiv_zmod_sphereLinkingNumber x
  set N : ℤ := m + r * (U.corePair 0).sphereLinkingNumber 0 1
  obtain ⟨a, rfl⟩ := (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x).surjective h
  refine (map_zsmul (Hurewicz.hurewiczAddEquiv (coeffEquiv.{0} ℤ) x) N a).symm.trans
    ((congrArg _ (?_ : N • a = 0)).trans (map_zero _))
  have h1 : a.toMul ^ N = 1 := e.injective (by
    rw [map_zpow, map_one]
    refine Multiplicative.toAdd.injective ?_
    rw [toAdd_zpow, toAdd_one, zsmul_eq_mul,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).2 (Int.natAbs_dvd.2 dvd_rfl), zero_mul])
  exact h1

/-- **The Chern class of a glued structure** is `k μ + j C`, for the meridian `μ` of the knot and
the new core `C`, with `μ = r C`. -/
theorem exists_isEulerChernClass_fillingTube [TopologicalSpace.MetrizableSpace M]
    (hψ : Manifold3.IsSurgeryMap (Manifold.sphereOrientation 3) U (fun _ => m) (fun _ => r) o ψ)
    (hd : r * x - m * y = 1)
    (h : ∀ t a θ : ℝ, V 0 (t, Complex.exp (a + θ * Complex.I)) =
      ψ (U 0 (y * t - r * θ, Complex.exp (a + (x * t - m * θ) * Complex.I)))) {k j : ℤ}
    {u : ∀ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, TangentSpace (𝓡 3) y}
    (hu : IsChargeField U (fun _ => k) u) {u₀ u₁ G : ∀ x : M, TangentSpace (𝓡 3) x}
    (hu₀ : ∀ y ∈ U.exterior, u₀ (ψ y) = mfderiv (𝓡 3) (𝓡 3) ψ y (u y))
    {l' : Knot.Link (𝓡 3) M 1} {W' : Knot.Tube l'} {s : ℝ → ℝ} {w : ℝ → ℂ} (hs : Continuous s)
    (hw : Continuous w)
    (hl' : ∀ t, l' 0 t = V 0 (s t, w t) ∧ s (t + 2 * Real.pi) = s t + j * (2 * Real.pi))
    (hu₁ : HasChernClassOn {innerCollar V 0} (solidTorus V 0) W' u₁) (hgl : IsGluedField V u₀ u₁ G)
    (hG : IsRelativeVectorField (𝓡 3) G) {T : Knot.Tube K}
    (hT : T.PreservesOrientation (Manifold.sphereOrientation 3)) {μ : C(stdSimplex ℝ (Fin 2), M)}
    (hμ : ∀ x, μ x = ψ (T 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1)))) :
    ∃ c, r • c =
        cycleClass ℤ (singularChainComplexB ℤ M) 1 (singularChainComplexB.ofSimplex ℤ 1 μ) ∧
      IsEulerChernClass o (SmoothEulerStructure.mk G hG) ((k * r + j) • c) := by
  obtain ⟨l, W, hu, hl⟩ := hu
  have hli : ∀ t, l 0 t ∈ interior U.exterior := fun t => by
    obtain ⟨ū, -, u', v', -, htw, -⟩ := hu
    rw [← W.core]
    exact htw.1 (W.apply_mem_closedTube_iff.2 (by simp))
  let γ : C(stdSimplex ℝ (Fin 2), M) := ⟨fun x => ψ (l 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1)),
    hψ.continuousOn.comp_continuous ((l.contMDiff 0).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val)))
        fun x => U.exterior_subset_coe_complement (interior_subset (hli _))⟩
  let κ : C(stdSimplex ℝ (Fin 2), M) := ⟨fun x => C 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1),
    (C.contMDiff 0).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  let γ' : C(stdSimplex ℝ (Fin 2), M) := ⟨fun x => l' 0 (2 * Real.pi * (x : Fin 2 → ℝ) 1),
    (l'.contMDiff 0).continuous.comp
      (continuous_const.mul ((continuous_apply 1).comp continuous_subtype_val))⟩
  let ν : C(stdSimplex ℝ (Fin 2), M) :=
    ⟨fun x => ψ (U 0 (0, Circle.exp (2 * Real.pi * (x : Fin 2 → ℝ) 1))),
      hψ.continuousOn.comp_continuous ((U.continuous 0).comp (continuous_const.prodMk
        (continuous_subtype_val.comp (Circle.exp.continuous.comp (continuous_const.mul
          ((continuous_apply 1).comp continuous_subtype_val))))))
        fun x => U.mem_complement 0 _ (Circle.coe_ne_zero _)⟩
  have h1 := cycleClass_meridian_fillingTube hd h (μ := ν) (κ := κ) (fun _ => rfl) fun _ => rfl
  have h2 := cycleClass_eq_sum_meridians hψ.2.1 hψ.continuousOn hli hl (γ := γ) (μ := fun _ => ν)
    (fun _ => rfl) fun j _ => by
      rw [Subsingleton.elim j 0]
      rfl
  rw [Fin.sum_univ_one] at h2
  refine ⟨_, h1.symm.trans (cycleClass_meridian_eq hψ.2.1 hT hψ.continuousOn (fun _ => rfl) hμ), ?_⟩
  obtain ⟨hc, -⟩ := hψ.compactSpace_and_metrizableSpace
  refine (isEulerChernClass_mk_iff hG).2 (Eq.subst
    (motive := fun h => IsEulerChernClass.HomologyAction h _ _) ?_
      (homologyAction_fillingTube hψ hd h hu hu₀ hu₁ hgl hG (γ := γ) (γ' := γ') (fun _ => rfl)
        fun _ => rfl))
  rw [h2, h1, cycleClass_winding hs hw hl' (γ := γ') (κ := κ) (fun _ => rfl) fun _ => rfl]
  have key : ∀ {A : Type} [AddCommGroup A] (c : A), k • (r : ℤ) • c + j • c = (k * r + j) • c :=
    fun c => by module
  exact key _

end FurtherTheorems.SurgeryNumber
