/-
Tubes of an even surgery link in a spin three-manifold.
-/
import Canon.Other.Proofs.Lemmas.Manifold.Curve.Avoidance
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.EvenSpinPresentation
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.IsotopicFrames

/-!
# The dual tubes of an even presentation

A connected spin three-manifold is surgery on a link in the three-sphere of which the empty
sublink has the spin structure.  The frames along the cores of the new solid tori then have
monodromy one, and the cores can be moved off any finite set.

## Main results

* `HandleCalculus.Wall.monodromy_coreFrame`: the monodromy along a new core.
* `HandleCalculus.Wall.exists_evenGluing`: the tubes off a finite set.
-/

open Set Function Filter Topology Metric Canon
open SpinBall (PosMatrix rowVector matrixParity)
open UnknotTube (splitEquiv)
open scoped Manifold ContDiff Real

noncomputable section

namespace HandleCalculus.Wall

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

variable {M : Type} [TopologicalSpace M] [ChartedSpace R3 M] [IsManifold (𝓡 3) ∞ M]
  {o : ManifoldOrientation (𝓡 3) M}

/-- The last vector of a frame of a solid torus. -/
private theorem splitEquiv_last (η : ℝ) :
    splitEquiv (rowVector (lastSignMatrix η) 2) = (0, η • Complex.I) := by
  refine Prod.ext ?_ (Complex.ext ?_ ?_) <;>
    simp [splitEquiv, lastSignMatrix, rowVector, Matrix.diagonal]

/-- The velocity and the direction to the centre of a small circle across a tube have parity
one. -/
private theorem parity_smallCircle {L : Link} {τ : Fin L.numComponents → ℝ × ℂ → R3}
    (hτ : L.IsOpenTubeFamily τ) (i : Fin L.numComponents) {r : ℝ} (hr : 0 < r)
    (a b : C(Circle, R3)) (h : ∀ z, LinearIndependent ℝ ![a z, b z])
    (ha : ∀ t, a (Circle.exp (2 * π * t)) = fderiv ℝ (τ i) (0, (r : ℂ) * unitPoint t)
      (0, (r : ℂ) * (2 * π * Complex.I * unitPoint t)))
    (hb : ∀ t, b (Circle.exp (2 * π * t)) =
      fderiv ℝ (τ i) (0, (r : ℂ) * unitPoint t) (0, unitPoint t)) :
    SpinBall.parity (loopHomologyClass (spacePairMap a b h)) = 1 := by
  have hu : Continuous unitPoint := contDiff_unitPoint.continuous
  let x : C(unitInterval × ℝ, ℝ × ℂ) :=
    ⟨fun y => (0, (((1 - (y.1 : ℝ)) * r : ℝ) : ℂ) * unitPoint y.2), by fun_prop⟩
  let p : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => ((y.1 : ℝ),
    (((1 - (y.1 : ℝ)) * (r * (2 * π)) : ℝ) : ℂ) * (Complex.I * unitPoint y.2)), by fun_prop⟩
  let q : C(unitInterval × ℝ, ℝ × ℂ) := ⟨fun y => (0, unitPoint y.2), by fun_prop⟩
  obtain ⟨A, B, hA, hB, hAp, hBp, hAB⟩ := hτ.exists_tubeFamily i x p q
    (fun s t => by simp [x, unitPoint_add_one]) (fun s t => by simp [p, unitPoint_add_one])
    (fun s t => by simp [q, unitPoint_add_one]) fun y => by
      refine LinearIndependent.pair_iff.2 fun c d hcd => ?_
      have h1 : c * (y.1 : ℝ) = 0 := by simpa [p, q] using congrArg Prod.fst hcd
      have h2 : c • ((((1 - (y.1 : ℝ)) * (r * (2 * π)) : ℝ) : ℂ) * (Complex.I * unitPoint y.2)) +
          d • unitPoint y.2 = 0 := congrArg Prod.snd hcd
      rw [Complex.real_smul, Complex.real_smul] at h2
      have hu' : unitPoint y.2 ≠ 0 := Circle.coe_ne_zero _
      generalize unitPoint y.2 = w at h2 hu'
      have h3 : ((c * ((1 - (y.1 : ℝ)) * (r * (2 * π))) : ℝ) : ℂ) * Complex.I + d = 0 := by
        refine (mul_eq_zero.1 ?_).resolve_right hu'
        push_cast at h2 ⊢
        linear_combination h2
      refine ⟨?_, by simpa using congrArg Complex.re h3⟩
      rcases mul_eq_zero.1 h1 with hc | hy
      · exact hc
      · have h4 := congrArg Complex.im h3
        simp [hy, hr.ne', Real.pi_ne_zero] at h4
        exact h4
  obtain ⟨a', ha'⟩ := exists_circleMap_of_periodic
    (A.continuous.comp (continuous_const.prodMk continuous_id)) fun t => hAp 1 t
  obtain ⟨b', hb'⟩ := exists_circleMap_of_periodic
    (B.continuous.comp (continuous_const.prodMk continuous_id)) fun t => hBp 1 t
  have h' : ∀ z, LinearIndependent ℝ ![a' z, b' z] := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    rw [ha', hb']
    exact hAB _
  rw [frameParity_eq_of_periodic_family h h' A B hAp hBp hAB (fun t => ?_)
    fun t => ⟨(ha' t).symm, (hb' t).symm⟩]
  · refine Eq.trans ?_ ((frameParity_loopHomologyClass a' b' h'
        (ContinuousMap.id Circle)).symm.trans
      (frameParity_eq_one_of_linear (v := fderiv ℝ (τ i) (0, 0) (1, 0))
        (A := fderiv ℝ (τ i) (0, 0) (0, 1)) (B := fderiv ℝ (τ i) (0, 0) (0, Complex.I))
        a' b' (fun z => ?_) (fun z => ?_) h'))
    · rfl
    · obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      rw [ha']
      simp [hA, x, p]
    · obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
      rw [hb']
      show B ((1 : unitInterval), t) = _
      rw [hB, ← map_smul, ← map_smul, ← map_add]
      refine congrArg₂ (fun y d => fderiv ℝ (τ i) y d) (by simp [x])
        (Prod.ext (by simp [q]) ?_)
      simp only [q, unitPoint, ContinuousMap.coe_mk, Prod.snd_add, Prod.smul_snd, Complex.real_smul,
        mul_one]
      exact (Complex.re_add_im _).symm
  · constructor
    · rw [hA, ha]
      refine congrArg₂ (fun y d => fderiv ℝ (τ i) y d) (by simp [x]) (Prod.ext (by simp [p]) ?_)
      simp [p]
      ring
    · rw [hB, hb]
      exact congrArg₂ (fun y d => fderiv ℝ (τ i) y d) (by simp [x]) (by simp [q])

variable {F : SpatialFramedLink} {τ : Fin F.numComponents → ℝ × ℂ → R3}
  {ψ : SphereThree → M} {σ : Fin F.numComponents → ℝ × ℂ → M}

/-- **The frames along a new core**: if the empty sublink has the spin structure, the velocity of
a new core and the vectors across it have monodromy one. -/
theorem monodromy_coreFrame (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (s : ManifoldSpinStructure o 3) (hs : F.HasSublinkParity ∅ s ψ) (i : Fin F.numComponents) :
    ∃ (η : ℝ) (γ : C(Circle, PositiveFrames o 3)), (η = 1 ∨ η = -1) ∧
      (∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 0 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) ⟨(t, 0), ((1 : ℝ), (0 : ℂ))⟩ ∧
        (γ (Circle.exp (2 * π * t))).1 1 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ ∧
        (γ (Circle.exp (2 * π * t))).1 2 =
          tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) ⟨(t, 0), ((0 : ℝ), η • Complex.I)⟩) ∧
      s.monodromy (closedCurveClass γ) = 1 := by
  obtain ⟨η, e, hη, hfoot, he⟩ := g.exists_solidFrame i
  have hball : ∀ u : unitInterval, (((u : ℝ) / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := fun u => by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg (by linarith [u.2.1])]
    linarith [u.2.2]
  obtain ⟨R, hR⟩ := SpinBall.exists_continuousMap_circle
    (⟨fun y : unitInterval × ℝ => (⟨σ i (y.2, (((y.1 : ℝ) / 2 : ℝ) : ℂ)),
      mem_image_of_mem _ ⟨trivial, hball y.1⟩⟩ : ↥(Link.IsSurgeryGluing.solidTorus σ i)),
      ((g.continuous_solid i).comp (by fun_prop)).subtype_mk _⟩)
    (fun u t => Subtype.ext (g.solid_periodic i t _))
  have hRv : ∀ u t, (R (u, Circle.exp (2 * π * t))).1 = σ i (t, (((u : ℝ) / 2 : ℝ) : ℂ)) :=
    fun u t => congrArg Subtype.val (hR u t)
  let c₀ : C(Circle, ↥(Link.IsSurgeryGluing.solidTorus σ i)) :=
    R.comp ⟨fun z => (0, z), by fun_prop⟩
  let c₁ : C(Circle, ↥(Link.IsSurgeryGluing.solidTorus σ i)) :=
    R.comp ⟨fun z => (1, z), by fun_prop⟩
  have hrow : ∀ (u : unitInterval) (t : ℝ) (k : Fin 3),
      (e (R (u, Circle.exp (2 * π * t)))).1 k = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i)
        ⟨(t, (((u : ℝ) / 2 : ℝ) : ℂ)), splitEquiv (rowVector (lastSignMatrix η) k)⟩ :=
    fun u t k => by
      refine Eq.trans ?_ (he (t, _) (hball u) k)
      exact congrArg (fun y => (e y).1 k) (Subtype.ext (hRv u t))
  have h0 : ∀ t k, ((e.comp c₀) (Circle.exp (2 * π * t))).1 k = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3)
      (σ i) ⟨(t, 0), splitEquiv (rowVector (lastSignMatrix η) k)⟩ := fun t k => by
    refine (hrow 0 t k).trans ?_
    rw [Set.Icc.coe_zero, zero_div, Complex.ofReal_zero]
  refine ⟨η, e.comp c₀, hη, fun t => ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [h0, rowVector_lastSignMatrix_zero, splitEquiv_single_zero]
  · rw [h0, rowVector_lastSignMatrix_one, splitEquiv_single_one]
  · rw [h0, splitEquiv_last]
  have hc : (e.comp c₀).Homotopic (e.comp c₁) := ⟨
    { toFun := fun y => e (R (y.1, y.2))
      continuous_toFun := by fun_prop
      map_zero_left := fun _ => rfl
      map_one_left := fun _ => rfl }⟩
  rw [closedCurveClass_eq_of_homotopic hc]
  -- in space the circle is a small one across the tube
  set r : ℝ := 1 / 2 with hr_def
  have hr : 0 < r := by norm_num
  have hne : ∀ (u : unitInterval) (z : Circle),
      ((((1 + (u : ℝ)) / 2 : ℝ)) : ℂ) * z ≠ 0 := fun u z =>
    mul_ne_zero (Complex.ofReal_ne_zero.2 (by linarith [u.2.1])) (Circle.coe_ne_zero z)
  let D : C(unitInterval × Circle, ↥F.toLink.complement) :=
    ⟨fun y => ⟨τ i (0, (((1 + (y.1 : ℝ)) / 2 : ℝ) : ℂ) * y.2),
      g.tubes.apply_notMem_image 0 (hne y.1 y.2)⟩,
      ((g.tubes.smooth i).continuous.comp (by fun_prop)).subtype_mk _⟩
  let d : C(Circle, ↥F.toLink.complement) := D.comp ⟨fun z => (0, z), by fun_prop⟩
  have hd : ∀ t, (d (Circle.exp (2 * π * t))).1 = τ i (0, (r : ℂ) * unitPoint t) := fun t => by
    show τ i (0, (((1 + 0) / 2 : ℝ) : ℂ) * _) = _
    rw [add_zero]
    rfl
  have hd1 : s.monodromy (closedCurveClass (g.exteriorFrame.comp d)) = 0 := by
    have h := (SpatialFramedLink.hasSublinkParity_iff g ∅ s).1 hs i
    rw [if_neg (Finset.notMem_empty i)] at h
    rw [← h]
    refine congrArg s.monodromy (closedCurveClass_eq_of_homotopic ⟨
      { toFun := fun y => g.exteriorFrame (D (y.1, y.2))
        continuous_toFun := by fun_prop
        map_zero_left := fun _ => rfl
        map_one_left := fun z => congrArg g.exteriorFrame (Subtype.ext ?_) }⟩)
    show τ i (0, (((1 + 1) / 2 : ℝ) : ℂ) * z) = τ i (0, (z : ℂ))
    norm_num
  have hu0 : unitPoint 0 = 1 := by simp [unitPoint]
  have hglue : ∀ (x y : ℝ), 0 < y →
      ψ (toSphereThree (τ i (0, (y : ℂ) * unitPoint x))) = σ i (x, (y : ℂ)) := fun x y hy => by
    rw [← g.gluing i x 0 y hy, hu0, mul_one]
  have hc1 : ∀ t, (c₁ (Circle.exp (2 * π * t))).1 = σ i (t, (r : ℂ)) := fun t => by
    refine (hRv 1 t).trans ?_
    simp [hr_def]
  have hft : ∀ z, PositiveFrames.foot o 3 ((g.exteriorFrame.comp d) z) =
      PositiveFrames.foot o 3 ((e.comp c₁) z) := fun z => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq z
    refine Eq.trans ?_ (hfoot (c₁ _)).symm
    rw [hc1]
    show ψ (toSphereThree (d _).1) = _
    rw [hd, hglue t r hr]
  set A := PositiveFrames.ratioMap (g.exteriorFrame.comp d) (e.comp c₁) hft
  rw [show e.comp c₁ = PositiveFrames.combineMap A (g.exteriorFrame.comp d) from
    ContinuousMap.ext fun z => (PositiveFrames.combine_ratio _ _ (hft z)).symm,
    s.monodromy_combine, hd1, add_zero]
  let a : C(Circle, R3) :=
    ⟨fun z => rowVector (A z).1 0, (SpinBall.continuous_rowVector 0).comp (by fun_prop)⟩
  let b : C(Circle, R3) :=
    ⟨fun z => rowVector (A z).1 1, (SpinBall.continuous_rowVector 1).comp (by fun_prop)⟩
  have hab : ∀ z, LinearIndependent ℝ ![a z, b z] := fun z =>
    SpinBall.linearIndependent_rowVector (A z).2.ne'
  rw [SpatialFramedLink.matrixParity_eq_spacePairMap A a b hab (fun _ => rfl) fun _ => rfl]
  have hrne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hnot : ∀ z : ℂ, z ≠ 0 → τ i (0, z) ∉ F.toLink.image := fun z hz =>
    g.tubes.apply_notMem_image 0 hz
  have hτd := fun w => ((g.tubes.smooth i).differentiable (by simp) w).hasFDerivAt
  refine parity_smallCircle g.tubes i hr a b hab (fun t => ?_) fun t => ?_
  · have hk := g.differential_eq_of_curves i (γ := fun x => τ i (0, (r : ℂ) * unitPoint x))
      (k := fun x : ℝ => (x, (r : ℂ))) (t := t)
      (hnot _ (mul_ne_zero hrne (Circle.coe_ne_zero _)))
      ((hτd _).comp_hasDerivAt t ((hasDerivAt_const t (0 : ℝ)).prodMk
        ((hasDerivAt_unitPoint t).const_mul (r : ℂ))))
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t _))
      (Eventually.of_forall fun x => hglue x r hr)
    refine g.rowVector_ratio_exteriorFrame _ _ (hft _) ((hrow 1 t 0).trans ?_)
    rw [rowVector_lastSignMatrix_zero, splitEquiv_single_zero]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show σ i (t, _) = ψ (toSphereThree (d _).1)
      rw [hd, hglue t r hr]
      simp [hr_def]
    · show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (t, _) _ =
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (d _).1 _
      rw [hd, show (((1 : unitInterval) : ℝ) / 2 : ℝ) = r from rfl]
      exact hk.symm
  · have hk := g.differential_eq_of_curves i (γ := fun y : ℝ => τ i (0, (y : ℂ) * unitPoint t))
      (k := fun y : ℝ => (t, (y : ℂ))) (t := r)
      (hnot _ (mul_ne_zero hrne (Circle.coe_ne_zero _)))
      ((hτd _).comp_hasDerivAt r ((hasDerivAt_const r (0 : ℝ)).prodMk
        (by simpa using (hasDerivAt_id r).ofReal_comp.mul_const (unitPoint t))))
      ((hasDerivAt_const r t).prodMk (hasDerivAt_id r).ofReal_comp)
      ((eventually_gt_nhds hr).mono fun y hy => hglue t y hy)
    refine g.rowVector_ratio_exteriorFrame _ _ (hft _) ((hrow 1 t 1).trans ?_)
    rw [rowVector_lastSignMatrix_one, splitEquiv_single_one]
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show σ i (t, _) = ψ (toSphereThree (d _).1)
      rw [hd, hglue t r hr]
      simp [hr_def]
    · show differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) (t, _) _ =
        differential (𝓡 3) (𝓡 3) (ψ ∘ toSphereThree) (d _).1 _
      rw [hd, show (((1 : unitInterval) : ℝ) / 2 : ℝ) = r from rfl]
      simpa using hk.symm

/-- A diffeomorphism isotopic to the identity does not change the parity of a sublink. -/
private theorem hasSublinkParity_comp (g : F.toLink.IsSurgeryGluing o τ ψ σ)
    (s : ManifoldSpinStructure o 3) {C : Finset (Fin F.numComponents)}
    (hs : F.HasSublinkParity C s ψ) {D : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M}
    (hD : IsIsotopicToIdIn (𝓡 3) univ D)
    (g' : F.toLink.IsSurgeryGluing o τ (D ∘ ψ) fun i => D ∘ σ i) :
    F.HasSublinkParity C s (D ∘ ψ) := by
  refine (SpatialFramedLink.hasSublinkParity_iff g' C s).2 fun j => ?_
  rw [← (SpatialFramedLink.hasSublinkParity_iff g C s).1 hs j]
  refine s.monodromy_eq_of_isotopic hD _ _ fun z k => ?_
  exact tangentMap_comp_at (f := ψ ∘ toSphereThree) ⟨(g.tubes.discCircle j z).1, _⟩
    (D.contMDiff.mdifferentiableAt (by simp))
    ((g.isLocalDiffeomorphAt_exterior (g.tubes.discCircle j z).2).contMDiffAt.mdifferentiableAt
      (by simp))

/-- **Dual tubes of an even presentation**: a connected spin three-manifold is surgery on a link
whose new tubes miss a given finite set and have frames of monodromy one along their cores. -/
theorem exists_evenGluing {L : ClosedOrientedManifold 3} [ConnectedSpace L.carrier]
    (s : ManifoldSpinStructure L.orientation 3) {P : Set L.carrier} (hP : P.Finite) :
    ∃ (E : SpatialFramedLink) (τ : Fin E.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3))
      (ψ : SphereThree → L.carrier) (σ : Fin E.numComponents → ℝ × ℂ → L.carrier) (δ : ℝ),
      0 < δ ∧ E.toLink.IsSurgeryGluing L.orientation τ ψ σ ∧
      (∀ i t z, ‖z‖ ≤ δ → σ i (t, z) ∉ P) ∧
      ∀ i, ∃ (η : ℝ) (γ : C(Circle, PositiveFrames L.orientation 3)), (η = 1 ∨ η = -1) ∧
        (∀ t : ℝ, (γ (Circle.exp (2 * π * t))).1 0 =
            tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) ⟨(t, 0), ((1 : ℝ), (0 : ℂ))⟩ ∧
          (γ (Circle.exp (2 * π * t))).1 1 =
            tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ ∧
          (γ (Circle.exp (2 * π * t))).1 2 =
            tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (σ i) ⟨(t, 0), ((0 : ℝ), η • Complex.I)⟩) ∧
        s.monodromy (closedCurveClass γ) = 1 := by
  obtain ⟨E, -, τ, ψ, σ, -, g, hs⟩ := L.exists_even_presentsSpin s
  have : Countable P := hP.countable.to_subtype
  obtain ⟨h, hh, hdis⟩ := exists_isIsotopicToIdIn_disjoint_curves
    (k := fun (p : P) (_ : ℝ) => (p : L.carrier)) (m := ∞) (fun _ => contMDiff_const) hP.isClosed
    (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, 0, rfl⟩) (γ := fun i t => σ i (t, 0))
    (S := fun _ => Icc 0 1) (fun _ => isCompact_Icc) (fun _ => convex_Icc 0 1)
    (fun i => ((g.isSurgeryExchange.target_tubes.isLocalDiffeomorph i).contMDiff.comp
      (contMDiff_id.prodMk_space contMDiff_const)).contMDiffOn)
    (B := ∅) isCompact_empty (empty_disjoint _) isOpen_univ fun _ => subset_univ _
  obtain ⟨D, rfl⟩ := hh.exists_diffeomorph
  have g' := g.comp_orientationPreserving D (hh.isOrientationPreserving L.orientation)
  have hcore : tubeCores (fun i => D ∘ σ i) ⊆ Pᶜ := by
    intro y hy hyP
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hy
    obtain ⟨u, hu, e⟩ := Periodic.exists_mem_Ico₀
      (f := fun t => σ i (t, 0)) (fun t => g.solid_periodic i t 0) one_pos t
    exact disjoint_left.1 hdis
      ⟨σ i (t, 0), .inr (mem_iUnion.2 ⟨i, u, Ico_subset_Icc_self hu, e.symm⟩), rfl⟩ hyP
  choose δ hδ0 hδ using fun i => exists_radius_notMem (f := D ∘ σ i)
    (D.continuous.comp (g.continuous_solid i))
    (fun t z => congrArg D (g.solid_periodic i t z)) hP.isClosed
    fun t => hcore (mem_iUnion.2 ⟨i, t, rfl⟩)
  have hall : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ i, d < δ i := eventually_all.2 fun i =>
    (eventually_lt_nhds (hδ0 i)).filter_mono nhdsWithin_le_nhds
  obtain ⟨d, hle, hd⟩ := (hall.and self_mem_nhdsWithin).exists
  exact ⟨E, τ, D ∘ ψ, fun i => D ∘ σ i, d, hd, g',
    fun i t z hz => hδ i t z (hz.trans_lt (hle i)),
    fun i => monodromy_coreFrame g' s (hasSublinkParity_comp g s hs hh g') i⟩

end HandleCalculus.Wall

end
