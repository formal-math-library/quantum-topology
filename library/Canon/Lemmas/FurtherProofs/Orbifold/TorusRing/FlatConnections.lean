/-
Flat connections over the product of an odd torus and the circle.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Holed.TwoClasses
import Canon.Lemmas.FurtherProofs.Orbifold.TorusRing.Basic

/-!
# Flat connections over the product of an odd torus and the circle

Let a bundle over the three-torus be odd over two of its directions.  Then for each flat connection
there is one parallel homomorphism from the connection zero over Euclidean space, up to the sign,
which the periods of these directions do not change.  The third period may change its sign.  The
flat connections have no parallel sections with imaginary values over the part where the third
coordinate is small.

## Main results

* `FurtherProofs.Orbifold.TorusRing.exists_isFixedAlong`: the homomorphism.
* `FurtherProofs.Orbifold.TorusRing.eq_zero_of_covForm`: parallel sections.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Manifold Filter
open Manifold (FlatTorus)
open Manifold.FlatTorus (proj isLocalHomeomorph_proj)

noncomputable section

namespace FurtherProofs.Orbifold.TorusRing

open InstantonKnot

/-- The automorphisms are involutions. -/
theorem holonomy_holonomy (y : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) :
    holonomy y (holonomy y p) = p := by
  rw [holonomy, signTurn_signTurn, Int.units_mul_self, Int.units_mul_self, signTurn_one]
  rfl

/-- Sections which the automorphisms carry to constants are parallel. -/
private theorem isParallelAlong_holonomy (c : ℍ[ℝ]) :
    isHolonomy_holonomy.bundle.IsParallelAlong (proj (d := 3)) fun y => holonomy y c := fun x => by
  have ho := isLocalHomeomorph_proj (d := 3)
  set l := ho.localInverseAt x
  have h1 : ∀ᶠ y in 𝓝 x, l (proj y) = y := by
    filter_upwards [l.open_target.mem_nhds ho.self_mem_localInverseAt_target] with y hy
    rw [← ho.localInverseAt_symm]
    exact l.right_inv hy
  refine ⟨fun q => holonomy (l q) c, ?_, h1.mono fun y hy => congrArg (holonomy · c) hy.symm⟩
  rw [← Manifold.FlatTorus.isOpenQuotientMap_proj.map_nhds_eq, eventually_map]
  filter_upwards [h1.eventually_nhds] with y hy
  have h2 : (fun z => holonomy z (holonomy (l (proj z)) c)) =ᶠ[𝓝 y] fun _ => c :=
    hy.mono fun z hz => (congrArg (fun w => holonomy z (holonomy w c)) hz).trans
      (holonomy_holonomy z c)
  have h3 : isHolonomy_holonomy.bundle.IsSmoothAt (fun q => holonomy (l q) c) (proj y) :=
    isHolonomy_holonomy.isSmoothAt_iff.2 (contDiffAt_const.congr_of_eventuallyEq h2)
  refine ⟨h3, PiLp.ext fun i => (holonomy y).injective ?_⟩
  refine (isHolonomy_holonomy.apply_deriv h3 i).trans ?_
  rw [h2.fderiv_eq]
  simp

/-- **The twisted parallel sections**: each of the last two periods changes the sign of one of two
orthogonal sections. -/
private theorem isTwistedAlong : isHolonomy_holonomy.bundle.IsTwistedAlong (proj (d := 3))
    (· + EuclideanSpace.single 1 1) (· + EuclideanSpace.single 2 1)
      (fun y => holonomy y (ofPair Complex.I 0)) fun y => holonomy y (ofPair 0 1) := by
  have h1 (i : Fin 3) (y : EuclideanSpace ℝ (Fin 3)) (p : ℍ[ℝ]) :
      holonomy (y + EuclideanSpace.single i 1) p = holonomy y (signTurn
        (Int.negOnePow (if 1 = i then 1 else 0)) (Int.negOnePow (if 2 = i then 1 else 0)) p) := by
    rw [holonomy_add_single, holonomy, signTurn_signTurn, signTurn_signTurn, mul_comm,
      mul_comm (Int.negOnePow (if 2 = i then 1 else 0))]
  have h2 (y : EuclideanSpace ℝ (Fin 3)) : holonomy y (-1) = -1 := by
    rw [holonomy, signTurn_apply]
    ext <;> simp
  exact {
    isParallelAlong_left := isParallelAlong_holonomy _
    isParallelAlong_right := isParallelAlong_holonomy _
    left_mul_left y := by
      rw [← isHolonomy_holonomy.map_mul, ← h2 y]
      congr 1
      ext <;> simp
    right_mul_right y := by
      rw [← isHolonomy_holonomy.map_mul, ← h2 y]
      congr 1
      ext <;> simp
    right_mul_left y := by
      rw [← isHolonomy_holonomy.map_mul, ← isHolonomy_holonomy.map_mul, ← map_neg]
      congr 1
      ext <;> simp
    left_apply y := by
      rw [h1]
      congr 1
      ext <;> simp [signTurn_apply]
    right_apply y := by
      rw [h1, ← map_neg]
      congr 1
      ext <;> simp [signTurn_apply]
    left_apply' y := by
      rw [h1, ← map_neg]
      congr 1
      ext <;> simp [signTurn_apply]
    right_apply' y := by
      rw [h1]
      congr 1
      ext <;> simp [signTurn_apply] }

/-- **The connection zero** has twisted parallel sections over the space. -/
theorem isTwistedCover : QuaternionBundle.IsTwistedCover
    isHolonomy_holonomy.bundle.isConnection_zero (proj (d := 3))
      (· + EuclideanSpace.single 1 1) (· + EuclideanSpace.single 2 1) where
  isLocalHomeomorph := isLocalHomeomorph_proj
  continuous_left := by fun_prop
  continuous_right := by fun_prop
  map_left x := Manifold.FlatTorus.proj_add_single_one x 1
  map_right x := Manifold.FlatTorus.proj_add_single_one x 2
  comm x := add_right_comm _ _ _
  exists_isTwistedAlong := by
    have h0 := isHolonomy_holonomy.bundle.isConnection_zero
    have key {u : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ]}
        (hu : isHolonomy_holonomy.bundle.IsParallelAlong (proj (d := 3)) u) :
        (isHolonomy_holonomy.bundle.recentre h0.1).IsParallelAlong (proj (d := 3)) u := fun x => by
      obtain ⟨s, hs, hus⟩ := hu x
      refine ⟨s, hs.mono fun y hy => ⟨hy.1, ?_⟩, hus⟩
      rw [QuaternionBundle.gradient_recentre, QuaternionBundle.covForm_zero]
      exact hy.2
    exact ⟨_, _, { isTwistedAlong with
      isParallelAlong_left := key isTwistedAlong.isParallelAlong_left
      isParallelAlong_right := key isTwistedAlong.isParallelAlong_right }⟩

variable {A : FlatTorus 3 → PiLp 2 fun _ : Fin 3 => ℍ[ℝ]}
  (hA : isHolonomy_holonomy.bundle.IsConnection A)
  (hA0 : ∀ i j x, isHolonomy_holonomy.bundle.curvature A i j x = 0)
include hA hA0

/-- **Flat connections**: a parallel homomorphism from the connection zero, which does not change
under the last two periods.  The first one may change its sign. -/
theorem exists_isFixedAlong : ∃ u, QuaternionBundle.IsFixedAlong hA
    isHolonomy_holonomy.bundle.isConnection_zero (proj (d := 3)) (· + EuclideanSpace.single 1 1)
      (· + EuclideanSpace.single 2 1) u ∧ ((∀ y, u (y + EuclideanSpace.single 0 1) = u y) ∨
        ∀ y, u (y + EuclideanSpace.single 0 1) = -u y) := by
  have h0 := QuaternionBundle.curvature_zero_of_form_eq_zero
    (F := isHolonomy_holonomy.bundle) fun _ _ _ => rfl
  obtain ⟨u, hu⟩ := isTwistedCover.exists_isFixedAlong (hA := hA) h0 hA0
  exact ⟨u, hu, isTwistedCover.apply_eq_or h0 hA0 h0 (σ := (· + EuclideanSpace.single 0 1))
    (by fun_prop) (fun x => Manifold.FlatTorus.proj_add_single_one x 0)
      (fun x => add_right_comm _ _ _) (fun x => add_right_comm _ _ _) hu⟩

/-- **Flat connections are irreducible** over the part where the first coordinate is small. -/
theorem eq_zero_of_covForm {f : FlatTorus 3 → ℍ[ℝ]}
    (hf : ∀ y : EuclideanSpace ℝ (Fin 3), y 0 ∈ Ioo (-4⁻¹ : ℝ) 4⁻¹ →
      isHolonomy_holonomy.bundle.IsSmoothAt f (proj y) ∧ (f (proj y)).re = 0 ∧
        isHolonomy_holonomy.bundle.covForm A f (proj y) = 0)
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y 0 ∈ Ioo (-4⁻¹ : ℝ) 4⁻¹) : f (proj y) = 0 := by
  let X := {y : EuclideanSpace ℝ (Fin 3) | y 0 ∈ Ioo (-4⁻¹ : ℝ) 4⁻¹}
  have hX : IsOpen X := isOpen_Ioo.preimage (by fun_prop)
  have hXc : Convex ℝ X := (convex_Ioo _ _).linear_preimage
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).toLinearMap
  have : ContractibleSpace X := hXc.contractibleSpace ⟨y, hy⟩
  have : LocallyPathConnectedSpace X := hX.locallyPathConnectedSpace
  have h0 := isHolonomy_holonomy.bundle.isConnection_zero
  have hf0 := QuaternionBundle.curvature_zero_of_form_eq_zero
    (F := isHolonomy_holonomy.bundle) fun _ _ _ => rfl
  let g : X → FlatTorus 3 := fun y => proj y.1
  let ρ (i : Fin 3) (hi : 0 ≠ i) (y : X) : X := ⟨y.1 + EuclideanSpace.single i 1, by
    have h : (y.1 + EuclideanSpace.single i (1 : ℝ)).ofLp 0 = y.1 0 := by simp [hi]
    exact (congrArg (· ∈ Ioo (-4⁻¹ : ℝ) 4⁻¹) h).mpr y.2⟩
  have hc : QuaternionBundle.IsTwistedCover h0 g (ρ 1 (by decide)) (ρ 2 (by decide)) :=
    { isLocalHomeomorph :=
        isLocalHomeomorph_proj.comp hX.isOpenEmbedding_subtypeVal.isLocalHomeomorph
      continuous_left := by fun_prop
      continuous_right := by fun_prop
      map_left := fun y => isTwistedCover.map_left y.1
      map_right := fun y => isTwistedCover.map_right y.1
      comm := fun y => Subtype.ext (isTwistedCover.comm y.1)
      exists_isTwistedAlong := by
        obtain ⟨p, q, h⟩ := isTwistedCover.exists_isTwistedAlong
        exact ⟨_, _, h.comp continuous_subtype_val (fun _ => rfl) (fun _ => rfl) fun _ => rfl⟩ }
  have h1 {s : FlatTorus 3 → ℍ[ℝ]} (hs : ∀ y : X,
      (isHolonomy_holonomy.bundle.between hA hA).IsParallelAt s (g y)) {y : X}
      (hs1 : ‖s (g y)‖ = 1) : QuaternionBundle.IsFixedAlong hA hA g (ρ 1 (by decide))
        (ρ 2 (by decide)) fun y => s (g y) := by
    have h2 : (isHolonomy_holonomy.bundle.between hA hA).IsParallelAlong g fun y => s (g y) :=
      fun y => ⟨s, by
        filter_upwards [hc.isLocalHomeomorph.isOpenMap.image_mem_nhds (univ_mem (f := 𝓝 y))]
        rintro _ ⟨z, -, rfl⟩
        exact hs z, .of_forall fun _ => rfl⟩
    exact ⟨h2, fun z => (h2.norm_eq hc.isLocalHomeomorph z y).trans hs1,
      fun z => congrArg s (hc.map_left z), fun z => congrArg s (hc.map_right z)⟩
  by_contra hy0
  have h2 := h1 (s := fun x => ‖f (proj y)‖⁻¹ • f x) (y := ⟨y, hy⟩) (fun z => by
    refine MetricBundle.IsParallelAt.const_smul
      (F := isHolonomy_holonomy.bundle.between hA hA) ⟨(hf z.1 z.2).1, ?_⟩ _
    rw [QuaternionBundle.gradient_between_self]
    exact (hf z.1 z.2).2.2) (by simp [g, norm_smul, hy0])
  have h3 := h1 (s := fun _ => 1) (y := ⟨y, hy⟩) (fun z => by
    refine ⟨(QuaternionBundle.isSmooth_one (Q := isHolonomy_holonomy.bundle)).isSmoothAt _, ?_⟩
    rw [QuaternionBundle.gradient_between_self]
    refine PiLp.ext fun i => ?_
    rw [QuaternionBundle.covForm_apply, QuaternionBundle.deriv_one]
    simp [Ring.lie_def]) norm_one
  have h4 : (‖f (proj y)‖⁻¹ • f (proj y)).re = 0 := by simp [(hf y hy).2.1]
  rcases hc.eq_or_eq_neg hf0 hA0 hA0 h2 h3 with h | h
  · have h5 := congrArg QuaternionAlgebra.re (congrFun h ⟨y, hy⟩)
    exact zero_ne_one (h4.symm.trans h5)
  · have h5 := congrArg QuaternionAlgebra.re (congrFun h ⟨y, hy⟩)
    exact zero_ne_one (α := ℝ) (by simpa using h4.symm.trans h5)

end FurtherProofs.Orbifold.TorusRing
