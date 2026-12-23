/-
The compact group of the isometries of the circle.
-/
import Canon.Geometry.Manifold.ChernSimons.Connection
import Canon.Lemmas.Manifold.FlatTorusDiffeo

/-!
# The isometries of the circle

The circle `ℝ / ℤ` extended by the sign `±1` is a compact Lie group with two components whose
Lie algebra is a line, on which the sign acts by multiplication.

* `Gauge.HalfTwistTorus.CircleFlip`: the group.
* `Gauge.HalfTwistTorus.lie_eq_zero`, `Gauge.HalfTwistTorus.adjoint_eq`: its bracket and its
  adjoint action.
* `Gauge.HalfTwistTorus.contMDiff_add_torus`, `Gauge.HalfTwistTorus.contMDiff_zsmul_torus`: the
  operations of the flat torus are smooth.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Gauge.HalfTwistTorus

open Manifold (FlatTorus)

/-- The trivial model space. -/
abbrev E₀ : Type := EuclideanSpace ℝ (Fin 0)

/-- The line. -/
abbrev R1 : Type := EuclideanSpace ℝ (Fin 1)

/-- The circle. -/
abbrev T1 : Type := FlatTorus 1

/-- The isometries of the circle, as the pairs of a rotation and a sign. -/
def CircleFlip : Type := T1 × ℤˣ

/-- The rotation part of an isometry. -/
def CircleFlip.turn (g : CircleFlip) : T1 := (g : T1 × ℤˣ).1

/-- The sign of an isometry. -/
def CircleFlip.sign (g : CircleFlip) : ℤˣ := (g : T1 × ℤˣ).2

/-- The isometry with given rotation part and sign. -/
def CircleFlip.mk (z : T1) (e : ℤˣ) : CircleFlip := (z, e)

theorem CircleFlip.ext {g h : CircleFlip} (hz : g.turn = h.turn) (he : g.sign = h.sign) : g = h :=
  Prod.ext hz he

theorem sign_zsmul_zsmul (e : ℤˣ) (z : T1) : (e : ℤ) • (e : ℤ) • z = z := by
  rw [smul_smul, ← Units.val_mul, Int.units_mul_self, Units.val_one, one_smul]

instance : Group CircleFlip where
  mul a b := CircleFlip.mk (a.turn + (a.sign : ℤ) • b.turn) (a.sign * b.sign)
  one := CircleFlip.mk 0 1
  inv a := CircleFlip.mk (-((a.sign : ℤ) • a.turn)) a.sign
  mul_assoc a b c := by
    refine CircleFlip.ext ?_ (mul_assoc a.sign b.sign c.sign)
    show a.turn + (a.sign : ℤ) • b.turn + ((a.sign * b.sign : ℤˣ) : ℤ) • c.turn =
      a.turn + (a.sign : ℤ) • (b.turn + (b.sign : ℤ) • c.turn)
    rw [Units.val_mul, smul_add, smul_smul, add_assoc]
  one_mul a := CircleFlip.ext
    (show (0 : T1) + ((1 : ℤˣ) : ℤ) • a.turn = a.turn by rw [Units.val_one, one_smul, zero_add])
    (one_mul a.sign)
  mul_one a := CircleFlip.ext
    (show a.turn + (a.sign : ℤ) • (0 : T1) = a.turn by rw [smul_zero, add_zero]) (mul_one a.sign)
  inv_mul_cancel a := CircleFlip.ext
    (show -((a.sign : ℤ) • a.turn) + (a.sign : ℤ) • a.turn = (0 : T1) from neg_add_cancel _)
    (Int.units_mul_self a.sign)

theorem turn_mul (a b : CircleFlip) : (a * b).turn = a.turn + (a.sign : ℤ) • b.turn := rfl

theorem sign_mul (a b : CircleFlip) : (a * b).sign = a.sign * b.sign := rfl

theorem turn_inv (a : CircleFlip) : a⁻¹.turn = -((a.sign : ℤ) • a.turn) := rfl

theorem sign_inv (a : CircleFlip) : a⁻¹.sign = a.sign := rfl

theorem sign_one : (1 : CircleFlip).sign = 1 := rfl

instance : TopologicalSpace CircleFlip := inferInstanceAs (TopologicalSpace (T1 × ℤˣ))

instance : T2Space CircleFlip := inferInstanceAs (T2Space (T1 × ℤˣ))

instance : CompactSpace CircleFlip := inferInstanceAs (CompactSpace (T1 × ℤˣ))

/-- The model space of a point. -/
abbrev uniqueModel : Unique E₀ := uniqueOfSubsingleton 0

/-- The model of the group. -/
abbrev groupModel : ModelWithCorners ℝ (R1 × E₀) (ModelProd R1 E₀) := (𝓡 1).prod 𝓘(ℝ, E₀)

instance : ChartedSpace (ModelProd R1 E₀) CircleFlip :=
  letI : Unique E₀ := uniqueModel
  letI : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  inferInstanceAs (ChartedSpace (ModelProd R1 E₀) (T1 × ℤˣ))

instance : IsManifold groupModel ∞ CircleFlip :=
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  haveI : IsManifold 𝓘(ℝ, E₀) ∞ ℤˣ := IsManifold.of_discreteTopology _
  inferInstanceAs (IsManifold groupModel ∞ (T1 × ℤˣ))

/-! ### Smoothness of the operations -/

/-- The addition of the flat torus is smooth. -/
theorem contMDiff_add_torus (d : ℕ) :
    ContMDiff ((𝓡 d).prod (𝓡 d)) (𝓡 d) ∞ (fun q : FlatTorus d × FlatTorus d => q.1 + q.2) := by
  rintro ⟨a, b⟩
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective a
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective b
  have hj : IsLocalDiffeomorphAt ((𝓡 d).prod (𝓡 d)) ((𝓡 d).prod (𝓡 d)) ∞
      (Prod.map (FlatTorus.proj (d := d)) (FlatTorus.proj (d := d))) (x, y) :=
    IsLocalDiffeomorphAt.prodMap (FlatTorus.isLocalDiffeomorph_proj ∞ x)
      (FlatTorus.isLocalDiffeomorph_proj ∞ y)
  refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt
    (j := Prod.map (FlatTorus.proj (d := d)) (FlatTorus.proj (d := d))) (w := (x, y)) hj ?_
  rw [show (fun q : FlatTorus d × FlatTorus d => q.1 + q.2) ∘
      Prod.map (FlatTorus.proj (d := d)) (FlatTorus.proj (d := d)) =
        FlatTorus.proj ∘ fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) =>
          p.1 + p.2 from funext fun p => (FlatTorus.proj_add _ _).symm]
  exact (FlatTorus.contMDiff_proj ∞).contMDiffAt.comp _
    (contMDiff_fst.add contMDiff_snd).contMDiffAt

theorem zsmul_proj {d : ℕ} (n : ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    n • FlatTorus.proj x = FlatTorus.proj ((n : ℝ) • x) := by
  refine (funext fun i => ?_ : n • FlatTorus.proj x = FlatTorus.proj ((n : ℝ) • x))
  show n • (x i : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_zsmul]
  exact congrArg _ (by simp)

/-- The multiples in the flat torus are smooth. -/
theorem contMDiff_zsmul_torus (d : ℕ) (n : ℤ) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ (fun q : FlatTorus d => n • q) := by
  intro q
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective q
  refine Manifold.contMDiffAt_of_comp_isLocalDiffeomorphAt (j := FlatTorus.proj (d := d)) (w := x)
    (FlatTorus.isLocalDiffeomorph_proj ∞ x) ?_
  rw [show (fun q : FlatTorus d => n • q) ∘ FlatTorus.proj (d := d) =
    FlatTorus.proj ∘ fun y => (n : ℝ) • y from funext (zsmul_proj n)]
  exact (FlatTorus.contMDiff_proj ∞).contMDiffAt.comp _
    (contDiff_id.const_smul (n : ℝ)).contMDiff.contMDiffAt

/-- The negation of the flat torus is smooth. -/
theorem contMDiff_neg_torus (d : ℕ) :
    ContMDiff (𝓡 d) (𝓡 d) ∞ (fun q : FlatTorus d => -q) :=
  (contMDiff_zsmul_torus d (-1)).congr fun q => (neg_one_zsmul q).symm

theorem continuous_sign : Continuous CircleFlip.sign := continuous_snd (X := T1) (Y := ℤˣ)

/-- Near a point the sign is constant. -/
theorem eventually_sign_eq (g : CircleFlip) : ∀ᶠ h in 𝓝 g, h.sign = g.sign :=
  continuous_sign.continuousAt.preimage_mem_nhds ((isOpen_discrete {g.sign}).mem_nhds rfl)

theorem contMDiff_turn : ContMDiff groupModel (𝓡 1) ∞ CircleFlip.turn := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  exact contMDiff_fst

theorem hasMFDerivAt_turn (g : CircleFlip) :
    HasMFDerivAt groupModel (𝓡 1) CircleFlip.turn g (ContinuousLinearMap.fst ℝ R1 E₀) := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  exact hasMFDerivAt_fst (M := T1) (M' := ℤˣ) g

/-- A map into the group whose sign is constant is as smooth as its rotation part. -/
theorem contMDiffWithinAt_mk {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {K : Type}
    [TopologicalSpace K] {J : ModelWithCorners ℝ F K} {N : Type} [TopologicalSpace N]
    [ChartedSpace K N] {f : N → T1} {s : Set N} {x : N}
    (hf : ContMDiffWithinAt J (𝓡 1) ∞ f s x) (e : ℤˣ) :
    ContMDiffWithinAt J groupModel ∞ (fun y => CircleFlip.mk (f y) e) s x := by
  let : Unique E₀ := uniqueModel
  let : ChartedSpace E₀ ℤˣ := ChartedSpace.ofDiscreteTopology
  exact hf.prodMk contMDiffWithinAt_const

instance : LieGroup groupModel ∞ CircleFlip where
  contMDiff_mul := by
    intro p
    have hev : ∀ᶠ r in 𝓝 p, r.1 * r.2 = CircleFlip.mk (r.1.turn + (p.1.sign : ℤ) • r.2.turn)
        (p.1.sign * p.2.sign) := by
      filter_upwards [continuousAt_fst.eventually (eventually_sign_eq p.1),
        continuousAt_snd.eventually (eventually_sign_eq p.2)] with r h1 h2
      exact CircleFlip.ext (by rw [turn_mul, h1]; rfl) (by rw [sign_mul, h1, h2]; rfl)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact contMDiffWithinAt_mk ((contMDiff_add_torus 1).contMDiffAt.comp p
      ((contMDiff_turn.comp contMDiff_fst).contMDiffAt.prodMk
        ((contMDiff_zsmul_torus 1 _).comp (contMDiff_turn.comp contMDiff_snd)).contMDiffAt)) _
  contMDiff_inv := by
    intro p
    have hev : ∀ᶠ r in 𝓝 p, r⁻¹ = CircleFlip.mk (-((p.sign : ℤ) • r.turn)) p.sign := by
      filter_upwards [eventually_sign_eq p] with r h
      exact CircleFlip.ext (by rw [turn_inv, h]; rfl) (by rw [sign_inv, h]; rfl)
    refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
    exact contMDiffWithinAt_mk
      ((contMDiff_neg_torus 1).comp ((contMDiff_zsmul_torus 1 _).comp contMDiff_turn) p) _

/-! ### The Lie algebra -/

/-- The sign, as a real number. -/
def signOf (e : ℤˣ) : ℝ := ((e : ℤ) : ℝ)

theorem signOf_mul (a b : ℤˣ) : signOf (a * b) = signOf a * signOf b := by simp [signOf]

/-- The Lie algebra of the group. -/
abbrev lieAlgebra : Type := GroupLieAlgebra groupModel CircleFlip

/-- The unit vector of the Lie algebra. -/
def basisVector : lieAlgebra := (EuclideanSpace.single (0 : Fin 1) (1 : ℝ), (0 : E₀))

theorem eq_smul_basisVector (X : lieAlgebra) : X = ((@id (R1 × E₀) X).1 0) • basisVector := by
  refine Prod.ext ?_ (Subsingleton.elim (α := E₀) _ _)
  show (@id (R1 × E₀) X).1 = ((@id (R1 × E₀) X).1 0) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  ext i
  rw [Subsingleton.elim i 0]
  simp

/-- The Lie algebra is abelian. -/
theorem lie_eq_zero (X Y : lieAlgebra) : ⁅X, Y⁆ = 0 := by
  obtain ⟨c, rfl⟩ : ∃ c : ℝ, X = c • basisVector := ⟨_, eq_smul_basisVector X⟩
  obtain ⟨d, rfl⟩ : ∃ d : ℝ, Y = d • basisVector := ⟨_, eq_smul_basisVector Y⟩
  exact (smul_lie c basisVector (d • basisVector)).trans
    (by rw [lie_smul, lie_self, smul_zero, smul_zero])

theorem mfderiv_zsmul_add (n : ℤ) (c a : T1) :
    mfderiv (𝓡 1) (𝓡 1) (fun q : T1 => c + n • q) a = (n : ℝ) • ContinuousLinearMap.id ℝ R1 := by
  obtain ⟨x, rfl⟩ := FlatTorus.proj_surjective a
  obtain ⟨y, rfl⟩ := FlatTorus.proj_surjective c
  refine FlatTorus.mfderiv_eq_of_forall_proj (G := fun z => y + (n : ℝ) • z) (fun z => ?_) ?_
    (((contMDiff_add_torus 1).comp (contMDiff_const.prodMk (contMDiff_zsmul_torus 1 n)))
      |>.mdifferentiable (by simp) _)
  · rw [FlatTorus.proj_add, zsmul_proj]
  · exact ((hasFDerivAt_id x).const_smul (n : ℝ)).const_add y

/-- The adjoint action multiplies by the sign. -/
theorem adjoint_eq (g : CircleFlip) (ξ : lieAlgebra) :
    @id (R1 × E₀) (LieGroup.adjoint groupModel CircleFlip g ξ) =
      signOf g.sign • @id (R1 × E₀) ξ := by
  refine Prod.ext ?_ (Subsingleton.elim (α := E₀) _ _)
  have hm : MDifferentiableAt groupModel groupModel (fun a : CircleFlip => g * a * g⁻¹) 1 :=
    ((contMDiff_mul_right (n := ∞)).comp contMDiff_mul_left).mdifferentiable (by simp) 1
  have h1 := (hasMFDerivAt_turn (g * 1 * g⁻¹)).comp (1 : CircleFlip) hm.hasMFDerivAt
  have hz : MDifferentiableAt (𝓡 1) (𝓡 1) (fun q : T1 => (0 : T1) + (g.sign : ℤ) • q)
      (1 : CircleFlip).turn :=
    ((contMDiff_add_torus 1).comp (contMDiff_const.prodMk (contMDiff_zsmul_torus 1 _))
      ).mdifferentiable (by simp) _
  have h2 := hz.hasMFDerivAt.comp (1 : CircleFlip) (hasMFDerivAt_turn 1)
  have hev : (CircleFlip.turn ∘ fun a : CircleFlip => g * a * g⁻¹) =ᶠ[𝓝 (1 : CircleFlip)]
      ((fun q : T1 => (0 : T1) + (g.sign : ℤ) • q) ∘ CircleFlip.turn) := by
    filter_upwards [eventually_sign_eq (1 : CircleFlip)] with a ha
    show (g * a * g⁻¹).turn = (0 : T1) + (g.sign : ℤ) • a.turn
    rw [turn_mul, turn_mul, sign_mul, turn_inv, ha, sign_one, mul_one, smul_neg,
      sign_zsmul_zsmul]
    abel
  have h3 := congrArg (fun L : R1 × E₀ →L[ℝ] R1 => L (@id (R1 × E₀) ξ))
    (h1.mfderiv.symm.trans ((h2.congr_of_eventuallyEq hev).mfderiv))
  refine h3.trans ?_
  show (mfderiv (𝓡 1) (𝓡 1) (fun q : T1 => (0 : T1) + (g.sign : ℤ) • q) (1 : CircleFlip).turn :
      R1 →L[ℝ] R1) (@id (R1 × E₀) ξ).1 = signOf g.sign • (@id (R1 × E₀) ξ).1
  rw [mfderiv_zsmul_add]
  rfl

end Gauge.HalfTwistTorus

end
