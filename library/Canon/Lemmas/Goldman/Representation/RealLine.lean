import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Canon.Lemmas.Goldman.LieGroup.UnitsCurve
import Canon.Lemmas.Manifold.Orientation.Opens
import Mathlib.Algebra.Group.End
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.GroupTheory.Subgroup.Center

/-!
# The positive representations of `ℤ` in `ℝˣ`

Their logarithm at the generator is a coordinate.  The facts are stated for the topology of
pointwise convergence written out, so that they depend on Mathlib alone.

## Main definitions

* `Goldman.RealLine.ofGen`, `Goldman.RealLine.gen`: representations of `ℤ` by their value.
* `Goldman.RealLine.posParam`: the exponential parametrisation of the positive ones.
-/

open TopologicalSpace
open scoped Manifold ContDiff Topology

noncomputable section

namespace Goldman.RealLine

/-- The representation of `ℤ` with value `a` at the generator. -/
abbrev ofGen {G : Type*} [Group G] (a : G) : Multiplicative ℤ →* G := zpowersHom G a

/-- The generator of `ℤ`. -/
abbrev gen : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem ofGen_gen {G : Type*} [Group G] (a : G) : ofGen a gen = a := by simp [gen]

theorem ofGen_apply_gen {G : Type*} [Group G] (φ : Multiplicative ℤ →* G) : ofGen (φ gen) = φ := by
  refine MonoidHom.ext_mint ?_
  simp [gen]

/-- The topology of pointwise convergence. -/
@[reducible]
def pointwise (π G : Type*) [Group π] [Group G] [TopologicalSpace G] : TopologicalSpace (π →* G) :=
  TopologicalSpace.induced (fun φ : π →* G => (φ : π → G)) inferInstance

/-- The positive unit `exp s`. -/
def expUnit (s : ℝ) : ℝˣ := Units.mk0 (Real.exp s) (Real.exp_ne_zero s)

/-- The logarithm of a real unit. -/
def logUnit (a : ℝˣ) : ℝ := Real.log a

theorem logUnit_expUnit (s : ℝ) : logUnit (expUnit s) = s := Real.log_exp s

theorem contMDiff_expUnit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ expUnit :=
  ContMDiff.of_comp_isOpenEmbedding Units.isOpenEmbedding_val Real.contDiff_exp.contMDiff

theorem contMDiff_logUnit : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ logUnit := fun a =>
  (Real.contDiffAt_log.2 a.ne_zero).contMDiffAt.comp a Units.contMDiff_val.contMDiffAt

theorem expUnit_logUnit {a : ℝˣ} (h : 0 < (a : ℝ)) : expUnit (logUnit a) = a :=
  Units.ext (Real.exp_log h)

theorem expUnit_mul (s : ℝ) (k : ℤ) : expUnit (k * s) = expUnit s ^ k :=
  Units.ext (by
    rw [Units.val_zpow_eq_zpow_val]
    show Real.exp (k * s) = Real.exp s ^ k
    rw [← Real.rpow_intCast, ← Real.exp_mul, mul_comm])

/-- The whole line as an open set. -/
abbrev line₁ : Opens (EuclideanSpace ℝ (Fin 1)) := ⊤

/-- The positive representation with logarithm `x` at the generator. -/
def posParam (x : line₁) : Multiplicative ℤ →* ℝˣ := ofGen (expUnit (x.1 0))

/-- The positive representations. -/
def positiveReps : Set (Multiplicative ℤ →* ℝˣ) := {φ | 0 < ((φ gen : ℝˣ) : ℝ)}

theorem contMDiff_coord :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞ fun x : line₁ => x.1 0 :=
  (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff.contMDiff.comp contMDiff_subtype_val

theorem mfderiv_coord (x : line₁) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x) :
    @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) (fun y : line₁ => y.1 0) x v) =
      @id (EuclideanSpace ℝ (Fin 1)) v 0 := by
  have h := mfderiv_comp_apply (I' := 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))) (I'' := 𝓘(ℝ, ℝ)) x
    (g := fun z : EuclideanSpace ℝ (Fin 1) => z 0) (f := (Subtype.val : line₁ → _))
    (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff (n := ∞)).contMDiff.mdifferentiable
      (by simp) _)
    ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp)) v
  rw [Manifold.mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h
  have h1 : fderiv ℝ (fun z : EuclideanSpace ℝ (Fin 1) => z 0) x.1 =
      EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) :=
    ContinuousLinearMap.fderiv (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1))
  rw [h1] at h
  exact h

theorem range_posParam : Set.range posParam = positiveReps := by
  ext φ
  constructor
  · rintro ⟨x, rfl⟩
    simp [positiveReps, posParam, expUnit, Real.exp_pos]
  · intro h
    refine ⟨⟨EuclideanSpace.single 0 (logUnit (φ gen)), trivial⟩, ?_⟩
    rw [posParam]
    simp [expUnit_logUnit h, ofGen_apply_gen]

theorem isOpen_positiveReps : IsOpen[pointwise (Multiplicative ℤ) ℝˣ] positiveReps :=
  letI := pointwise (Multiplicative ℤ) ℝˣ
  (isOpen_lt continuous_const (Units.continuous_val.comp
    (continuous_apply (A := fun _ : Multiplicative ℤ => ℝˣ) gen))).preimage
    continuous_induced_dom

/-- The parametrisation is an embedding. -/
theorem isEmbedding_posParam :
    @Topology.IsEmbedding _ _ _ (pointwise (Multiplicative ℤ) ℝˣ) posParam := by
  let _ := pointwise (Multiplicative ℤ) ℝˣ
  refine Function.LeftInverse.isEmbedding
    (f := fun φ => (⟨EuclideanSpace.single 0 (logUnit (φ gen)), trivial⟩ : line₁)) ?_ ?_ ?_
  · intro x
    refine Subtype.ext ?_
    ext i
    fin_cases i
    simp [posParam, logUnit_expUnit]
  · exact Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_single 0)|>.comp
      (contMDiff_logUnit.continuous.comp ((continuous_apply gen).comp continuous_induced_dom))) _
  · refine continuous_induced_rng.2 (continuous_pi fun γ => ?_)
    show Continuous fun x => posParam x γ
    simp only [posParam, ofGen, zpowersHom_apply]
    exact (continuous_zpow _).comp (contMDiff_expUnit.continuous.comp contMDiff_coord.continuous)

/-- The values of the parametrisation are smooth. -/
theorem contMDiff_posParam (γ : Multiplicative ℤ) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) ∞ fun x => posParam x γ := by
  simp only [posParam, ofGen, zpowersHom_apply, ← expUnit_mul]
  exact contMDiff_expUnit.comp
    (((contDiff_const.mul contDiff_id).contMDiff).comp contMDiff_coord)

/-- The parametrisation is an immersion. -/
theorem immersion_posParam (x : line₁) (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) x)
    (h : ∀ γ, mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) (fun y => posParam y γ) x v = 0) :
    v = 0 := by
  have h1 := h gen
  rw [show (fun y => posParam y gen) = fun y => expUnit (y.1 0) from
    funext fun y => ofGen_gen _] at h1
  have h2 := mfderiv_comp_apply (I'' := 𝓘(ℝ, ℝ)) x (g := logUnit)
    (f := fun y : line₁ => expUnit (y.1 0))
    (contMDiff_logUnit.mdifferentiable (by simp) _)
    ((contMDiff_expUnit.comp contMDiff_coord).mdifferentiable (by simp) x) v
  have h2 := h2.trans ((congrArg _ h1).trans (map_zero _))
  rw [show (logUnit ∘ fun y : line₁ => expUnit (y.1 0)) = fun y => y.1 0 from
    funext fun y => logUnit_expUnit _] at h2
  have h3 : @id (EuclideanSpace ℝ (Fin 1)) v 0 = 0 :=
    (mfderiv_coord x v).symm.trans (congrArg (@id ℝ) h2)
  exact PiLp.ext fun i => by rw [Subsingleton.elim i 0]; exact h3

/-- Every homomorphism of `ℤ` to `ℝ` is a derivative of the parametrisation, translated to the
identity. -/
theorem exists_mfderiv_posParam (x : line₁) (u : Multiplicative ℤ → ℝ)
    (hu : ∀ a b, u (a * b) = u a + u b) :
    ∃ v : EuclideanSpace ℝ (Fin 1), ∀ γ, u γ = @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1))
      𝓘(ℝ, ℝ) (fun y => posParam y γ * (posParam x γ)⁻¹) x v) := by
  refine ⟨EuclideanSpace.single 0 (u gen), fun γ => ?_⟩
  induction γ using Multiplicative.rec with | ofAdd k => ?_
  let U : ℤ →+ ℝ := AddMonoidHom.mk' (fun n => u (Multiplicative.ofAdd n)) fun a b => hu _ _
  have hk : u (Multiplicative.ofAdd k) = (k : ℝ) * u gen := by
    refine Eq.trans ?_ (zsmul_eq_mul (u gen) k)
    show U k = k • U 1
    rw [← map_zsmul, smul_eq_mul, mul_one]
  let g : ℝ → ℝˣ := fun s => expUnit ((k : ℝ) * s) * (expUnit ((k : ℝ) * x.1 0))⁻¹
  have hf : (fun y => posParam y (Multiplicative.ofAdd k) *
      (posParam x (Multiplicative.ofAdd k))⁻¹) = g ∘ fun y : line₁ => y.1 0 :=
    funext fun y => by simp [g, posParam, expUnit_mul]
  have hg : HasDerivAt (fun s => (g s : ℝ)) (k : ℝ) (x.1 0) := by
    have h := ((hasDerivAt_id (x.1 0)).const_mul (k : ℝ)).exp.mul_const
      ((Real.exp ((k : ℝ) * x.1 0))⁻¹)
    simpa [g, expUnit, mul_comm (Real.exp _) (k : ℝ), mul_assoc, Real.exp_ne_zero] using h
  have hgs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ g :=
    (contMDiff_expUnit.comp (contDiff_const.mul contDiff_id).contMDiff).mul contMDiff_const
  have h1 : @id ℝ (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 1)) 𝓘(ℝ, ℝ) (fun y : line₁ => y.1 0) x
      (EuclideanSpace.single 0 (u gen))) = u gen :=
    (mfderiv_coord x (EuclideanSpace.single 0 (u gen))).trans (by simp)
  have h2 := Units.mfderiv_curve_apply_one hg
  rw [hf]
  refine hk.trans (Eq.symm ((mfderiv_comp_apply (I' := 𝓘(ℝ, ℝ)) x (hgs.mdifferentiable (by simp) _)
    (contMDiff_coord.mdifferentiable (by simp) x) _).trans ?_))
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (x.1 0)) h1).trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) g (x.1 0))
    (show (u gen : ℝ) = u gen • (1 : ℝ) by simp)).trans ?_
  refine (map_smul _ (u gen) _).trans ?_
  refine (congrArg (fun z : ℝ => u gen • z) h2).trans ?_
  exact mul_comm _ _

/-- A single representation is not open. -/
theorem not_isOpen_singleton_rep (φ : Multiplicative ℤ →* ℝˣ) :
    ¬ IsOpen[pointwise (Multiplicative ℤ) ℝˣ] ({φ} : Set (Multiplicative ℤ →* ℝˣ)) := by
  let _ := pointwise (Multiplicative ℤ) ℝˣ
  intro ho
  have hc : Continuous fun a : ℝˣ => ofGen a := continuous_induced_rng.2 <| continuous_pi fun γ => by
    show Continuous fun a : ℝˣ => ofGen a γ
    simp only [ofGen, zpowersHom_apply]
    exact continuous_zpow _
  have h1 : IsOpen ((fun a : ℝˣ => ofGen a) ⁻¹' {φ}) := ho.preimage hc
  have he : (fun a : ℝˣ => ofGen a) ⁻¹' {φ} = {φ gen} := by
    ext a
    exact ⟨fun h => (ofGen_gen a).symm.trans (DFunLike.congr_fun h gen),
      fun h => (congrArg ofGen h).trans (ofGen_apply_gen φ)⟩
  rw [he] at h1
  have h2 := Units.isOpenEmbedding_val.isOpenMap _ h1
  rw [Set.image_singleton] at h2
  exact not_isOpen_singleton _ h2

/-- The logarithm of the value at the generator. -/
def logGen (φ : positiveReps) : ℝ := logUnit (φ.1 gen)

/-- The representations in the permutations of `ℕ` with central stabiliser only. -/
def freeReps : Set (FreeGroup ℕ →* Equiv.Perm ℕ) :=
  {φ | ∀ g, (MulAut.conj g).toMonoidHom.comp φ = φ → g ∈ Subgroup.center (Equiv.Perm ℕ)}

end Goldman.RealLine

end
