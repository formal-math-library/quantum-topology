/-
An abelian connection whose curvature is the form of a surface.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.PointConnection
import Canon.Lemmas.FurtherProofs.InstantonKnot.Universal.SurfacePotential

/-!
# The connection of a surface

The potential of the form of a surface, times the imaginary unit, is an abelian connection on the
parameters of each family of irreducible connections.  The square of the form of the surface is
twice the four-form of this connection, up to a factor.

## Main definition

* `FurtherProofs.InstantonKnot.QuaternionBundle.surfaceConnection F β c`: the connection.

## Main results

* `FurtherProofs.InstantonKnot.QuaternionBundle.localCurvature_surfaceConnection`: its curvature.
* `FurtherProofs.InstantonKnot.QuaternionBundle.pullback_wedge_surfaceForm`: the square of the
  form of the surface.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold

set_option maxSynthPendingDepth 3

noncomputable section

namespace FurtherProofs.InstantonKnot.QuaternionBundle

/-- A sum over the permutations of four letters, written out. -/
private theorem sum_perm_four (g : ℤ × Fin 4 × Fin 4 × Fin 4 × Fin 4 → ℝ) :
    ∑ σ : Equiv.Perm (Fin 4), g ((Equiv.Perm.sign σ : ℤ), σ 0, σ 1, σ 2, σ 3) =
      (Multiset.map g (Multiset.ofList
        [(1, 0, 1, 2, 3), (-1, 0, 1, 3, 2), (-1, 0, 2, 1, 3), (1, 0, 2, 3, 1),
          (1, 0, 3, 1, 2), (-1, 0, 3, 2, 1), (-1, 1, 0, 2, 3), (1, 1, 0, 3, 2),
          (1, 1, 2, 0, 3), (-1, 1, 2, 3, 0), (-1, 1, 3, 0, 2), (1, 1, 3, 2, 0),
          (1, 2, 0, 1, 3), (-1, 2, 0, 3, 1), (-1, 2, 1, 0, 3), (1, 2, 1, 3, 0),
          (1, 2, 3, 0, 1), (-1, 2, 3, 1, 0), (-1, 3, 0, 1, 2), (1, 3, 0, 2, 1),
          (1, 3, 1, 0, 2), (-1, 3, 1, 2, 0), (-1, 3, 2, 0, 1), (1, 3, 2, 1, 0)])).sum := by
  have h := Multiset.map_map g (fun σ : Equiv.Perm (Fin 4) =>
    ((Equiv.Perm.sign σ : ℤ), σ 0, σ 1, σ 2, σ 3)) (Finset.univ : Finset (Equiv.Perm (Fin 4))).val
  refine (congrArg Multiset.sum h).symm.trans (congrArg (fun s => (Multiset.map g s).sum) ?_)
  decide +kernel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] {n : ℕ} {T : MetricFrame I M n}

/-- The abelian connection whose curvature is `c` times the form of the surface. -/
def surfaceConnection (F : QuaternionBundle T)
    (β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ) (c : ℝ)
    (A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) : (M → PiLp 2 fun _ : Fin n => ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
  ((AlternatingMap.ofSubsingleton ℝ _ ℝ (0 : Fin 1)).symm (F.surfacePotential β A)).smulRight
    (c • ((Complex.I : ℂ) : ℍ[ℝ]))

variable {F : QuaternionBundle T} {β : M → PiLp 2 fun _ : Fin n => PiLp 2 fun _ : Fin n => ℝ}
  {A : M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] {U : Set P} {p : P} {B : P → M → PiLp 2 fun _ : Fin n => ℍ[ℝ]} {c : ℝ}

theorem parameterForm_surfaceConnection (p w : P) :
    parameterForm (F.surfaceConnection β c) B p w =
      (c * (F.surfacePotential β).pullback B p fun _ => w) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  rw [mul_comm, mul_smul]
  rfl

variable [I.Boundaryless] [T2Space M] [T.HasGreen] [SigmaCompactSpace M]
  (hβ : IsClosedBivector T β) (hU : IsOpen U) (hB : F.forms.IsSmoothFamily U B)
  (hB' : MapsTo B U F.irreducibles)
include hβ hU hB hB'

theorem contDiffOn_surfaceConnection :
    ContDiffOn ℝ ∞ (parameterForm (F.surfaceConnection β c) B) U := by
  refine contDiffOn_clm_apply.2 fun w => ?_
  simp only [parameterForm_surfaceConnection]
  have h := (isExtDeriv_surfacePotential (F := F) hβ).contDiffOn hU hB hB'
  exact (contDiffOn_const.mul ((ContinuousAlternatingMap.apply ℝ P ℝ fun _ => w).contDiff
    |>.comp_contDiffOn h)).smul (contDiffOn_const (c := ((Complex.I : ℂ) : ℍ[ℝ])))

theorem localCurvature_surfaceConnection (hp : p ∈ U) (s t : P) :
    localCurvature (parameterForm (F.surfaceConnection β c) B) univ p s t =
      (c * (F.surfaceForm β).pullback B p ![s, t]) • ((Complex.I : ℂ) : ℍ[ℝ]) := by
  have hd := ((contDiffOn_surfaceConnection (c := c) hβ hU hB hB').contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  have h0 := (isExtDeriv_surfacePotential hβ).differentiableAt hU hB hB' hp
  have h (s t : P) : fderiv ℝ (parameterForm (F.surfaceConnection β c) B) p s t =
      (c * fderiv ℝ (fun q => (F.surfacePotential β).pullback B q fun _ => t) p s) •
        ((Complex.I : ℂ) : ℍ[ℝ]) := by
    have h1 := (ContinuousAlternatingMap.apply ℝ P ℝ fun _ : Fin 1 => t).hasFDerivAt.comp p
      h0.hasFDerivAt
    have h2 := (hasFDerivAt_apply_const hd t).unique (((h1.differentiableAt.hasFDerivAt.const_mul
      c).smul_const ((Complex.I : ℂ) : ℍ[ℝ])).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun q => parameterForm_surfaceConnection q t))
    exact congrArg (· s) h2
  rw [localCurvature, fderivWithin_univ, h, h, ← (isExtDeriv_surfacePotential hβ).extDeriv_eq hU hB
    hB' p hp, extDeriv_apply h0, Fin.sum_univ_two]
  have e : Fin.removeNth 0 ![s, t] = fun _ => t := funext (Fin.forall_fin_one.2 rfl)
  have e' : Fin.removeNth 1 ![s, t] = fun _ => s := funext (Fin.forall_fin_one.2 rfl)
  rw [e, e', parameterForm_surfaceConnection, parameterForm_surfaceConnection, smul_mul_smul_comm,
    smul_mul_smul_comm, mul_comm (c * _) (c * _), sub_self, add_zero, ← sub_smul]
  refine congrArg (· • _) ?_
  simp
  ring

/-- **The square of the form of the surface.** -/
theorem pullback_wedge_surfaceForm (hp : p ∈ U) (w : Fin 4 → P) :
    c ^ 2 * ((F.surfaceForm β).wedge (F.surfaceForm β)).pullback B p w =
      2 * pointForm (parameterForm (F.surfaceConnection β c) B) p (w 0) (w 1) (w 2) (w 3) := by
  have h0 : ‖((Complex.I : ℂ) : ℍ[ℝ])‖ ^ 2 = 1 := by
    rw [pow_two, ← Quaternion.normSq_eq_norm_mul_self]
    simp [Quaternion.normSq_def']
  set κ := (F.surfaceForm β).pullback B p with hκ
  have hs (v w : P) : κ ![w, v] = -κ ![v, w] := by
    have h := κ.toAlternatingMap.map_swap ![v, w] (zero_ne_one (α := Fin 2))
    have e : ![v, w] ∘ Equiv.swap (0 : Fin 2) 1 = ![w, v] :=
      funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rwa [e] at h
  have h1 := sum_perm_four fun a =>
    (a.1 : ℝ) * (κ ![w a.2.1, w a.2.2.1] * κ ![w a.2.2.2.1, w a.2.2.2.2])
  have h2 (a : Fin 4 → P) : κ (a ∘ Fin.castAdd 2) * κ (a ∘ Fin.natAdd 2) =
      κ ![a 0, a 1] * κ ![a 2, a 3] := congrArg₂ (fun v w => κ v * κ w)
    (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)) (funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩))
  rw [SectionForm.pullback_wedge, WedgeAlgebra.wedgeAt_apply, WedgeAlgebra.altSum]
  simp only [← hκ, h2, pointForm, localCurvature_surfaceConnection hβ hU hB hB' hp,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, h0,
    Units.smul_def, zsmul_eq_mul]
  refine (congrArg (fun x => c ^ 2 * (_ * x)) h1).trans ?_
  simp only [Multiset.map_coe, Multiset.sum_coe, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, hs (w 0) (w 1),
    hs (w 0) (w 2), hs (w 0) (w 3), hs (w 1) (w 2), hs (w 1) (w 3), hs (w 2) (w 3)]
  norm_num [Nat.factorial]
  ring

end FurtherProofs.InstantonKnot.QuaternionBundle
