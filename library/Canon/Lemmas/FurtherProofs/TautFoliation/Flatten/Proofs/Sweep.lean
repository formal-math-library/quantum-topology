/-
A surface swept along a flow.
-/
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.LocalDiffeomorphChart
import Canon.Lemmas.FurtherProofs.TautFoliation.Flatten.Squeeze
import Canon.Lemmas.FurtherProofs.TautFoliation.RimField.Proofs.Insert

/-!
# A surface swept along a flow

A flow moves a surface through a three-manifold.  This gives coordinates along every arc of an orbit
that does not close.  In these coordinates a closed two-form that vanishes on the field of the flow
has a density which does not depend on the height.

## Main definitions

* `FurtherProofs.TautFoliation.sweep φ b`: the surface `b` moved by the flow `φ`.

## Main results

* `FurtherProofs.TautFoliation.density_sweep`: the density.
* `FurtherProofs.TautFoliation.exists_sweep_chart`: the coordinates.
-/

open Canon Canon.MorseDynamics Filter Set Topology
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.TautFoliation

/-- Three-space. -/
private abbrev Space := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} {φ : ℝ → M → M} {b : ℝ × ℝ → M}

/-- The surface `b` moved by the flow `φ`. -/
def sweep (φ : ℝ → M → M) (b : ℝ × ℝ → M) (y : Space) : M := φ (y 2) (b (y 0, y 1))

variable [TopologicalSpace M] [ChartedSpace Space M] [IsManifold (𝓡 3) ∞ M] {X : M → Space}
  (hφ : IsFlowOf φ X) (hb : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ b)
include hφ hb

/-- The sweep of a smooth surface is smooth. -/
theorem contMDiff_sweep : ContMDiff (𝓡 3) (𝓡 3) ∞ (sweep φ b) := by
  have h1 : ContDiff ℝ ∞ fun y : Space => (y 0, y 1) := by fun_prop
  have h2 : ContDiff ℝ ∞ fun y : Space => y 2 := by fun_prop
  exact hφ.contMDiff.comp (h2.contMDiff.prodMk (hb.comp h1.contMDiff))

/-- The vertical direction goes to the field. -/
theorem mfderiv_sweep (y : Space) :
    mfderiv (𝓡 3) (𝓡 3) (sweep φ b) y (EuclideanSpace.single 2 1) = X (sweep φ b y) := by
  set g : ℝ → Space := fun s => y + (s - y 2) • EuclideanSpace.single 2 1 with hg
  have hgy : g (y 2) = y := by simp [hg]
  have h1 : HasDerivAt g (EuclideanSpace.single 2 1) (y 2) :=
    ((((hasDerivAt_id (y 2)).sub_const (y 2)).smul_const _).const_add y).congr_deriv (one_smul _ _)
  have h2 : HasMFDerivAt (𝓡 3) (𝓡 3) (sweep φ b) (g (y 2)) (mfderiv (𝓡 3) (𝓡 3) (sweep φ b) y) := by
    rw [hgy]
    exact ((contMDiff_sweep hφ hb).mdifferentiableAt (by simp)).hasMFDerivAt
  have h3 : sweep φ b ∘ g = fun s => φ s (b (y 0, y 1)) := by
    funext s
    simp [sweep, hg]
  have h4 := h2.comp (y 2) h1.hasFDerivAt.hasMFDerivAt
  rw [h3] at h4
  have h5 := DFunLike.congr_fun (hasMFDerivAt_unique h4 (hφ.isIntegralCurve _ (y 2))) (1 : ℝ)
  exact (congrArg (mfderiv (𝓡 3) (𝓡 3) (sweep φ b) y) (one_smul ℝ _).symm).trans
    (h5.trans (one_smul ℝ _))

variable {l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  (hker : ∀ x (w : Space), Manifold.extDeriv (𝓡 3) l x ![X x, w] = 0)
include hker

/-- The differential of the form vanishes in the vertical direction. -/
theorem reading_sweep_single_two (y v : Space) :
    reading (sweep φ b) (Manifold.extDeriv (𝓡 3) l) y ![EuclideanSpace.single 2 1, v] = 0 := by
  have h1 : (fun i => mfderiv (𝓡 3) (𝓡 3) (sweep φ b) y
      ((![EuclideanSpace.single 2 1, v] : Fin 2 → Space) i)) =
        ![X (sweep φ b y), mfderiv (𝓡 3) (𝓡 3) (sweep φ b) y v] := by
    funext j
    fin_cases j
    exacts [mfderiv_sweep hφ hb y, rfl]
  rw [reading_apply, h1]
  exact hker _ _

/-- The density does not depend on the height. -/
theorem density_sweep (hl : Manifold.IsSmoothForm (𝓡 3) l) (y : Space) :
    density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) y = Manifold.extDeriv (𝓡 3) l (b (y 0, y 1))
      ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (y 0, y 1) (1, 0),
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (y 0, y 1) (0, 1)] := by
  have hΘ := contMDiff_sweep hφ hb
  have hρ := (contDiff_density hΘ hl).differentiable (by simp)
  set ι : ℝ × ℝ →L[ℝ] Space :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight (EuclideanSpace.single 0 1) +
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight (EuclideanSpace.single 1 1) with hι
  have hιy : y + (-y 2) • EuclideanSpace.single 2 1 = ι (y 0, y 1) := by
    ext l
    fin_cases l <;> simp [hι]
  -- the density at the height zero
  have h1 : density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) y =
      density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) (ι (y 0, y 1)) := by
    have h2 : ∀ t : ℝ, HasDerivAt (fun t => density (sweep φ b) (Manifold.extDeriv (𝓡 3) l)
        (y + t • EuclideanSpace.single 2 1)) 0 t := fun t => by
      have h3 := (hρ (y + t • EuclideanSpace.single 2 1)).hasFDerivAt.comp_hasDerivAt t
        (((hasDerivAt_id t).smul_const _).const_add y)
      refine h3.congr_deriv ?_
      rw [one_smul]
      exact IsVerticalAt.fderiv_density hΘ hl (.of_forall (reading_sweep_single_two hφ hb hker))
    have h3 := is_const_of_deriv_eq_zero (fun t => (h2 t).differentiableAt) (fun t => (h2 t).deriv)
      0 (-y 2)
    simp only [zero_smul, add_zero, hιy] at h3
    exact h3
  have h2 : sweep φ b ∘ ι = b := by
    funext p
    simp [sweep, hι, hφ.map_zero]
  have h3 : ∀ v : ℝ × ℝ, mfderiv (𝓡 3) (𝓡 3) (sweep φ b) (ι (y 0, y 1)) (ι v) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) b (y 0, y 1) v := fun v => by
    have h4 := mfderiv_comp (I := 𝓘(ℝ, ℝ × ℝ)) (y 0, y 1) (hΘ.mdifferentiableAt (by simp))
      ι.mdifferentiableAt
    rw [h2, mfderiv_eq_fderiv, ι.fderiv] at h4
    exact (DFunLike.congr_fun h4 v).symm
  have h4 : ∀ {x x' : M} {v v' w w' : Space}, x = x' → v = v' → w = w' →
      Manifold.extDeriv (𝓡 3) l x ![v, w] = Manifold.extDeriv (𝓡 3) l x' ![v', w'] := by
    rintro x _ v _ w _ rfl rfl rfl
    rfl
  have h5 : (fun i => mfderiv (𝓡 3) (𝓡 3) (sweep φ b) (ι (y 0, y 1))
      ((![EuclideanSpace.single 0 1, EuclideanSpace.single 1 1] : Fin 2 → Space) i)) =
        ![mfderiv (𝓡 3) (𝓡 3) (sweep φ b) (ι (y 0, y 1)) (EuclideanSpace.single 0 1),
          mfderiv (𝓡 3) (𝓡 3) (sweep φ b) (ι (y 0, y 1)) (EuclideanSpace.single 1 1)] := by
    funext j
    fin_cases j <;> rfl
  rw [h1, density, reading_apply, h5]
  have h6 : ι (1, 0) = EuclideanSpace.single 0 1 := by simp [hι]
  have h7 : ι (0, 1) = EuclideanSpace.single 1 1 := by simp [hι]
  exact h4 (congrFun h2 _) (h6 ▸ h3 (1, 0)) (h7 ▸ h3 (0, 1))

/-- Where the density is positive, the sweep is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sweep {y : Space} (hX : X (sweep φ b y) ≠ 0)
    (hpos : density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) y ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (sweep φ b) y := by
  have hΘ := contMDiff_sweep hφ hb
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (.of_forall fun z => hΘ z) ?_
  let A : Space →L[ℝ] Space := mfderiv (𝓡 3) (𝓡 3) (sweep φ b) y
  have hA : A (EuclideanSpace.single 2 1) = X (sweep φ b y) := mfderiv_sweep hφ hb y
  have h1 : Function.Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    have h2 : ∀ w : Space, v 0 * w 1 - v 1 * w 0 = 0 := fun w => by
      have h3 := apply_eq_mul_of_vertical (reading_sweep_single_two hφ hb hker y) v w
      have h4 : reading (sweep φ b) (Manifold.extDeriv (𝓡 3) l) y ![v, w] = 0 := by
        rw [reading_apply]
        exact (Manifold.extDeriv (𝓡 3) l (sweep φ b y)).map_coord_zero 0 hv
      rw [h4] at h3
      exact (mul_eq_zero.1 h3.symm).resolve_right hpos
    have h3 := h2 (EuclideanSpace.single 0 1)
    have h4 := h2 (EuclideanSpace.single 1 1)
    have h5 : v = v 2 • EuclideanSpace.single 2 1 := by
      ext l
      fin_cases l <;> simp_all
    rw [h5, map_smul, hA, smul_eq_zero] at hv
    rw [h5, hv.resolve_right hX, zero_smul]
  exact ⟨h1, LinearMap.injective_iff_surjective (f := (A : Space →ₗ[ℝ] Space)) |>.1 h1⟩

/-- **Coordinates along an arc of an orbit.** -/
theorem exists_sweep_chart [T2Space M] {p : ℝ × ℝ} (hX : ∀ x, X x ≠ 0) {T₀ T₁ : ℝ}
    (hpos : ∀ t, density (sweep φ b) (Manifold.extDeriv (𝓡 3) l) !₂[p.1, p.2, t] ≠ 0)
    (hinj : InjOn (fun t => φ t (b p)) (Icc T₀ T₁)) :
    ∃ Φ : OpenPartialHomeomorph Space M, ⇑Φ = sweep φ b ∧
      ContMDiffOn (𝓡 3) (𝓡 3) ∞ Φ.symm Φ.target ∧ ∀ t ∈ Icc T₀ T₁, !₂[p.1, p.2, t] ∈ Φ.source := by
  have hl : ∀ t, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (sweep φ b) !₂[p.1, p.2, t] := fun t =>
    isLocalDiffeomorphAt_sweep hφ hb hker (hX _) (hpos t)
  obtain ⟨U, hU, hSU, hUi⟩ := InjOn.exists_isOpen_superset (f := sweep φ b)
    (s := (fun t : ℝ => (!₂[p.1, p.2, t] : Space)) '' Icc T₀ T₁) (by
      rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ h
      exact congrArg (fun t : ℝ => (!₂[p.1, p.2, t] : Space)) (hinj hs ht h))
    (isCompact_Icc.image (by fun_prop))
    (fun _ _ => (contMDiff_sweep hφ hb).continuous.continuousAt) (by
      rintro _ ⟨t, -, rfl⟩
      obtain ⟨Φ, h₁, h₂⟩ := hl t
      exact ⟨Φ.source, Φ.open_source.mem_nhds h₁, Φ.toPartialEquiv.injOn.congr h₂.symm⟩)
  have hW : IsOpen {q | IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (sweep φ b) q} :=
    isOpen_iff_mem_nhds.2 fun p ⟨Φ, hx, hΦ⟩ =>
      mem_of_superset (Φ.open_source.mem_nhds hx) fun y hy => ⟨Φ, hy, hΦ⟩
  obtain ⟨Φ, hΦs, -, hΦ, -, hΦ'⟩ := Manifold.exists_openPartialHomeomorph_of_injOn (hU.inter hW)
    (hUi.mono inter_subset_left) fun q hq => hq.2
  exact ⟨Φ, hΦ, hΦ', fun t ht => hΦs ▸ ⟨hSU ⟨t, ht, rfl⟩, hl t⟩⟩

end FurtherProofs.TautFoliation

end
