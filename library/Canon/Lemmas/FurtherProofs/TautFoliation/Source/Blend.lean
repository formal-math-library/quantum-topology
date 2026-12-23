/-
The form whose leaves lie between two families of leaves of a Lipschitz form on space.
-/
import Canon.Lemmas.FurtherProofs.TautFoliation.Source.Volume

/-!
# The form between two families of leaves

Let `a` be a one-form on space whose leaves are graphs over the plane of the first two coordinates.
From two leaves with heights `A` and `B` the function `(1 - η) A + η B`, with a step function `η` of
the second coordinate, makes a new graph.  These graphs are the leaves of a form.

## Main definitions

* `FurtherProofs.TautFoliation.blend a η A B`: this form.

## Main results

* `FurtherProofs.TautFoliation.blend_apply_eq_zero`: the form vanishes on the new graphs.
* `FurtherProofs.TautFoliation.exists_lipschitzOnWith_blend`: the form is Lipschitz.
-/

open Set Filter
open scoped ContDiff Topology NNReal
open GaugeAnalysis.ContactExistence (Space3)

noncomputable section

namespace FurtherProofs.TautFoliation

/-- The point above or below `z` at the height `s`. -/
def atHeight (z : Space3) (s : ℝ) : Space3 := z + (s - z 2) • EuclideanSpace.single 2 1

@[simp]
theorem atHeight_zero (z : Space3) (s : ℝ) : atHeight z s 0 = z 0 := by simp [atHeight]

@[simp]
theorem atHeight_one (z : Space3) (s : ℝ) : atHeight z s 1 = z 1 := by simp [atHeight]

@[simp]
theorem atHeight_two (z : Space3) (s : ℝ) : atHeight z s 2 = s := by simp [atHeight]

theorem atHeight_eq (z : Space3) (s : ℝ) : atHeight z s = !₂[z 0, z 1, s] := by
  ext i
  fin_cases i <;> simp

@[simp]
theorem atHeight_self (z : Space3) : atHeight z (z 2) = z := by simp [atHeight]

variable {a : Space3 → Space3 [⋀^Fin 1]→L[ℝ] ℝ} {η : ℝ → ℝ} {A B : Space3 → ℝ}

variable (a η A B) in
/-- The form whose leaves interpolate, by the function `η` of the second coordinate, between leaves
of `a` at the heights `A` and `B`. -/
def blend (z : Space3) : Space3 [⋀^Fin 1]→L[ℝ] ℝ :=
  (1 - η (z 1)) • a (atHeight z (A z)) + η (z 1) • a (atHeight z (B z)) -
    ((B z - A z) * deriv η (z 1)) • coordForm 1

theorem blend_apply (z v : Space3) : blend a η A B z (fun _ => v) =
    (1 - η (z 1)) * a (atHeight z (A z)) (fun _ => v) +
      η (z 1) * a (atHeight z (B z)) (fun _ => v) - (B z - A z) * deriv η (z 1) * v 1 := rfl

/-- A one-form on a sum of vectors. -/
theorem apply_add_smul (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (u w : Space3) (c : ℝ) :
    p (fun _ => u + c • w) = p (fun _ => u) + c * p (fun _ => w) := by
  let l : Space3 →L[ℝ] ℝ := (ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm p
  exact (l.map_add u (c • w)).trans (congrArg (l u + ·) (l.map_smul c w))

/-- A one-form on a multiple of a vector. -/
theorem apply_smul (p : Space3 [⋀^Fin 1]→L[ℝ] ℝ) (w : Space3) (c : ℝ) :
    p (fun _ => c • w) = c * p (fun _ => w) :=
  ((ContinuousAlternatingMap.ofSubsingleton ℝ Space3 ℝ (0 : Fin 1)).symm p).map_smul c w

/-- The form vanishes on the tangent vectors of the interpolated graphs. -/
theorem blend_apply_eq_zero {z : Space3} {p q dA dB : ℝ}
    (h2 : ∀ s, a (atHeight z s) (fun _ => EuclideanSpace.single 2 1) = 1)
    (hA : a (atHeight z (A z)) (fun _ => !₂[p, q, dA]) = 0)
    (hB : a (atHeight z (B z)) (fun _ => !₂[p, q, dB]) = 0) :
    blend a η A B z (fun _ => !₂[p, q, (1 - η (z 1)) * dA + η (z 1) * dB +
      deriv η (z 1) * q * (B z - A z)]) = 0 := by
  have h : ∀ (s d d' : ℝ), a (atHeight z s) (fun _ => !₂[p, q, d]) = 0 →
      a (atHeight z s) (fun _ => !₂[p, q, d']) = d' - d := fun s d d' h => by
    have h3 : (!₂[p, q, d'] : Space3) = !₂[p, q, d] + (d' - d) • EuclideanSpace.single 2 1 := by
      ext j
      fin_cases j <;> simp
    rw [h3, apply_add_smul, h, h2, zero_add, mul_one]
  rw [blend_apply, h _ _ _ hA, h _ _ _ hB]
  simp
  ring

/-- The interpolated form is Lipschitz. -/
theorem exists_lipschitzOnWith_blend (hη : ContDiff ℝ ∞ η)
    (ha : ∀ z, ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K a U) {C : ℝ≥0} (hA : LipschitzWith C A)
    (hB : LipschitzWith C B) (z : Space3) :
    ∃ K, ∃ U ∈ 𝓝 z, LipschitzOnWith K (blend a η A B) U := by
  have hh : ∀ {A : Space3 → ℝ}, LipschitzWith C A → ∃ K, ∃ U ∈ 𝓝 z,
      LipschitzOnWith K (fun z => a (atHeight z (A z))) U := fun {A} hA => by
    have h2 : ContDiff ℝ 1 fun p : Space3 × ℝ => atHeight p.1 p.2 := by
      unfold atHeight
      fun_prop
    have h3 : LipschitzWith (max 1 C) fun z : Space3 => (z, A z) := LipschitzWith.id.prodMk hA
    exact exists_lipschitzOnWith_comp (f := a) (g := fun z => atHeight z (A z))
      (h2.continuous.comp h3.continuous).continuousAt
      (exists_lipschitzOnWith_comp (f := fun p : Space3 × ℝ => atHeight p.1 p.2)
        (g := fun z => (z, A z)) h3.continuous.continuousAt
        ⟨_, univ, univ_mem, h3.lipschitzOnWith⟩ h2.contDiffAt.exists_lipschitzOnWith) (ha _)
  let F : ((Space3 [⋀^Fin 1]→L[ℝ] ℝ) × (Space3 [⋀^Fin 1]→L[ℝ] ℝ)) × (ℝ × ℝ × ℝ) →
    Space3 [⋀^Fin 1]→L[ℝ] ℝ := fun q => (1 - η q.2.1) • q.1.1 + η q.2.1 • q.1.2 -
      ((q.2.2.2 - q.2.2.1) * deriv η q.2.1) • coordForm 1
  have hF : ContDiff ℝ 1 F := by
    have h4 : ContDiff ℝ 1 η := hη.of_le (by simp)
    have h5 : ContDiff ℝ 1 (deriv η) := (contDiff_infty_iff_deriv.1 hη).2.of_le (by simp)
    fun_prop
  obtain ⟨K₁, U₁, hU₁, h4⟩ := hh hA
  obtain ⟨K₂, U₂, hU₂, h5⟩ := hh hB
  have h6 : LipschitzWith ‖(EuclideanSpace.proj 1 : Space3 →L[ℝ] ℝ)‖₊ fun z : Space3 => z 1 :=
    (EuclideanSpace.proj 1 : Space3 →L[ℝ] ℝ).lipschitz
  have h7 := ((h4.mono inter_subset_left).prodMk (h5.mono inter_subset_right)).prodMk
    ((h6.prodMk (hA.prodMk hB)).lipschitzOnWith (s := U₁ ∩ U₂))
  exact exists_lipschitzOnWith_comp (f := F) (g := fun z => ((a (atHeight z (A z)),
    a (atHeight z (B z))), z 1, A z, B z)) (h7.continuousOn.continuousAt (inter_mem hU₁ hU₂))
    ⟨_, _, inter_mem hU₁ hU₂, h7⟩ hF.contDiffAt.exists_lipschitzOnWith

end FurtherProofs.TautFoliation
