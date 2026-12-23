/-
Coordinates of the product of a circle and a closed surface of genus two, and of its coverings.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Framed.Symmetry
import Canon.Lemmas.FurtherProofs.PropertyP.Neck.Sheet
import Canon.Lemmas.FurtherProofs.PropertyP.Parallel.Pullback
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# The product of a circle and a surface of genus two

A closed surface of genus two is two tori, each with a square hole, glued along the rings about the
holes.  The product with a circle is covered by two sheets: maps from the product of the line and
the plane without squares about the Gaussian integers.  On a covering of the product a translation
of the sheets is an element of the group of the covering.

## Main definitions

* `FurtherProofs.PropertyP.gluingRing`, `ringInversion`: the ring and the gluing map.
* `FurtherProofs.PropertyP.IsSheet I d p`: one sheet `p`; the translations by the units of time
  and of the plane are the elements `d` of the group.
* `FurtherProofs.PropertyP.IsGenusTwoNeck I d d' up low`: the two sheets.

## Main results

* `FurtherProofs.PropertyP.IsSheet.isSheetConnection`: connections in the coordinates.
-/

open scoped ContDiff Manifold Quaternion Topology
open Set Manifold

noncomputable section

namespace FurtherProofs.PropertyP

/-- The ring about the hole at zero where the sheets are glued. -/
def gluingRing : Set ℂ :=
  {z | 1 / 8 < max |z.re| |z.im| ∧ Complex.normSq z < max |z.re| |z.im| / 2}

/-- The gluing map: the inversion in the circle of radius `1/4`. -/
def ringInversion (z : ℂ) : ℂ := (16 * Complex.normSq z)⁻¹ • z

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {G : Type*} [Group G] [MulAction G N]

/-- The map `p` is a sheet in the total space of a covering with group `G`, on which the
translations by the units of time and of the plane are the elements `d`. -/
structure IsSheet (d : Fin 3 → G) (p : ℝ × ℂ → N) : Prop where
  isLocalDiffeomorphAt (x : ℝ × ℂ) : x ∈ sheet → IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) I ∞ p x
  add_time (x : ℝ × ℂ) : x ∈ sheet → p (x + (1, 0)) = d 0 • p x
  add_one (x : ℝ × ℂ) : x ∈ sheet → p (x + (0, 1)) = d 1 • p x
  add_I (x : ℝ × ℂ) : x ∈ sheet → p (x + (0, Complex.I)) = d 2 • p x
  exists_eq_add (g : G) (x y : ℝ × ℂ) : x ∈ sheet → y ∈ sheet → g • p x = p y →
    ∃ m n k, y = x + latticeVector m n k

/-- The maps `up` and `low` are the two sheets of a covering of the product of a circle and a closed
surface of genus two. -/
structure IsGenusTwoNeck (d d' : Fin 3 → G) (up low : ℝ × ℂ → N) : Prop where
  isSheet_up : IsSheet I d up
  isSheet_low : IsSheet I d' low
  up_eq (t : ℝ) (z : ℂ) : z ∈ gluingRing → up (t, z) = low (t, ringInversion z)
  exists_mem_ring (g : G) (x y : ℝ × ℂ) : x ∈ sheet → y ∈ sheet → g • up x = low y →
    ∃ t : ℝ, ∃ z ∈ gluingRing, ∃ m n k m' n' k', x = (t, z) + latticeVector m n k ∧
      y = (t, ringInversion z) + latticeVector m' n' k'
  exists_eq (p : N) : ∃ g : G, ∃ x ∈ sheet, g • up x = p ∨ g • low x = p

variable {I} {ι : Type*} [Fintype ι] {e : ι → (x : N) → TangentSpace I x} {q : G → ℍ[ℝ]}
  {A : ι → N → ℍ[ℝ]} {d : Fin 3 → G} {p : ℝ × ℂ → N}

theorem IsSheet.contMDiffOn (hp : IsSheet I d p) : ContMDiffOn 𝓘(ℝ, ℝ × ℂ) I ∞ p sheet :=
  fun x hx => (hp.isLocalDiffeomorphAt x hx).contMDiffAt.contMDiffWithinAt

variable [FiniteDimensional ℝ E] [IsManifold I ∞ N] {he : IsLocalFrameOn I E ∞ e univ}

/-- A form which an element of the group changes by a linear map in the coordinates of a sheet, on
which the element is a translation. -/
theorem IsSheet.formPullback_add (hp : IsSheet I d p) (ht : IsTwist e q) {τ x : ℝ × ℂ} {g : G}
    (hτ : ∀ x ∈ sheet, x + τ ∈ sheet) (hpτ : ∀ x ∈ sheet, p (x + τ) = g • p x)
    {T : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ]} (hA : ∀ i y, A i (g • y) = T (A i y)) (hx : x ∈ sheet) (v : ℝ × ℂ) :
    formPullback he p A (x + τ) v = T (formPullback he p A x v) := by
  have hd : ∀ x ∈ sheet, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) I p x := fun x hx =>
    (hp.contMDiffOn.contMDiffAt (isOpen_sheet.mem_nhds hx)).mdifferentiableAt (by simp)
  have h1 : HasFDerivAt (fun y : ℝ × ℂ => y + τ) (ContinuousLinearMap.id ℝ (ℝ × ℂ)) x :=
    (hasFDerivAt_id x).add_const τ
  have h2 := formPullback_comp (he := he) (A := A) (φ := fun y => y + τ) (hd _ (hτ x hx))
    h1.differentiableAt
  rw [h1.fderiv, ContinuousLinearMap.comp_id] at h2
  rw [← h2, ← formPullback_smul_of_forall ht hA (hd x hx) v]
  exact DFunLike.congr_fun (formPullback_congr
    ((isOpen_sheet.eventually_mem hx).mono fun y hy => hpτ y hy)) v

/-- **Connections in the coordinates of a sheet.** -/
theorem IsSheet.isSheetConnection [BoundarylessManifold I N] (hp : IsSheet I d p)
    (ht : IsTwist e q) (hA : IsConnection I q A) :
    IsSheetConnection (q ∘ d) (formPullback he p A) := by
  have key : ∀ (τ : ℝ × ℂ) (g : G), (∀ x ∈ sheet, x + τ ∈ sheet) →
      (∀ x ∈ sheet, p (x + τ) = g • p x) → ∀ x v, x ∈ sheet →
      formPullback he p A (x + τ) v = q g * formPullback he p A x v * (q g)⁻¹ :=
    fun τ g hτ hpτ x v hx => hp.formPullback_add ht hτ hpτ
      (T := LinearMap.mulLeftRight ℝ (q g, (q g)⁻¹)) (fun i y => (hA i).2.2 g y) hx v
  exact ⟨⟨contDiffOn_formPullback isOpen_sheet hp.contMDiffOn fun i => (hA i).1,
    fun x v _ => re_formPullback (fun i => (hA i).2.1) v⟩, fun k => ht.norm_eq_one _,
    key _ _ (fun _ => add_time_mem_sheet.2) hp.add_time,
    key _ _ (fun _ => add_one_mem_sheet.2) hp.add_one,
    key _ _ (fun _ => add_I_mem_sheet.2) hp.add_I⟩

end FurtherProofs.PropertyP
