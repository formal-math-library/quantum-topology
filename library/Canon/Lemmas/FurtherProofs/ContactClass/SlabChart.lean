/-
Coordinates of a slab about a page in which a contact form is standard.
-/
import Canon.Lemmas.Manifold.DifferentialForm.LocalSmooth
import Canon.Lemmas.FurtherProofs.ContactClass.BandedPlane
import Canon.Lemmas.FurtherProofs.ContactClass.ContactCovector

/-!
# Slab charts

Near a page of an open book a contact form can be brought into the form `C dτ + λ`, where `τ` is the
angle and `λ` the Liouville form of the page.

## Main definitions

* `ContactClass.BandedPlane.skeleton`: the points that the Liouville field does not carry to the
  boundary.
* `ContactClass.BandedPlane.cocores`: the middles of the bands.
* `ContactClass.BandedPlane.IsSlabChart`: coordinates in which a one-form is `C dτ + λ`.

## Main results

* `ContactClass.BandedPlane.IsSlabChart.extDeriv_apply`: the exterior derivative of the form.
* `ContactClass.BandedPlane.IsSlabChart.bijective`: the coordinates are independent when the form is
  a contact form.
* `ContactClass.BandedPlane.IsSlabChart.extDeriv_contactField`: the contact field of the angle moves
  along the Liouville field.
-/

open Set Function Filter Complex Module Manifold3 GaugeAnalysis.ContactExistence
open FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Real Topology

noncomputable section

namespace ContactClass

variable {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y]

/-- The skeleton of the disc with bands: the radii that lead to the bands, continued along the bands
through their middles.  It consists of the points that the Liouville field does not carry to the
boundary. -/
def BandedPlane.skeleton (B : BandedPlane e Y) : Set Y :=
  B.disc '' {ζ | normSq ζ < 5 ∧ (ζ = 0 ∨ ∃ j : Fin (2 * d),
    ζ = ‖ζ‖ * exp ((π * j / d : ℝ) * I))} ∪ ⋃ i, B.strip i '' {z | z ∈ band d ∧ z.re = 0}

/-- The arcs that cut the bands in the middle. -/
def BandedPlane.cocores (B : BandedPlane e Y) : Set Y :=
  ⋃ i, B.strip i '' {z | z ∈ band d ∧ z.im = 0}

variable [IsManifold (𝓡 2) ∞ Y] {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- On the open set `W` the maps `τ` and `q` are coordinates, in the line and in the part of
positive height of the disc with bands, in which the one-form `α` is `C dτ + λ`. -/
structure BandedPlane.IsSlabChart (B : BandedPlane e Y)
    (lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ)
    (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ) (C : ℝ) (W : Set M) (τ : M → ℝ)
    (q : M → Y) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen W
  /-- The first coordinate is smooth. -/
  contMDiffOn_fst : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ W
  /-- The second coordinate is smooth. -/
  contMDiffOn_snd : ContMDiffOn (𝓡 3) (𝓡 2) ∞ q W
  /-- The coordinates separate points. -/
  injOn : InjOn (fun x => (τ x, q x)) W
  /-- The second coordinate lies in the interior of the page. -/
  height_pos : ∀ x ∈ W, 0 < B.height (q x)
  /-- The factor is positive. -/
  pos : 0 < C
  /-- The form in the coordinates. -/
  apply_eq : ∀ x ∈ W, ∀ v : TangentSpace (𝓡 3) x,
    α x ![v] = C * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v) +
      lam (q x) ![mfderiv (𝓡 3) (𝓡 2) q x v]

variable {B : BandedPlane e Y} {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ}
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}
  {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {C : ℝ} {W : Set M} {τ : M → ℝ} {q : M → Y}

/-- The exterior derivative of the form in a slab chart. -/
theorem BandedPlane.IsSlabChart.extDeriv_apply (hW : B.IsSlabChart lam α C W τ q)
    (hlam : Manifold.IsSmoothForm (𝓡 2) lam) {x : M} (hx : x ∈ W) (v w : TangentSpace (𝓡 3) x) :
    Manifold.extDeriv (𝓡 3) α x ![v, w] = Manifold.extDeriv (𝓡 2) lam (q x)
      ![mfderiv (𝓡 3) (𝓡 2) q x v, mfderiv (𝓡 3) (𝓡 2) q x w] := by
  let δ := C • Manifold.differential 𝓘(ℝ, ℝ) (id : ℝ → ℝ)
  have hδ : Manifold.IsSmoothForm 𝓘(ℝ, ℝ) δ :=
    (Manifold.isSmoothForm_differential contMDiff_id).const_smul C
  have hτ : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ τ y := by
    filter_upwards [hW.isOpen.mem_nhds hx] with y hy
    exact hW.contMDiffOn_fst.contMDiffAt (hW.isOpen.mem_nhds hy)
  have hq : ∀ᶠ y in 𝓝 x, ContMDiffAt (𝓡 3) (𝓡 2) ∞ q y := by
    filter_upwards [hW.isOpen.mem_nhds hx] with y hy
    exact hW.contMDiffOn_snd.contMDiffAt (hW.isOpen.mem_nhds hy)
  have h2 : ∀ {N E H : Type _} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
      {I : ModelWithCorners ℝ E H} [TopologicalSpace N] [ChartedSpace H N] (f : M → N)
      (η : (z : N) → TangentSpace I z [⋀^Fin 1]→L[ℝ] ℝ) (y : M) (v : TangentSpace (𝓡 3) y),
      Manifold.pullback (𝓡 3) I f η y ![v] = η (f y) ![mfderiv (𝓡 3) I f y v] := fun f η y v =>
    (Manifold.pullback_apply f η y ![v]).trans (congrArg _ (funext fun i => by fin_cases i; rfl))
  have he : ∀ᶠ y in 𝓝 x, α y = (Manifold.pullback (𝓡 3) 𝓘(ℝ, ℝ) τ δ +
      Manifold.pullback (𝓡 3) (𝓡 2) q lam) y := by
    filter_upwards [hW.isOpen.mem_nhds hx] with y hy
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] by funext i; fin_cases i; rfl]
    have h1 : δ (τ y) ![mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ y (v 0)] =
        C * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ y (v 0)) := by
      refine congrArg (C * ·) ((Manifold.differential_apply (I := 𝓘(ℝ, ℝ))
        mdifferentiableAt_id _).trans ?_)
      rw [mfderiv_id]
      rfl
    refine (hW.apply_eq y hy (v 0)).trans ?_
    show _ = Manifold.pullback (𝓡 3) 𝓘(ℝ, ℝ) τ δ y ![v 0] +
      Manifold.pullback (𝓡 3) (𝓡 2) q lam y ![v 0]
    rw [h2, h2, h1]
  have hdd : Manifold.extDeriv 𝓘(ℝ, ℝ) δ = 0 := by
    rw [Manifold.extDeriv_smul]
    exact (congrArg (C • ·) (Manifold.extDeriv_extDeriv
      (Manifold.isSmoothForm_functionForm contMDiff_id))).trans (smul_zero C)
  have hlam' := (hlam.contDiffWithinAt (q x)).differentiableWithinAt (by simp)
  have hδ' := (hδ.contDiffWithinAt (τ x)).differentiableWithinAt (by simp)
  rw [Manifold.extDeriv_congr_of_eventuallyEq he, Manifold.extDeriv_add_apply
    ((Manifold.contDiffWithinAt_formInChart_pullback hτ
      (hδ.contDiffWithinAt (τ x))).differentiableWithinAt (by simp))
    ((Manifold.contDiffWithinAt_formInChart_pullback hq
      (hlam.contDiffWithinAt (q x))).differentiableWithinAt (by simp)),
    Manifold.extDeriv_pullback_apply hτ hδ', Manifold.extDeriv_pullback_apply hq hlam', hdd,
    Manifold.pullback_zero]
  exact (zero_add _).trans ((Manifold.pullback_apply q _ x ![v, w]).trans
    (congrArg _ (funext fun i => by fin_cases i <;> rfl)))

/-- A contact form makes the coordinates of a slab chart independent. -/
theorem BandedPlane.IsSlabChart.bijective (hW : B.IsSlabChart lam α C W τ q)
    (hα : IsContactForm o α) (hlam : Manifold.IsSmoothForm (𝓡 2) lam) {x : M} (hx : x ∈ W) :
    Bijective ((mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x).prod (mfderiv (𝓡 3) (𝓡 2) q x)) := by
  let A : Space3 →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 2) :=
    (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x).prod (mfderiv (𝓡 3) (𝓡 2) q x)
  have hinj : Injective A := (injective_iff_map_eq_zero A).2 fun v hv => by
    have h1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v) = 0 := congrArg Prod.fst hv
    have h2 : mfderiv (𝓡 3) (𝓡 2) q x v = 0 := congrArg Prod.snd hv
    have h3 : ∀ {k : ℕ} (η : TangentSpace (𝓡 2) (q x) [⋀^Fin (k + 1)]→L[ℝ] ℝ)
        (u : Fin (k + 1) → TangentSpace (𝓡 2) (q x)), u 0 = 0 → η u = 0 := fun η u hu =>
      η.map_coord_zero 0 hu
    refine eq_zero_of_isContactForm hα (x := x) ?_ fun w => ?_
    · refine (hW.apply_eq x hx v).trans ?_
      rw [h1, mul_zero, zero_add]
      exact h3 _ _ h2
    · exact (hW.extDeriv_apply hlam hx v w).trans (h3 _ _ h2)
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := A.toLinearMap)
    (by simp)).1 hinj⟩

/-- Where the function has the differential of the angle, its contact field moves the second
coordinate along the Liouville field. -/
theorem BandedPlane.IsSlabChart.extDeriv_contactField (hW : B.IsSlabChart lam α C W τ q)
    (hα : IsContactForm o α) (hlam : Manifold.IsSmoothForm (𝓡 2) lam) {h m : M → ℝ}
    {f : (x : M) → TangentSpace (𝓡 3) x} (hf : IsContactField α h m f) {x : M} (hx : x ∈ W)
    (hh : ∀ v : TangentSpace (𝓡 3) x, (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x v) =
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v)) (w : TangentSpace (𝓡 2) (q x)) :
    Manifold.extDeriv (𝓡 2) lam (q x) ![mfderiv (𝓡 3) (𝓡 2) q x (f x), w] =
      C⁻¹ * lam (q x) ![w] := by
  have hC := hW.pos
  have h1 : ∀ v : TangentSpace (𝓡 3) x,
      Manifold.extDeriv (𝓡 2) lam (q x) ![mfderiv (𝓡 3) (𝓡 2) q x (f x),
        mfderiv (𝓡 3) (𝓡 2) q x v] + (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v) =
      m x * (C * (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v) +
        lam (q x) ![mfderiv (𝓡 3) (𝓡 2) q x v]) := fun v => by
    rw [← hW.extDeriv_apply hlam hx, ← hW.apply_eq x hx, ← hh]
    exact hf.extDeriv_add x v
  obtain ⟨r, hr⟩ := (hW.bijective hα hlam hx).2 ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))
  obtain ⟨v, hv⟩ := (hW.bijective hα hlam hx).2 ((0 : ℝ), (show EuclideanSpace ℝ (Fin 2) from w))
  have r1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x r) = 1 := congrArg Prod.fst hr
  have r2 : mfderiv (𝓡 3) (𝓡 2) q x r = 0 := congrArg Prod.snd hr
  have v1 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) τ x v) = 0 := congrArg Prod.fst hv
  have v2 : mfderiv (𝓡 3) (𝓡 2) q x v = w := congrArg Prod.snd hv
  have k1 := h1 r
  have k2 := h1 v
  rw [r1, r2] at k1
  rw [v1, v2] at k2
  have z1 : lam (q x) ![(0 : TangentSpace (𝓡 2) (q x))] = 0 := (lam (q x)).map_coord_zero 0 rfl
  have z2 : Manifold.extDeriv (𝓡 2) lam (q x) ![mfderiv (𝓡 3) (𝓡 2) q x (f x),
      (0 : TangentSpace (𝓡 2) (q x))] = 0 :=
    (Manifold.extDeriv (𝓡 2) lam (q x)).map_coord_zero 1 rfl
  rw [z1, z2] at k1
  have hm : m x = C⁻¹ := by
    field_simp
    linarith
  rw [hm] at k2
  linarith

end ContactClass
