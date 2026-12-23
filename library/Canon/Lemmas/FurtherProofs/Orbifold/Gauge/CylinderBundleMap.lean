/-
Maps of bundles over cylinders over orbifolds.
-/
import Canon.Lemmas.FurtherProofs.InstantonKnot.Ends.CylinderEnergy
import Canon.Lemmas.FurtherProofs.InstantonKnot.Gauge.CylinderBundleMap
import Canon.Lemmas.FurtherProofs.Orbifold.Gauge.CylinderFibreMap
import Canon.Lemmas.FurtherProofs.Orbifold.TurnedEnds.Transfer

/-!
# Maps of bundles over cylinders over orbifolds

A map of bundles of quaternion algebras over orbifolds gives a map of the bundles over the cylinders
which does not depend on the time.

## Main results

* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.cylinder`: maps of bundles.
* `FurtherProofs.Orbifold.QuaternionBundle.IsBundleMap.isTurn`: isomorphisms of two bundles over a
  compact orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.cylinder`: isomorphisms of two bundles over the
  same orbifold.
* `FurtherProofs.Orbifold.QuaternionBundle.IsTurn.timeSlice_carry`: slices of connections.
-/

open scoped Manifold Quaternion
open Set
open FurtherProofs.InstantonKnot (cylinderTurn formMap_one_apply headForm timeSlice)

noncomputable section

namespace FurtherProofs.Orbifold.QuaternionBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {X : Type*} [TopologicalSpace X]
  [OrbifoldSpace I X] {n : ℕ} {T : MetricFrame I X n} {F : QuaternionBundle T}

/-- **The product of the line with a map of bundles.** -/
theorem IsBundleMap.cylinder {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [FiniteDimensional ℝ E'] {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
    {X' : Type*} [TopologicalSpace X'] [OrbifoldSpace I' X'] {T' : MetricFrame I' X' n}
    {F' : QuaternionBundle T'} {j : OpenPartialHomeomorph X' X} {U : X' → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
    {B : X' → Matrix (Fin n) (Fin n) ℝ} {b : X' → PiLp 2 fun _ : Fin n => ℍ[ℝ]}
    (h : F'.IsBundleMap F j U B b) :
    F'.cylinder.IsBundleMap F.cylinder ((OpenPartialHomeomorph.refl ℝ).prod j) (fun p => U p.2)
      (fun p => cylinderTurn (B p.2)) fun p => headForm n ℍ[ℝ] (b p.2) where
  exists_lift {p} hp := by
    obtain ⟨e, W, C, c, he⟩ := h.exists_lift hp.2
    refine ⟨_, _, _, _, he.toIsLift.cylinder p.1, he.isBundleMap.cylinder, fun {q} hq hq' => ?_⟩
    obtain ⟨h1, h2, h3⟩ := he.apply_eq hq.2 (hq'.imp (congrArg Prod.snd) And.right)
    exact ⟨h1, congrArg cylinderTurn h2, congrArg (headForm n ℍ[ℝ]) h3⟩
  map_mul p := h.map_mul p.2
  re_eq_zero p i := Fin.cases rfl (h.re_eq_zero p.2) i

variable {F' : QuaternionBundle T} {U : X → ℍ[ℝ] ≃ₗᵢ[ℝ] ℍ[ℝ]}
  {b : X → PiLp 2 fun _ : Fin n => ℍ[ℝ]}

/-- The reference connections of isomorphic bundles over a compact orbifold differ by a bounded
one-form. -/
theorem IsBundleMap.isTurn [I.Boundaryless] [CompactSpace X]
    (h : F'.IsBundleMap F (.refl X) U 1 b) : F'.IsTurn F U b :=
  ⟨h, by
    have h1 : F'.forms.IsSmooth b :=
      MetricBundle.isSmooth_iff.2 fun x => h.isSmoothAt_shift (mem_univ x)
    exact (isCompact_range h1.continuous_norm).bddAbove.imp fun _ h x => h ⟨x, rfl⟩⟩

/-- **The product of the line with an isomorphism** of two bundles over the same orbifold. -/
theorem IsTurn.cylinder (h : F'.IsTurn F U b) : F'.cylinder.IsTurn F.cylinder (fun p => U p.2)
    fun p => headForm n ℍ[ℝ] (b p.2) where
  isBundleMap := by
    have h1 := h.isBundleMap.cylinder
    rw [OpenPartialHomeomorph.refl_prod_refl] at h1
    convert h1 using 2
    ext i j
    refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
      simp [Matrix.one_apply, Fin.ext_iff]
  exists_norm_le := h.exists_norm_le.imp fun C hC p =>
    (InstantonKnot.norm_headForm _).trans_le (hC p.2)

/-- **The slices** of corresponding connections correspond. -/
theorem IsTurn.timeSlice_carry (h : F'.IsTurn F U b)
    (A : ℝ × X → PiLp 2 fun _ : Fin (n + 1) => ℍ[ℝ]) (t : ℝ) :
    timeSlice (h.cylinder.carry A) t = h.carry (timeSlice A t) :=
  funext fun x => PiLp.ext fun i => by
    rw [h.carry_apply, PiLp.add_apply, formMap_one_apply]
    exact congrArg (· + b x i) (formMap_one_apply (U x).symm (A (t, x)) i.succ)

end FurtherProofs.Orbifold.QuaternionBundle
