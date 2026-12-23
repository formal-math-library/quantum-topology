/-
The turning field of a page turn, bent along the binding.
-/
import Canon.Lemmas.Knot.TubeCone
import Canon.Lemmas.FurtherProofs.ContactClass.BookPage
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.FamilyVelocity
import Canon.Lemmas.FurtherProofs.ContactClass.Threaded.TurningField
import Canon.Lemmas.FurtherProofs.LightFloer.Knot.CoreGeneralPosition
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The bent field

The velocity of the turn of the pages of an open book is a turning field that is a rotation in the
closed tubes.  Adding a field along the cores bends it near the binding.

## Main results

* `FurtherProofs.ContactClass.exists_coreField`: fields along the cores of a tube.
* `FurtherProofs.ContactClass.exists_bentField`: the turning field and the bent fields.
-/

open Set Function Filter Topology ContactClass Manifold3 GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.ContactClass

section Core

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- The velocity of a curve along the core of a tube. -/
theorem mfderiv_coreCurve (T : Knot.Tube L) (i : Fin n) (p : ℝ × ℂ) (c : ℝ) :
    (show EuclideanSpace ℝ (Fin 3) from
      mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s : ℝ => T i (p.1 + s * c, p.2)) 0 (1 : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (c, (0 : ℂ)) := by
  have h1 : HasDerivAt (fun s : ℝ => p.1 + s * c) c 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const c).const_add p.1).congr_deriv (one_mul c)
  have h2 := (HasMFDerivAt.comp (g := T i) (0 : ℝ)
    ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
    (h1.prodMk (hasDerivAt_const (0 : ℝ) p.2)).hasFDerivAt.hasMFDerivAt).mfderiv
  rw [zero_mul, add_zero] at h2
  exact (congrArg (fun A : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) => A 1) h2).trans
    (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) (one_smul ℝ _))

/-- **Fields along the cores.**  A smooth function on the plane that vanishes off the open unit disc
is the speed of a field along the cores. -/
theorem exists_coreField [T2Space M] [SigmaCompactSpace M] [IsManifold (𝓡 3) ∞ M]
    (T : Knot.Tube L) {χ : ℂ → ℝ} (hχ : ContDiff ℝ ∞ χ) (hχ0 : ∀ w, 1 ≤ ‖w‖ → χ w = 0) :
    ∃ W : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, W x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        W (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, (0 : ℂ))) ∧
      ∀ x ∉ T.closedTube, W x = 0 := by
  refine (exists_contMDiffSection_forall_mem_convex_of_local (n := (⊤ : ℕ∞)) (𝓡 3)
    (F_fiber := EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3) : M → Type _)
    (fun x => {u | (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 → T i p = x →
      u = (show EuclideanSpace ℝ (Fin 3) from
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, (0 : ℂ)))) ∧ (x ∉ T.closedTube → u = 0)})
    (fun x u hu v hv a b _ _ hab => ⟨fun i p hp hx => by
      rw [hu.1 i p hp hx, hv.1 i p hp hx]
      exact Convex.combo_self hab _, fun hx => by
      rw [hu.2 hx, hv.2 hx, smul_zero, smul_zero, add_zero]⟩) fun x₀ => ?_).elim fun W hW =>
    ⟨fun x => W x, W.contMDiff, fun i p hp => (hW _).1 i p hp rfl, fun x => (hW x).2⟩
  by_cases hx₀ : x₀ ∈ T.closedTube
  · obtain ⟨i, p, -, rfl⟩ := mem_iUnion.1 hx₀
    obtain ⟨U, hU, hxU, g, hg, hgi⟩ : ∃ U : Set M, IsOpen U ∧ T i p ∈ U ∧ ∃ g : M → ℝ × ℂ,
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ g U ∧ ∀ y ∈ U, T i (g y) = y :=
      have hT := T.isLocalDiffeomorphAt_self' i p
      ⟨hT.localInverse.source, hT.localInverse.open_source, hT.localInverse_mem_source,
        hT.localInverse, hT.localInverse_contMDiffOn, fun y hy => hT.localInverse_right_inv hy⟩
    refine ⟨U, hU.mem_nhds hxU, fun y => (mfderiv 𝓘(ℝ, ℝ) (𝓡 3)
      (fun s : ℝ => T i ((g y).1 + s * χ (g y).2, (g y).2)) 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 3)),
      fun y hy => ?_, fun y hy => ⟨fun k q hq hqy => ?_, fun hyT => ?_⟩⟩
    · refine (contMDiffAt_velocity (G := fun (s : ℝ) (y : M) =>
        T i ((g y).1 + s * χ (g y).2, (g y).2)) ?_ ?_).contMDiffWithinAt
      · have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℝ × (ℝ × ℂ)) ∞
            (fun p : ℝ × M => (p.1, g p.2)) (0, y) :=
          contMDiffAt_fst.prodMk_space
            ((hg.contMDiffAt (hU.mem_nhds hy)).comp (0, y) contMDiffAt_snd)
        have h2 : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℂ) => (p.2.1 + p.1 * χ p.2.2, p.2.2) :=
          ((contDiff_fst.comp contDiff_snd).add (contDiff_fst.mul
            (hχ.comp (contDiff_snd.comp contDiff_snd)))).prodMk (contDiff_snd.comp contDiff_snd)
        exact ((T.contMDiff_self i).comp h2.contMDiff).contMDiffAt.comp (0, y) h1
      · filter_upwards [hU.mem_nhds hy] with z hz
        simpa using hgi z hz
    · obtain ⟨rfl, h1, m, hm⟩ := T.injective ((hgi y hy).trans hqy.symm)
      rw [← mfderiv_coreCurve, ← show (fun s : ℝ => T i ((g y).1 + s * χ (g y).2, (g y).2)) =
        fun s : ℝ => T i (q.1 + s * χ q.2, q.2) from
          funext fun s => T.apply_eq_iff.2 ⟨rfl, h1, m, by rw [h1, ← hm]; ring⟩]
      rfl
    · refine (mfderiv_coreCurve T i (g y) _).trans ?_
      rw [hχ0 (g y).2 (by
        by_contra! h1
        exact hyT (mem_iUnion.2 ⟨i, g y, ⟨mem_univ _, by simpa using h1.le⟩, hgi y hy⟩))]
      exact map_zero _
  · refine ⟨T.closedTubeᶜ, T.isCompact_closedTube.isClosed.isOpen_compl.mem_nhds hx₀, fun _ => 0,
      (Bundle.contMDiff_zeroSection ℝ (TangentSpace (𝓡 3) : M → Type _)).contMDiffOn,
      fun y hy => ⟨fun i p hp hpy => (hy ?_).elim, fun _ => rfl⟩⟩
    exact mem_iUnion.2 ⟨i, p, ⟨mem_univ _, by simpa using hp⟩, hpy⟩

end Core

variable {M : Type} [TopologicalSpace M] [ChartedSpace Space3 M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] [CompactSpace M] {n : ℕ} {L : Knot.Link (𝓡 3) M n}
  {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
  {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] [IsManifold (𝓡 2) ∞ Y]

/-- **The turning field of a page turn**, and this field bent along the binding. -/
theorem exists_bentField {o : Manifold.Orientation (𝓡 3) M} {π : M → ℂ} {T : Knot.Tube L}
    {H : ℝ → M → M} {j : P → M} {B : BandedPlane e Y}
    {lam : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 1]→L[ℝ] ℝ} {φ : P → Y}
    (h : IsBookPage o π T H j B lam φ) : ∃ v : (x : M) → TangentSpace (𝓡 3) x,
      IsTurningField (⋃ i, range (L i)) π v ∧ (∀ x, IsMIntegralCurve (fun s => H s x) v) ∧
      (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
        v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2)) ∧
      ∀ χ : ℂ → ℝ, ContDiff ℝ ∞ χ → (∀ w, 1 / 2 ≤ ‖w‖ → χ w = 0) →
        ∃ X : (x : M) → TangentSpace (𝓡 3) x,
          ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M)) ∧
          (∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
            X (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p (χ p.2, Complex.I * p.2)) ∧
          ∀ x ∉ T.closedTube, X x = v x := by
  let v : (x : M) → TangentSpace (𝓡 3) x := fun x =>
    (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) 0 (1 : ℝ) : Space3)
  have hHx : ∀ x, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ fun s => H s x := fun x =>
    h.contMDiff_turn.comp (contMDiff_id.prodMk contMDiff_const)
  have hint : ∀ x, HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight (v x)) := fun x =>
    ((hHx x).mdifferentiableAt (by simp)).hasMFDerivAt.congr_mfderiv
      (ContinuousLinearMap.ext_ring (one_smul ℝ _).symm)
  have hexp : ∀ w : ℂ, HasDerivAt (fun s : ℝ => Complex.exp (s * Complex.I) * w)
      (Complex.I * w) 0 := fun w =>
    (((Complex.ofRealCLM.hasDerivAt (x := 0)).mul_const Complex.I).cexp.mul_const w).congr_deriv
      (by simp)
  have hcurve : ∀ x, IsMIntegralCurve (fun s => H s x) v := fun x t => by
    have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s (H t x)) (t - t)
        ((1 : ℝ →L[ℝ] ℝ).smulRight (v (H t x))) := by
      rw [sub_self]
      exact hint (H t x)
    have h2 := HasMFDerivAt.comp (f := fun s : ℝ => id s - t) t h1
      ((hasFDerivAt_id (𝕜 := ℝ) t).sub_const t).hasMFDerivAt
    rw [show (fun s => H s (H t x)) ∘ (fun s => id s - t) = fun s => H s x from
      funext fun s => by simp [← h.turn_add]] at h2
    exact h2
  have hvT : ∀ i (p : ℝ × ℂ), ‖p.2‖ ≤ 1 →
      v (T i p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p ((0 : ℝ), Complex.I * p.2) := fun i p hp => by
    have h1 := (HasMFDerivAt.comp (g := T i) (0 : ℝ)
      ((T.contMDiff_self i).mdifferentiableAt (by simp)).hasMFDerivAt
      ((hasDerivAt_const (0 : ℝ) p.1).prodMk (hexp p.2)).hasFDerivAt.hasMFDerivAt).mfderiv
    rw [show T i ∘ (fun s : ℝ => (p.1, Complex.exp (s * Complex.I) * p.2)) =
      fun s => H s (T i p) from funext fun s => (h.turn_tube i p hp s).symm] at h1
    rw [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] at h1
    exact (congrArg (fun A : ℝ →L[ℝ] Space3 => A 1) h1).trans
      (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p) (one_smul ℝ _))
  have hvs : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M) :=
    fun x => contMDiffAt_velocity h.contMDiff_turn.contMDiffAt (Eventually.of_forall h.turn_zero)
  refine ⟨v, ⟨hvs, fun x hx => ?_, fun x hx => (h.isOpenBook.1 x hx).1, fun x hx => ?_⟩, hcurve,
    hvT, fun χ hχ hχ0 => ?_⟩
  · show (mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun s => H s x) 0 (1 : ℝ) : Space3) = 0
    rw [show (fun s => H s x) = fun _ => x from funext fun s => h.turn_binding s x hx,
      mfderiv_const]
    rfl
  · have h1 : HasMFDerivAt (𝓡 3) 𝓘(ℝ, ℂ) π (H 0 x) (mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x) := by
      rw [h.turn_zero]
      exact ((h.isOpenBook.1 x hx).1.mdifferentiableAt (by simp)).hasMFDerivAt
    have h2 := h1.comp (0 : ℝ) (hint x)
    rw [show π ∘ (fun s => H s x) = fun s : ℝ => Complex.exp (s * Complex.I) * π x from
      funext fun s => h.angle_turn s x hx] at h2
    have h3 := DFunLike.congr_fun (hasMFDerivAt_unique h2 (hexp (π x)).hasFDerivAt.hasMFDerivAt)
      (1 : ℝ)
    exact (congrArg (show Space3 →L[ℝ] ℂ from mfderiv (𝓡 3) 𝓘(ℝ, ℂ) π x)
      (one_smul ℝ (show Space3 from v x))).symm.trans (h3.trans (one_smul ℝ _))
  · obtain ⟨W, hWs, hWT, hW0⟩ := exists_coreField T hχ fun w hw => hχ0 w (by linarith)
    refine ⟨fun x => v x + W x, hvs.add_section hWs, fun i p hp => ?_, fun x hx => ?_⟩
    · show v (T i p) + W (T i p) = _
      rw [hvT i p hp, hWT i p hp]
      exact ((show ℝ × ℂ →L[ℝ] Space3 from mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p).map_add
        ((0 : ℝ), Complex.I * p.2) (χ p.2, (0 : ℂ))).symm.trans
          (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) p)
            (show ((0 : ℝ), Complex.I * p.2) + (χ p.2, (0 : ℂ)) = (χ p.2, Complex.I * p.2) by simp))
    · show v x + W x = v x
      rw [hW0 x hx, add_zero]

end FurtherProofs.ContactClass
