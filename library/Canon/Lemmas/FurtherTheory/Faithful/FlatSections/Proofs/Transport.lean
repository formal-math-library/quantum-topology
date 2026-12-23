/-
Parallel transport of holomorphic sections along a smooth path of markings.
-/
import Canon.Lemmas.FurtherTheory.Faithful.FlatSections.Proofs.Verlinde
import Canon.Lemmas.QuantumRep.HitchinOperator

/-!
# Parallel transport in the Verlinde bundle

Along a smooth path of markings Hitchin's connection carries the fibre over the start
isomorphically to the fibre over the end, and every covariantly constant section of the
projectivised bundle follows this isomorphism.

## Main results

* `FurtherTheory.Faithful.exists_parallelTransport`: the isomorphism of the fibres.
-/

open FlatConnection QuantumRep.SUn Set
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {k : ℕ+}
  {u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ)}

/-- `R` gives a parallel family of holomorphic sections over the times `0 ≤ r ≤ 1` of the path
`c` of markings. -/
def IsParallelAlong (Q : QuantumModuli g n d) (k : ℕ+)
    (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
      (IrrTotal Q → ℂ) →ₗ[ℂ] (IrrTotal Q → ℂ))
    (c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)) (R : ℝ → IrrTotal Q → ℂ) : Prop :=
  ∀ r ∈ Icc (0 : ℝ) 1, (∃ hh, R r ∈ Q.verlindeFibre k (c r) hh) ∧
    ∀ p, HasDerivAt (fun r => R r p) (u (c r) (markingVelocity c r) (R r) p) r

/-- Parallel families over a path in a two-parameter family. -/
theorem isParallelAt_iff {Γ : ℝ → ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hΓ : IsSmoothMarkingFamily Γ) {τ : ℝ} {R : ℝ → IrrTotal Q → ℂ} :
    IsParallelAt (fun z => Q.verlindeFibre k (Γ z.1 z.2) ((hΓ.1 z.1).1 z.2))
      (fun z => u (Γ z.1 z.2) (markingVelocity (fun σ => Γ σ z.2) z.1)) τ R ↔
        IsParallelAlong Q k u (fun r => Γ r τ) R :=
  forall₂_congr fun _ _ => and_congr_left fun _ => ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => h⟩

/-- A path is a family that does not depend on the second parameter. -/
theorem isSmoothMarkingFamily_const {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
    (hc : IsSmoothMarkingCurve c) : IsSmoothMarkingFamily fun σ _ => c σ :=
  ⟨fun σ => ⟨fun _ => hc.1 σ, fun _ _ _ => contDiff_const⟩, fun _ => hc,
    fun x i j => (hc.2 x i j).comp contDiff_fst⟩

section

variable (hu : Q.IsConnectionForm k u)
  (hJ : ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t m X,
    DifferentiableAt ℝ (fun τ => Q.complexStructure (c τ) (hc.1 τ) m X) t)
  (hfr : HasSmoothFrames Q k) {c : ℝ → SurfaceGroupExtension g →* SL(2, ℝ)}
  (hc : IsSmoothMarkingCurve c)

include hu hJ hfr hc

/-- Parallel transport exists. -/
theorem exists_isParallelAlong {s : IrrTotal Q → ℂ} (hs : s ∈ Q.verlindeFibre k (c 0) (hc.1 0)) :
    ∃ R, R 0 = s ∧ IsParallelAlong Q k u c R := by
  have H := isPlaneConnection hu hJ hfr (isSmoothMarkingFamily_const hc)
  obtain ⟨S, hS, hSW, h⟩ := H.exists_parallel (s := fun _ => s) (fun _ => contDiff_const)
    (fun _ => hs) 0
  obtain ⟨h0, hp⟩ := h 0 ⟨by norm_num, by norm_num⟩
  exact ⟨fun r => S (r, 0), h0,
    (isParallelAt_iff (isSmoothMarkingFamily_const hc)).1 (H.isParallelAt hS hSW hp)⟩

/-- Parallel transport is unique. -/
theorem eq_of_isParallelAlong {R R' : ℝ → IrrTotal Q → ℂ} (hR : IsParallelAlong Q k u c R)
    (hR' : IsParallelAlong Q k u c R') (h0 : R 0 = R' 0) : R 1 = R' 1 :=
  have hΓ := isSmoothMarkingFamily_const hc
  (isPlaneConnection hu hJ hfr hΓ).eq_of_isParallelAt (τ := 0) ((isParallelAt_iff hΓ).2 hR)
    ((isParallelAt_iff hΓ).2 hR') h0 ⟨zero_le_one, le_rfl⟩

/-- Parallel transport does not send a vector to zero. -/
theorem eq_zero_of_isParallelAlong {R : ℝ → IrrTotal Q → ℂ} (hR : IsParallelAlong Q k u c R)
    (h1 : R 1 = 0) : R 0 = 0 :=
  have hΓ := isSmoothMarkingFamily_const hc
  (isPlaneConnection hu hJ hfr hΓ).eq_zero_of_isParallelAt_one (τ := 0)
    ((isParallelAt_iff hΓ).2 hR) h1 ⟨le_rfl, zero_le_one⟩

/-- A covariantly constant section of the projectivised bundle follows parallel transport. -/
theorem exists_eq_smul_of_isFlatSection
    {T : (SurfaceGroupExtension g →* SL(2, ℝ)) → IrrTotal Q → ℂ}
    (hT : Q.IsFlatSection k u T) {R : ℝ → IrrTotal Q → ℂ}
    (hR : IsParallelAlong Q k u c R) (h0 : R 0 = T (c 0)) : ∃ b : ℂ, T (c 1) = b • R 1 :=
  have hΓ := isSmoothMarkingFamily_const hc
  (isPlaneConnection hu hJ hfr hΓ).exists_smul_of_isParallelAt (τ := 0) (T := fun r => T (c r))
    ((isParallelAt_iff hΓ).2 hR)
    (fun r _ => ⟨(hT.1 _ (hc.1 r)).1, (hT.1 _ (hc.1 r)).2, hT.2.2 c hc r⟩) h0.symm

omit hu hJ hc in
/-- The fibres are finite dimensional. -/
theorem finiteDimensional_verlindeFibre_of_frames (h : SurfaceGroupExtension g →* SL(2, ℝ))
    (hh : IsTeichmullerPoint h) : FiniteDimensional ℂ (Q.verlindeFibre k h hh) := by
  obtain ⟨N, e, -, -, -, hb⟩ := hfr (fun _ _ => h)
    (isSmoothMarkingFamily_const (c := fun _ => h) ⟨fun _ => hh, fun _ _ _ => contDiff_const⟩) 0
  have : FiniteDimensional ℂ (Submodule.span ℂ (range fun i => e i 0)) :=
    FiniteDimensional.span_of_finite ℂ (finite_range _)
  exact Submodule.finiteDimensional_of_le hb.self_of_nhds.2

/-- Parallel transport is linear and injective. -/
theorem exists_parallelTransport_injective : ∃ L : Q.verlindeFibre k (c 0) (hc.1 0) →ₗ[ℂ]
      Q.verlindeFibre k (c 1) (hc.1 1), Function.Injective L ∧
    ∀ (s : Q.verlindeFibre k (c 0) (hc.1 0)) R, IsParallelAlong Q k u c R → R 0 = s →
      (L s : IrrTotal Q → ℂ) = R 1 := by
  choose R hR0 hR using fun s : Q.verlindeFibre k (c 0) (hc.1 0) =>
    exists_isParallelAlong hu hJ hfr hc s.2
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hadd : ∀ (a : ℂ) s t, R (a • s + t) 1 = a • R s 1 + R t 1 := fun a s t => by
    refine eq_of_isParallelAlong hu hJ hfr hc (hR _) (R' := fun r => a • R s r + R t r)
      (fun r hr => ⟨⟨hc.1 r, add_mem (Submodule.smul_mem _ _ (hR s r hr).1.2) (hR t r hr).1.2⟩,
        fun p => ?_⟩) (by simp [hR0])
    refine (((hR s r hr).2 p).const_mul a |>.add ((hR t r hr).2 p)).congr_deriv ?_
    simp
  refine ⟨⟨⟨fun s => ⟨R s 1, (hR s 1 h1).1.2⟩, fun s t => Subtype.ext ?_⟩,
    fun a s => Subtype.ext ?_⟩, ?_, fun s R' hR' h0 => ?_⟩
  · simpa using hadd 1 s t
  · have h := hadd a s 0
    have h0 := hadd 1 0 0
    simp only [one_smul, add_zero, left_eq_add] at h0
    simpa [h0] using h
  · refine (injective_iff_map_eq_zero _).2 fun s hs => Subtype.ext ?_
    rw [← hR0 s]
    exact eq_zero_of_isParallelAlong hu hJ hfr hc (hR s) (congrArg Subtype.val hs)
  · exact eq_of_isParallelAlong hu hJ hfr hc (hR s) hR' ((hR0 s).trans h0.symm)

omit hc in
/-- The dimension of the fibres does not fall along a path. -/
theorem finrank_verlindeFibre_le {h h' : SurfaceGroupExtension g →* SL(2, ℝ)}
    (hh : IsTeichmullerPoint h) (hh' : IsTeichmullerPoint h') (hc : IsSmoothMarkingCurve c)
    (h0 : c 0 = h) (h1 : c 1 = h') : Module.finrank ℂ (Q.verlindeFibre k h hh) ≤
      Module.finrank ℂ (Q.verlindeFibre k h' hh') := by
  subst h0 h1
  have := finiteDimensional_verlindeFibre_of_frames hfr (c 1) (hc.1 1)
  exact LinearMap.finrank_le_finrank_of_injective
    (exists_parallelTransport_injective hu hJ hfr hc).choose_spec.1

/-- **Parallel transport** along a smooth path of markings, as an isomorphism of the fibres over
its ends. -/
theorem exists_parallelTransport : ∃ L : Q.verlindeFibre k (c 0) (hc.1 0) ≃ₗ[ℂ]
      Q.verlindeFibre k (c 1) (hc.1 1),
    ∀ (s : Q.verlindeFibre k (c 0) (hc.1 0)) R, IsParallelAlong Q k u c R → R 0 = s →
      (L s : IrrTotal Q → ℂ) = R 1 := by
  obtain ⟨L, hL, h⟩ := exists_parallelTransport_injective hu hJ hfr hc
  have := finiteDimensional_verlindeFibre_of_frames hfr (c 0) (hc.1 0)
  have := finiteDimensional_verlindeFibre_of_frames hfr (c 1) (hc.1 1)
  have hc' : IsSmoothMarkingCurve fun r => c (1 - r) :=
    ⟨fun r => hc.1 _, fun x i j => (hc.2 x i j).comp (contDiff_const.sub contDiff_id)⟩
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq L hL (le_antisymm
    (finrank_verlindeFibre_le hu hJ hfr _ _ hc rfl rfl)
    (finrank_verlindeFibre_le hu hJ hfr _ _ hc' (by simp) (by simp))), h⟩

end

end FurtherTheory.Faithful

end
