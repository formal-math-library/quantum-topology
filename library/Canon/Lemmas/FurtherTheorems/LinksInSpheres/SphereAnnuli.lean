/-
Annuli over closed curves of the 3-sphere.
-/
import Canon.Knot.Basic
import Canon.Lemmas.FoamCategories.Ball.RoundAnnulus
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Annuli over a link in the 3-sphere

Disjoint embedded closed curves of the unit sphere of `ℝ⁴` sweep out disjoint embedded annuli in
the shell of radii from one half to one.

## Main definitions and results

* `FurtherTheorems.LinksInSpheres.IsSphereLink c`: the curves `c` form a link in the unit sphere.
* `FurtherTheorems.LinksInSpheres.annuli c`: the annuli, with
  `FurtherTheorems.LinksInSpheres.IsSphereLink.injective_annuli`,
  `FurtherTheorems.LinksInSpheres.IsSphereLink.injective_mfderiv_annuli`.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace EuclideanSpace
open Set Function Manifold FoamCat

noncomputable section

namespace FurtherTheorems.LinksInSpheres

/-- The space `ℝ⁴`. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {n : ℕ}

/-- The closed curves `c` are disjoint embedded curves of the unit sphere. -/
structure IsSphereLink (c : Fin n → ℝ → E4) : Prop where
  /-- The period is `2π`. -/
  periodic : ∀ i, Periodic (c i) (2 * Real.pi)
  /-- The curves are smooth. -/
  contDiff : ∀ i, ContDiff ℝ ∞ (c i)
  /-- They lie in the unit sphere. -/
  norm_eq : ∀ i t, ‖c i t‖ = 1
  /-- They are immersed. -/
  deriv_ne_zero : ∀ i t, deriv (c i) t ≠ 0
  /-- They are disjoint and embedded. -/
  eq_of_apply_eq : ∀ i j s t, c i s = c j t → i = j ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi)

/-- A link in a manifold that is diffeomorphic to the 3-sphere, seen in four-space. -/
theorem isSphereLink_of_link {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
    (ν : N ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ Metric.sphere (0 : E4) 1) (L : Knot.Link (𝓡 3) N n) :
    IsSphereLink fun i t => (ν (L i t) : E4) := by
  have hs : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 4) ∞ fun t => (ν (L i t) : E4) := fun i =>
    (contMDiff_coe_sphere (n := 3)).comp (ν.contMDiff.comp (L.contMDiff i))
  refine ⟨fun i t => by simp only [L.periodic i t], fun i => (hs i).contDiff,
    fun i t => norm_eq_of_mem_sphere _, fun i t h => L.mfderiv_ne_zero i t ?_, fun i j s t h =>
      L.injective (ν.injective (Subtype.ext h))⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡 4) (fun t => (ν (L i t) : E4)) t (1 : ℝ) = 0 := by
    rw [mfderiv_eq_fderiv]
    exact (fderiv_apply_one_eq_deriv (f := fun t => (ν (L i t) : E4))).trans h
  have h2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) (L i) t := (L.contMDiff i t).mdifferentiableAt (by simp)
  have h3 : MDifferentiableAt (𝓡 3) (𝓡 3) ν (L i t) := ν.mdifferentiable (by simp) _
  have h4 := mfderiv_comp (I'' := 𝓡 4) t
    (((contMDiff_coe_sphere (n := 3) (m := ∞)) (ν (L i t))).mdifferentiableAt (by simp))
    (h3.comp t h2)
  rw [mfderiv_comp t h3 h2] at h4
  have h5 := (DFunLike.congr_fun h4 (1 : ℝ)).symm.trans h1
  have h6 := (injective_iff_map_eq_zero (mvfderiv (𝓡 3) Subtype.val (ν (L i t)))).1
    (injective_mvfderiv_subtypeVal_sphere (n := 3) (ν (L i t))) _ h5
  exact ContinuousLinearMap.ext_ring ((injective_iff_map_eq_zero (mfderiv (𝓡 3) (𝓡 3) ν (L i t))).1
    (ν.mfderivToContinuousLinearEquiv (by simp) (L i t)).injective _ h6)

/-- The annuli swept out by the curves in the shell. -/
def annuli (c : Fin n → ℝ → E4) (q : Sheets (Fin n) RoundAnnulus.Pt) : E4 :=
  RoundAnnulus.sweep (c (Sheets.index q)) (RoundAnnulus.plane q)

namespace IsSphereLink

variable {c : Fin n → ℝ → E4} (h : IsSphereLink c)

include h

/-- A point of a curve and the velocity there are independent. -/
theorem independent (i : Fin n) (t : ℝ) {a b : ℝ} (hab : a • c i t + b • deriv (c i) t = 0) :
    a = 0 ∧ b = 0 := by
  have hd := ((h.contDiff i).differentiable (by simp) t).hasDerivAt
  have h1 := hd.norm_sq.unique ((hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => by simp [h.norm_eq]))
  have horth : ⟪c i t, deriv (c i) t⟫ = 0 := (mul_eq_zero.1 h1).resolve_left two_ne_zero
  have ha : a = 0 := by
    have := congrArg (fun z => ⟪c i t, z⟫) hab
    simpa [inner_add_right, real_inner_smul_right, h.norm_eq, horth] using this
  rw [ha, zero_smul, zero_add] at hab
  exact ⟨ha, (smul_eq_zero.1 hab).resolve_right (h.deriv_ne_zero i t)⟩

/-- The velocities are periodic. -/
theorem periodic_deriv (i : Fin n) : Periodic (deriv (c i)) (2 * Real.pi) := fun t => by
  rw [← deriv_comp_add_const, funext (h.periodic i)]

/-- A point of the annuli has the absolute value of its point of the plane. -/
theorem norm_annuli (q : Sheets (Fin n) RoundAnnulus.Pt) :
    ‖annuli c q‖ = ‖RoundAnnulus.plane q‖ := by
  rw [annuli, RoundAnnulus.sweep, norm_smul, h.norm_eq, mul_one, norm_norm]

omit h in
/-- Near a point the annuli are the sweep of one curve. -/
theorem annuli_eventuallyEq (c : Fin n → ℝ → E4) (q : Sheets (Fin n) RoundAnnulus.Pt) :
    annuli c =ᶠ[𝓝 q] RoundAnnulus.sweep (c (Sheets.index q)) ∘ RoundAnnulus.plane := by
  filter_upwards [(Sheets.isOpen_index (Sheets.index q)).mem_nhds rfl] with p hp
  rw [annuli, show Sheets.index p = Sheets.index q from hp]
  rfl

/-- The annuli are smooth. -/
theorem contMDiff_annuli : ContMDiff (𝓡∂ 2) (𝓡 4) ∞ (annuli c) := fun q =>
  ((RoundAnnulus.contDiffAt_sweep (h.periodic _) (h.contDiff _)
    (RoundAnnulus.plane_ne_zero q)).contMDiffAt.comp q
      (RoundAnnulus.contMDiff_plane q)).congr_of_eventuallyEq (annuli_eventuallyEq c q)

/-- The differential of the annuli. -/
theorem mfderiv_annuli (q : Sheets (Fin n) RoundAnnulus.Pt) (v : TangentSpace (𝓡∂ 2) q) :
    let z := RoundAnnulus.plane q
    let w : ℂ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) RoundAnnulus.plane q v
    mfderiv (𝓡∂ 2) (𝓡 4) (annuli c) q v =
      (‖z‖ * (w / z).re) • c (Sheets.index q) (Complex.arg z) +
        (‖z‖ * (w / z).im) • deriv (c (Sheets.index q)) (Complex.arg z) := by
  intro z w
  have hs : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓡 4) (RoundAnnulus.sweep (c (Sheets.index q))) z :=
    (RoundAnnulus.contDiffAt_sweep (n := ∞) (h.periodic _) (h.contDiff _)
      (RoundAnnulus.plane_ne_zero q)).contMDiffAt.mdifferentiableAt (by simp)
  rw [(annuli_eventuallyEq c q).mfderiv_eq, mfderiv_comp q hs
    ((RoundAnnulus.contMDiff_plane q).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  exact RoundAnnulus.fderiv_sweep (h.periodic _) ((h.contDiff _).differentiable (by simp))
    (RoundAnnulus.plane_ne_zero q) w

/-- The annuli are disjoint and embedded. -/
theorem injective_annuli : Injective (annuli c) := by
  intro q q' e
  have hn : ‖RoundAnnulus.plane q‖ = ‖RoundAnnulus.plane q'‖ := by
    rw [← h.norm_annuli, e, h.norm_annuli]
  have h0 : ‖RoundAnnulus.plane q'‖ ≠ 0 := norm_ne_zero_iff.2 (RoundAnnulus.plane_ne_zero q')
  rw [annuli, annuli, RoundAnnulus.sweep, RoundAnnulus.sweep, hn] at e
  obtain ⟨hi, k, hk⟩ := h.eq_of_apply_eq _ _ _ _ (smul_right_injective _ h0 e)
  have hexp : Circle.exp (Complex.arg (RoundAnnulus.plane q)) =
      Circle.exp (Complex.arg (RoundAnnulus.plane q')) :=
    Circle.exp_eq_exp.2 ⟨k, by linarith⟩
  have hp : RoundAnnulus.plane q = RoundAnnulus.plane q' := by
    rw [← Complex.norm_mul_exp_arg_mul_I (RoundAnnulus.plane q),
      ← Complex.norm_mul_exp_arg_mul_I (RoundAnnulus.plane q'), hn, ← Circle.coe_exp, hexp,
      Circle.coe_exp]
  rw [← Sheets.mk_index_proj q, ← Sheets.mk_index_proj q', hi,
    show Sheets.proj q = Sheets.proj q' from Subtype.ext hp]

/-- The annuli are immersed. -/
theorem injective_mfderiv_annuli (q : Sheets (Fin n) RoundAnnulus.Pt) :
    Injective (mfderiv (𝓡∂ 2) (𝓡 4) (annuli c) q) :=
  (injective_iff_map_eq_zero _).2 fun v hv => by
    rw [h.mfderiv_annuli] at hv
    obtain ⟨e0, e1⟩ := h.independent _ _ hv
    have hz : ‖RoundAnnulus.plane q‖ ≠ 0 := norm_ne_zero_iff.2 (RoundAnnulus.plane_ne_zero q)
    have hw := (div_eq_zero_iff.1 (Complex.ext ((mul_eq_zero.1 e0).resolve_left hz)
      ((mul_eq_zero.1 e1).resolve_left hz))).resolve_right (RoundAnnulus.plane_ne_zero q)
    exact (injective_iff_map_eq_zero _).1 (RoundAnnulus.bijective_mfderiv_plane q).1 v hw

/-- The annuli at a radius and a parameter of a curve, with a positive basis of the tangent plane
that goes in the direction of the radius and in the direction of the curve. -/
theorem exists_annuli_eq (i : Fin n) {ρ : ℝ} (hρ : ρ ∈ Icc (1 / 2 : ℝ) 1) (t : ℝ) :
    ∃ q : Sheets (Fin n) RoundAnnulus.Pt, ‖RoundAnnulus.plane q‖ = ρ ∧ annuli c q = ρ • c i t ∧
      ∃ b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓡∂ 2) q),
        b.orientation = _root_.Orientation.reindex ℝ (TangentSpace (𝓡∂ 2) q)
          (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)))
            (RoundAnnulus.orientation.toFun q) ∧
        mfderiv (𝓡∂ 2) (𝓡 4) (annuli c) q (b 0) = ρ • c i t ∧
        mfderiv (𝓡∂ 2) (𝓡 4) (annuli c) q (b 1) = ρ • deriv (c i) t := by
  obtain ⟨q, rfl, hn, he⟩ := RoundAnnulus.exists_plane_eq i hρ t
  have hg : ∀ g : ℝ → E4, Periodic g (2 * Real.pi) →
      g (Complex.arg (RoundAnnulus.plane q)) = g t := fun g h => eq_of_circleExp_eq h he
  have hz := RoundAnnulus.plane_ne_zero q
  obtain ⟨b, hb, h0, h1⟩ := RoundAnnulus.exists_basis q (u := RoundAnnulus.plane q)
    (v := Complex.I * RoundAnnulus.plane q) (by
      have h2 := Complex.normSq_pos.2 hz
      rw [Complex.normSq_apply] at h2
      simpa using h2)
  refine ⟨q, hn, by rw [annuli, RoundAnnulus.sweep, hn, hg _ (h.periodic _)], b, hb, ?_, ?_⟩
  · rw [h.mfderiv_annuli, h0, div_self hz, hn, hg _ (h.periodic _)]
    simp
    rfl
  · rw [h.mfderiv_annuli, h1, mul_div_cancel_right₀ _ hz, hn, hg _ (h.periodic_deriv _)]
    simp
    rfl

end IsSphereLink

end FurtherTheorems.LinksInSpheres

end
