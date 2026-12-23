/-
The pages of an open book sweep an annulus of a page round the binding.
-/
import Canon.Lemmas.FloerApplications.Contact.PageTurn
import Canon.Lemmas.Manifold.ImplantMapOn
import Canon.Lemmas.FurtherProofs.ContactClass.Stein.PlaneTwist

/-!
# The sweep of an annulus of a page

A page turn moves an annulus of a page through the other pages.  In less than one turn the annulus
sweeps an open subset of the manifold once.

## Main definitions

* `FurtherProofs.ContactClass.sweep H A`: the point `A z` at the time `s`.

## Main results

* `FurtherProofs.ContactClass.IsTwistAnnulus.isLocalDiffeomorphAt_sweep`,
  `FurtherProofs.ContactClass.IsTwistAnnulus.injOn_sweep`.
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff Real

noncomputable section

namespace FurtherProofs.ContactClass

open HeegaardFloer.IsContactDiagram (IsPageTurn)

/-- The plane annulus on which twist annuli are defined. -/
def ring : Set ℂ := {z | 1 / 2 < ‖z‖ ∧ ‖z‖ < 3}

/-- The annulus is open. -/
theorem isOpen_ring : IsOpen ring :=
  (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The point `A z` moved by the diffeomorphism of the time `s`. -/
def sweep (H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (A : ℂ → M) (p : ℝ × ℂ) : M := H p.1 (A p.2)

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {ρ : M → ℂ} {A : ℂ → M} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- A turn carries the points off the binding to points off the binding. -/
theorem turn_notMem (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph) (t : ℝ) {q : M}
    (hq : q ∉ L.carrier) : H t q ∉ L.carrier := fun h => hq <| by
  have h1 : H t (H t q) = H t q := hH.2.2.1 t _ h
  rwa [← (H t).injective h1]

namespace IsTwistAnnulus

variable (hA : IsTwistAnnulus o L ρ A)

include hA

/-- The angle of a point of the sweep. -/
theorem angle_sweep (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph) {p : ℝ × ℂ}
    (hp : p.2 ∈ ring) : ρ (sweep H A p) = -Circle.exp p.1 := by
  obtain ⟨h1, h2⟩ := hA.mapsTo hp
  refine (hH.2.2.2 p.1 _ h2).trans ?_
  rw [show ρ (A p.2) = -1 from h1, mul_neg, mul_one]

/-- The sweep misses the binding. -/
theorem sweep_notMem (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph) {p : ℝ × ℂ}
    (hp : p.2 ∈ ring) : sweep H A p ∉ L.carrier :=
  turn_notMem hH _ (hA.mapsTo hp).2

/-- The sweep is smooth. -/
theorem contMDiffAt_sweep
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2) {p : ℝ × ℂ}
    (hp : p.2 ∈ ring) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) p :=
  (hHs.contMDiffAt (x := (p.1, A p.2))).comp p (contDiff_fst.contMDiff.contMDiffAt.prodMk
    ((hA.contMDiffOn.contMDiffAt (isOpen_ring.mem_nhds hp)).comp p
      contDiff_snd.contMDiff.contMDiffAt))

/-- The sweep is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_sweep
    (hsm : ∀ x ∉ L.carrier, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ ρ x)
    (hHs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 3) ∞ fun p : ℝ × M => H p.1 p.2)
    (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph) {p : ℝ × ℂ} (hp : p.2 ∈ ring) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (sweep H A) p := by
  have hO : IsOpen {p : ℝ × ℂ | p.2 ∈ ring} := isOpen_ring.preimage continuous_snd
  have hd := (hA.contMDiffAt_sweep hHs hp).mdifferentiableAt (by simp)
  have hinj : Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (sweep H A) p) := by
    refine (injective_iff_map_eq_zero _).2 ?_
    rintro ⟨a, w⟩ h0
    -- the angle of the sweep is that of the time
    have h1 := mfderiv_comp_apply p
      ((hsm _ (hA.sweep_notMem hH hp)).mdifferentiableAt (by simp)) hd (a, w)
    rw [h0, map_zero] at h1
    have he : ρ ∘ sweep H A =ᶠ[𝓝 p] fun r => -(Circle.exp r.1 : ℂ) := by
      filter_upwards [hO.mem_nhds hp] with r hr using hA.angle_sweep hH hr
    have hexp : HasDerivAt (fun u : ℝ => (Circle.exp u : ℂ)) ((Circle.exp p.1 : ℂ) * Complex.I)
        p.1 := by
      simpa [Circle.coe_exp] using
        ((Complex.ofRealCLM.hasDerivAt (x := p.1)).mul_const Complex.I).cexp
    rw [he.mfderiv_eq, mfderiv_eq_fderiv,
      HasFDerivAt.fderiv (f := fun r : ℝ × ℂ => -(Circle.exp r.1 : ℂ))
        (hexp.neg.hasFDerivAt.comp p hasFDerivAt_fst)] at h1
    have ha : a = 0 := (smul_eq_zero.1 (show a • -((Circle.exp p.1 : ℂ) * Complex.I) = 0 from
      h1)).resolve_right (neg_ne_zero.2 (mul_ne_zero (Circle.coe_ne_zero _) Complex.I_ne_zero))
    subst ha
    -- at a fixed time the annulus is immersed
    have h2 := mfderiv_comp_apply (f := fun z : ℂ => (p.1, z)) p.2 hd
      (hasFDerivAt_prodMk_right p.1 p.2).differentiableAt.mdifferentiableAt w
    rw [mfderiv_eq_fderiv (f := fun z : ℂ => (p.1, z)), (hasFDerivAt_prodMk_right p.1 p.2).fderiv]
      at h2
    have h3 := mfderiv_comp_apply p.2 ((H p.1).contMDiff.mdifferentiable (by simp) (A p.2))
      ((hA.contMDiffOn.contMDiffAt (isOpen_ring.mem_nhds hp)).mdifferentiableAt (by simp)) w
    have h4 : mfderiv (𝓡 3) (𝓡 3) (H p.1) (A p.2) (mfderiv 𝓘(ℝ, ℂ) (𝓡 3) A p.2 w) = 0 :=
      h3.symm.trans (h2.trans h0)
    have h5 := (((H p.1).isLocalDiffeomorph (A p.2)).mfderivToContinuousLinearEquiv
      (by simp)).injective (h4.trans (map_zero _).symm)
    exact Prod.ext rfl (hA.injective_mfderiv p.2 hp.1 hp.2 (h5.trans (map_zero _).symm))
  refine isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint
    (eventually_of_mem (hO.mem_nhds hp) fun r hr => hA.contMDiffAt_sweep hHs hr) ⟨hinj, ?_⟩
  have hfin : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp [Complex.finrank_real_complex]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := (show (ℝ × ℂ) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) from
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (sweep H A) p).toLinearMap)) hfin).1 hinj

/-- In less than one turn the annulus passes each point once. -/
theorem injOn_sweep (hH : IsPageTurn L ρ fun t => (H t).toHomeomorph) {a b : ℝ}
    (hab : b - a ≤ 2 * π) : InjOn (sweep H A) (Ioo a b ×ˢ ring) := by
  rintro ⟨s, z⟩ ⟨hs, hz⟩ ⟨t, w⟩ ⟨ht, hw⟩ h
  have h1 : (Circle.exp s : ℂ) = Circle.exp t := neg_injective
    ((hA.angle_sweep hH (p := (s, z)) hz).symm.trans ((congrArg ρ h).trans
      (hA.angle_sweep hH (p := (t, w)) hw)))
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Subtype.ext h1)
  have hm0 : m = 0 := by
    have h2 : |(m : ℝ)| < 1 := by
      have h3 : |(m : ℝ) * (2 * π)| < 2 * π := by
        rw [show (m : ℝ) * (2 * π) = s - t by rw [hm]; exact eq_sub_iff_add_eq'.2 rfl, abs_lt]
        constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      rw [abs_mul, abs_of_pos Real.two_pi_pos] at h3
      exact lt_of_mul_lt_mul_right (by linarith) Real.two_pi_pos.le
    exact Int.abs_lt_one_iff.1 (by exact_mod_cast h2)
  have hst : s = t := by rw [hm, hm0]; simp
  subst hst
  exact Prod.ext rfl (hA.injOn hz hw ((H s).injective h))

end IsTwistAnnulus

end FurtherProofs.ContactClass
