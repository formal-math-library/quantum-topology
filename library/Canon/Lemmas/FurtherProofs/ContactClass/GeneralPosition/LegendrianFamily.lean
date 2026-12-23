/-
Families of Legendrian curves that are moved by a contact flow, in plane coordinates of a slab.
-/
import Canon.Lemmas.FurtherProofs.ContactClass.ContactFlow
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.GenericParameter
import Canon.Lemmas.FurtherProofs.ContactClass.GeneralPosition.SlabReading

/-!
# Families of Legendrian curves

A contact flow carries an immersed Legendrian curve to a family of Legendrian curves.  In plane
coordinates of a slab the first derivatives of the family at the time `0` are explicit.

## Main definitions

* `ContactClass.IsLegendrianFamily`: the family.

## Main results

* `ContactClass.IsLegendrianFamily.fderiv_eq_of_hamiltonian`: the first derivatives.
* `ContactClass.IsLegendrianFamily.isThinAt_wall`: critical points leave a wall.
-/

open Set Filter Manifold3
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
  {e : (x : M) → TangentSpace (𝓡 3) x} {σ : ℝ × ℝ → M}

/-- The curves `σ (s, ·)` are Legendrian, the first one is immersed and the family begins in the
direction of the field `e`. -/
structure IsLegendrianFamily (α : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ)
    (e : (x : M) → TangentSpace (𝓡 3) x) (σ : ℝ × ℝ → M) : Prop where
  /-- The family is smooth. -/
  contMDiff : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ σ
  /-- The curves are Legendrian. -/
  apply_eq_zero : ∀ p, α (σ p) ![mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ p ((0, 1) : ℝ × ℝ)] = 0
  /-- The family begins in the direction of the field. -/
  mfderiv_fst : ∀ t, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((1, 0) : ℝ × ℝ) = e (σ (0, t))
  /-- The first curve is immersed. -/
  mfderiv_snd_ne_zero : ∀ t, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ (0, t) ((0, 1) : ℝ × ℝ) ≠ 0

omit [IsManifold (𝓡 3) ∞ M] in
/-- The derivative of a function on a surface in the manifold. -/
theorem fderiv_comp_surface_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → F}
    {p : ℝ × ℝ} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, F) ∞ f (σ p)) (hσ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ σ)
    (w : ℝ × ℝ) : fderiv ℝ (f ∘ σ) p w =
      mvfderiv (𝓡 3) f (σ p) (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) σ p w) := by
  rw [← mfderiv_eq_fderiv]
  exact mfderiv_comp_apply p (hf.mdifferentiableAt (by simp)) (hσ.mdifferentiable (by simp) p) w

/-- If the derivative in the direction of the parameter is a function of other coordinates, then so
is the mixed derivative. -/
theorem fderiv_fderiv_eq {t : ℝ} {T : ℝ × ℝ → ℝ} {z : ℝ × ℝ → ℂ} {k : ℂ → ℝ}
    (hT : ContDiffAt ℝ 2 T (0, t)) (hz : DifferentiableAt ℝ z (0, t))
    (hk : DifferentiableAt ℝ k (z (0, t)))
    (h : ∀ᶠ u in 𝓝 t, fderiv ℝ T (0, u) (1, 0) = k (z (0, u))) :
    fderiv ℝ (fun p => fderiv ℝ T p (0, 1)) (0, t) (1, 0) =
      fderiv ℝ k (z (0, t)) (fderiv ℝ z (0, t) (0, 1)) := by
  have hd : DifferentiableAt ℝ (fderiv ℝ T) (0, t) :=
    (hT.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ∀ v w : ℝ × ℝ, fderiv ℝ (fun p => fderiv ℝ T p v) (0, t) w =
      fderiv ℝ (fderiv ℝ T) (0, t) w v := fun v w => by
    rw [fderiv_clm_apply hd (differentiableAt_const v)]
    simp
  have h2 : HasFDerivAt (fun u : ℝ => ((0 : ℝ), u)) (ContinuousLinearMap.inr ℝ ℝ ℝ) t :=
    hasFDerivAt_prodMk_right 0 t
  rw [h1, (hT.isSymmSndFDerivAt (by simp)).eq, ← h1]
  have h3 := ((hd.clm_apply (differentiableAt_const ((1, 0) : ℝ × ℝ))).hasFDerivAt.comp t h2)
  have h4 := (hk.hasFDerivAt.comp t (hz.hasFDerivAt.comp t h2)).congr_of_eventuallyEq h
  exact congrArg (fun L : ℝ →L[ℝ] ℝ => L 1) (h3.unique h4)

variable {C κ : ℝ} {τ : M → ℝ} {ψ : M → ℂ} {a b : ℂ → ℝ} {t : ℝ}

namespace IsLegendrianFamily

variable (hσ : IsLegendrianFamily α e σ) (h : IsSlabReading α C κ τ ψ a b (σ (0, t)))

include hσ h

/-- The first coordinate is smooth. -/
theorem contDiffAt_fst : ContDiffAt ℝ ∞ (τ ∘ σ) (0, t) :=
  (h.contMDiffAt_fst.self_of_nhds.comp _ (hσ.contMDiff _)).contDiffAt

/-- The second coordinate is smooth. -/
theorem contDiffAt_snd : ContDiffAt ℝ ∞ (ψ ∘ σ) (0, t) :=
  (h.contMDiffAt_snd.self_of_nhds.comp _ (hσ.contMDiff _)).contDiffAt

/-- The curves are Legendrian in the coordinates. -/
theorem eventually_eq_zero : ∀ᶠ p in 𝓝 ((0 : ℝ), t),
    C * fderiv ℝ (τ ∘ σ) p (0, 1) + (a (ψ (σ p)) * (fderiv ℝ (ψ ∘ σ) p (0, 1)).re +
      b (ψ (σ p)) * (fderiv ℝ (ψ ∘ σ) p (0, 1)).im) = 0 := by
  have hc : Tendsto σ (𝓝 (0, t)) (𝓝 (σ (0, t))) := hσ.contMDiff.continuous.continuousAt
  filter_upwards [hc.eventually h.contMDiffAt_fst, hc.eventually h.contMDiffAt_snd,
    hc.eventually h.apply_eq] with p h1 h2 h3
  rw [fderiv_comp_surface_apply h1 hσ.contMDiff, fderiv_comp_surface_apply h2 hσ.contMDiff, ← h3]
  exact hσ.apply_eq_zero p

/-- The second coordinate of the first curve is immersed. -/
theorem fderiv_snd_ne_zero {o : Manifold.Orientation (𝓡 3) M} (hα : IsContactForm o α) :
    fderiv ℝ (ψ ∘ σ) (0, t) (0, 1) ≠ 0 := fun h1 => by
  rw [fderiv_comp_surface_apply h.contMDiffAt_snd.self_of_nhds hσ.contMDiff] at h1
  refine hσ.mfderiv_snd_ne_zero t ((nondegenerate_of_isContactForm hα _).2 _ (hσ.apply_eq_zero _)
    fun w _ => ?_)
  rw [h.extDeriv_eq.self_of_nhds, h1]
  simp

/-- The beginning of the family that belongs to the contact field of a function of the second
coordinate. -/
theorem eventually_contactField [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {f m : M → ℝ} (he : IsContactField α f m e) {F : ℂ → ℝ}
    (hF : ∀ᶠ z in 𝓝 (ψ (σ (0, t))), DifferentiableAt ℝ F z)
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = F (ψ x)) :
    ∀ᶠ u in 𝓝 t, (∀ w : ℂ, κ * ((fderiv ℝ (ψ ∘ σ) (0, u) (1, 0)).re * w.im -
        (fderiv ℝ (ψ ∘ σ) (0, u) (1, 0)).im * w.re) = -fderiv ℝ F (ψ (σ (0, u))) w) ∧
      C * fderiv ℝ (τ ∘ σ) (0, u) (1, 0) = F (ψ (σ (0, u))) -
        (a (ψ (σ (0, u))) * (fderiv ℝ (ψ ∘ σ) (0, u) (1, 0)).re +
          b (ψ (σ (0, u))) * (fderiv ℝ (ψ ∘ σ) (0, u) (1, 0)).im) := by
  have hc : Tendsto (fun u => σ (0, u)) (𝓝 t) (𝓝 (σ (0, t))) :=
    (hσ.contMDiff.continuous.comp (by fun_prop : Continuous fun u : ℝ => ((0 : ℝ), u))).continuousAt
  filter_upwards [hc.eventually h.contMDiffAt_fst, hc.eventually h.contMDiffAt_snd,
    hc.eventually (h.contactField_eq hα he hF hf)] with u h1 h2 h3
  rw [fderiv_comp_surface_apply h1 hσ.contMDiff, fderiv_comp_surface_apply h2 hσ.contMDiff,
    hσ.mfderiv_fst]
  exact h3

/-- **Hamiltonian fields.**  Let `X` be the Hamiltonian field of the function `F` of the second
coordinate.  It is the direction in which the second coordinate begins, and the slope of the first
coordinate changes by the derivative of a function `k`. -/
theorem fderiv_eq_of_hamiltonian [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    (hα : IsContactForm o α) {f m : M → ℝ} (he : IsContactField α f m e) {F k : ℂ → ℝ} {X : ℂ → ℂ}
    (hf : ∀ᶠ x in 𝓝 (σ (0, t)), f x = F (ψ x)) (hκ : κ ≠ 0) (hC : C ≠ 0)
    (hF : ∀ᶠ z in 𝓝 (ψ (σ (0, t))), DifferentiableAt ℝ F z ∧
      (∀ w : ℂ, κ * ((X z).re * w.im - (X z).im * w.re) = -fderiv ℝ F z w) ∧
      F z - (a z * (X z).re + b z * (X z).im) = C * k z)
    (hk : DifferentiableAt ℝ k (ψ (σ (0, t)))) :
    fderiv ℝ (ψ ∘ σ) (0, t) (1, 0) = X (ψ (σ (0, t))) ∧
      fderiv ℝ (fun p => fderiv ℝ (τ ∘ σ) p (0, 1)) (0, t) (1, 0) =
        fderiv ℝ k (ψ (σ (0, t))) (fderiv ℝ (ψ ∘ σ) (0, t) (0, 1)) := by
  have hz := (hσ.contDiffAt_snd h).differentiableAt (by simp)
  have hc : Tendsto (fun u => ψ (σ (0, u))) (𝓝 t) (𝓝 (ψ (σ (0, t)))) :=
    ContinuousAt.comp (g := ψ ∘ σ) (f := fun u : ℝ => ((0 : ℝ), u)) hz.continuousAt (by fun_prop)
  have key : ∀ᶠ u in 𝓝 t, fderiv ℝ (ψ ∘ σ) (0, u) (1, 0) = X (ψ (σ (0, u))) ∧
      fderiv ℝ (τ ∘ σ) (0, u) (1, 0) = k (ψ (σ (0, u))) := by
    filter_upwards [hσ.eventually_contactField h hα he (hF.mono fun z hz => hz.1) hf,
      hc.eventually hF] with u hu hFu
    obtain ⟨-, hX, hk⟩ := hFu
    have h1 : fderiv ℝ (ψ ∘ σ) (0, u) (1, 0) = X (ψ (σ (0, u))) := by
      have h1 := (hu.1 Complex.I).trans (hX Complex.I).symm
      have h2 := (hu.1 1).trans (hX 1).symm
      simp only [Complex.I_re, Complex.I_im, Complex.one_re, Complex.one_im] at h1 h2
      exact Complex.ext (mul_left_cancel₀ hκ (by linear_combination h1))
        (mul_left_cancel₀ hκ (by linear_combination -h2))
    refine ⟨h1, mul_left_cancel₀ hC ?_⟩
    rw [hu.2, h1, hk]
  exact ⟨key.self_of_nhds.1, fderiv_fderiv_eq (contDiffAt_infty.1 (hσ.contDiffAt_fst h) 2) hz hk
    (key.mono fun u hu => hu.2)⟩

/-- **Walls.**  Let a set lie over a curve of the plane that is tangent to Legendrian curves where
their first coordinate is critical.  If the family moves across the curve, then for most values of
the parameter the points with critical first coordinate do not lie in the set. -/
theorem isThinAt_wall {S : Set M} {g : ℂ → ℝ} (hg : ContDiff ℝ ∞ g)
    (hS : ∀ᶠ x in 𝓝 (σ (0, t)), x ∈ S → g (ψ x) = 0 ∧
      ∀ w : ℂ, a (ψ x) * w.re + b (ψ x) * w.im = 0 → fderiv ℝ g (ψ x) w = 0)
    (h0 : g (ψ (σ (0, t))) = 0 →
      fderiv ℝ g (ψ (σ (0, t))) (fderiv ℝ (ψ ∘ σ) (0, t) (1, 0)) ≠ 0) :
    IsThinAt {p | deriv (fun u => τ (σ (p.1, u))) p.2 = 0 ∧ σ p ∈ S} (0, t) := by
  have hz := hσ.contDiffAt_snd h
  have hd : ∀ {p : ℝ × ℝ}, DifferentiableAt ℝ (ψ ∘ σ) p → ∀ w,
      fderiv ℝ (g ∘ ψ ∘ σ) p w = fderiv ℝ g (ψ (σ p)) (fderiv ℝ (ψ ∘ σ) p w) := fun {p} hp w => by
    rw [fderiv_comp p (hg.differentiable (by simp) _) hp]
    rfl
  refine (isThinAt_double_zeros (contDiffAt_infty.1 (hg.contDiffAt.comp _ hz) 2) fun h _ => by
    rw [hd (hz.differentiableAt (by simp))]
    exact h0 h).mono ?_
  filter_upwards [hσ.contMDiff.continuous.continuousAt.eventually hS, hσ.eventually_eq_zero h,
    eventually_deriv_eq (contDiffAt_infty.1 (hσ.contDiffAt_fst h) 2),
    (contDiffAt_infty.1 hz 1).eventually (by simp)] with p hp hp0 hpd hpz hpS
  obtain ⟨hg0, hg1⟩ := hp hpS.2
  refine ⟨hg0, ?_⟩
  rw [hd (hpz.differentiableAt (by simp))]
  refine hg1 _ ?_
  rwa [← hpd.1, show deriv (fun u => (τ ∘ σ) (p.1, u)) p.2 = 0 from hpS.1, mul_zero,
    zero_add] at hp0

end IsLegendrianFamily

end ContactClass
