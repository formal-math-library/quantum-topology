/-
Maps of a closed surface to the circle and the symplectic lattice.
-/
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.GroupMaps
import Canon.Lemmas.FurtherProofs.PropertyP.Surfaces.Proofs.Genus

/-!
# Maps of a closed surface to the circle

The classes of maps of a closed oriented surface of genus `n` to the circle are determined by `2n`
winding numbers.  So a map of the symplectic lattice to them is onto if it carries the symplectic
form to a bilinear form on the classes.

## Main results

* `FurtherProofs.PropertyP.contMDiff_of_mul_exp_eq`
* `FurtherProofs.PropertyP.surjective_of_form`
-/

open Set Function Topology Bruschlinsky
open Surface.Johnson (Homology form)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherProofs.PropertyP

/-- A continuous angle between two smooth maps to the complex numbers without zeros is smooth. -/
theorem contMDiff_of_mul_exp_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {g h : M → ℂ} (hg : ContMDiff J 𝓘(ℝ, ℂ) ∞ g)
    (hh : ContMDiff J 𝓘(ℝ, ℂ) ∞ h) (h0 : ∀ x, g x ≠ 0) {u : M → ℝ} (hu : Continuous u)
    (hgh : ∀ x, g x * Complex.exp (u x * Complex.I) = h x) : ContMDiff J 𝓘(ℝ, ℝ) ∞ u := by
  intro x₀
  let q : ℂ × ℂ → ℂ := fun p => p.2 * p.1⁻¹ * Complex.exp (-(u x₀ * Complex.I))
  have hqu : ∀ x, q (g x, h x) = Complex.exp ((u x - u x₀ : ℝ) * Complex.I) := fun x => by
    simp only [q]
    rw [← hgh, mul_comm (g x), mul_inv_cancel_right₀ (h0 x), ← Complex.exp_add]
    push_cast
    ring_nf
  have hq : ContDiffAt ℝ ∞ q (g x₀, h x₀) :=
    (contDiffAt_snd.mul (contDiffAt_fst.inv (h0 x₀))).mul contDiffAt_const
  have hlog : ContDiffAt ℝ ∞ Complex.log (q (g x₀, h x₀)) :=
    (Complex.contDiffAt_log (by simp [hqu])).restrict_scalars ℝ
  have hu' : ContDiffAt ℝ ∞ (fun p => u x₀ + (Complex.log (q p)).im) (g x₀, h x₀) :=
    contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp _ (hlog.comp _ hq))
  refine (hu'.contMDiffAt.comp x₀ ((hg x₀).prodMk_space (hh x₀))).congr_of_eventuallyEq ?_
  filter_upwards [(hu.tendsto x₀).eventually (Ioo_mem_nhds (sub_lt_self _ Real.pi_pos)
    (lt_add_of_pos_right _ Real.pi_pos))] with x hx
  have := Complex.log_exp (x := (u x - u x₀ : ℝ) * Complex.I) (by simp; linarith [hx.1])
    (by simp; linarith [hx.2])
  simp only [comp_apply, hqu, this, Complex.im_ofReal_mul, Complex.I_im]
  ring

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [PathConnectedSpace S] {n : ℕ} {P : H1 S →ₗ[ℤ] H1 S →ₗ[ℤ] ℤ}

/-- A map of the lattice to the classes that keeps the forms is onto, and its image detects the
classes. -/
theorem surjective_of_form (hS : Surface.IsOfType S n 0 0) {M : Homology n →ₗ[ℤ] H1 S}
    (hM : ∀ v w, P (M v) (M w) = form v w) :
    Surjective M ∧ ∀ z, (∀ p, P z (M (Finsupp.single p 1)) = 0) → z = 0 := by
  have := ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 2)) S
  obtain ⟨x⟩ := (inferInstance : Nonempty S)
  obtain ⟨E⟩ := nonempty_fundamentalGroup_mulEquiv hS x
  let f : H1 S →ₗ[ℤ] (Fin n ⊕ Fin n → ℤ) := LinearMap.pi fun p => P.flip (M (Finsupp.single p 1))
  have hf (t) : ∃ v, f (M v) = t :=
    (exists_form_single_eq t).imp fun v hv => funext fun p => (hM _ _).trans (hv p)
  let N : H1 S →ₗ[ℤ] (Fin n ⊕ Fin n → ℤ) := LinearMap.pi fun p =>
    ((loopPairing x).flip (.ofMul (.of (E.symm (PresentedGroup.of p))))).toIntLinearMap
  have hN : Injective N := (injective_iff_map_eq_zero N).2 fun u hu => by
    obtain ⟨d, rfl⟩ := cls_surjective u
    refine cls_eq_zero_iff.2 (isNull_of_loopDegree_eq_one x ?_)
    have h1 : (loopDegree x d).comp (E.symm.toMonoidHom.comp
        (PresentedGroup.mk {Surface.surfaceRelator n})) = 1 :=
      FreeGroup.ext_hom _ _ fun p => congrArg Multiplicative.ofAdd (congrFun hu p)
    refine MonoidHom.ext fun a => ?_
    obtain ⟨w, hw⟩ := PresentedGroup.mk_surjective _ (E a)
    have h2 := DFunLike.congr_fun h1 w
    rwa [MonoidHom.comp_apply, MonoidHom.comp_apply, hw,
      show E.symm.toMonoidHom (E a) = a from E.symm_apply_apply a] at h2
  have hinj : Injective f := OrzechProperty.injective_of_surjective_of_injective N f hN fun t =>
    ⟨_, (hf t).choose_spec⟩
  exact ⟨fun u => (hf (f u)).imp fun v hv => hinj hv,
    fun z hz => hinj ((funext hz).trans (map_zero f).symm)⟩

end FurtherProofs.PropertyP
