/-
The contact form from which the freezing of a contact pair starts.
-/
import Canon.Lemmas.Manifold.OneFormBracket
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.CommonField
import Canon.Lemmas.FurtherProofs.TautFoliation.Freeze.SteepChart

/-!
# The first form of a contact pair

Let `α` be the positive form of a contact pair over `β`.  For small `t > 0` the form `α + t β` is a
contact form too, and `α` is positive on the kernel of its differential.  As the manifold is
compact, this kernel and any given field on which `α` is positive lie in the cones of `α` for some
number.

## Main results

* `FurtherProofs.TautFoliation.eventually_isContactForm_add_smul`: small changes of contact forms.
* `FurtherProofs.TautFoliation.exists_mem_coneAt`: fields in cones.
* `FurtherProofs.TautFoliation.IsContactPair.exists_isContactForm`: the form.
-/

open Set Module
open GaugeAnalysis.ContactExistence
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherProofs.TautFoliation

variable {M E : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {o : Manifold.Orientation (𝓡 3) M}
  {β α α' : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ} {e : M → E}
  {X : M → EuclideanSpace ℝ (Fin 3)}

/-- Small changes of a contact form are contact forms. -/
theorem eventually_isContactForm_add_smul (hα : Manifold3.IsContactForm o α)
    (hβ : Manifold.IsSmoothForm (𝓡 3) β) :
    ∀ᶠ t in 𝓝 (0 : ℝ), Manifold3.IsContactForm o (α + t • β) := by
  have key : ∀ y ∈ (univ : Set M), ∀ᶠ p : ℝ × M in 𝓝 (0, y),
      IsPositiveAt o (contactVolume (α + p.1 • β)) p.2 := by
    intro x₀ _
    obtain ⟨b₀, h₀⟩ := exists_positive_basis o x₀
    have hc {Ω : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 3]→L[ℝ] ℝ}
        (hΩ : Manifold.IsSmoothForm (𝓡 3) Ω) : ContinuousAt (fun p : ℝ × M => Ω p.2 fun i =>
          tangentCoordChange (𝓡 3) x₀ p.2 p.2 (frame b₀ i)) (0, x₀) :=
      ContinuousAt.comp (f := Prod.snd) (x := ((0 : ℝ), x₀))
        (continuousAt_apply_frame hΩ x₀ (frame b₀)) continuousAt_snd
    have h₁ := ((hc (isSmoothForm_contactVolume hα.1)).add (continuousAt_fst.mul
      (hc (isSmoothForm_crossTerm hα.1 hβ)))).add ((continuousAt_fst.pow 2).mul
        (hc (isSmoothForm_contactVolume hβ)))
    have h₂ := h₁.eventually (lt_mem_nhds (a := (0 : ℝ)) (by
      have h₃ := apply_frame_self (contactVolume α) x₀ (frame b₀)
      change 0 < _ + (0 : ℝ) * _ + (0 : ℝ) ^ 2 * _
      rw [zero_pow two_ne_zero, zero_mul, zero_mul, add_zero, add_zero]
      exact (hα.2 x₀ b₀ h₀).trans_eq h₃.symm))
    filter_upwards [h₂, continuousAt_snd.eventually (eventually_exists_positive_frame x₀ h₀)]
      with p hp ⟨b, hb, hbe⟩
    rw [isPositiveAt_iff _ hb, contactVolume_add_smul hα.1 hβ, funext hbe]
    exact hp
  filter_upwards [isCompact_univ.eventually_forall_of_forall_eventually
    (P := fun t x => IsPositiveAt o (contactVolume (α + t • β)) x) key] with t ht
  exact ⟨hα.1.add (hβ.const_smul t), fun x => ht x (mem_univ x)⟩

/-- A field on which a one-form is positive lies in some of its cones. -/
theorem exists_mem_coneAt (hα : Manifold.IsSmoothForm (𝓡 3) α) (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXα : ∀ x, 0 < α x ![X x]) : ∃ c > 0, ∀ x, X x ∈ coneAt α e c x := by
  have h₁ : Continuous fun x => α x ![X x] := (hα.contMDiff_apply_vectorField hX).continuous
  let N (x : M) : E := mfderiv (𝓡 3) 𝓘(ℝ, E) e x (X x)
  have h₂ : Continuous N :=
    (continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).continuous).comp
      ((he.continuous_tangentMap (by simp)).comp hX.continuous)
  have h₀ (x : M) : 0 < ‖N x‖ + 1 := by positivity
  obtain ⟨c, hc, h⟩ := isCompact_univ.exists_forall_le' (a := 0)
    (h₁.div (h₂.norm.add continuous_const) fun x => (h₀ x).ne').continuousOn
    fun x _ => div_pos (hXα x) (h₀ x)
  refine ⟨c, hc, fun x => ?_⟩
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hc.le).trans
    ((le_div_iff₀ (h₀ x)).1 (h x (mem_univ x)))

variable [T2Space M]

/-- **The first form.**  A field on which the positive form `α` of a contact pair is positive and
the kernel of the differential of some contact form lie in the same cones of `α`. -/
theorem IsContactPair.exists_isContactForm (h : IsContactPair o β α α')
    (he : ContMDiff (𝓡 3) 𝓘(ℝ, E) ∞ e)
    (hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 3) M))
    (hXα : ∀ x, 0 < α x ![X x]) :
    ∃ l : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ, ∃ c > 0, Manifold3.IsContactForm o l ∧
      ∀ x, 0 < l x ![X x] ∧ X x ∈ coneAt α e c x ∧ reebAt l x ⊆ coneAt α e c x := by
  have hα := h.isContactForm
  have h₁ : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ x ∈ (univ : Set M), 0 < α x ![X x] + t * β x ![X x] :=
    isCompact_univ.eventually_forall_of_forall_eventually fun x _ => by
      have h₂ : Continuous fun p : ℝ × M => α p.2 ![X p.2] + p.1 * β p.2 ![X p.2] :=
        ((hα.1.contMDiff_apply_vectorField hX).continuous.comp continuous_snd).add
          (continuous_fst.mul ((h.isSmoothForm.contMDiff_apply_vectorField hX).continuous.comp
            continuous_snd))
      exact h₂.continuousAt.eventually (lt_mem_nhds (by simpa using hXα x))
  obtain ⟨t, ht, h₂, h₃⟩ := (eventually_mem_nhdsWithin.and ((Filter.Eventually.and h₁
    (eventually_isContactForm_add_smul hα h.isSmoothForm)).filter_mono
      (nhdsWithin_le_nhds (s := Ioi 0)))).exists
  let l := α + t • β
  have hl (x : M) : IsPositiveAt o (Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α
      (Manifold.extDeriv (𝓡 3) l)) x := by
    intro b hb
    have hv : frame b = ![frame b 0, frame b 1, frame b 2] := by
      funext i
      fin_cases i <;> rfl
    have h₄ := hα.2 x b hb
    have h₅ := h.isPositiveAt x b hb
    change 0 < Manifold.wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) α (Manifold.extDeriv (𝓡 3) α) x
      (frame b) at h₄
    rw [hv, Manifold.wedgeOne_apply_two] at h₄ h₅ ⊢
    rw [Manifold.extDeriv_add hα.1 (h.isSmoothForm.const_smul t), Manifold.extDeriv_smul]
    simp only [Pi.add_apply, Pi.smul_apply, ContinuousAlternatingMap.add_apply,
      ContinuousAlternatingMap.smul_apply, ContinuousLinearMap.mul_apply', smul_eq_mul] at h₄ h₅ ⊢
    have := mul_pos ht h₅
    linarith
  obtain ⟨R, hR, hRl⟩ := exists_field_of_isPositiveAt h₃.1.extDeriv hl h₃.2
  obtain ⟨c₁, hc₁, h₄⟩ := exists_mem_coneAt hα.1 he hX hXα
  obtain ⟨c₂, hc₂, h₅⟩ := exists_mem_coneAt hα.1 he hR fun x => (hRl x).2.1
  refine ⟨l, min c₁ c₂, lt_min hc₁ hc₂, h₃, fun x => ⟨h₂ x (mem_univ x),
    coneAt_subset (min_le_left _ _) (h₄ x), fun v hv => coneAt_subset (min_le_right _ _) ?_⟩⟩
  have h₆ : Manifold.wedgeOneAt (E := Space3) (ContinuousLinearMap.mul ℝ ℝ) (l x)
      (Manifold.extDeriv (𝓡 3) l x) ≠ 0 := fun h₀ => by
    obtain ⟨b, hb⟩ := exists_positive_basis o x
    exact (h₃.2 x b hb).ne' (DFunLike.congr_fun h₀ _)
  rw [eq_smul_of_wedgeOneAt_ne_zero h₆ hv.2 (hRl x).1 (hRl x).2.2.ne']
  exact smul_mem_coneAt (div_pos hv.1 (hRl x).2.2).le (h₅ x)

end FurtherProofs.TautFoliation
