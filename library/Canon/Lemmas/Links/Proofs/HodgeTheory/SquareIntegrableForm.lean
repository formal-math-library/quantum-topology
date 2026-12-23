import Canon.Lemmas.Links.Proofs.HodgeTheory.KahlerMetric

/-!
# Square-integrable differential forms

A star operator on the global forms of a `HodgeRiemann.ChartAtlas` has a Hilbert space
`HodgeRiemann.HodgeStar.L2` in each degree. A Riemannian metric on a compact manifold has the
Hilbert spaces `Published.Riemannian.SquareIntegrableForm`. This file proves that they agree for the
star operator of a metric on a manifold with the charts of the atlas, and that the star operator of
a Kähler form is of this kind. The charts of an atlas can always be glued to such a manifold.

Not every `HodgeRiemann.HodgeStar` comes from a metric: the zero operator is one. Its Hilbert spaces
are zero, so that they are not spaces of square-integrable forms.

## Main results

* `exists_linearIsometryEquiv`: the Hilbert spaces of a Riemannian metric.
* `exists_linearIsometryEquiv_of_isKahler`: the Hilbert spaces of a Kähler form.
* `isEmpty_linearIsometryEquiv_zeroStar`: the zero operator.
-/

open Bundle HodgeRiemann
open scoped ContDiff InnerProductSpace Manifold

noncomputable section

namespace Published.Links.SquareIntegrableForm

variable {ι : Type} [Fintype ι] {d : ℕ} {X : ChartAtlas ι d}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin (d * 2))) M]
  [IsManifold (𝓡 (d * 2)) ∞ M] [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]
  (R : Realization X M)
  (g : ContMDiffRiemannianMetric (𝓡 (d * 2)) ∞ (EuclideanSpace ℝ (Fin (d * 2)))
    (fun x : M => TangentSpace (𝓡 (d * 2)) x))

/-- **The two Hilbert spaces of square-integrable forms agree.** Let `g` be a Riemannian metric on a
manifold with the charts of the atlas `X`. The Hilbert space `HodgeRiemann.HodgeStar.L2` of the star
operator of `g` is the Hilbert space `Published.Riemannian.SquareIntegrableForm` of `g`, by an
isometry that sends a smooth form to its coefficients in the charts. -/
theorem exists_linearIsometryEquiv (k : ℕ) :
    ∃ e : Published.Riemannian.SquareIntegrableForm g ℝ k ≃ₗᵢ[ℝ] (R.hodgeStar g).L2 k,
      ∀ η : Published.Riemannian.SmoothForm g ℝ k,
        e η = (R.hodgeStar g).incl k (R.formEquiv k η) := by
  let f : Published.Riemannian.SmoothForm g ℝ k ≃ₗ[ℝ] (R.hodgeStar g).Smooth k := R.formEquiv k
  let j : Published.Riemannian.SmoothForm g ℝ k →ₗ[ℝ]
      Published.Riemannian.SquareIntegrableForm g ℝ k :=
    UniformSpace.Completion.toComplL.toLinearMap
  have hf : ∀ η, ‖(R.hodgeStar g).incl k (f η)‖ = ‖j η‖ := fun η => by
    refine (UniformSpace.Completion.norm_coe (f η)).trans
      (Eq.trans ?_ (UniformSpace.Completion.norm_coe η).symm)
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), ← real_inner_self_eq_norm_sq,
      ← real_inner_self_eq_norm_sq]
    exact R.hodgeSign_mul_integral g η η
  exact ⟨f.extendOfIsometry j _ UniformSpace.Completion.denseRange_coe
    UniformSpace.Completion.denseRange_coe hf, f.extendOfIsometry_eq j _ _ _ hf⟩

/-- The Hilbert spaces `HodgeRiemann.HodgeStar.L2` of the star operator of a Kähler form `w` are the
spaces `Published.Riemannian.SquareIntegrableForm` of the Kähler metric, which is `w (u, i v)` in
the charts. -/
theorem exists_linearIsometryEquiv_of_isKahler {w : ι → (Fin d → ℂ) → Form d}
    (hw : X.IsKahler w) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 (d * 2)) ∞ (EuclideanSpace ℝ (Fin (d * 2)))
      (fun x : M => TangentSpace (𝓡 (d * 2)) x),
      (∀ σ z u v, R.metricInChart g σ z u v = Form.bilin (w σ z) u (Complex.I • v)) ∧
      ∀ k, ∃ e : Published.Riemannian.SquareIntegrableForm g ℝ k ≃ₗᵢ[ℝ]
          hw.starField.toHodgeStar.L2 k,
        ∀ η : Published.Riemannian.SmoothForm g ℝ k,
          e η = hw.starField.toHodgeStar.incl k (R.formEquiv k η) := by
  obtain ⟨g, hg⟩ := exists_metric R hw
  exact ⟨g, hg, fun k => hodgeStar_eq R hw hg ▸ exists_linearIsometryEquiv R g k⟩

/-- The Hilbert spaces of a Kähler form on an atlas are those of a metric on the compact manifold
glued from the charts. -/
theorem exists_linearIsometryEquiv_space {w : ι → (Fin d → ℂ) → Form d} (hw : X.IsKahler w) :
    ∃ g : ContMDiffRiemannianMetric (𝓡 (d * 2)) ∞ (EuclideanSpace ℝ (Fin (d * 2)))
      (fun x : Space X => TangentSpace (𝓡 (d * 2)) x),
      ∀ k, Nonempty (Published.Riemannian.SquareIntegrableForm g ℝ k ≃ₗᵢ[ℝ]
        hw.starField.toHodgeStar.L2 k) :=
  (exists_linearIsometryEquiv_of_isKahler (glued X) hw).imp fun _ hg k => (hg.2 k).nonempty

/-- The zero operator as a star operator. -/
def zeroStar (X : ChartAtlas ι d) : HodgeStar X where
  star := 0
  star_mem _ _ _ := zero_mem _
  pairing_comm _ _ _ _ _ := by simp
  pairing_nonneg _ _ _ := by simp [ChartAtlas.integral]

include R in
/-- The Hilbert space of the zero operator in degree zero is not that of the square-integrable
functions, for any metric. -/
theorem isEmpty_linearIsometryEquiv_zeroStar [Nonempty ι] :
    IsEmpty (Published.Riemannian.SquareIntegrableForm g ℝ 0 ≃ₗᵢ[ℝ] (zeroStar X).L2 0) := by
  refine ⟨fun e => ?_⟩
  have h0 : ∀ x : (zeroStar X).L2 0, ‖x‖ = 0 := fun x => by
    refine (zeroStar X).induction (isClosed_eq continuous_norm continuous_const) (fun a => ?_) x
    have h : ⟪(zeroStar X).incl 0 a, (zeroStar X).incl 0 a⟫_ℝ = 0 := by
      rw [HodgeStar.inner_incl]
      simp [zeroStar, ChartAtlas.integral]
    exact norm_eq_zero.2 (inner_self_eq_zero.1 h)
  let u : X.globalGr 0 := ⟨1, X.globalForms.one_mem, fun _ _ => Form.one_mem_gr⟩
  let η : Published.Riemannian.SmoothForm g ℝ 0 := (R.formEquiv 0).symm u
  have h1 : ‖η‖ = 0 := by
    rw [← UniformSpace.Completion.norm_coe, ← e.norm_map, h0]
  have h2 : u = 0 := (R.formEquiv 0).symm.map_eq_zero_iff.1 (norm_eq_zero.1 h1)
  have h3 : (1 : Form d) = 0 :=
    congrFun (congrFun (congrArg Subtype.val h2) (Classical.arbitrary ι)) 0
  have h4 : (Form.monomial ∅ : Form d) ∅ = 0 := by
    rw [Form.monomial_empty, h3]
    rfl
  rw [Form.monomial_apply, if_pos rfl] at h4
  exact one_ne_zero h4

end Published.Links.SquareIntegrableForm
