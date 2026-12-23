/-
The exchange of the two angles of a solid torus reverses orientation.
-/
import Canon.Lemmas.Knot.TubePreserves
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Lemmas.Manifold3.SolidTorusGluing
import Canon.Manifold3.OrientedSurgery

/-!
# The exchange of the angles of a solid torus

* `Published2.SurgeryTori.preserves_neg_of_exchange`: if a map that preserves orientation carries a
solid torus without its core to another one and exchanges the two angles, then one of the two solid
tori is parametrized with and the other against the orientation. -/

open scoped Manifold ContDiff Topology
open Set Manifold Manifold3

namespace Published2.SurgeryTori

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [IsManifold (𝓡 3) ∞ M'] {n n' : ℕ}
  {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) M' n'}

/-- Let `f` preserve orientation and carry the `i`-th solid torus of the tube `T`, without its core,
to the `j`-th solid torus of the tube `T'`, with the angle along the core and the angle of the
meridian disc exchanged.  If the parametrization of the second solid torus preserves orientation,
then that of the first one reverses it. -/
theorem preserves_neg_of_exchange (T : Knot.Tube L) (T' : Knot.Tube L') {i : Fin n} {j : Fin n'}
    {f : M → M'} {o : Orientation (𝓡 3) M} {o' : Orientation (𝓡 3) M'}
    (hf : ∀ (t : ℝ) (w : ℂ), w ≠ 0 → ‖w‖ ≤ 1 →
      MDifferentiableAt (𝓡 3) (𝓡 3) f (T i (t, w)) ∧ o.PreservesAt o' f (T i (t, w)))
    (hswap : ∀ t θ r : ℝ, r ∈ Ioc 0 1 → f (T i (t, r * Complex.exp (θ * Complex.I))) =
      T' j (θ, r * Complex.exp (t * Complex.I)))
    (hT' : (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves o' (T' j)) :
    (Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves (-o) (T i) := by
  set std := Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex
  let x₀ : ℝ × ℂ := (0, -1)
  let A : (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) := angleChange 0 1 1 0
  have hdE : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) expCoord z := fun z =>
    (hasFDerivAt_expCoord z).differentiableAt.mdifferentiableAt
  have hdA : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) A z := fun z =>
    A.differentiableAt.mdifferentiableAt
  have hdT : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T i) z := fun z =>
    ((T.contMDiff_self i) z).mdifferentiableAt (by simp)
  have hdT' : ∀ z, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (T' j) z := fun z =>
    ((T'.contMDiff_self j) z).mdifferentiableAt (by simp)
  have hA : std.PreservesAt (-std) A x₀ := by
    refine Orientation.preservesAt_ofModel_neg_of_det_neg _ ?_
    rw [A.hasFDerivAt.fderiv]
    change LinearMap.det (A : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ)) < 0
    rw [det_angleChange]
    norm_num
  have h1 : (-std).PreservesAt (-o') (T' j ∘ expCoord) (A x₀) :=
    Orientation.preservesAt_neg_neg_iff.2
      ((hT' _).comp (preservesAt_expCoord _) (hdT' _) (hdE _))
  have h2 : std.PreservesAt (-o') ((T' j ∘ expCoord) ∘ A) x₀ :=
    h1.comp hA ((hdT' _).comp _ (hdE _)) (hdA _)
  have hx₀ := hf (expCoord x₀).1 (expCoord x₀).2 (Complex.exp_ne_zero _)
    (by simp [x₀, expCoord, Complex.norm_exp])
  have hev : (T' j ∘ expCoord) ∘ A =ᶠ[𝓝 x₀] f ∘ (T i ∘ expCoord) := by
    have hopen : IsOpen {x : ℝ × ℂ | x.2.re < 0} :=
      isOpen_lt (Complex.continuous_re.comp continuous_snd) continuous_const
    filter_upwards [hopen.mem_nhds (show x₀.2.re < 0 by simp [x₀])] with x hx
    have hexp : ∀ b : ℝ, Complex.exp ((x.2.re : ℂ) + b * Complex.I) =
        (Real.exp x.2.re : ℝ) * Complex.exp (b * Complex.I) := fun b => by
      rw [Complex.exp_add, Complex.ofReal_exp]
    have h3 := hswap x.1 x.2.im (Real.exp x.2.re) ⟨Real.exp_pos _, Real.exp_le_one_iff.2 hx.le⟩
    rw [← hexp, ← hexp, Complex.re_add_im] at h3
    show T' j (expCoord (A x)) = f (T i (x.1, Complex.exp x.2))
    rw [h3]
    congr 1
    simp [A, angleChange_apply, expCoord]
  have h4 : std.PreservesAt (-o') (f ∘ (T i ∘ expCoord)) x₀ := h2.congr_of_eventuallyEq hev
  have h5 : std.PreservesAt (-o) (T i ∘ expCoord) x₀ :=
    Orientation.PreservesAt.of_comp_left (Orientation.preservesAt_neg_neg_iff.2 hx₀.2) h4
      hx₀.1 ((hdT _).comp _ (hdE _))
  exact T.preserves_of_preservesAt i
    ((preservesAt_expCoord x₀).of_comp_right h5 (hdT _) (hdE _))

end Published2.SurgeryTori
