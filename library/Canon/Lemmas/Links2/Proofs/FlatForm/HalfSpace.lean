/-
The norm of forms on hyperbolic 3-space with values in the Lie algebra of `SL(2, ℂ)`, and the square
integrable forms.
-/
import Canon.Lemmas.Hyperbolic.MoebiusAction
import Canon.Lemmas.Links2.Proofs.FlatForm.Equivariant
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.FrameAction
import Canon.Published2.FlatForm.HalfSpace

/-!
# Square integrable forms on hyperbolic 3-manifolds

The proof of the rigidity of hyperbolic structures uses the norm of **Matsushima and Murakami** on
the forms with values in the Lie algebra of `SL(2, ℂ)`, in the coordinates of the upper half-space.
The official norm is that of the forms with values in any representation of `SL(2, ℂ)`, here in the
adjoint representation. The two differ by the factor `q!` for forms of degree `q`, and the square
integrable forms are the same.

## Main results

* `Published2.Links.FlatForm.normSq_toForm`: the two norms.
* `Published2.Links.FlatForm.isSquareIntegrable_iff`: the two notions of a square integrable form.
-/

noncomputable section

open Canon Hyperbolic Topology MeasureTheory
open Canon.EquivariantForm (Form Space upperHalf)
open scoped Manifold MatrixGroups

namespace Published2.Links.FlatForm

attribute [local instance] FlatForm.halfSpaceChart

/-- The adjoint representation of `SL(2, ℂ)`, with the norm that is invariant under the unitary
matrices. -/
def adjointSL : SL(2, ℂ) →* Sl2 →L[ℝ] Sl2 := adjointRep.comp moebius

theorem adjointSL_rescale (g : SL(2, ℂ)) (X : Sl2) :
    adjointSL g (rescale X) = rescale (Sl2.adjoint (UpperHalfSpace3.toIsometryEquiv g) X) := by
  rw [← isometryGroupEquiv_moebius]
  exact adjointRep_rescale _ _

/-- **The norm of Matsushima and Murakami**: the squared norm of the proof
(`Canon.EquivariantForm.normSq`) is `q!` times the official one (`Published2.FlatForm.normSq`), for
all forms of degree `q` and at all points. -/
theorem normSq_toForm {q : ℕ} (α : Form q) (x : Hyperbolic.UpperHalfSpace) :
    Published2.FlatForm.normSq adjointSL (toForm α) x =
      (q.factorial : ℝ)⁻¹ * Canon.EquivariantForm.normSq α x.toOther.toEuclidean := by
  obtain ⟨g, hg, h⟩ : ∃ g : SL(2, ℂ), Canon.EquivariantForm.toBasePoint x.toOther.toEuclidean =
      UpperHalfSpace3.toIsometryEquiv g ∧
      Published2.FlatForm.normSq adjointSL (toForm α) x = (q.factorial : ℝ)⁻¹ *
        ∑ f : Fin q → Fin 3, ‖adjointSL g (toForm α x fun i =>
          (x.t • ![((1 : ℂ), (0 : ℝ)), (Complex.I, 0), (0, 1)] (f i) : ℂ × ℝ))‖ ^ 2 := by
    refine ⟨_, ?_, rfl⟩
    have ht : ((√x.t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 x.t_pos).ne'
    refine (dif_pos x.t_pos).trans (congrArg UpperHalfSpace3.toIsometryEquiv
      (eq_inv_of_mul_eq_one_left (Subtype.ext ?_)))
    change !![((√x.t : ℝ) : ℂ)⁻¹, 0; 0, (((√x.t : ℝ) : ℂ)⁻¹)⁻¹] * !![1, -x.z; 0, 1] *
      !![((√x.t : ℝ) : ℂ), x.z / (√x.t : ℝ); 0, ((√x.t : ℝ) : ℂ)⁻¹] = 1
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, ht]
    ring
  rw [h, Canon.EquivariantForm.normSq, hg]
  refine congrArg _ (Finset.sum_congr rfl fun f _ => ?_)
  rw [← norm_sq_rescale, ← adjointSL_rescale]
  refine congrArg (fun w => ‖adjointSL g (rescale (α _ w))‖ ^ 2) (funext fun i => ?_)
  refine (map_smul real x.t _).trans (congrArg (x.t • ·) ?_)
  generalize f i = j
  ext k
  fin_cases j <;> fin_cases k <;> simp [real_apply]

/-- A family of alternating maps is measurable if its values on a basis are. -/
theorem aestronglyMeasurable_of_basis {X : Type*} [MeasurableSpace X] {μ : Measure X} {q : ℕ}
    {η : X → (ℂ × ℝ) [⋀^Fin q]→L[ℝ] Sl2} (h : ∀ s : Fin q → Fin 3,
      AEStronglyMeasurable (fun x => η x fun i => real.symm (EuclideanSpace.single (s i) 1)) μ) :
    AEStronglyMeasurable η μ := by
  let J : ((ℂ × ℝ) [⋀^Fin q]→L[ℝ] Sl2) →ₗ[ℝ] (Fin q → Fin 3) → Sl2 :=
    { toFun := fun f s => f fun i => real.symm (EuclideanSpace.single (s i) 1)
      map_add' := fun f g => rfl
      map_smul' := fun r f => rfl }
  have hJ : LinearMap.ker J = ⊥ := by
    refine LinearMap.ker_eq_bot.2 fun f g hfg => ContinuousAlternatingMap.toAlternatingMap_injective
      (((EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.map
        real.symm.toLinearEquiv).ext_alternating fun s _ => ?_)
    simp only [Module.Basis.map_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    exact congrFun hfg s
  obtain ⟨K, hK⟩ := J.exists_leftInverse_of_injective hJ
  have hc : Continuous K := K.continuous_of_finiteDimensional
  have h1 : AEStronglyMeasurable (fun x => J (η x)) μ :=
    (aemeasurable_pi_iff.2 fun s => (h s).aemeasurable).aestronglyMeasurable
  have h2 : η = fun x => K (J (η x)) := funext fun x => (LinearMap.congr_fun hK (η x)).symm
  rw [h2]
  exact hc.comp_aestronglyMeasurable h1

/-- The two volumes of hyperbolic 3-space agree. -/
theorem measurePreserving_toOther : MeasurePreserving Hyperbolic.UpperHalfSpace.toOther volume
    UpperHalfSpace3.hyperbolicMeasure := by
  refine ⟨Hyperbolic.UpperHalfSpace.toOther.continuous.measurable, Measure.ext fun s hs => ?_⟩
  have h := Hyperbolic.UpperHalfSpace.toOther.continuous.measurable hs
  rw [Measure.map_apply Hyperbolic.UpperHalfSpace.toOther.continuous.measurable hs,
    ← Hyperbolic.UpperHalfSpace.hyperbolicMeasure_image_toOther h,
    Set.image_preimage_eq _ Hyperbolic.UpperHalfSpace.toOther.surjective]

/-- The two conditions that a form is measurable are equivalent. -/
theorem aestronglyMeasurable_toForm_iff {q : ℕ} (α : Form q) :
    AEStronglyMeasurable (β := (ℂ × ℝ) [⋀^Fin q]→L[ℝ] Sl2) (toForm α) volume ↔
      ∀ u : Fin q → Space, AEStronglyMeasurable (fun v => α v u) (volume.restrict upperHalf) := by
  have he : MeasurableEmbedding Hyperbolic.UpperHalfSpace.toOther :=
    Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.measurableEmbedding
  have h1 (g : Space → Sl2) : AEStronglyMeasurable g (volume.restrict upperHalf) ↔
      AEStronglyMeasurable (fun x : Hyperbolic.UpperHalfSpace => g x.toOther.toEuclidean)
        volume := by
    refine Iff.trans ?_ ((measurePreserving_toOther.aestronglyMeasurable_comp_iff he).trans
      (Canon.EquivariantForm.measurePreserving_toEuclidean.aestronglyMeasurable_comp_iff
        Canon.UpperHalfSpace3.measurableEmbedding_toEuclidean)).symm
    exact ⟨fun h => h.mono_ac (withDensity_absolutelyContinuous _ _),
      fun h => h.mono_ac Canon.EquivariantForm.restrict_absolutelyContinuous_halfMeasure⟩
  simp only [h1]
  constructor
  · intro h u
    have hc : Continuous fun f : (ℂ × ℝ) [⋀^Fin q]→L[ℝ] Sl2 =>
        rescale.symm (f fun i => real.symm (u i)) := by fun_prop
    refine (hc.comp_aestronglyMeasurable h).congr (ae_of_all _ fun x => ?_)
    refine (rescale.symm_apply_apply _).trans (congrArg (α _) (funext fun i => ?_))
    exact real.apply_symm_apply (u i)
  · intro h
    refine aestronglyMeasurable_of_basis fun s => ?_
    refine (rescale.continuous.comp_aestronglyMeasurable
      (h fun i => EuclideanSpace.single (s i) 1)).congr (ae_of_all _ fun x => ?_)
    exact congrArg (fun w => rescale (α _ w)) (funext fun i => (real.apply_symm_apply _).symm)

/-- The two integrals of the squared norm are finite for the same sets. -/
theorem lintegral_normSq_lt_top_iff {q : ℕ} (α : Form q) (Ω : Set UpperHalfSpace3) :
    ∫⁻ x in Hyperbolic.UpperHalfSpace.toOther ⁻¹' Ω,
        ENNReal.ofReal (Published2.FlatForm.normSq adjointSL (toForm α) x) < ⊤ ↔
      ∫⁻ p in Ω, ENNReal.ofReal (Canon.EquivariantForm.normSq α p.toEuclidean)
        ∂UpperHalfSpace3.hyperbolicMeasure < ⊤ := by
  have hq : 0 < (q.factorial : ℝ)⁻¹ := by positivity
  simp only [normSq_toForm, ENNReal.ofReal_mul hq.le]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    measurePreserving_toOther.setLIntegral_comp_preimage_emb
      Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.measurableEmbedding
      fun p => ENNReal.ofReal (Canon.EquivariantForm.normSq α p.toEuclidean)]
  have h0 : ENNReal.ofReal (q.factorial : ℝ)⁻¹ ≠ 0 := (ENNReal.ofReal_pos.2 hq).ne'
  rw [ENNReal.mul_lt_top_iff]
  refine ⟨?_, fun h => .inl ⟨ENNReal.ofReal_lt_top, h⟩⟩
  rintro (⟨-, h⟩ | h | h)
  exacts [h, (h0 h).elim, h ▸ ENNReal.zero_lt_top]

/-- **Square integrable forms**: a form is square integrable on the quotient by a group of
isometries in the sense of the proof (`Canon.EquivariantForm.IsSquareIntegrable`) if and only if it
is in the official sense (`Published2.FlatForm.IsSquareIntegrable`), for all forms and for every
group of matrices that does not contain `-1`. -/
theorem isSquareIntegrable_iff (G : Subgroup SL(2, ℂ)) (hG : (-1 : SL(2, ℂ)) ∉ G) {q : ℕ}
    (α : Form q) : Canon.EquivariantForm.IsSquareIntegrable (otherGroup (G.map moebius)) α ↔
      Published2.FlatForm.IsSquareIntegrable adjointSL G (toForm α) := by
  have h1 : Canon.EquivariantForm.IsEquivariant (otherGroup (G.map moebius)) α ↔
      Published2.FlatForm.IsEquivariant 𝓘(ℝ, ℂ × ℝ) (adjointSL.comp G.subtype) (toForm α) := by
    have := isEquivariant_iff (moebius.comp G.subtype) (fun _ _ => rfl) α
    rwa [MonoidHom.range_comp, Subgroup.range_subtype] at this
  obtain ⟨e, he⟩ : ∃ e : G ≃ otherGroup (G.map moebius), ∀ (g : G) (x : Hyperbolic.UpperHalfSpace),
      Hyperbolic.UpperHalfSpace.toOther (g • x) = e g • x.toOther := by
    refine ⟨Equiv.ofBijective (fun g => ⟨isometryGroupEquiv (moebius g), moebius g, ⟨g, g.2, rfl⟩,
      rfl⟩) ⟨fun g g' h => ?_, ?_⟩, fun g x => (isometryGroupEquiv_apply (moebius g) x).symm⟩
    · have h2 : moebius (g⁻¹ * g' : G).1 = 1 := by
        have h3 : moebius g.1 = moebius g'.1 :=
          isometryGroupEquiv.injective (congrArg Subtype.val h)
        rw [Subgroup.coe_mul, Subgroup.coe_inv, map_mul, map_inv, h3, inv_mul_cancel]
      rcases (moebius_eq_one_iff _).1 h2 with h3 | h3
      · exact inv_mul_eq_one.1 (Subtype.ext h3)
      · exact (hG (h3 ▸ (g⁻¹ * g').2)).elim
    · rintro ⟨_, _, ⟨g, hg, rfl⟩, rfl⟩
      exact ⟨⟨g, hg⟩, rfl⟩
  constructor
  · rintro ⟨ha, hb, Ω, hΩ, hc⟩
    refine ⟨h1.1 ha, (aestronglyMeasurable_toForm_iff α).2 hb, _, hΩ.preimage_of_equiv
      measurePreserving_toOther.quasiMeasurePreserving e.symm.bijective fun γ x => ?_,
      (lintegral_normSq_lt_top_iff α Ω).2 hc⟩
    rw [he, Equiv.apply_symm_apply]
  · rintro ⟨ha, hb, F, hF, hc⟩
    have hF' : Hyperbolic.UpperHalfSpace.toOther ⁻¹'
        (Hyperbolic.UpperHalfSpace.toOther.symm ⁻¹' F) = F := by
      ext x
      simp
    refine ⟨h1.2 ha, (aestronglyMeasurable_toForm_iff α).1 hb,
      Hyperbolic.UpperHalfSpace.toOther.symm ⁻¹' F,
      hF.preimage_of_equiv ?_ e.bijective fun γ x => ?_,
      (lintegral_normSq_lt_top_iff α _).1 (by rwa [hF'])⟩
    · exact (measurePreserving_toOther.symm
        Hyperbolic.UpperHalfSpace.toOther.toHomeomorph.toMeasurableEquiv).quasiMeasurePreserving
    · rw [IsometryEquiv.symm_apply_eq, he, IsometryEquiv.apply_symm_apply]

end Published2.Links.FlatForm

end
