/-
Change of the manifold of Floer cohomology by an exact symplectomorphism.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Bounds.Confinement
import Canon.Lemmas.HeegaardFloer.NearlySymmetricTransport
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.EnergyConfinement
import Canon.Lemmas.FurtherProofs.SeidelSmith.Suspension.TamedCutoff

/-!
# Change of the manifold

An exact symplectomorphism between Kähler submanifolds carries holomorphic discs to holomorphic
discs for the structures that it intertwines.  These need not be the complex structures far out, as
no condition at infinity is put on the map.  The discs do not see this: with their boundaries they
stay in a bounded set.

## Main results

* `SeidelSmith.symplecticForm_eq_of_exact`: exact maps of manifolds are symplectic.
* `SeidelSmith.norm_sq_disc_le`: the discs stay in a bounded set.
* `SeidelSmith.exists_isTamedStructure_pullback`: the change of the manifold.
-/

open Set Metric HeegaardFloer EmbeddedKahler Function
open HeegaardFloer.NearlySymmetricTransport (transport intertwines_transport)
open scoped Manifold ContDiff Topology InnerProductSpace

noncomputable section

namespace SeidelSmith

section Chart

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {M : Type*} [TopologicalSpace M]
  [ChartedSpace V M] [IsManifold 𝓘(ℝ, V) ∞ M] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {f : M → F} (hf : ContMDiff 𝓘(ℝ, V) 𝓘(ℝ, F) ∞ f) (x₀ : M) {y : V}
  (hy : y ∈ (extChartAt 𝓘(ℝ, V) x₀).target)
include hf hy

/-- A smooth map is smooth in a chart. -/
private theorem contDiffAt_comp_extChartAt_symm :
    ContDiffAt ℝ ∞ (f ∘ (extChartAt 𝓘(ℝ, V) x₀).symm) y :=
  (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm x₀))).contDiffAt
    ((isOpen_extChartAt_target x₀).mem_nhds hy)

/-- The derivative of a map of a manifold, read in a chart. -/
private theorem fderiv_comp_extChartAt_symm_apply (v : V) :
    fderiv ℝ (f ∘ (extChartAt 𝓘(ℝ, V) x₀).symm) y v =
      mfderiv 𝓘(ℝ, V) 𝓘(ℝ, F) f ((extChartAt 𝓘(ℝ, V) x₀).symm y)
        (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, V) (extChartAt 𝓘(ℝ, V) x₀).symm y v) := by
  rw [← mfderiv_eq_fderiv, mfderiv_comp y ((hf _).mdifferentiableAt (by simp))
    (((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hy)).mdifferentiableAt (by simp))]
  rfl

end Chart

variable {E E' : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup E'] [InnerProductSpace ℂ E'] {d : ℕ}
  {M : Type*} [TopologicalSpace M] [ChartedSpace (Fin d → ℂ) M]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M]

/-- **Exact maps are symplectic.**  If the pullbacks of the Liouville forms to two maps of a
manifold differ by the differential of a function, the pullbacks of the symplectic forms agree. -/
theorem symplecticForm_eq_of_exact {f : M → E} {f' : M → E'} {k : M → ℝ}
    (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ f) (hf' : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E') ∞ f')
    (hk : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k)
    (h : ∀ (p : M) (v : Fin d → ℂ), liouvilleForm (f' p) (differentialAt (d := d) f' p v) -
      liouvilleForm (f p) (differentialAt (d := d) f p v) = derivAt k p v)
    (p : M) (v w : Fin d → ℂ) :
    symplecticForm (differentialAt f' p v) (differentialAt f' p w) =
      symplecticForm (differentialAt f p v) (differentialAt f p w) := by
  set φ := extChartAt 𝓘(ℝ, Fin d → ℂ) p
  have hp : φ p ∈ φ.target := mem_extChartAt_target p
  have h2 : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.2 le_top
  have h1 := im_inner_eq_of_exact ((contDiffAt_comp_extChartAt_symm hf p hp).of_le h2)
    ((contDiffAt_comp_extChartAt_symm hf' p hp).of_le h2)
    ((contDiffAt_comp_extChartAt_symm hk p hp).of_le h2) ?_ v w
  · have h3 := ((hf p).mdifferentiableAt (by simp)).mfderiv
    have h4 := ((hf' p).mdifferentiableAt (by simp)).mfderiv
    rw [modelWithCornersSelf_coe, range_id, fderivWithin_univ] at h3 h4
    rw [differentialAt, differentialAt, h3, h4]
    exact h1
  · filter_upwards [(isOpen_extChartAt_target p).mem_nhds hp] with y hy ξ
    rw [fderiv_comp_extChartAt_symm_apply hf p hy, fderiv_comp_extChartAt_symm_apply hf' p hy,
      fderiv_comp_extChartAt_symm_apply hk p hy]
    exact h (φ.symm y) _

omit [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M] in
/-- **Confinement of holomorphic discs by energy.**  Let the pullback of the symplectic form to a
map `f` tame the structures `J`, and let `f` carry them to multiplication by `i` where
`a < ‖f‖² < a + 1`.  Holomorphic discs with boundary where `‖f‖² < a` lie where `‖f‖² ≤ a`. -/
theorem norm_sq_disc_le {f : M → E} (hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E) ∞ f)
    {J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M} {a : ℝ}
    (hJ : ∀ s ∈ Icc (0 : ℝ) 1, ∀ (p : M) (v : Fin d → ℂ), v ≠ 0 →
      0 < symplecticForm (differentialAt f p v) (differentialAt f p (J s p v)))
    (hol : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p : M, a < ‖f p‖ ^ 2 → ‖f p‖ ^ 2 < a + 1 → ∀ v : Fin d → ℂ,
      differentialAt f p (J s p v) = Complex.I • differentialAt f p v)
    {u : C(closedBall (0 : ℂ) 1, M)} (hu : IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u)
    (hb : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → ‖f (u z)‖ ^ 2 < a)
    (z : closedBall (0 : ℂ) 1) : ‖f (u z)‖ ^ 2 ≤ a := by
  have he : ∀ z : closedBall (0 : ℂ) 1, diskExtension u z = u z := fun z => dif_pos z.2
  have hfd : ∀ z ∈ ball (0 : ℂ) 1, ∀ ξ, fderiv ℝ (f ∘ diskExtension u) z ξ =
      differentialAt f (diskExtension u z)
        (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, Fin d → ℂ) (diskExtension u) z ξ) := fun z hz ξ => by
    rw [← mfderiv_eq_fderiv, mfderiv_comp z ((hf _).mdifferentiableAt (by simp))
      ((hu.1.contMDiffAt (isOpen_ball.mem_nhds hz)).mdifferentiableAt (by simp))]
    rfl
  have hz := norm_sq_le_of_im_inner_pos (v := f ∘ diskExtension u) (a := a) ?_ ?_ ?_ ?_ ?_ z.2
  · rwa [comp_apply, he] at hz
  · refine hf.continuous.comp_continuousOn (continuousOn_iff_continuous_domRestrict.2 ?_)
    exact u.continuous.congr fun z => (he z).symm
  · exact (contMDiffOn_iff_contDiffOn.1 (hf.comp_contMDiffOn hu.1)).of_le
      (WithTop.coe_le_coe.2 le_top)
  · intro z hz
    have h := hb ⟨z, sphere_subset_closedBall hz⟩ (mem_sphere_zero_iff_norm.1 hz)
    rwa [← he] at h
  · intro z hz h0
    have h1 := MultiplicityPositive.stripCoordinate_mem_Icc hz
    rw [hfd z hz, hfd z hz, hu.2 z hz]
    refine hJ _ h1 _ _ fun hw => h0 (ContinuousLinearMap.ext fun ξ => ?_)
    have h2 : fderiv ℝ (f ∘ diskExtension u) z 1 = 0 := by
      rw [hfd z hz, hw, map_zero]
    have h3 : fderiv ℝ (f ∘ diskExtension u) z Complex.I = 0 := by
      rw [hfd z hz, hu.2 z hz, hw]
      exact (congrArg (differentialAt f _) (map_zero (J _ _))).trans (map_zero _)
    have h4 : ξ = ξ.re • (1 : ℂ) + ξ.im • Complex.I := by simp
    rw [h4, map_add, map_smul, map_smul, h2, h3]
    simp
  · intro z hz h1 h2
    rw [hfd z hz, hfd z hz, hu.2 z hz]
    exact hol _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ h1 h2 _

variable [FiniteDimensional ℂ E'] {M' : Type*} [TopologicalSpace M']
  [ChartedSpace (Fin d → ℂ) M'] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ M'] {ι : M → E} {ι' : M' → E'}

/-- **Change of the manifold by an exact symplectomorphism**, with no condition at infinity: a
path that is tamed and `i` off a compact set has a counterpart of the same kind with the same
discs. -/
theorem exists_isTamedStructure_pullback (hι : IsKahlerEmbedding (d := d) ι)
    (hι' : IsKahlerEmbedding (d := d) ι')
    (g : M ≃ₘ^∞⟮𝓘(ℝ, Fin d → ℂ), 𝓘(ℝ, Fin d → ℂ)⟯ M') {k : M → ℝ}
    (hk : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ k)
    (hg : ∀ (p : M) (v : Fin d → ℂ), liouvilleForm (ι' (g p))
      (differentialAt (d := d) (fun p => ι' (g p)) p v) - liouvilleForm (ι p)
        (differentialAt (d := d) ι p v) = derivAt k p v)
    {K' : Set M'} (hK' : IsCompact K') {J' : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M'}
    (hJ' : IsTamedStructure ι' K' J') {L : Set M'} (hL : IsCompact L) :
    ∃ (J : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) M) (K O : Set M), IsCompact K ∧
      IsTamedStructure ι K J ∧ IsOpen O ∧
      (∀ s ∈ Icc (0 : ℝ) 1, ∀ p ∈ O, ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
        J' s (g p) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p v) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p (J s p v)) ∧
      (∀ u : C(closedBall (0 : ℂ) 1, M'), IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J' u →
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → u z ∈ L) → ∀ z, u z ∈ g '' O) ∧
      ∀ u : C(closedBall (0 : ℂ) 1, M), IsHolomorphicDisk 𝓘(ℝ, Fin d → ℂ) J u →
        (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → g (u z) ∈ L) → ∀ z, u z ∈ O := by
  have hs' := hι'.1.contMDiff
  have hf : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, E') ∞ fun p => ι' (g p) := hs'.comp g.contMDiff
  have hω := symplecticForm_eq_of_exact hι.1.contMDiff hf hk hg
  have hD : ∀ (p : M) (v : Fin d → ℂ), differentialAt (d := d) (fun p => ι' (g p)) p v =
      differentialAt ι' (g p) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p v) := fun p v =>
    ContinuousLinearMap.ext_iff.1 (mfderiv_comp p ((hs' _).mdifferentiableAt (by simp))
      (g.mdifferentiable (by simp) p)) v
  have hJ₁ : ModuliTransport.Intertwines g (transport g.symm J') J' :=
    (intertwines_transport g.symm J').symm
  obtain ⟨R, hR, hRLK⟩ := ((hL.union hK').image hs'.continuous).isBounded.exists_pos_norm_lt
  have hlt : ∀ q ∈ L ∪ K', ‖ι' q‖ < R := fun q hq => hRLK _ (mem_image_of_mem ι' hq)
  have hρ : ContMDiff 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, ℝ) ∞ fun p => R ^ 2 + 2 - ‖ι' (g p)‖ ^ 2 :=
    (contDiff_const.sub (contDiff_norm_sq ℂ)).contMDiff.comp hf
  obtain ⟨J, hJ, hJJ₁⟩ := exists_isTamedStructure_of_pos hι
    (ModuliTransport.isAlmostComplexPath_of_intertwines (intertwines_transport g.symm J')
      hJ'.isAlmostComplexPath) (fun s hs p v hv => by
        refine (hJ'.pos s hs (g p) _ fun h => hv (ModuliTransport.mfderiv_injective g p
          (h.trans (map_zero _).symm))).trans_eq ?_
        rw [← hJ₁ s p v]
        exact (congrArg₂ symplecticForm (hD p v) (hD p _)).symm.trans (hω p v _)) hρ
  have hO : ∀ s ∈ Icc (0 : ℝ) 1, ∀ p, ‖ι' (g p)‖ ^ 2 < R ^ 2 + 1 →
      ∀ v : TangentSpace 𝓘(ℝ, Fin d → ℂ) p,
        J' s (g p) (mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p v) =
          mfderiv 𝓘(ℝ, Fin d → ℂ) 𝓘(ℝ, Fin d → ℂ) g p (J s p v) := fun s hs p hp v => by
    rw [hJJ₁ s hs p (by linarith)]
    exact (hJ₁ s p v).symm
  refine ⟨J, _, {p | ‖ι' (g p)‖ ^ 2 < R ^ 2 + 1}, ?_, hJ,
    isOpen_lt (hf.continuous.norm.pow 2) continuous_const,
    fun s hs p hp => hO s hs p (mem_ofPred.1 hp), fun u hu hb z => ?_,
    fun u hu hb z => ?_⟩
  · have : ProperSpace E' := FiniteDimensional.proper_rclike ℂ E'
    have h1 : IsCompact {y : E' | 0 ≤ R ^ 2 + 2 - ‖y‖ ^ 2} := by
      refine (isCompact_closedBall (0 : E') (R + 2)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_const.sub (continuous_norm.pow 2))) fun y hy => ?_
      rw [mem_closedBall_zero_iff]
      refine le_of_sq_le_sq ?_ (by linarith)
      nlinarith [mem_ofPred.1 hy]
    exact ((⟨hι'.1.isEmbedding, hι'.2.1⟩ : Topology.IsClosedEmbedding ι').comp
      g.toHomeomorph.isClosedEmbedding).isCompact_preimage h1
  · have h := FurtherTheory.SymplecticKhovanov.norm_disc_le (R := R)
      (fun p => ((hs' p).mdifferentiableAt (by simp)).hasMFDerivAt) hι'.2.2 hu.1
      (fun z hz h => (hu.2 z hz).trans ?_) (fun z hz => (hlt _ (Or.inl (hb z hz))).le) z
    · refine ⟨g.symm (u z), mem_ofPred.2 ?_, g.apply_symm_apply _⟩
      rw [g.apply_symm_apply]
      exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_lt (lt_add_one _)
    · rw [hJ'.eq_complexStructure _ (MultiplicityPositive.stripCoordinate_mem_Icc hz) _ fun h1 =>
        (hlt _ (Or.inr h1)).not_gt h]
  · refine mem_ofPred.2 ((norm_sq_disc_le hf (J := J) (a := R ^ 2) (fun s hs p v hv =>
      (hJ.pos s hs p v hv).trans_eq (hω p v _).symm) (fun s hs p h1 h2 v => ?_) hu (fun z hz =>
        pow_lt_pow_left₀ (hlt _ (Or.inl (hb z hz))) (norm_nonneg _) two_ne_zero) z).trans_lt
          (lt_add_one _))
    refine (hD p _).trans (Eq.trans ?_ (congrArg (Complex.I • ·) (hD p v)).symm)
    rw [← hO s hs p h2 v, hJ'.eq_complexStructure s hs (g p) fun h =>
      h1.not_gt (pow_lt_pow_left₀ (hlt _ (Or.inr h)) (norm_nonneg _) two_ne_zero)]
    exact hι'.2.2 (g p) _

end SeidelSmith
