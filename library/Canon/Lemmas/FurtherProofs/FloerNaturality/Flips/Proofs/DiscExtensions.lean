/-
Embeddings of surfaces without a disc extend over the disc.
-/
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.Lemmas.FurtherProofs.BorderedMoves.Proofs.DiscExtension
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.ChangeOfCoordinates
import Canon.Lemmas.FurtherProofs.FloerNaturality.Births.Proofs.PunctureFilling
import Mathlib.Geometry.Euclidean.Inversion.Calculus

/-!
# Extension over a disc

An embedding of a closed surface without a disc in a closed surface of the same genus extends to a
diffeomorphism, after a change near the disc.

## Main results

* `FurtherProofs.FloerNaturality.exists_curve_image`: images of circles;
* `FurtherProofs.FloerNaturality.exists_diffeomorph_extension`: the extension.
-/

noncomputable section

open Set Function Metric Topology Canon Canon.SimpleClosedCurve
open scoped Manifold ContDiff

namespace FurtherProofs.FloerNaturality

/-- The inversion in the unit sphere is a local diffeomorphism off the origin. -/
theorem isLocalDiffeomorphAt_inversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x : E} (hx : x ≠ 0) :
    IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (EuclideanGeometry.inversion (0 : E) 1) x := by
  set ι := EuclideanGeometry.inversion (0 : E) 1
  have h0 : MapsTo ι {0}ᶜ {0}ᶜ := fun y hy h =>
    hy ((EuclideanGeometry.inversion_eq_center one_ne_zero).1 h)
  have hι : ∀ y, ι (ι y) = y := EuclideanGeometry.inversion_inversion 0 one_ne_zero
  have hs : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ι {0}ᶜ := fun y hy =>
    (contDiffAt_const.inversion contDiffAt_const contDiffAt_id hy).contMDiffAt.contMDiffWithinAt
  exact ⟨⟨⟨ι, ι, {0}ᶜ, {0}ᶜ, fun _ h => h0 h, fun _ h => h0 h, fun y _ => hι y, fun y _ => hι y⟩,
    isOpen_compl_singleton, isOpen_compl_singleton, hs, hs⟩, hx, fun _ _ => rfl⟩

/-- A punctured space is pushed off a ball, along the rays, by a map at rest off a larger ball. -/
theorem exists_radialPush {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r s : ℝ}
    (hr : 0 < r) (hrs : r < s) : ∃ f : E → E,
      (∀ x ≠ 0, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ f x) ∧ Injective f ∧
      f '' {0}ᶜ = (closedBall 0 r)ᶜ ∧ ∀ x, s ≤ ‖x‖ → f x = x := by
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, hψσ, hid, hray⟩ := Manifold.exists_radialSqueeze (E := E)
    (inv_nonneg.2 (hr.trans hrs).le) (inv_strictAnti₀ hr hrs)
  set ι := EuclideanGeometry.inversion (0 : E) 1
  have hι : ∀ y, ι (ι y) = y := EuclideanGeometry.inversion_inversion 0 one_ne_zero
  have hn : ∀ y, ‖ι y‖ = ‖y‖⁻¹ := fun y => by
    simpa using EuclideanGeometry.dist_inversion_center (0 : E) y 1
  have h0 : ∀ y, ι y = 0 ↔ y = 0 := fun y => EuclideanGeometry.inversion_eq_center one_ne_zero
  have hψ0 : ∀ y, ψ y = 0 ↔ y = 0 := fun y => by
    obtain ⟨t, ht, h⟩ := hray y
    rw [h, smul_eq_zero_iff_right ht.ne']
  have hψl : ∀ y, IsLocalDiffeomorphAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ ψ y := fun y =>
    ⟨⟨⟨ψ, σ, univ, ball 0 r⁻¹, fun z _ => mem_ball_zero_iff.2 (hψb z), fun _ _ => mem_univ _,
      fun z _ => hσψ z, fun z hz => hψσ z (mem_ball_zero_iff.1 hz)⟩, isOpen_univ, isOpen_ball,
      hψ.contMDiff.contMDiffOn, hσ.contMDiffOn⟩, mem_univ _, fun _ _ => rfl⟩
  refine ⟨ι ∘ ψ ∘ ι, fun x hx => ?_, ?_, ?_, fun x hx => ?_⟩
  · exact ((isLocalDiffeomorphAt_inversion hx).comp _ _ (hψl _)).comp _ _
      (isLocalDiffeomorphAt_inversion ((hψ0 _).not.2 ((h0 _).not.2 hx)))
  · exact (EuclideanGeometry.inversion_injective 0 one_ne_zero).comp
      ((LeftInverse.injective hσψ).comp (EuclideanGeometry.inversion_injective 0 one_ne_zero))
  · ext y
    constructor
    · rintro ⟨x, hx, rfl⟩
      have h1 : 0 < ‖ψ (ι x)‖ := norm_pos_iff.2 ((hψ0 _).not.2 ((h0 _).not.2 hx))
      rw [mem_compl_iff, mem_closedBall_zero_iff, comp_apply, comp_apply, hn, not_le]
      exact (lt_inv_comm₀ hr h1).2 (hψb _)
    · intro hy
      rw [mem_compl_iff, mem_closedBall_zero_iff, not_le] at hy
      have h1 : ‖ι y‖ < r⁻¹ := by
        rw [hn]
        exact inv_strictAnti₀ hr hy
      have h2 : ι y ≠ 0 := (h0 _).not.2 (norm_pos_iff.1 (hr.trans hy))
      refine ⟨ι (σ (ι y)), fun h => h2 ?_, by simp only [comp_apply, hι, hψσ _ h1]⟩
      rw [← hψσ _ h1, hψ0]
      exact (h0 _).1 h
  · simp only [comp_apply]
    rw [hid _ (by rw [hn]; exact inv_anti₀ (hr.trans hrs) hx), hι]

variable {F F' : BasedSurface}

/-- **Images of circles** under maps which are embeddings near them. -/
theorem exists_curve_image {γ : SimpleClosedCurve (𝓡 2) F} {u : F → F'}
    (hu : ∀ x ∈ γ.range, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ u x) (hui : InjOn u γ.range) :
    ∃ γ' : SimpleClosedCurve (𝓡 2) F', ∀ t, γ' t = u (γ t) := by
  have hγ : ∀ t, γ t ∈ γ.range := mem_range_self
  refine ⟨⟨u ∘ γ, fun t => (hu _ (hγ t)).contMDiffAt.comp t γ.contMDiff_toFun.contMDiffAt,
    γ.periodic.comp u, fun s t h => γ.injective_mod s t (hui (hγ s) (hγ t) h), fun t h => ?_⟩,
    fun _ => rfl⟩
  rw [mfderiv_comp t ((hu _ (hγ t)).mdifferentiableAt (by simp))
    (γ.contMDiff_toFun.mdifferentiableAt (by simp))] at h
  exact γ.immersion t (((hu _ (hγ t)).mfderivToContinuousLinearEquiv (by simp)).injective
    (h.trans (map_zero _).symm))

/-- The points of the unit circle. -/
theorem range_unitCircle : unitCircle.range = sphere 0 1 := by
  ext z
  rw [mem_sphere_zero_iff_norm]
  constructor
  · rintro ⟨t, rfl⟩
    exact norm_unitCircle t
  · intro hz
    refine ⟨z.arg / (2 * Real.pi), ?_⟩
    have h := Complex.norm_mul_exp_arg_mul_I z
    rw [hz, Complex.ofReal_one, one_mul] at h
    refine Eq.trans (congrArg Complex.exp ?_) h
    push_cast
    field_simp

/-- **Extension over a disc.** An embedding of a closed surface without a disc in a closed surface
of the same genus extends to a diffeomorphism, after a change near the disc. -/
theorem exists_diffeomorph_extension {g : ℕ} (hF : Surface.IsOfType F g 0 0)
    (hF' : Surface.IsOfType F' g 0 0) {d : EuclideanSpace ℝ (Fin 2) → F}
    (hd : IsLocalDiffeomorph (𝓡 2) (𝓡 2) ∞ d) (hdi : Injective d) {r s : ℝ} (hr : 0 < r)
    (hrs : r < s) {j : F → F'}
    (hj : ∀ x ∉ d '' closedBall 0 r, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ j x)
    (hji : InjOn j (d '' closedBall 0 r)ᶜ) :
    ∃ β : F ≃ₘ^∞⟮𝓡 2, 𝓡 2⟯ F', ∀ x ∉ d '' ball 0 s, β x = j x := by
  have hde : IsOpenEmbedding d := hd.isLocalHomeomorph.isOpenEmbedding_of_injective hdi
  obtain ⟨q, hrq, hqs⟩ := exists_between hrs
  have hq : 0 < q := hr.trans hrq
  have hcl : ∀ t : ℝ, IsOpen (d '' closedBall 0 t)ᶜ := fun t =>
    ((isCompact_closedBall _ _).image hde.continuous).isClosed.isOpen_compl
  -- the embedding extends to a homeomorphism
  let L : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv.trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 q hq.ne'))
  have hL : ∀ z, ‖L z‖ = q * ‖z‖ := fun z => by
    show ‖q • Complex.orthonormalBasisOneI.repr z‖ = _
    rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg hq.le]
  have hLi : ∀ P : Set ℝ, L '' {z | q * ‖z‖ ∈ P} = {y | ‖y‖ ∈ P} := fun P => by
    ext y
    refine ⟨?_, fun hy => ⟨L.symm y, ?_, L.apply_symm_apply y⟩⟩
    · rintro ⟨z, hz, rfl⟩
      rw [mem_ofPred_eq, hL]
      exact hz
    · rwa [mem_ofPred_eq, ← hL, L.apply_symm_apply]
  have hball : (d ∘ L) '' ball 0 1 = d '' ball 0 q := by
    rw [image_comp]
    convert congrArg (d '' ·) (hLi (Iio q)) using 2 <;> ext <;> simp [hq]
  have hcball : (d ∘ L) '' closedBall 0 1 = d '' closedBall 0 q := by
    rw [image_comp]
    convert congrArg (d '' ·) (hLi (Iic q)) using 2 <;> ext <;> simp [hq]
  have hel : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ (d ∘ L) := fun z =>
    (L.toDiffeomorph.isLocalDiffeomorph z).comp _ _ (hd _)
  have hei : Injective (d ∘ L) := hdi.comp L.injective
  have hO : (d '' ball 0 q)ᶜ ⊆ (d '' closedBall 0 r)ᶜ :=
    compl_subset_compl.2 (image_mono (closedBall_subset_ball hrq))
  obtain ⟨ψ, hψ⟩ := exists_homeomorph_extension hF hF' le_rfl
    (hel.isLocalHomeomorph.isOpenEmbedding_of_injective hei) (hcl r) (hball ▸ hO)
    (fun x hx => (hj x hx).contMDiffAt.continuousAt.continuousWithinAt) hji
  rw [hball] at hψ
  -- what it omits is a disc with smooth boundary
  let γ := unitCircle.map hel.contMDiff hei fun x =>
    ((hel x).mfderivToContinuousLinearEquiv (by simp)).injective
  have hγ : γ.range = (d ∘ L) '' sphere 0 1 := by
    rw [← range_unitCircle]
    exact range_map _ _ _ _
  have hγq : γ.range ⊆ (d '' ball 0 q)ᶜ := by
    rw [hγ, ← hball]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    rw [hei h] at hw
    exact (mem_ball.1 hw).ne hz
  obtain ⟨γ', hγ'⟩ := exists_curve_image (fun x hx => hj x (hO (hγq hx))) (hji.mono (hγq.trans hO))
  obtain ⟨T, hT, hTs, hTi, hTγ, -⟩ := γ'.exists_planeChart_of_isDiscMap (f := ψ ∘ d ∘ L)
    ⟨(ψ.continuous.comp hel.contMDiff.continuous).continuousOn, (ψ.injective.comp hei).injOn⟩ (by
      rw [image_comp, ← hγ]
      exact (range_comp ψ γ.toFun).symm.trans
        (congrArg range (funext fun t => (hψ (hγq ⟨t, rfl⟩)).trans (hγ' t).symm)))
  -- the puncture is pushed off the disc
  obtain ⟨f, hf, hfi, hfr, hfs⟩ := exists_radialPush (E := EuclideanSpace ℝ (Fin 2)) hq hqs
  set k : F → F := extend d (d ∘ f) id
  have hk : ∀ y, k (d y) = d (f y) := hdi.extend_apply _ _
  have hks : ∀ x ∉ d '' ball 0 s, k x = x := fun x hx => by
    by_cases h : x ∈ range d
    · obtain ⟨y, rfl⟩ := h
      rw [hk, hfs y (not_lt.1 fun h => hx ⟨y, mem_ball_zero_iff.2 h, rfl⟩)]
    · exact extend_apply' _ _ _ h
  have hkl : ∀ x ≠ d 0, IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ k x := fun x hx => by
    by_cases h : x ∈ range d
    · obtain ⟨y, rfl⟩ := h
      exact Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (hd y)
        ((hf y fun h => hx (congrArg d h)).comp _ _ (hd _)) (.of_forall hk)
    · refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
        ((Diffeomorph.refl (𝓡 2) F ∞).isLocalDiffeomorph x) ?_
      filter_upwards [(hcl s).mem_nhds fun h' => h (image_subset_range _ _ h')] with y hy
      exact (hks y fun h => hy (image_mono ball_subset_closedBall h)).symm
  have hkc : ∀ x ≠ d 0, k x ∉ d '' closedBall 0 q := fun x hx => by
    by_cases h : x ∈ range d
    · obtain ⟨y, rfl⟩ := h
      rw [hk, hdi.mem_set_image]
      exact hfr.le ⟨y, fun h => hx (congrArg d h), rfl⟩
    · rw [hks x fun h' => h (image_subset_range _ _ h')]
      exact fun h' => h (image_subset_range _ _ h')
  have hki : Injective k := fun x y h => by
    by_cases hx : x ∈ range d <;> by_cases hy : y ∈ range d
    · obtain ⟨x, rfl⟩ := hx
      obtain ⟨y, rfl⟩ := hy
      rw [hk, hk] at h
      rw [hfi (hdi h)]
    · obtain ⟨x, rfl⟩ := hx
      rw [hk, hks y fun h' => hy (image_subset_range _ _ h')] at h
      exact absurd ⟨_, h⟩ hy
    · obtain ⟨y, rfl⟩ := hy
      rw [hk, hks x fun h' => hx (image_subset_range _ _ h')] at h
      exact absurd ⟨_, h.symm⟩ hx
    · rwa [hks x fun h' => hx (image_subset_range _ _ h'),
        hks y fun h' => hy (image_subset_range _ _ h')] at h
  have hqr : (d '' closedBall 0 q)ᶜ ⊆ (d '' closedBall 0 r)ᶜ :=
    compl_subset_compl.2 (image_mono (closedBall_subset_closedBall hrq.le))
  obtain ⟨δ, hδ, hδs⟩ := Skein.exists_isPlaneChartAt finrank_euclideanSpace_fin (𝓡 2) (d 0)
    BoundarylessManifold.isInteriorPoint
    ((hde.isOpenMap _ isOpen_ball).mem_nhds ⟨0, mem_ball_self (hq.trans hqs), rfl⟩)
  have hloc : ∀ {G : BasedSurface} {e : ℂ → G}, ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ e →
      (∀ z, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) e z)) → IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ e :=
    fun he hi => isLocalDiffeomorph_of_bijective_mfderiv he fun z =>
      bijective_mfderiv_of_injective (hi z)
  have hrange : ((j ∘ k) '' {δ 0}ᶜ)ᶜ ⊆ range T := fun y hy => by
    obtain ⟨x, rfl⟩ := ψ.surjective y
    by_cases hx : x ∈ d '' closedBall 0 q
    · rw [← hcball] at hx
      exact image_subset_range _ _ (hTγ.ge ((image_comp ψ (d ∘ L) _).ge (mem_image_of_mem ψ hx)))
    · refine (hy ?_).elim
      obtain ⟨x', hx', rfl⟩ : ∃ x' ≠ d 0, k x' = x := by
        by_cases h : x ∈ range d
        · obtain ⟨y, rfl⟩ := h
          obtain ⟨z, hz, rfl⟩ := hfr.ge fun h => hx ⟨y, h, rfl⟩
          exact ⟨d z, fun h => hz (hdi h), hk z⟩
        · exact ⟨x, fun h' => h ⟨0, h'.symm⟩, hks x fun h' => h (image_subset_range _ _ h')⟩
      refine ⟨x', hδ.apply_zero ▸ hx', (hψ fun h => hx ?_).symm⟩
      exact image_mono ball_subset_closedBall h
  obtain ⟨β, hβ⟩ := exists_diffeomorph_of_puncture (f := j ∘ k)
    (hloc hδ.contMDiff hδ.injective_mfderiv) hδ.isOpenEmbedding.injective
    (fun x hx => (hkl x (hδ.apply_zero ▸ hx)).comp _ _ (hj _ (hqr (hkc x (hδ.apply_zero ▸ hx)))))
    (fun x hx y hy h => hki (hji (hqr (hkc x (hδ.apply_zero ▸ hx)))
      (hqr (hkc y (hδ.apply_zero ▸ hy))) h))
    (hloc hTs hTi) hT.injective hrange
  exact ⟨β, fun x hx => (hβ x fun h => hx (hδs h)).trans (congrArg j (hks x hx))⟩

end FurtherProofs.FloerNaturality

end
