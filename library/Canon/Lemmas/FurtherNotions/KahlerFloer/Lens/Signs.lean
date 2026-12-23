/-
The signs of the strip between two circles in the plane without two points.
-/
import Canon.Lemmas.FloerAnalysis.Orientation.Exist.Assembly.Nonempty
import Canon.Lemmas.KhovanovStudies.SymplecticKhovanov.StripSigns
import Canon.Lemmas.FurtherNotions.KahlerFloer.Lens.Data
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.CommonFrames
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.TamedPairs
import Canon.Lemmas.FurtherProofs.SeidelSmith.Signs.Velocity

/-!
# The signed strip between the two circles

The two circles have coherent orientations, because their tangent lines have frames.  In each
system the strip from `-i` to `i` has a sign, which is the only signed number that is not zero.

## Main results

* `FurtherNotions.KahlerFloer.Lens.signedCount_bottomCorner_topCorner`
* `FurtherNotions.KahlerFloer.Lens.signedCount_eq_zero`
* `FurtherNotions.KahlerFloer.Lens.nonempty_coherentOrientation`
-/

open Complex Set EmbeddedKahler HeegaardFloer
open KhovanovStudies.SymplecticKhovanov (diskSign_eq_zero)
open scoped Manifold ContDiff

noncomputable section

namespace FurtherNotions.KahlerFloer.Lens

/-! ### Signed numbers -/

/-- **The strip has a sign** in each system of orientations, and no other orbit has one. -/
theorem exists_diskSign {Tα Tβ : Set plane} (hα : Tα = circle (-1)) (hβ : Tβ = circle 1)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) plane)} (hJ : complexStructurePath plane ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)} (hx : (x : plane) = bottom)
    (hy : (y : plane) = top) : ∃ φ₀ : WhitneyClass Tα Tβ (x : plane) y,
      bigon ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath plane) Tα Tβ (x : plane) y φ₀ ∧
      (o.diskSign (complexStructurePath plane) φ₀ {u | IsTranslate bigon u} = 1 ∨
        o.diskSign (complexStructurePath plane) φ₀ {u | IsTranslate bigon u} = -1) ∧
      ∀ φ O, o.diskSign (x := x) (y := y) (complexStructurePath plane) φ O ≠ 0 →
        φ = φ₀ ∧ O = {u | IsTranslate bigon u} := by
  subst hα hβ
  obtain ⟨x, hx'⟩ := x
  obtain ⟨y, hy'⟩ := y
  obtain rfl : x = bottom := hx
  obtain rfl : y = top := hy
  have hu : bigon ∈ moduliSpace 𝓘(ℝ, Fin 1 → ℂ) (complexStructurePath plane) (circle (-1))
      (circle 1) bottom top (Quot.mk _ ⟨bigon, isWhitneyDisk_bigon⟩) :=
    ⟨isAlmostComplexPath_plane, isWhitneyDisk_bigon, rfl, isHolomorphicDisk_bigon⟩
  refine ⟨_, hu, SeidelSmith.diskSign_eq_one_or o hJ hu ?_ bottom_ne_top, fun φ O h => ?_⟩
  · rcases strips hx' hy' isWhitneyDisk_bigon isHolomorphicDisk_bigon with ⟨h, -⟩ | ⟨-, -, -, h⟩
    · exact absurd h bottom_ne_top
    · exact h
  · have h1 : O ∈ rigidStrips (d := 1) (complexStructurePath plane) (circle (-1)) (circle 1) bottom
        top := by
      by_contra h'
      exact h (diskSign_eq_zero o (x := ⟨bottom, hx'⟩) (y := ⟨top, hy'⟩) h')
    obtain ⟨ε, hε⟩ : ∃ ε, o.HasDiskSign (x := ⟨bottom, hx'⟩) (y := ⟨top, hy'⟩)
        (complexStructurePath plane) φ O ε := by
      by_contra h'
      push Not at h'
      exact h (by simp [CoherentOrientation.diskSign, h'])
    rw [rigidStrips_bottom_top, mem_singleton_iff] at h1
    subst h1
    obtain ⟨-, -, hw, h2, -⟩ :=
      FloerAnalysis.GLUB.eq_setOf_isTranslate hε.2.1 (IsTranslate.refl bigon)
    exact ⟨h2.symm, rfl⟩

/-- In each system of orientations the number of strips from `-i` to `i` is a sign. -/
theorem signedCount_circles {Tα Tβ : Set plane} (hα : Tα = circle (-1)) (hβ : Tβ = circle 1)
    {𝒥 : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) plane)} (hJ : complexStructurePath plane ∈ 𝒥)
    (o : CoherentOrientation 𝒥 Tα Tβ) {x y : ↥(Tα ∩ Tβ)} (hx : (x : plane) = bottom)
    (hy : (y : plane) = top) :
    o.signedCount (complexStructurePath plane) x y (fun _ => True) = 1 ∨
      o.signedCount (complexStructurePath plane) x y (fun _ => True) = -1 := by
  classical
  obtain ⟨φ₀, hu, hs, hne⟩ := exists_diskSign hα hβ hJ o hx hy
  have hsum : o.signedCount (complexStructurePath plane) x y (fun _ => True) =
      o.diskSign (complexStructurePath plane) φ₀ {u | IsTranslate bigon u} := by
    refine (finsum_eq_single _ φ₀ fun φ hφ => ?_).trans ?_
    · rw [if_pos trivial]
      exact finsum_eq_zero_of_forall_eq_zero fun O => finsum_eq_if.trans
        (ite_eq_right_iff.2 fun _ => by_contra fun h => hφ (hne φ O h).1)
    · rw [if_pos trivial]
      exact (finsum_eq_single _ {u | IsTranslate bigon u} fun O hO => finsum_eq_if.trans
        (ite_eq_right_iff.2 fun _ => by_contra fun h => hO (hne φ₀ O h).2)).trans
          (finsum_eq_if.trans (if_pos ⟨bigon, hu, rfl⟩))
  rwa [hsum]

/-- **From `-i` to `i` the signed number of strips is a sign.** -/
theorem signedCount_bottomCorner_topCorner (o : CoherentOrientation
    ({data.J} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) data.M)) data.firstSet data.secondSet) :
    o.signedCount data.J bottomCorner topCorner (fun _ => True) = 1 ∨
      o.signedCount data.J bottomCorner topCorner (fun _ => True) = -1 :=
  signedCount_circles firstSet_data secondSet_data (mem_singleton _) o rfl rfl

/-- **Between other corners it is zero.** -/
theorem signedCount_eq_zero (o : CoherentOrientation
    ({data.J} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) data.M)) data.firstSet data.secondSet)
    {x y : data.Generator} (h : ¬ (x = bottomCorner ∧ y = topCorner))
    (P : WhitneyClass data.firstSet data.secondSet (x : data.M) y → Prop) :
    o.signedCount data.J x y P = 0 := by
  classical
  have hm : ∀ z : data.Generator, z.1 ∈ circle (-1) ∩ circle 1 := fun z =>
    ⟨firstSet_data ▸ z.2.1, secondSet_data ▸ z.2.2⟩
  have he : rigidStrips data.J data.firstSet data.secondSet x.1 y.1 = ∅ :=
    (rigidStrips_data x.1 y.1).trans
      (rigidStrips_eq_empty (hm x) (hm y) fun h' => h ⟨Subtype.ext h'.1, Subtype.ext h'.2⟩)
  refine finsum_eq_zero_of_forall_eq_zero fun φ => ?_
  split_ifs
  · refine finsum_eq_zero_of_forall_eq_zero fun O => finsum_eq_if.trans (ite_eq_right_iff.2 ?_)
    exact fun _ => diskSign_eq_zero o (by simp [he])
  · rfl

/-- The coefficients of a sum over the generators. -/
theorem finsum_single_apply {R : Type*} [AddCommMonoid R] (n : data.Generator → R)
    (x : data.Generator) : (∑ᶠ z, Finsupp.single z (n z)) x = n x := by
  have := finite_generator data
  have := Fintype.ofFinite data.Generator
  rw [finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single x (fun z _ hz => Finsupp.single_eq_of_ne hz.symm) (by simp),
    Finsupp.single_eq_same]

/-! ### Orientations -/

/-- The tangent vectors of the circles. -/
theorem mem_tangentVectors_circle {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) {ζ : plane} (hζ : ζ ∈ circle σ)
    (v : Fin 1 → ℂ) : v ∈ tangentVectors (d := 1) (circle σ) ζ ↔
      ∃ r : ℝ, I * (ζ.1 0 - σ) * r = v 0 := by
  have hL := isSubmanifold_lagrangian hσ
  have key : v ∈ tangentVectors (d := 1) (circle σ) ζ ↔
      differentialAt embedding ζ v ∈ tangent (lagrangian σ) (embedding ζ) := by
    rw [← preimage_lagrangian]
    exact ⟨SeidelSmith.differentialAt_mem_tangent isKahlerEmbedding_embedding,
      SeidelSmith.mem_tangentVectors_of_differentialAt_mem isKahlerEmbedding_embedding hL
        (image_subset_range _ _) (mem_image_of_mem _ hζ)⟩
  rw [key, differentialAt_embedding, tangent_lagrangian hσ hζ, Submodule.mem_span_singleton]
  refine exists_congr fun r => ?_
  rw [← Complex.coe_smul, smul_smul, smul_left_inj (velocity_ne_zero _), mul_comm]

/-- The frame of the tangent line of the circle with the centre `σ`. -/
def frame (σ : ℝ) (ζ : plane) : (Fin 1 → ℂ) →L[ℂ] (Fin 1 → ℂ) :=
  (I * (ζ.1 0 - σ)) • ContinuousLinearMap.id ℂ _

theorem isTangentFrame_frame {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    SeidelSmith.IsTangentFrame (d := 1) (circle σ) (frame σ) where
  bijective ζ hζ := by
    have h : I * (ζ.1 0 - σ) ≠ 0 := mul_ne_zero I_ne_zero fun h => by
      have := normSq_sub hζ
      simp [h] at this
    exact ⟨smul_right_injective _ h, fun v => ⟨(I * (ζ.1 0 - σ))⁻¹ • v, smul_inv_smul₀ h v⟩⟩
  image ζ hζ := by
    ext v
    rw [mem_tangentVectors_circle hσ hζ]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w 0).re, congrArg (I * (ζ.1 0 - σ) * ·) (Complex.ext rfl (hw 0).symm)⟩
    · rintro ⟨r, hr⟩
      exact ⟨fun _ => r, fun _ => Complex.ofReal_im r, funext fun k => by
        rw [Subsingleton.elim k 0, ← hr]
        rfl⟩
  extendsLocally ζ _ := by
    refine ⟨univ, isOpen_univ, mem_univ _, by simp [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq], fun y =>
      (I * (y 0 - σ)) • ContinuousLinearMap.id ℝ (Fin 1 → ℂ), ?_, fun z _ => ?_⟩
    · exact ((contDiff_const.mul ((contDiff_apply ℝ ℂ 0).sub contDiff_const)).smul
        contDiff_const).contDiffOn
    · have h : FloerAnalysis.Orientation.chartDeriv (d := 1) ζ z = ContinuousLinearMap.id ℝ _ :=
        FarFloer.Sutured.mfderiv_opens_val _ z
      rw [h]
      rfl

/-- **The circles have coherent orientations.** -/
theorem nonempty_coherentOrientation_circles : Nonempty (CoherentOrientation (d := 1)
    {complexStructurePath plane} (circle (-1)) (circle 1)) := by
  have h₀ := isGradedLagrangian_lagrangian (σ := -1) (.inr rfl)
  have h₁ := isGradedLagrangian_lagrangian (σ := 1) (.inl rfl)
  have ht := SeidelSmith.isTamedPath_of_isFloerPath isKahlerEmbedding_embedding
    isRegularPath_complexStructurePath.1 h₀.2.2.1 h₁.2.2.1
  rw [preimage_lagrangian, preimage_lagrangian] at ht
  obtain ⟨F, hF⟩ := SeidelSmith.exists_framedTori_of_isTangentFrame one_pos
    (isTangentFrame_frame (.inr rfl)) (isTangentFrame_frame (.inl rfl))
    (by rw [circle_inter_circle]; exact toFinite _) fun x hx => by
      have hx' : x ∈ embedding ⁻¹' lagrangian (-1) ∩ embedding ⁻¹' lagrangian 1 := by
        rwa [preimage_lagrangian, preimage_lagrangian]
      obtain ⟨k, hk⟩ : ∃ k, HasMaslovDegree (range embedding) (embedding x)
          (tangent (lagrangian (-1)) (embedding x)) (grading (-1) (embedding x))
          (tangent (lagrangian 1) (embedding x)) (grading 1 (embedding x)) k := by
        rcases circle_inter_circle.le hx with rfl | rfl
        exacts [⟨1, hasMaslovDegree_bottom⟩, ⟨0, hasMaslovDegree_top⟩]
      obtain ⟨B, θ, hB, -⟩ := SeidelSmith.exists_isEndBasis_of_hasMaslovDegree
        isKahlerEmbedding_embedding h₀.2.1 h₁.2.1 h₀.1 h₁.1 hx' hk
      rw [preimage_lagrangian, preimage_lagrangian] at hB
      exact ⟨B, θ, hB⟩
  exact FloerAnalysis.Orientation.nonempty_coherentOrientation hF fun _ hJ => hJ ▸ ht

/-- **The data have coherent orientations.** -/
theorem nonempty_coherentOrientation : Nonempty (CoherentOrientation
    ({data.J} : Set (EndomorphismPath 𝓘(ℝ, Fin 1 → ℂ) data.M)) data.firstSet data.secondSet) := by
  rw [firstSet_data, secondSet_data]
  exact nonempty_coherentOrientation_circles

end FurtherNotions.KahlerFloer.Lens
