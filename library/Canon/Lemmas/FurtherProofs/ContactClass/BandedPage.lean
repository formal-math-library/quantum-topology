/-
Every compact surface with boundary is a disc with bands.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Integral.Continuity
import Canon.Lemmas.Manifold.Integral.VolumeForm
import Canon.Lemmas.FurtherProofs.ContactClass.BandedCut
import Canon.Lemmas.Surface.BorderedClassification
import Canon.Lemmas.Surface.TypeBoundary

/-!
# Pages as discs with bands

A compact connected oriented surface with boundary is, in explicit coordinates, the compact part of
a disc with bands.  The coordinates can be chosen such that a given two-form is positive.

## Main results

* `ContactClass.exists_bandedPage_of_isOfType`: the coordinates for a surface of given type.
* `ContactClass.exists_bandedPage`: the coordinates.
-/

open Set Function Filter Metric FarFloer.Contact FarFloer.Contact.BandedDisc
open scoped Manifold ContDiff Topology

noncomputable section

namespace ContactClass

/-- Images of a compact set under maps with the same fibres are homeomorphic. -/
theorem nonempty_homeomorph_image {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space Y] [TopologicalSpace Z] [T2Space Z] {K : Set X} (hK : IsCompact K) {f : X → Y}
    {g : X → Z} (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (h : ∀ x ∈ K, ∀ y ∈ K, f x = f y ↔ g x = g y) : Nonempty (f '' K ≃ₜ g '' K) := by
  have := isCompact_iff_compactSpace.1 hK
  let f' : C(K, f '' K) := ⟨K.imageFactorization f, hf.domRestrict.subtype_mk _⟩
  let g' : C(K, g '' K) := ⟨K.imageFactorization g, hg.domRestrict.subtype_mk _⟩
  have hf' : Topology.IsQuotientMap f' :=
    f'.continuous.isClosedMap.isQuotientMap f'.continuous imageFactorization_surjective
  have hg' : Topology.IsQuotientMap g' :=
    g'.continuous.isClosedMap.isQuotientMap g'.continuous imageFactorization_surjective
  have e : Setoid.ker g' = Setoid.ker f' := Setoid.ext fun x y => by
    change g' x = g' y ↔ f' x = f' y
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact (h x x.2 y y.2).symm
  exact ⟨hf'.homeomorph.symm.trans (e ▸ hg'.homeomorph)⟩

/-- Let a surface have the orientation in which a two-form is positive.  A map that preserves
orientations carries positive bases to bases on which the form is positive. -/
theorem pos_of_preserves {P X : Type*} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 2) X]
    [IsManifold (𝓡∂ 2) ∞ X] {o : Manifold.Orientation (𝓡∂ 2) P}
    {α : (x : X) → TangentSpace (𝓡∂ 2) x [⋀^Fin 2]→L[ℝ] ℝ}
    {hα : Manifold.ContinuousInCharts (𝓡∂ 2) α} {h0 : ∀ x, α x ≠ 0} {Φ : P → X}
    (hΦ : o.Preserves (.ofForm (𝓡∂ 2) finrank_euclideanSpace_fin.symm α hα h0) Φ) (x : P)
    (b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
      (TangentSpace (𝓡∂ 2) x)) (hb : b.orientation = o.toFun x) :
    0 < α (Φ x) fun i => mfderiv (𝓡∂ 2) (𝓡∂ 2) Φ x
      (b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  obtain ⟨A, hA, ho⟩ := hΦ x
  have hpos : (b.map A).orientation = (Manifold.Orientation.ofForm (𝓡∂ 2)
      finrank_euclideanSpace_fin.symm α hα h0).toFun (Φ x) := by
    rw [Module.Basis.orientation_map, hb, ← ho]
    exact (Manifold.Orientation.reindex_finCongr_self _ _).symm
  have := (Module.Basis.orientation_eq_rayOfNeZero_iff _ _ _).1 hpos
  simp only [← hA]
  exact this

/-- The zeros of the height are regular. -/
theorem BandedPlane.surjective_mfderiv_height {d : ℕ} {e : Fin d × Bool → Fin (2 * d)} {Y : Type}
    [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y] (B : BandedPlane e Y) {y : Y}
    (hy : B.height y = 0) : Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) B.height y) := by
  have key : ∀ (φ : ℂ → Y) (f : ℂ → ℝ) (z : ℂ), IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) (𝓡 2) ∞ φ z →
      (∀ᶠ w in 𝓝 z, B.height (φ w) = f w) → fderiv ℝ f z ≠ 0 →
      Surjective (mfderiv (𝓡 2) 𝓘(ℝ, ℝ) B.height (φ z)) := fun φ f z hφ hev hne => by
    have h1 := mfderiv_comp z (g := B.height) (f := φ)
      ((B.contMDiff_height _).mdifferentiableAt (by simp))
      (hφ.contMDiffAt.mdifferentiableAt (by simp))
    rw [Filter.EventuallyEq.mfderiv_eq (f₁ := B.height ∘ φ) (f := f) hev, mfderiv_eq_fderiv] at h1
    refine LinearMap.surjective_of_ne_zero (f := (show EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ from
      mfderiv (𝓡 2) 𝓘(ℝ, ℝ) B.height (φ z)).toLinearMap) fun h0 => hne (h1.trans ?_)
    exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h0 _
  rcases B.exists_eq y with ⟨ζ, hζ, rfl⟩ | ⟨i, z, hz, rfl⟩
  · rw [B.height_disc ζ hζ] at hy
    refine key B.disc (profile d) ζ (B.isLocalDiffeomorphAt_disc ζ hζ) ?_ fun h => ?_
    · filter_upwards [(isOpen_lt Complex.continuous_normSq continuous_const).mem_nhds hζ]
        with w hw using B.height_disc w hw
    · simpa [h] using (exists_deriv_profile_neg hζ hy).2
  · rw [B.height_strip i z hz] at hy
    refine key (B.strip i) (bandProfile d) z (B.isLocalDiffeomorphAt_strip i z hz) ?_
      (fderiv_bandProfile_ne_zero (Fin.pos i) hz.2 hy)
    filter_upwards [(isOpen_band d).mem_nhds hz] with w hw using B.height_strip i w hw

/-- **A surface of genus `g` with `m + 1` boundary circles is a disc with bands**, with the
orientation in which a given two-form is positive. -/
theorem exists_bandedPage_of_isOfType {P : Type} [TopologicalSpace P]
    [ChartedSpace (EuclideanHalfSpace 2) P] [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] [T2Space P]
    [ConnectedSpace P] (o : Manifold.Orientation (𝓡∂ 2) P) {g m : ℕ}
    (hg : Surface.IsOfType P g (m + 1) 0) :
    ∃ (Y : Type) (_ : TopologicalSpace Y) (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y)
      (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y) (B : BandedPlane (stdPairing g m) Y),
      ∀ Ω : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 2) Ω →
        (∀ y, 0 ≤ B.height y → Ω y ≠ 0) →
        ∃ φ : P → Y, ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ ∧ Injective φ ∧ range φ = {y | 0 ≤ B.height y} ∧
          (∀ x, B.height (φ x) = 0 ↔ x ∈ (𝓡∂ 2).boundary P) ∧
          ∀ x, ∀ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
            (TangentSpace (𝓡∂ 2) x), b.orientation = o.toFun x →
            0 < Ω (φ x) fun i => mfderiv (𝓡∂ 2) (𝓡 2) φ x
              (b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  have he := injective_stdPairing g m
  obtain ⟨Y, _, _, _, _, oY, H, c, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := exists_bandedPlane _ he
  let B : BandedPlane (stdPairing g m) Y := ⟨H, c, b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩
  obtain ⟨_, _, hval, hbij, hbd, -⟩ := exists_superlevelSurface oY B.contMDiff_height
    fun y => B.surjective_mfderiv_height
  -- the type of the compact part
  obtain ⟨Q, hQc, hQi, hQ⟩ := B.exists_cut he
  obtain ⟨X, _, _, _, _, _, _, oX, Q', S, G, hX⟩ := exists_bandedDisc _ he
  obtain ⟨E⟩ := nonempty_homeomorph_image (isCompact_closedBall 0 1) hX.continuousOn hQc
    fun x hx y hy => by
      refine ⟨fun h => (hQ x hx y hy).2 (hX.eq_or_of_apply_eq hx hy h), fun h => ?_⟩
      rcases (hQ x hx y hy).1 h with rfl | ⟨i, b, s, hs, rfl, rfl⟩
      exacts [rfl, (hX.apply_side i b s hs).trans (hX.apply_side i _ s hs).symm]
  have hT : Surface.IsOfType {y | 0 ≤ B.height y} g (m + 1) 0 :=
    (isOfType_stdPairing oX hX).of_homeomorph (((Homeomorph.Set.univ X).symm.trans
      (Homeomorph.setCongr hX.image_eq.symm)).trans (E.trans (Homeomorph.setCongr hQi)))
  refine ⟨Y, _, _, ‹_›, ‹_›, B, fun Ω hΩ h0 => ?_⟩
  -- the orientation in which the form is positive
  set α := Manifold.pullback (𝓡∂ 2) (𝓡 2) (Subtype.val : {y | 0 ≤ B.height y} → Y) Ω
  have hα0 : ∀ x, α x ≠ 0 := fun x h => h0 x x.2 <| by
    ext v
    choose w hw using fun i => (hbij x).2 (v i)
    obtain rfl := funext hw
    exact DFunLike.congr_fun h w
  obtain ⟨Φ, hΦ⟩ := Surface.exists_diffeomorph_of_isOfType_bordered o
    (.ofForm (𝓡∂ 2) finrank_euclideanSpace_fin.symm α (hΩ.pullback hval).continuousInCharts hα0)
    hg hT
  refine ⟨Subtype.val ∘ Φ, hval.comp Φ.contMDiff, Subtype.val_injective.comp Φ.injective, ?_,
    fun x => ?_, fun x b hb => ?_⟩
  · rw [range_comp, EquivLike.range_eq_univ, image_univ, Subtype.range_coe]
  · have h := IsLocalDiffeomorph.preimage_boundary (by simp) Φ.isLocalDiffeomorph
    rw [← h, mem_preimage, hbd]
    rfl
  · have h := pos_of_preserves hΦ x b hb
    rw [mfderiv_comp x ((hval _).mdifferentiableAt (by simp))
      ((Φ.contMDiff x).mdifferentiableAt (by simp))]
    exact h

/-- **Every compact surface with boundary is a disc with bands**, with the orientation in which a
given two-form is positive. -/
theorem exists_bandedPage {P : Type} [TopologicalSpace P] [ChartedSpace (EuclideanHalfSpace 2) P]
    [IsManifold (𝓡∂ 2) ∞ P] [CompactSpace P] [T2Space P] [ConnectedSpace P]
    (o : Manifold.Orientation (𝓡∂ 2) P) (hP : ((𝓡∂ 2).boundary P).Nonempty) :
    ∃ (d : ℕ) (e : Fin d × Bool → Fin (2 * d)) (Y : Type) (_ : TopologicalSpace Y)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) Y) (_ : IsManifold (𝓡 2) ∞ Y) (_ : T2Space Y)
      (B : BandedPlane e Y), Injective e ∧
      ∀ Ω : (y : Y) → TangentSpace (𝓡 2) y [⋀^Fin 2]→L[ℝ] ℝ, Manifold.IsSmoothForm (𝓡 2) Ω →
        (∀ y, 0 ≤ B.height y → Ω y ≠ 0) →
        ∃ φ : P → Y, ContMDiff (𝓡∂ 2) (𝓡 2) ∞ φ ∧ Injective φ ∧ range φ = {y | 0 ≤ B.height y} ∧
          (∀ x, B.height (φ x) = 0 ↔ x ∈ (𝓡∂ 2).boundary P) ∧
          ∀ x, ∀ b : Module.Basis (Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ
            (TangentSpace (𝓡∂ 2) x), b.orientation = o.toFun x →
            0 < Ω (φ x) fun i => mfderiv (𝓡∂ 2) (𝓡 2) φ x
              (b (finCongr finrank_euclideanSpace_fin.symm i)) := by
  obtain ⟨g, hg⟩ := exists_isOfType_of_orientation o
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero
      (n := Nat.card (ConnectedComponents ((𝓡∂ 2).boundary P))) fun h0 => by
    have h1 := hg.topManifold_boundary_eq_empty_iff.2 h0
    rw [hg.topManifold_boundary_eq_setOf_not_isPlanarAt,
      ← Surface.boundary_eq_setOf_not_isPlanarAt (𝓡∂ 2) finrank_euclideanSpace_fin] at h1
    exact hP.ne_empty h1
  rw [hm] at hg
  obtain ⟨Y, _, _, _, _, B, h⟩ := exists_bandedPage_of_isOfType o hg
  exact ⟨_, _, Y, _, _, ‹_›, ‹_›, B, injective_stdPairing g m, h⟩

end ContactClass
