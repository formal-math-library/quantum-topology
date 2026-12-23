import Canon.CobordismLow.Structured.Proofs.One.Open.UnitTangents
import Canon.Lemmas.Links2.OrientationCover
import Canon.Lemmas.Manifold.ImmersionCriterion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.FibreSubmanifold
import Canon.Other.Proofs.Lemmas.TQFT.Extended.RoundSphere
import Canon.Other.Proofs.Lemmas.TQFT.Extended.SubmanifoldSpace

/-!
# Unit tangent vectors and the orientation covering of a curve

An orientation of a line in a Euclidean space is one of its two unit vectors. Hence a manifold of
dimension one in such a space has as orientation covering the set of its unit tangent vectors. The
tautological field on this set, whose value at a unit vector lies over that vector, gives the
canonical orientation of the covering.

## Main definitions

* `Published2.Links.OrientationCover.unitTangent ι`: for an immersion `ι` of a manifold of dimension
  one, the map from its orientation covering to the unit tangent vectors.

## Main results

* `Published2.Links.OrientationCover.isSmoothEmbedding_unitTangent`: it is a smooth embedding.
* `Published2.Links.OrientationCover.range_unitTangent`: it reaches all unit tangent vectors.
* `Published2.Links.OrientationCover.orientation_eq_iff_tangentLift`: it carries the canonical
  orientation to the tautological field.
* `Published2.Links.OrientationCover.exists_isSmoothEmbedding`: the members of a family of curves
  are such manifolds.
-/

open Set Filter Module Manifold Topology CobordismLow.DimensionOne Canon.Bordism
open scoped Manifold ContDiff

noncomputable section

namespace Published2.Links.OrientationCover

/-- The line that the manifolds of dimension one are modelled on. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

section Line

local instance : Subsingleton (Fin (finrank ℝ Line)) := by
  rw [finrank_euclideanSpace_fin]; infer_instance

local instance : Nonempty (Fin (finrank ℝ Line)) := by
  rw [finrank_euclideanSpace_fin]; infer_instance

/-- A positive vector for an orientation of the line. -/
def positiveVector (o : Orientation ℝ Line (Fin (finrank ℝ Line))) : Line :=
  o.someBasis (Fintype.card_fin _) (Classical.arbitrary _)

/-- A positive vector is not zero. -/
theorem positiveVector_ne_zero (o : Orientation ℝ Line (Fin (finrank ℝ Line))) :
    positiveVector o ≠ 0 :=
  Basis.ne_zero _ _

/-- A basis of the line has a given orientation exactly when its vector is a positive multiple of a
positive vector. -/
theorem orientation_eq_iff {o : Orientation ℝ Line (Fin (finrank ℝ Line))}
    {b : Basis (Fin (finrank ℝ Line)) ℝ Line} (i : Fin (finrank ℝ Line)) :
    b.orientation = o ↔ ∃ c : ℝ, 0 < c ∧ b i = c • positiveVector o := by
  let b' := o.someBasis (Fintype.card_fin _)
  have hi : b' i = positiveVector o := congrArg b' (Subsingleton.elim _ _)
  have hb : b i = b'.repr (b i) i • b' i := by
    conv_lhs => rw [← b'.sum_repr (b i), Fintype.sum_subsingleton _ i]
  have hdet : b'.det b = b'.repr (b i) i := Matrix.det_eq_elem_of_subsingleton _ i
  rw [← o.someBasis_orientation (Fintype.card_fin _), eq_comm, Basis.orientation_eq_iff_det_pos,
    Orientation.someBasis_orientation, hdet, ← hi]
  refine ⟨fun h => ⟨_, h, hb⟩, ?_⟩
  rintro ⟨c, hc, h⟩
  rwa [h, map_smul, b'.repr_self, Finsupp.smul_single, Finsupp.single_eq_same, smul_eq_mul, mul_one]

/-- A linear automorphism of the line carries positive vectors to positive vectors. -/
theorem exists_apply_positiveVector {o o' : Orientation ℝ Line (Fin (finrank ℝ Line))}
    {A : Line ≃ₗ[ℝ] Line} (h : Orientation.map _ A o = o') :
    ∃ c : ℝ, 0 < c ∧ A (positiveVector o) = c • positiveVector o' :=
  (orientation_eq_iff (b := (o.someBasis (Fintype.card_fin _)).map A) _).1 <| by
    rw [Basis.orientation_map, Orientation.someBasis_orientation, h]

/-- The positive vectors for the opposite orientation are the negative ones. -/
theorem exists_positiveVector_neg (o : Orientation ℝ Line (Fin (finrank ℝ Line))) :
    ∃ c : ℝ, 0 < c ∧ positiveVector (-o) = -(c • positiveVector o) := by
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' _ (positiveVector_ne_zero o)).1
    finrank_euclideanSpace_fin (positiveVector (-o))
  rcases lt_trichotomy c 0 with h | rfl | h
  · exact ⟨-c, neg_pos.2 h, by rw [← hc, neg_smul, neg_neg]⟩
  · exact absurd (hc.symm.trans (zero_smul ℝ _)) (positiveVector_ne_zero (-o))
  · have h₁ := (orientation_eq_iff _).2 ⟨c, h, hc.symm⟩
    rw [Orientation.someBasis_orientation] at h₁
    exact absurd h₁.symm (Ray.ne_neg_self o)

end Line

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

section Direction

variable [FiniteDimensional ℝ V]

/-- The vector of Euclidean length one in the direction of `v`. -/
def direction (v : V) : V := ‖toEuclidean v‖⁻¹ • v

/-- A positive multiple has the same direction. -/
theorem direction_smul {c : ℝ} (hc : 0 < c) (v : V) : direction (c • v) = direction v := by
  rw [direction, direction, map_smul, norm_smul, Real.norm_of_nonneg hc.le, smul_smul, mul_inv,
    mul_right_comm, inv_mul_cancel₀ hc.ne', one_mul]

/-- The opposite vector has the opposite direction. -/
theorem direction_neg (v : V) : direction (-v) = -direction v := by
  rw [direction, direction, map_neg, norm_neg, smul_neg]

/-- The direction of a vector other than zero has length one. -/
theorem norm_direction {v : V} (hv : v ≠ 0) : ‖toEuclidean (direction v)‖ = 1 := by
  rw [direction, map_smul, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (by simpa using hv)]

/-- The direction depends smoothly on the vector. -/
theorem contDiffAt_direction {v : V} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (direction : V → V) v :=
  ((toEuclidean.contDiff.contDiffAt.norm ℝ (by simpa using hv)).inv (by simpa using hv)).smul
    contDiffAt_id

end Direction

/-- The differential of a map to a member of a family takes its values in the tangent spaces. -/
theorem mfderiv_mem_tangentLine {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {P : Type*}
    {U : Set (V × P)} {s : P} {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {g : M → V}
    (hg : ∀ x, (g x, s) ∈ U) {x : M} (hd : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, V) g x) (u : E) :
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x u ∈ tangentLine U (g x, s) := by
  have h : HasFDerivWithinAt (writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, V) x g)
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, V) g x : E →L[ℝ] V) univ (extChartAt 𝓘(ℝ, E) x x) := by
    simpa using hd.hasMFDerivAt.2
  have h' := h.mapsTo_tangent_cone (tangentConeAt_univ.superset (mem_univ u))
  rw [show writtenInExtChartAt 𝓘(ℝ, E) 𝓘(ℝ, V) x g (extChartAt 𝓘(ℝ, E) x x) = g x by
    simp [writtenInExtChartAt, chartAt_self_eq]] at h'
  refine Submodule.subset_span (tangentConeAt_mono ?_ h')
  rintro _ ⟨y, -, rfl⟩
  exact hg _

variable {W : Type*} [TopologicalSpace W] [ChartedSpace Line W] [IsManifold (𝓡 1) ∞ W] {ι : W → V}

/-- The image of a positive tangent vector at a point of the orientation covering. -/
def velocity (ι : W → V) (ξ : OrientationCover (𝓡 1) W) : V :=
  mfderiv (𝓡 1) 𝓘(ℝ, V) ι ξ.proj (positiveVector ξ.localOrientation)

/-- Near a point of the orientation covering the velocity is, up to a positive factor, the
derivative in a chart in a fixed direction. -/
theorem eventually_velocity (hι : ContMDiff (𝓡 1) 𝓘(ℝ, V) ∞ ι) (ξ₀ : OrientationCover (𝓡 1) W) :
    ∀ᶠ ξ in 𝓝 ξ₀, ξ.proj ∈ (chartAt Line ξ₀.proj).source ∧
      ∃ c : ℝ, 0 < c ∧ velocity ι ξ = c • fderiv ℝ (ι ∘ (chartAt Line ξ₀.proj).symm)
        (chartAt Line ξ₀.proj ξ.proj) (positiveVector ξ₀.localOrientation) := by
  filter_upwards [TwistedIBundle.Cover.sheet_mem_nhds ξ₀
    ((chartAt Line ξ₀.proj).open_source.mem_nhds (mem_chart_source Line ξ₀.proj))] with ξ hξ
  obtain ⟨hξ, A, hA, hAo⟩ := hξ
  refine ⟨hξ, ?_⟩
  obtain ⟨c, hc, h⟩ := exists_apply_positiveVector hAo
  refine ⟨c, hc, ?_⟩
  set φ := chartAt Line ξ₀.proj
  have hφ : MDifferentiableAt (𝓡 1) (𝓡 1) φ ξ.proj :=
    mdifferentiableAt_atlas (chart_mem_atlas Line ξ₀.proj) hξ
  have hf : MDifferentiableAt (𝓡 1) 𝓘(ℝ, V) (ι ∘ φ.symm) (φ ξ.proj) :=
    (hι.mdifferentiableAt (by simp)).comp _
      (mdifferentiableAt_atlas_symm (chart_mem_atlas Line ξ₀.proj) (φ.map_source hξ))
  have hloc : ι =ᶠ[𝓝 ξ.proj] (ι ∘ φ.symm) ∘ φ :=
    eventually_of_mem (φ.open_source.mem_nhds hξ) fun y hy => congrArg ι (φ.left_inv hy).symm
  have hd : (mfderiv (𝓡 1) 𝓘(ℝ, V) ι ξ.proj : Line →L[ℝ] V) = (fderiv ℝ (ι ∘ φ.symm)
      (φ ξ.proj)).comp (tangentCoordChange (𝓡 1) ξ.proj ξ₀.proj ξ.proj) := by
    have h₁ := mfderiv_chartAt_eq_tangentCoordChange (I := 𝓡 1) (x := ξ.proj) (y := ξ₀.proj) hξ
    rw [← h₁, hloc.mfderiv_eq, mfderiv_comp _ hf hφ, mfderiv_eq_fderiv]
    rfl
  let D : Line →L[ℝ] V := fderiv ℝ (ι ∘ φ.symm) (φ ξ.proj)
  exact (DFunLike.congr_fun hd _).trans ((congrArg D ((hA _).symm.trans h)).trans (map_smul D c _))

/-- An immersion has no velocity zero. -/
theorem velocity_ne_zero (hι : IsImmersion (𝓡 1) 𝓘(ℝ, V) ∞ ι) (ξ : OrientationCover (𝓡 1) W) :
    velocity ι ξ ≠ 0 := fun h =>
  positiveVector_ne_zero _ (hι.injective_mfderiv (by simp) ξ.proj
    (h.trans (map_zero (mfderiv (𝓡 1) 𝓘(ℝ, V) ι ξ.proj : Line →L[ℝ] V)).symm))

variable [FiniteDimensional ℝ V]

/-- The **unit tangent vector** of an immersed curve at a point of the orientation covering: the
image of the base point, with the tangent vector of length one that is positive for the
orientation. -/
def unitTangent (ι : W → V) (ξ : OrientationCover (𝓡 1) W) : V × V :=
  (ι ξ.proj, direction (velocity ι ξ))

/-- The unit tangent vector depends smoothly on the point of the orientation covering. -/
theorem contMDiff_unitTangent (hι : IsImmersion (𝓡 1) 𝓘(ℝ, V) ∞ ι) :
    ContMDiff (𝓡 1) 𝓘(ℝ, V × V) ∞ (unitTangent ι) := by
  intro ξ₀
  set φ := chartAt Line ξ₀.proj
  let G : Line → V × V := fun x => (ι (φ.symm x),
    direction (fderiv ℝ (ι ∘ φ.symm) x (positiveVector ξ₀.localOrientation)))
  have hφ : φ ξ₀.proj ∈ φ.target := φ.map_source (mem_chart_source Line ξ₀.proj)
  have hf : ContDiffAt ℝ ∞ (ι ∘ φ.symm) (φ ξ₀.proj) :=
    contMDiffAt_iff_contDiffAt.1 (hι.contMDiff.contMDiffAt.comp _
      (contMDiffOn_chart_symm.contMDiffAt (φ.open_target.mem_nhds hφ)))
  have hv := fun h => velocity_ne_zero hι ξ₀ <|
    (eventually_velocity hι.contMDiff ξ₀).self_of_nhds.2.elim
      fun c hc => hc.2.trans ((congrArg (c • ·) h).trans (smul_zero c))
  have hG : ContDiffAt ℝ ∞ G (φ ξ₀.proj) := hf.prodMk (ContDiffAt.comp (g := direction)
    (f := fun x => fderiv ℝ (ι ∘ φ.symm) x (positiveVector ξ₀.localOrientation)) _
      (contDiffAt_direction hv) ((hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const))
  refine (hG.contMDiffAt.comp ξ₀ ((contMDiffOn_chart.contMDiffAt (φ.open_source.mem_nhds
    (mem_chart_source Line ξ₀.proj))).comp ξ₀
      (Published2.OrientationCover.isLocalDiffeomorph_proj
        ∞).contMDiff.contMDiffAt)).congr_of_eventuallyEq ?_
  filter_upwards [eventually_velocity hι.contMDiff ξ₀] with ξ ⟨hξ, c, hc, h⟩
  exact Prod.ext (congrArg ι (φ.left_inv hξ).symm)
    ((congrArg direction h).trans (direction_smul hc _))

/-- The differential of the map to the unit tangent vectors lies over that of the curve. -/
theorem fst_mfderiv_unitTangent (hι : IsImmersion (𝓡 1) 𝓘(ℝ, V) ∞ ι)
    (ξ : OrientationCover (𝓡 1) W) (u : Line) :
    (mfderiv (𝓡 1) 𝓘(ℝ, V × V) (unitTangent ι) ξ u).1 = mfderiv (𝓡 1) 𝓘(ℝ, V) ι ξ.proj u := by
  have h₁ := mfderiv_comp ξ (ContinuousLinearMap.fst ℝ V V).mdifferentiableAt
    ((contMDiff_unitTangent hι).mdifferentiableAt (by simp))
  have h₂ := mfderiv_comp ξ (hι.contMDiff.mdifferentiableAt (by simp) (x := ξ.proj))
    ((Published2.OrientationCover.isLocalDiffeomorph_proj (I := 𝓡 1) (M := W) 1).mdifferentiable
      one_ne_zero ξ)
  rw [ContinuousLinearMap.mfderiv_eq] at h₁
  rw [Published2.OrientationCover.mfderiv_proj] at h₂
  exact (DFunLike.congr_fun h₁ u).symm.trans (DFunLike.congr_fun h₂ u)

/-- The opposite orientation has the opposite unit tangent vector. -/
theorem unitTangent_deck (ξ : OrientationCover (𝓡 1) W) :
    unitTangent ι (TwistedIBundle.Cover.deck ξ) = (ι ξ.proj, -direction (velocity ι ξ)) := by
  obtain ⟨c, hc, h⟩ := exists_positiveVector_neg ξ.localOrientation
  let D : Line →L[ℝ] V := mfderiv (𝓡 1) 𝓘(ℝ, V) ι ξ.proj
  have h₁ : velocity ι (TwistedIBundle.Cover.deck ξ) = -(c • velocity ι ξ) :=
    (congrArg D h).trans ((map_neg D _).trans (congrArg Neg.neg (map_smul D c _)))
  exact Prod.ext rfl ((congrArg direction h₁).trans
    ((direction_neg _).trans (congrArg Neg.neg (direction_smul hc _))))

/-- **The orientation covering of a curve in a vector space** is embedded smoothly by the unit
tangent vectors. -/
theorem isSmoothEmbedding_unitTangent (hι : IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, V) ∞ ι) :
    IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, V × V) ∞ (unitTangent (W := W) ι) := by
  have : IsAddTorsionFree V := .of_isTorsionFree ℝ V
  have hne : ∀ ξ : OrientationCover (𝓡 1) W, direction (velocity ι ξ) ≠ 0 := fun ξ h => by
    have := norm_direction (velocity_ne_zero hι.isImmersion ξ)
    simp [h] at this
  have hs := contMDiff_unitTangent hι.isImmersion
  refine ⟨isImmersion_of_injective_mfderiv (by simp) hs fun ξ u v h =>
    hι.isImmersion.injective_mfderiv (by simp) ξ.proj <|
      (fst_mfderiv_unitTangent hι.isImmersion ξ u).symm.trans <|
        (congrArg Prod.fst h).trans (fst_mfderiv_unitTangent hι.isImmersion ξ v),
    isInducing_iff_nhds.2 fun ξ₀ => le_antisymm hs.continuous.continuousAt.le_comap ?_,
    fun ξ η h => ?_⟩
  · obtain ⟨g, hg, hproj, hξ₀⟩ := TwistedIBundle.Cover.exists_continuousOn_section ξ₀.proj ξ₀
      (mem_chart_source Line ξ₀.proj)
    have hJ : Tendsto (unitTangent ι) (comap (unitTangent ι) (𝓝 (unitTangent ι ξ₀)))
      (𝓝 (unitTangent ι ξ₀)) := tendsto_comap
    have h₁ : Tendsto Published2.OrientationCover.proj
        (comap (unitTangent ι) (𝓝 (unitTangent ι ξ₀))) (𝓝 ξ₀.proj) :=
      hι.isEmbedding.isInducing.tendsto_nhds_iff.2 ((continuous_fst.tendsto _).comp hJ)
    have h₂ := (hg.continuousAt ((chartAt Line ξ₀.proj).open_source.mem_nhds
      (mem_chart_source Line ξ₀.proj))).tendsto.comp h₁
    rw [show g ξ₀.proj = ξ₀ from hξ₀] at h₂
    have h₃ := ((continuous_snd.tendsto _).comp hJ).add
      ((continuous_snd.tendsto _).comp ((hs.continuous.tendsto ξ₀).comp h₂))
    refine tendsto_id'.1 (h₂.congr' ?_)
    filter_upwards [h₃.eventually_ne fun h => hne ξ₀ (self_eq_neg.1 (eq_neg_of_add_eq_zero_left h))]
      with η hη
    rcases TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq (hproj η.proj) with h | h
    · exact h
    · refine absurd ?_ hη
      change direction (velocity ι η) + (unitTangent ι (g η.proj)).2 = 0
      rw [h, unitTangent_deck, add_neg_cancel]
  · have hp : η.proj = ξ.proj := (hι.isEmbedding.injective (congrArg Prod.fst h)).symm
    rcases TwistedIBundle.Cover.eq_or_eq_deck_of_proj_eq hp with rfl | rfl
    · rfl
    · rw [unitTangent_deck] at h
      exact absurd (self_eq_neg.1 (congrArg Prod.snd h)) (hne ξ)

variable {P : Type*} [MetricSpace P] {S : Set (V × P)} {s : P}

omit [MetricSpace P] in
/-- The values are unit tangent vectors of a family of curves when the curve is a member. -/
theorem unitTangent_mem (hι : IsImmersion (𝓡 1) 𝓘(ℝ, V) ∞ ι) (hr : range ι = {e | (e, s) ∈ S})
    (ξ : OrientationCover (𝓡 1) W) : (unitTangent ι ξ, s) ∈ unitTangents S :=
  have h : ∀ w, (ι w, s) ∈ S := fun w => hr.subset (mem_range_self w)
  ⟨h _, Submodule.smul_mem _ _ (mfderiv_mem_tangentLine h
    (hι.contMDiff.mdifferentiableAt (by simp)) _), norm_direction (velocity_ne_zero hι ξ)⟩

/-- The orientation covering of a member of a family of curves reaches all its unit tangent
vectors. -/
theorem range_unitTangent (hS : IsFibrewiseSubmanifold 1 S) (hι : IsImmersion (𝓡 1) 𝓘(ℝ, V) ∞ ι)
    (hr : range ι = {e | (e, s) ∈ S}) : range (unitTangent ι) = {z | (z, s) ∈ unitTangents S} := by
  refine subset_antisymm (range_subset_iff.2 (unitTangent_mem hι hr)) fun z hz => ?_
  obtain ⟨w, hw⟩ := hr.superset hz.1
  obtain ⟨ξ, rfl⟩ := TwistedIBundle.Cover.surjective_proj (I := 𝓡 1) w
  obtain ⟨e, v⟩ := z
  obtain rfl : ι (TwistedIBundle.Cover.proj ξ) = e := hw
  rcases eq_or_eq_neg_of_mem_unitTangents hS (unitTangent_mem hι hr ξ) hz with h | h
  · exact ⟨ξ, Prod.ext rfl h.symm⟩
  · exact ⟨TwistedIBundle.Cover.deck ξ, (unitTangent_deck ξ).trans (Prod.ext rfl h.symm)⟩

/-- **The canonical orientation and the tautological field.** A basis of the tangent line of the
orientation covering has the canonical orientation exactly when its vector goes to a positive
multiple of the tautological field on the unit tangent vectors. -/
theorem orientation_eq_iff_tangentLift (hS : IsFibrewiseSubmanifold 1 S)
    (hι : IsImmersion (𝓡 1) 𝓘(ℝ, V) ∞ ι) (hr : range ι = {e | (e, s) ∈ S})
    (ξ : OrientationCover (𝓡 1) W) (b : Basis (Fin (finrank ℝ Line)) ℝ (TangentSpace (𝓡 1) ξ)) (i) :
    b.orientation = OrientationCover.orientation.toFun ξ ↔ ∃ c : ℝ, 0 < c ∧
      mfderiv (𝓡 1) 𝓘(ℝ, V × V) (unitTangent ι) ξ (b i) =
        c • tangentLift S (unitTangent ι ξ, s) := by
  let o : Orientation ℝ Line (Fin (finrank ℝ Line)) := ξ.localOrientation
  let D : Line →L[ℝ] V × V := mfderiv (𝓡 1) 𝓘(ℝ, V × V) (unitTangent ι) ξ
  have hD : ∀ {u v}, D u = D v → u = v := fun {u v} h =>
    hι.injective_mfderiv (by simp) ξ.proj <| (fst_mfderiv_unitTangent hι ξ u).symm.trans <|
      (congrArg Prod.fst h).trans (fst_mfderiv_unitTangent hι ξ v)
  have hJ := unitTangent_mem hι hr ξ
  have hv : 0 < ‖toEuclidean (velocity ι ξ)‖ := by simpa using velocity_ne_zero hι ξ
  set c₀ := ‖toEuclidean (velocity ι ξ)‖
  have h₀ : D (positiveVector o) = c₀ • tangentLift S (unitTangent ι ξ, s) := by
    refine (inv_smul_eq_iff₀ hv.ne').1 ((existsUnique_tangent_lift hS hJ).unique
      ⟨Submodule.smul_mem _ _ (mfderiv_mem_tangentLine (unitTangent_mem hι hr)
        ((contMDiff_unitTangent hι).mdifferentiableAt (by simp)) _), ?_⟩ (tangentLift_spec hS hJ))
    exact congrArg (c₀⁻¹ • ·) (fst_mfderiv_unitTangent hι ξ _)
  rw [Published2.OrientationCover.orientation_toFun]
  refine (orientation_eq_iff (b := (b : Basis _ ℝ Line)) i).trans ⟨?_, ?_⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨c * c₀, mul_pos hc hv, (congrArg D h).trans ((map_smul D c _).trans ?_)⟩
    exact (congrArg (c • ·) h₀).trans (mul_smul c c₀ _).symm
  · rintro ⟨c, hc, h⟩
    refine ⟨c * c₀⁻¹, mul_pos hc (inv_pos.2 hv), hD (h.trans ?_)⟩
    rw [map_smul, h₀, smul_smul, inv_mul_cancel_right₀ hv.ne']

/-- Each member of a family of curves is a smoothly embedded manifold of dimension one. -/
theorem exists_isSmoothEmbedding (hS : IsFibrewiseSubmanifold 1 S) (s : P) :
    ∃ (W : Type) (_ : TopologicalSpace W) (_ : ChartedSpace Line W) (_ : IsManifold (𝓡 1) ∞ W)
      (ι : W → V), IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, V) ∞ ι ∧ range ι = {e | (e, s) ∈ S} :=
  let M : Canon.SignedSubmanifold Unit 1 V := .ofUnique (hS.isSubmanifold_fibre s)
  ⟨M.Space, inferInstance, inferInstance, inferInstance, M.incl, ⟨isImmersion_of_injective_mfderiv
    (by simp) M.contMDiff_incl M.injective_tangentMap, M.isEmbedding_incl⟩, M.range_incl⟩

end Published2.Links.OrientationCover
