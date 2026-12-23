/-
Orbits and stabilisers of smooth actions of compact Lie groups have slices.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Basic
import Canon.Lemmas.Manifold.SubmersionChart
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import Mathlib.Geometry.Manifold.Algebra.SMul
import Mathlib.Topology.Algebra.MulAction
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Orbits and stabilisers

Let a Lie group `G` act smoothly on a manifold `M`, both without boundary and of finite dimension.
The orbit map `g ↦ g • c` has differentials of constant rank, so near `1` it factors through a
submersion to `ℝⁿ`, `n` the rank.  This gives slice data for the stabiliser of `c` in `G`, and,
when `G` is compact and `M` is Hausdorff, for the orbit of `c` in `M`.

## Main statements

* `Manifold.finrank_range_mfderiv_orbitMap`: the rank of the differential of an orbit map.
* `Manifold.smul_eq_smul_of_coordinates`, `Manifold.exists_orbitMap_factorisation`: the normal form
  of an orbit map near `1`.
* `Manifold.exists_isOpen_image_orbitMap_eq`: for a compact group, images of open sets are open
  in the orbit.
* `Manifold.nonempty_sliceAt_stabilizer`, `Manifold.nonempty_sliceAt_orbit`: slice data.
* `Manifold.range_mfderiv_slice_val_stabilizer`: the tangent space of the stabiliser.
* `Manifold.surjective_mfderiv_orbitMap`: the orbit map submerges `G` onto the orbit.
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology Pointwise

noncomputable section

namespace Manifold

/-- For a compact group acting on a Hausdorff space, the image of an open set under an orbit map
is the trace on the orbit of an open set. -/
theorem exists_isOpen_image_orbitMap_eq {G M : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [CompactSpace G] [TopologicalSpace M] [T2Space M] [MulAction G M]
    {c : M} (hπ : Continuous fun g : G => g • c) {W : Set G} (hW : IsOpen W) :
    ∃ O : Set M, IsOpen O ∧ O ∩ MulAction.orbit G c = (fun g : G => g • c) '' W := by
  refine ⟨((fun g : G => g • c) '' (W * (MulAction.stabilizer G c : Set G))ᶜ)ᶜ,
    (hW.mul_right.isClosed_compl.isCompact.image hπ).isClosed.isOpen_compl, ?_⟩
  ext z
  constructor
  · rintro ⟨hz, g, rfl⟩
    obtain ⟨a, ha, s, hs, rfl⟩ : g ∈ W * (MulAction.stabilizer G c : Set G) :=
      not_not.1 fun hg => hz ⟨g, hg, rfl⟩
    exact ⟨a, ha, by simp only [mul_smul, MulAction.mem_stabilizer_iff.1 hs]⟩
  · rintro ⟨g, hg, rfl⟩
    refine ⟨?_, g, rfl⟩
    rintro ⟨h, hh, heq⟩
    refine hh ⟨g, hg, g⁻¹ * h, ?_, mul_inv_cancel_left g h⟩
    rw [SetLike.mem_coe, MulAction.mem_stabilizer_iff, mul_smul]
    exact (congrArg (g⁻¹ • ·) heq).trans (inv_smul_smul g c)

/-- If a linear map out of a product has rank at most that of the second factor and becomes
the second projection after a linear map, it vanishes on the first factor. -/
theorem apply_inl_eq_zero_of_comp_eq_snd {A B W : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] [FiniteDimensional ℝ B] [AddCommGroup W] [Module ℝ W]
    [FiniteDimensional ℝ W] (L : A × B →ₗ[ℝ] W) (P : W →ₗ[ℝ] B)
    (hPL : ∀ x, P (L x) = x.2)
    (hrank : finrank ℝ (LinearMap.range L) ≤ finrank ℝ B) (v : A) : L (v, 0) = 0 := by
  set P' : LinearMap.range L →ₗ[ℝ] B := P ∘ₗ (LinearMap.range L).subtype
  have hs : Surjective P' := fun q => ⟨⟨L (0, q), LinearMap.mem_range_self _ _⟩, hPL (0, q)⟩
  have hfin : finrank ℝ (LinearMap.range L) = finrank ℝ B :=
    le_antisymm hrank (LinearMap.finrank_le_finrank_of_surjective hs)
  have hi := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).2 hs
  exact congrArg Subtype.val (hi (a₁ := ⟨L (v, 0), LinearMap.mem_range_self _ _⟩) (a₂ := 0)
    ((hPL (v, 0)).trans (map_zero P').symm))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {K : Type*} [TopologicalSpace K] {J : ModelWithCorners ℝ F K}
  {M : Type*} [TopologicalSpace M] [ChartedSpace K M] [MulAction G M]

variable (I J) in
/-- The differential at `g` of the orbit map of `c`, as a linear map between model spaces. -/
def orbitMapDeriv (c : M) (g : G) : E →ₗ[ℝ] F :=
  (mfderiv I J (fun h : G => h • c) g).toLinearMap

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [LieGroup I ∞ G] in
/-- An orbit map is smooth. -/
theorem contMDiff_orbitMap [ContMDiffSMul I J ∞ G M] (c : M) :
    ContMDiff I J ∞ fun g : G => g • c :=
  contMDiff_id.smul contMDiff_const

variable [ContMDiffSMul I J ∞ G M]

omit [FiniteDimensional ℝ E] in
/-- The differential of an orbit map has at every element the rank that it has at `1`. -/
theorem finrank_range_mfderiv_orbitMap (c : M) (g : G) :
    finrank ℝ (LinearMap.range (orbitMapDeriv I J c g)) =
      finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) := by
  suffices key : ∀ a b : G, finrank ℝ (LinearMap.range (orbitMapDeriv I J c (a * b))) ≤
      finrank ℝ (LinearMap.range (orbitMapDeriv I J c b)) by
    refine le_antisymm ?_ ?_
    · have h := key g 1
      rwa [mul_one] at h
    · have h := key g⁻¹ g
      rwa [inv_mul_cancel] at h
  intro a b
  have hπ : ∀ x : G, MDifferentiableAt I J (fun h : G => h • c) x := fun x =>
    (contMDiff_orbitMap c x).mdifferentiableAt (by simp)
  have hL : MDifferentiableAt I I (fun h : G => a⁻¹ * h) (a * b) :=
    (contMDiffAt_const.mul contMDiffAt_id).mdifferentiableAt (n := ∞) (by simp)
  have hA : MDifferentiableAt J J (fun y : M => a • y) (b • c) :=
    (ContMDiffSMul.contMDiff_const_smul (I := I) (I' := J) (n := ∞) a).mdifferentiableAt (by simp)
  have he : (fun h : G => h • c) = (fun y : M => a • y) ∘
      ((fun h : G => h • c) ∘ fun h : G => a⁻¹ * h) :=
    funext fun h => by simp [comp_apply, ← mul_smul]
  let A : F →ₗ[ℝ] F := (mfderiv J J (fun y : M => a • y) (b • c)).toLinearMap
  have hle : LinearMap.range (orbitMapDeriv I J c (a * b)) ≤
      (LinearMap.range (orbitMapDeriv I J c b)).map A := by
    rintro _ ⟨v, rfl⟩
    have h1 := mfderiv_comp_apply_of_eq (I'' := J) (g := fun h : G => h • c)
      (f := fun h : G => a⁻¹ * h) (a * b) (hπ b) hL (inv_mul_cancel_left a b) v
    have h2 := mfderiv_comp_apply_of_eq (I'' := J) (g := fun y : M => a • y)
      (f := (fun h : G => h • c) ∘ fun h : G => a⁻¹ * h) (a * b) hA
      ((hπ _).comp _ hL) (by simp [comp_apply]) v
    rw [← he] at h2
    refine ⟨_, LinearMap.mem_range_self _ (@id E (mfderiv I I (fun h : G => a⁻¹ * h) (a * b) v)),
        ?_⟩
    exact (congrArg A h1).symm.trans h2.symm
  exact (Submodule.finrank_mono hle).trans (Submodule.finrank_map_le A _)

omit [FiniteDimensional ℝ E] in
/-- A map from a normed space that factors through an orbit map has derivatives of rank at most
that of the orbit map. -/
theorem finrank_range_fderiv_comp_orbitMap (c : M) {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] {γ : V → G} {p : V} {χ : M → F}
    (hγ : MDifferentiableAt 𝓘(ℝ, V) I γ p) (hχ : MDifferentiableAt J 𝓘(ℝ, F) χ (γ p • c)) :
    finrank ℝ (LinearMap.range (fderiv ℝ (fun q => χ (γ q • c)) p).toLinearMap) ≤
      finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) := by
  let A : F →ₗ[ℝ] F := (mfderiv J 𝓘(ℝ, F) χ (γ p • c)).toLinearMap
  have hπ : MDifferentiableAt I J (fun g : G => g • c) (γ p) :=
    (contMDiff_orbitMap c (γ p)).mdifferentiableAt (by simp)
  have hle : LinearMap.range (fderiv ℝ (fun q => χ (γ q • c)) p).toLinearMap ≤
      (LinearMap.range (orbitMapDeriv I J c (γ p))).map A := by
    rintro _ ⟨v, rfl⟩
    have h1 := mfderiv_comp_apply (I := 𝓘(ℝ, V)) (I'' := J) (g := fun g : G => g • c) (f := γ)
      p hπ hγ v
    have h2 := mfderiv_comp_apply (I := 𝓘(ℝ, V)) (I'' := 𝓘(ℝ, F)) (g := χ)
      (f := (fun g : G => g • c) ∘ γ) p hχ (hπ.comp p hγ) v
    rw [mfderiv_eq_fderiv] at h2
    exact ⟨_, LinearMap.mem_range_self _ _, ((congrArg A h1).symm.trans h2.symm)⟩
  refine (Submodule.finrank_mono hle).trans ((Submodule.finrank_map_le A _).trans ?_)
  rw [finrank_range_mfderiv_orbitMap]

variable [I.Boundaryless] [IsManifold J ∞ M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] in
/-- If coordinates `(w, u)` on `G` have `u` linear in the chart of the value of the orbit map and
there are as many `u` as the rank, the orbit map does not depend on `w`. -/
theorem smul_eq_smul_of_coordinates (c : M) {k n : ℕ}
    (hn : finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) = n)
    (e : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)))
    (P : F →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hei : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞
      e.symm e.target)
    (hev2 : ∀ g ∈ e.source, g • c ∈ (extChartAt J c).source ∧
      (e g).2 = P (extChartAt J c (g • c)))
    {B₁ : Set (EuclideanSpace ℝ (Fin k))} {B₂ : Set (EuclideanSpace ℝ (Fin n))}
    (hB₁ : IsOpen B₁) (hc₁ : IsPreconnected B₁) (hball : B₁ ×ˢ B₂ ⊆ e.target)
    {w w' : EuclideanSpace ℝ (Fin k)} (hw : w ∈ B₁) (hw' : w' ∈ B₁)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ∈ B₂) :
    e.symm (w, u) • c = e.symm (w', u) • c := by
  -- the orbit map in coordinates does not depend on the first variable
  set R : EuclideanSpace ℝ (Fin k) → F := fun x => extChartAt J c (e.symm (x, u) • c) with hR
  have hRd : ∀ x ∈ B₁, HasFDerivAt R (0 : EuclideanSpace ℝ (Fin k) →L[ℝ] F) x := by
    intro x hx
    have hxu : (x, u) ∈ e.target := hball ⟨hx, hu⟩
    have hg := hev2 _ (e.map_target hxu)
    -- all of `(z, v) ↦ chart (e.symm (z, v) • c)`
    set Rf : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) → F :=
      fun p => extChartAt J c (e.symm p • c) with hRf
    have hψ : MDifferentiableAt J 𝓘(ℝ, F) (extChartAt J c) (e.symm (x, u) • c) :=
      mdifferentiableAt_extChartAt (by rw [← extChartAt_source (I := J)]; exact hg.1)
    have hei' : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I
        e.symm (x, u) :=
      (hei.contMDiffAt (e.open_target.mem_nhds hxu)).mdifferentiableAt (by simp)
    have hπd : MDifferentiableAt I J (fun g : G => g • c) (e.symm (x, u)) :=
      (contMDiff_orbitMap c _).mdifferentiableAt (by simp)
    have hRfm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n))
        𝓘(ℝ, F) Rf (x, u) :=
      MDifferentiableAt.comp (I' := J) (x, u) hψ (hπd.comp (x, u) hei')
    set L := fderiv ℝ Rf (x, u) with hL
    have hLd : HasFDerivAt Rf L (x, u) := hRfm.differentiableAt.hasFDerivAt
    have hPL : P.comp L = ContinuousLinearMap.snd ℝ _ _ := by
      have h2 : (fun p => P (Rf p)) =ᶠ[𝓝 (x, u)] Prod.snd := by
        filter_upwards [e.open_target.mem_nhds hxu] with p hp
        have h := (hev2 _ (e.map_target hp)).2
        rw [e.right_inv hp] at h
        exact h.symm
      have h3 := P.hasFDerivAt.comp (x, u) hLd
      exact (h3.congr_of_eventuallyEq h2.symm).unique hasFDerivAt_snd
    have hrank : finrank ℝ (LinearMap.range L.toLinearMap) ≤ n :=
      (finrank_range_fderiv_comp_orbitMap c hei' hψ).trans hn.le
    have hzero : ∀ v : EuclideanSpace ℝ (Fin k), L (v, 0) = 0 :=
      apply_inl_eq_zero_of_comp_eq_snd L.toLinearMap P.toLinearMap
        (fun p => congrArg (fun f => f p) hPL) (hrank.trans finrank_euclideanSpace_fin.ge)
    have hcomp := HasFDerivAt.comp (f := fun z => (id z, u)) x hLd
      ((hasFDerivAt_id x).prodMk (hasFDerivAt_const u x))
    have hz : L.comp ((ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin k))).prod 0) = 0 :=
      ContinuousLinearMap.ext fun v => hzero v
    rw [hz] at hcomp
    exact hcomp
  have hconst : R w = R w' :=
    hB₁.is_const_of_fderiv_eq_zero hc₁
      (fun x hx => (hRd x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (hRd x hx).fderiv) hw hw'
  exact (extChartAt J c).injOn (hev2 _ (e.map_target (hball ⟨hw, hu⟩))).1
    (hev2 _ (e.map_target (hball ⟨hw', hu⟩))).1 hconst

/-- **The normal form of an orbit map near `1`.** With `n` the rank of the differential at `1`
there are smooth coordinates `(w, u)` on `G` near `1` in which the orbit map depends only on `u`,
and `u` is a smooth function of the value. -/
theorem exists_orbitMap_factorisation (c : M) {k n : ℕ}
    (hn : finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) = n)
    (hk : finrank ℝ E = k + n) :
    ∃ (e : OpenPartialHomeomorph G (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)))
      (B₁ : Set (EuclideanSpace ℝ (Fin k))) (B₂ : Set (EuclideanSpace ℝ (Fin n)))
      (O : Set M) (T : M → EuclideanSpace ℝ (Fin n)),
      IsOpen B₁ ∧ IsOpen B₂ ∧ IsOpen O ∧ (1 : G) ∈ e.source ∧ e 1 ∈ B₁ ×ˢ B₂ ∧
      B₁ ×ˢ B₂ ⊆ e.target ∧
      ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ e e.source ∧
      ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) I ∞
        e.symm e.target ∧
      ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ T O ∧
      (∀ g ∈ e.source, g • c ∈ O ∧ (e g).2 = T (g • c)) ∧
      ∀ w ∈ B₁, ∀ w' ∈ B₁, ∀ u ∈ B₂, e.symm (w, u) • c = e.symm (w', u) • c := by
  set O : Set M := (extChartAt J c).source with hO
  have hOo : IsOpen O := isOpen_extChartAt_source c
  set D : E →ₗ[ℝ] F := orbitMapDeriv I J c (1 : G) with hD
  -- a linear map that is bijective on the range of the differential
  obtain ⟨P, hP⟩ : ∃ P : F →L[ℝ] EuclideanSpace ℝ (Fin n), Surjective (P.toLinearMap ∘ₗ D) := by
    obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (LinearMap.range D).subtype
      (Submodule.ker_subtype _)
    let R : LinearMap.range D ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
      LinearEquiv.ofFinrankEq _ _ (by rw [hn, finrank_euclideanSpace_fin])
    refine ⟨LinearMap.toContinuousLinearMap (R.toLinearMap ∘ₗ L), fun u => ?_⟩
    obtain ⟨v, hv⟩ := (R.symm u).2
    refine ⟨v, ?_⟩
    show R (L (D v)) = u
    rw [hv, show L (R.symm u) = R.symm u from congrArg (fun f => f (R.symm u)) hL,
      R.apply_symm_apply]
  let D' : E →L[ℝ] EuclideanSpace ℝ (Fin n) := P.comp (LinearMap.toContinuousLinearMap D)
  obtain ⟨Q, S, hS⟩ := exists_continuousLinearEquiv_prod_of_surjective (n := k)
    (G' := D') (by rw [hk, finrank_euclideanSpace_fin]) hP
  set U : Set G := (extChartAt I (1 : G)).source ∩ (fun g : G => g • c) ⁻¹' O with hU
  have hUo : IsOpen U := (isOpen_extChartAt_source _).inter
    (hOo.preimage (contMDiff_orbitMap (I := I) (J := J) c).continuous)
  have h1U : (1 : G) ∈ U := ⟨mem_extChartAt_source 1, by
    show (1 : G) • c ∈ O
    rw [one_smul]; exact mem_extChartAt_source c⟩
  set T : M → EuclideanSpace ℝ (Fin n) := fun y => P (extChartAt J c y) with hT
  have hTs : ContMDiffOn J 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ T O :=
    P.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := c)).mono fun y hy => by
      rw [← extChartAt_source (I := J)]; exact hy)
  set f : G → EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n) :=
    fun g => (Q (extChartAt I 1 g), T (g • c)) with hf
  have hfU : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin n)) ∞ f U :=
    (Q.contMDiff.comp_contMDiffOn ((contMDiffOn_extChartAt (x := (1 : G))).mono fun g hg => by
      rw [← extChartAt_source (I := I)]; exact hg.1)).prodMk_space
      (hTs.comp (contMDiff_orbitMap c).contMDiffOn fun g hg => hg.2)
  have hfd : fderiv ℝ (f ∘ (extChartAt I (1 : G)).symm) (extChartAt I (1 : G) 1) = Q.prod D' := by
    have hm : MDifferentiableAt I J (fun g : G => g • c) 1 :=
      (contMDiff_orbitMap c 1).mdifferentiableAt (by simp)
    have hz : MDifferentiableAt I J (fun g : G => g • c) 1 ∧
        HasFDerivAt (writtenInExtChartAt I J 1 fun g : G => g • c)
          (LinearMap.toContinuousLinearMap D) (extChartAt I (1 : G) 1) := by
      refine ⟨hm, ?_⟩
      have h := hm.hasMFDerivAt.2
      rw [I.range_eq_univ] at h
      exact hasFDerivWithinAt_univ.1 h
    have h1 : (f ∘ (extChartAt I (1 : G)).symm) =ᶠ[𝓝 (extChartAt I (1 : G) 1)]
        fun z => (Q z, P (writtenInExtChartAt I J 1 (fun g : G => g • c) z)) := by
      filter_upwards [(isOpen_extChartAt_target 1).mem_nhds (mem_extChartAt_target (1 : G))]
        with z hz'
      simp only [f, T, comp_apply, writtenInExtChartAt, (extChartAt I (1 : G)).right_inv hz',
        one_smul]
    rw [h1.fderiv_eq]
    exact (Q.hasFDerivAt.prodMk (P.hasFDerivAt.comp _ hz.2)).fderiv
  obtain ⟨e, h1e, hes, hev, he, hei⟩ :=
    exists_openPartialHomeomorph_of_bijective_fderiv (f := f) hUo h1U hfU
      (by rw [hfd, ← hS]; exact S.bijective)
  have hev2 : ∀ g ∈ e.source, g • c ∈ O ∧ (e g).2 = T (g • c) := fun g hg =>
    ⟨(hes hg).1.2, congrArg Prod.snd (hev g hg)⟩
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (e.open_target.mem_nhds (e.map_source h1e))
  rw [show e 1 = ((e 1).1, (e 1).2) from rfl, ← ball_prod_same] at hball
  refine ⟨e, Metric.ball (e 1).1 ε, Metric.ball (e 1).2 ε, O, T, Metric.isOpen_ball,
    Metric.isOpen_ball, hOo, h1e, ⟨Metric.mem_ball_self hε, Metric.mem_ball_self hε⟩, hball,
    he, hei, hTs, hev2, ?_⟩
  exact fun w hw w' hw' u hu => smul_eq_smul_of_coordinates c hn e P hei hev2
    Metric.isOpen_ball (convex_ball _ _).isPreconnected hball hw hw' hu

/-- The orbit of a point under a compact group has slice data at that point, with model space of
the dimension of the rank of the orbit map. -/
theorem nonempty_sliceAt_orbit_self [CompactSpace G] [T2Space M] (c : M) {n : ℕ}
    (hn : finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) = n) :
    Nonempty (SliceAt J (EuclideanSpace ℝ (Fin n)) (MulAction.orbit G c) c) := by
  have hk : finrank ℝ E = (finrank ℝ E - n) + n :=
    (Nat.sub_add_cancel (hn ▸ LinearMap.finrank_range_le _)).symm
  obtain ⟨e, B₁, B₂, O, T, hB₁, hB₂, hO, h1e, h1B, hB, he, hei, hT, hev, hconst⟩ :=
    exists_orbitMap_factorisation (I := I) (J := J) c hn hk
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  obtain ⟨U₀, hU₀, hU₀eq⟩ := exists_isOpen_image_orbitMap_eq
    (contMDiff_orbitMap (I := I) (J := J) c).continuous (e.isOpen_inter_preimage (hB₁.prod hB₂))
  set s : EuclideanSpace ℝ (Fin n) → M := fun u => e.symm ((e 1).1, u) • c with hs
  have hsm : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ∞ s B₂ :=
    (contMDiff_orbitMap c).comp_contMDiffOn (hei.comp
      (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun u hu => hB ⟨h1B.1, hu⟩)
  have hTs : ∀ u ∈ B₂, s u ∈ O ∧ T (s u) = u := fun u hu => by
    have ht : ((e 1).1, u) ∈ e.target := hB ⟨h1B.1, hu⟩
    have h := hev _ (e.map_target ht)
    rw [e.right_inv ht] at h
    exact ⟨h.1, h.2.symm⟩
  set V := B₂ ∩ s ⁻¹' U₀ with hV
  have hVo : IsOpen V := hsm.continuousOn.isOpen_inter_preimage hB₂ hU₀
  have hs1 : s (e 1).2 = c := by
    show e.symm (e 1) • c = c
    rw [e.left_inv h1e, one_smul]
  refine ⟨{ U := U₀ ∩ (O ∩ T ⁻¹' V)
            V := V
            proj := T
            param := s
            isOpen_U := hU₀.inter (hT.continuousOn.isOpen_inter_preimage hO hVo)
            isOpen_V := hVo
            mem_U := ?_
            contMDiffOn_proj := hT.mono fun z hz => hz.2.1
            contMDiffOn_param := hsm.mono inter_subset_left
            proj_param := fun u hu => ?_
            param_proj := fun z hz => ?_ }⟩
  · have hc : c ∈ U₀ := by
      have h : c ∈ (fun g : G => g • c) '' (e.source ∩ e ⁻¹' B₁ ×ˢ B₂) :=
        ⟨1, ⟨h1e, h1B⟩, one_smul G c⟩
      rw [← hU₀eq] at h
      exact h.1
    refine ⟨hc, ?_⟩
    rw [← hs1]
    exact ⟨(hTs _ h1B.2).1, by
      show T (s (e 1).2) ∈ V
      rw [(hTs _ h1B.2).2]
      exact ⟨h1B.2, by rw [mem_preimage, hs1]; exact hc⟩⟩
  · exact ⟨⟨MulAction.mem_orbit c _, hu.2, (hTs u hu.1).1,
      (congrArg (· ∈ V) (hTs u hu.1).2).mpr hu⟩, (hTs u hu.1).2⟩
  · obtain ⟨hzC, hzU, -, hzV⟩ := hz
    refine ⟨hzV, ?_⟩
    obtain ⟨g, ⟨hge, hgB⟩, rfl⟩ : z ∈ (fun g : G => g • c) '' (e.source ∩ e ⁻¹' B₁ ×ˢ B₂) :=
      hU₀eq ▸ ⟨hzU, hzC⟩
    have h2 := (hev g hge).2
    show e.symm ((e 1).1, T (g • c)) • c = g • c
    rw [← h2, hconst _ h1B.1 _ hgB.1 _ hgB.2, Prod.mk.eta, e.left_inv hge]

omit [IsManifold J ∞ M] [I.Boundaryless] in
/-- The rank of the orbit maps is constant along an orbit. -/
theorem finrank_range_mfderiv_orbitMap_smul (c : M) (g : G) :
    finrank ℝ (LinearMap.range (orbitMapDeriv I J (g • c) (1 : G))) =
      finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) := by
  suffices key : ∀ (a : G) (b : M),
      finrank ℝ (LinearMap.range (orbitMapDeriv I J (a • b) (1 : G))) ≤
      finrank ℝ (LinearMap.range (orbitMapDeriv I J b (1 : G))) by
    have h := key g⁻¹ (g • c)
    rw [inv_smul_smul] at h
    exact le_antisymm (key g c) h
  intro a b
  rw [← finrank_range_mfderiv_orbitMap (I := I) (J := J) b a]
  refine Submodule.finrank_mono ?_
  rintro _ ⟨v, rfl⟩
  have he : (fun h : G => h • (a • b)) = (fun h : G => h • b) ∘ fun h : G => h * a :=
    funext fun h => smul_smul h a b
  have h1 := mfderiv_comp_apply_of_eq (I'' := J) (g := fun h : G => h • b)
    (f := fun h : G => h * a) 1
    ((contMDiff_orbitMap (I := I) (J := J) b a).mdifferentiableAt (by simp))
    (((contMDiff_id (I := I)).mul contMDiff_const 1).mdifferentiableAt (n := ∞) (by simp))
    (one_mul a) v
  rw [← he] at h1
  exact ⟨@id E (mfderiv I I (fun h : G => h * a) 1 v), h1.symm⟩

/-- The orbit of a point under a compact group has slice data at each of its points. -/
theorem nonempty_sliceAt_orbit [CompactSpace G] [T2Space M] (c : M) {n : ℕ}
    (hn : finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) = n) {p : M}
    (hp : p ∈ MulAction.orbit G c) :
    Nonempty (SliceAt J (EuclideanSpace ℝ (Fin n)) (MulAction.orbit G c) p) := by
  obtain ⟨g, rfl⟩ := hp
  rw [← MulAction.orbit_eq_iff.2 (MulAction.mem_orbit c g)]
  exact nonempty_sliceAt_orbit_self _ ((finrank_range_mfderiv_orbitMap_smul c g).trans hn)

/-- A stabiliser has slice data at each of its elements, with model space of the dimension of the
kernel of the differential of the orbit map. -/
theorem nonempty_sliceAt_stabilizer (c : M) {k : ℕ}
    (hk : finrank ℝ (LinearMap.ker (orbitMapDeriv I J c (1 : G))) = k) {h : G}
    (hh : h • c = c) :
    Nonempty (SliceAt I (EuclideanSpace ℝ (Fin k)) (MulAction.stabilizer G c : Set G) h) := by
  have hE : finrank ℝ E =
      k + finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) := by
    rw [← hk, add_comm]
    exact (LinearMap.finrank_range_add_finrank_ker _).symm
  obtain ⟨e, B₁, B₂, O, T, hB₁, hB₂, hO, h1e, h1B, hB, he, hei, hT, hev, hconst⟩ :=
    exists_orbitMap_factorisation (I := I) (J := J) c rfl hE
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  have hstab : ∀ g, g ∈ (MulAction.stabilizer G c : Set G) ↔ g • c = c :=
    fun g => MulAction.mem_stabilizer_iff
  have hh' : h⁻¹ • c = c := inv_smul_eq_iff.2 hh.symm
  have hu : ∀ g ∈ e.source, g • c = c → (e g).2 = (e 1).2 := fun g hg hgc => by
    rw [(hev g hg).2, (hev 1 h1e).2, hgc, one_smul]
  have hinv : ∀ w ∈ B₁, e.symm (w, (e 1).2) • c = c := fun w hw => by
    rw [hconst w hw _ h1B.1 _ h1B.2, Prod.mk.eta, e.left_inv h1e, one_smul]
  refine ⟨{ U := (fun g => h⁻¹ * g) ⁻¹' (e.source ∩ e ⁻¹' B₁ ×ˢ B₂)
            V := B₁
            proj := fun g => (e (h⁻¹ * g)).1
            param := fun w => h * e.symm (w, (e 1).2)
            isOpen_U := (e.isOpen_inter_preimage (hB₁.prod hB₂)).preimage (continuous_const_mul _)
            isOpen_V := hB₁
            mem_U := by simpa using And.intro h1e h1B
            contMDiffOn_proj := ?_
            contMDiffOn_param := ?_
            proj_param := fun w hw => ?_
            param_proj := fun g hg => ?_ }⟩
  · exact contDiff_fst.contMDiff.comp_contMDiffOn
      (he.comp (contMDiff_const.mul contMDiff_id).contMDiffOn fun g hg => hg.1)
  · exact (contMDiff_const.mul contMDiff_id).comp_contMDiffOn (hei.comp
      (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn fun w hw => hB ⟨hw, h1B.2⟩)
  · have ht : (w, (e 1).2) ∈ e.target := hB ⟨hw, h1B.2⟩
    refine ⟨⟨(hstab _).2 (by rw [mul_smul, hinv w hw, hh]), ?_⟩, ?_⟩
    · show h⁻¹ * (h * e.symm (w, (e 1).2)) ∈ e.source ∩ e ⁻¹' B₁ ×ˢ B₂
      rw [inv_mul_cancel_left]
      exact ⟨e.map_target ht, by rw [mem_preimage, e.right_inv ht]; exact ⟨hw, h1B.2⟩⟩
    · show (e (h⁻¹ * (h * e.symm (w, (e 1).2)))).1 = w
      rw [inv_mul_cancel_left, e.right_inv ht]
  · obtain ⟨hgc, hge, hgB⟩ := hg
    have hc' : (h⁻¹ * g) • c = c := by rw [mul_smul, (hstab g).1 hgc, hh']
    refine ⟨hgB.1, ?_⟩
    show h * e.symm ((e (h⁻¹ * g)).1, (e 1).2) = g
    rw [← hu _ hge hc', Prod.mk.eta, e.left_inv hge, mul_inv_cancel_left]

omit [FiniteDimensional ℝ F] [I.Boundaryless] [IsManifold J ∞ M] in
/-- The tangent space at `1` of the stabiliser, in the slice structure, is the kernel of the
differential of the orbit map. -/
theorem range_mfderiv_slice_val_stabilizer (c : M) {k : ℕ}
    (hk : finrank ℝ (LinearMap.ker (orbitMapDeriv I J c (1 : G))) = k)
    (d : ∀ p : ↥(MulAction.stabilizer G c : Set G),
      SliceAt I (EuclideanSpace ℝ (Fin k)) (MulAction.stabilizer G c : Set G) p) :
    letI := sliceChartedSpace d
    LinearMap.range (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I
        (Subtype.val : ↥(MulAction.stabilizer G c : Set G) → G) ⟨1, one_mem _⟩).toLinearMap =
      LinearMap.ker (mfderiv I J (fun g : G => g • c) 1).toLinearMap := by
  let _ := sliceChartedSpace d
  let p₀ : ↥(MulAction.stabilizer G c : Set G) := ⟨1, one_mem _⟩
  let V : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) I
    (Subtype.val : ↥(MulAction.stabilizer G c : Set G) → G) p₀).toLinearMap
  show LinearMap.range V = LinearMap.ker (orbitMapDeriv I J c (1 : G))
  refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
  · rintro _ ⟨v, rfl⟩
    have h := mfderiv_comp_apply (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (I'' := J)
      (g := fun g : G => g • c) (f := (Subtype.val : ↥(MulAction.stabilizer G c : Set G) → G))
      p₀ ((contMDiff_orbitMap c _).mdifferentiableAt (by simp))
      ((contMDiff_slice_val d _).mdifferentiableAt (by simp)) v
    rw [show (fun g : G => g • c) ∘ (Subtype.val : ↥(MulAction.stabilizer G c : Set G) → G) =
      fun _ => c from funext fun g => MulAction.mem_stabilizer_iff.1 g.2, mfderiv_const] at h
    exact h.symm
  · rw [LinearMap.finrank_range_of_inj (f := V) (injective_mfderiv_slice_val d p₀),
      finrank_euclideanSpace_fin, hk]

omit [I.Boundaryless] in
/-- In a slice structure of the orbit with the dimension of the rank, the orbit map of each of
its points submerges `G` onto it. -/
theorem surjective_mfderiv_orbitMap (c : M) {n : ℕ}
    (hn : finrank ℝ (LinearMap.range (orbitMapDeriv I J c (1 : G))) = n)
    (d : ∀ p : MulAction.orbit G c,
      SliceAt J (EuclideanSpace ℝ (Fin n)) (MulAction.orbit G c) p) (p : MulAction.orbit G c) :
    letI := sliceChartedSpace d
    Surjective (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun g : G => g • p) 1) := by
  let _ := sliceChartedSpace d
  let _ := isManifold_slice d
  have hsm : ContMDiff I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ fun g : G => g • p :=
    contMDiff_slice_of_comp_val d (contMDiff_orbitMap p.1)
  let S : E →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (mfderiv I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (fun g : G => g • p) 1).toLinearMap
  let V : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] F := (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
    (Subtype.val : MulAction.orbit G c → M) p).toLinearMap
  have hcomp : V ∘ₗ S = orbitMapDeriv I J p.1 (1 : G) := by
    refine LinearMap.ext fun v => ?_
    exact (mfderiv_comp_apply_of_eq (I'' := J) (g := (Subtype.val : MulAction.orbit G c → M))
      (f := fun g : G => g • p) 1 ((contMDiff_slice_val d _).mdifferentiableAt (by simp))
      ((hsm 1).mdifferentiableAt (by simp)) (one_smul G p) v).symm
  have hrk : finrank ℝ (LinearMap.range (orbitMapDeriv I J p.1 (1 : G))) = n := by
    obtain ⟨g, hg⟩ := p.2
    rw [← hg]
    exact (finrank_range_mfderiv_orbitMap_smul c g).trans hn
  show Surjective S
  rw [← LinearMap.range_eq_top]
  refine Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le _) ?_)
  rw [finrank_euclideanSpace_fin]
  refine hrk.symm.le.trans ?_
  rw [← hcomp, LinearMap.range_comp]
  exact Submodule.finrank_map_le _ _

end Manifold
