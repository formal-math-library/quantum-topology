/-
Parallel lifts over the simplices of a triangulation.
-/
import Canon.Lemmas.Gauge.ParallelLift
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Parallel lifts over the simplices of a triangulation

For a connection with local parallel frames the parallel sections over the open star of a face
take every value at the barycentre, so a system of frames has the rank of the local frames; and
its functions extend over the closed faces as parallel lifts with the same transition matrices.

## Main results

* `Gauge.IsReidemeisterTorsion.exists_parallelSection_openStar`.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem.rank_eq_of_hasLocalFrames`.
* `Gauge.IsReidemeisterTorsion.IsFrameSystem.exists_faceLift`.
-/

namespace Gauge

open scoped Manifold ContDiff Topology

open Set Filter

set_option maxSynthPendingDepth 3

noncomputable section

namespace IsReidemeisterTorsion

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {r m : ℕ}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {T : TriangulationB M}
  {f : (Fin T.numVertices → ℝ) → M} {s s' : Finset (Fin T.numVertices)}

/-- A closed face is compact. -/
theorem isCompact_closedFace {ι : Type*} [Fintype ι] (s : Finset ι) :
    IsCompact (AbstractSimplicialComplex.closedFace s) := by
  have h : AbstractSimplicialComplex.closedFace s =
      stdSimplex ℝ ι ∩ ⋂ i, {x : ι → ℝ | i ∉ s → x i = 0} := by
    ext x
    simp [AbstractSimplicialComplex.closedFace]
  rw [h]
  refine (isCompact_stdSimplex ℝ ι).inter_right (isClosed_iInter fun i => ?_)
  by_cases hi : i ∈ s
  · simp [hi]
  · simpa [hi] using isClosed_eq (continuous_apply (A := fun _ : ι => ℝ) i) continuous_const

/-- A closed face is convex. -/
theorem convex_closedFace {ι : Type*} [Fintype ι] (s : Finset ι) :
    Convex ℝ (AbstractSimplicialComplex.closedFace s) := by
  intro x hx y hy a b ha hb hab
  exact ⟨convex_stdSimplex ℝ ι hx.1 hy.1 ha hb hab,
    fun i hi => by simp [hx.2 i hi, hy.2 i hi]⟩

/-- The barycentre of a set of vertices. -/
def faceCentre {ι : Type*} [Fintype ι] [DecidableEq ι] (s : Finset ι) (i : ι) : ℝ :=
  if i ∈ s then (s.card : ℝ)⁻¹ else 0

/-- The barycentre of a non-empty set of vertices is a point of its closed face. -/
theorem faceCentre_mem {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι} (hs : s.Nonempty) :
    faceCentre s ∈ AbstractSimplicialComplex.closedFace s := by
  refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => if_neg hi⟩
  · unfold faceCentre
    split_ifs <;> positivity
  · simp only [faceCentre, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hs.card_pos.ne')

/-- The barycentre has no vanishing coordinate on its vertices. -/
theorem faceCentre_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {s : Finset ι} {i : ι}
    (hi : i ∈ s) : faceCentre s i ≠ 0 := by
  simp only [faceCentre, if_pos hi, ne_eq, inv_eq_zero, Nat.cast_eq_zero]
  exact Finset.card_ne_zero_of_mem hi

/-- A closed face of a triangulation lies in the realisation. -/
theorem closedFace_subset_stdRealization (hs : s ∈ faces T) :
    AbstractSimplicialComplex.closedFace s ⊆ T.complex.stdRealization :=
  fun _ hy => mem_iUnion₂.2 ⟨s, mem_faces.1 hs, hy⟩

/-- A face of a triangulation is not empty. -/
theorem nonempty_of_mem_faces (hs : s ∈ faces T) : s.Nonempty :=
  (T.complex.isRelLowerSet_faces (mem_faces.1 hs)).1

/-- An extension of the homeomorphism of a triangulation is continuous on the realisation. -/
theorem continuousOn_of_eq_toHomeomorph
    (hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y) :
    ContinuousOn f T.complex.stdRealization :=
  continuousOn_iff_continuous_domRestrict.2 (T.toHomeomorph.continuous.congr fun y => (hf y).symm)

/-- A point with non-zero coordinates at a set of vertices goes to its open star. -/
theorem apply_mem_openStarB (hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y)
    {y : Fin T.numVertices → ℝ} (hy : y ∈ T.complex.stdRealization) (h : ∀ v ∈ s, y v ≠ 0) :
    f y ∈ openStarB T s := by
  rw [show f y = T.toHomeomorph ⟨y, hy⟩ from hf ⟨y, hy⟩]
  exact ⟨⟨y, hy⟩, h, rfl⟩

/-- The barycentre of a face goes to its open star. -/
theorem centre_mem_openStarB (hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y)
    (hs : s ∈ faces T) : f (faceCentre s) ∈ openStarB T s :=
  apply_mem_openStarB hf (closedFace_subset_stdRealization hs
    (faceCentre_mem (nonempty_of_mem_faces hs))) fun _ hv => faceCentre_ne_zero hv

variable [FiniteDimensional ℝ 𝔸] [I.Boundaryless]

/-- **Parallel sections over open stars.**  They take every value at the barycentre. -/
theorem exists_parallelSection_openStar (hA : HasLocalFrames A B r)
    (hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y) (hs : s ∈ faces T) {Y : 𝔸}
    (hY : Y ∈ Submodule.span ℝ (lieAlgebra G)) :
    ∃ u ∈ parallelSections A (openStarB T s), u (f (faceCentre s)) = Y := by
  classical
  have hcont := continuousOn_of_eq_toHomeomorph hf
  have hne := nonempty_of_mem_faces hs
  have hsub : ∀ {a b : Finset (Fin T.numVertices)}, a ⊆ b →
      AbstractSimplicialComplex.closedFace a ⊆ AbstractSimplicialComplex.closedFace b :=
    fun h y hy => ⟨hy.1, fun i hi => hy.2 i fun hi' => hi (h hi')⟩
  have hL : ∀ t, ∃ σ : (Fin T.numVertices → ℝ) → 𝔸, t ∈ faces T → s ⊆ t →
      IsParallelLift A B r f (AbstractSimplicialComplex.closedFace t) σ ∧
        σ (faceCentre s) = Y := by
    intro t
    by_cases ht : t ∈ faces T ∧ s ⊆ t
    · obtain ⟨σ, h⟩ := exists_isParallelLift hA (isCompact_closedFace t) (convex_closedFace t)
        (hcont.mono (closedFace_subset_stdRealization ht.1))
        (hsub ht.2 (faceCentre_mem hne)) hY
      exact ⟨σ, fun _ _ => h⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ ht⟩
  choose L hL using hL
  let S : (Fin T.numVertices → ℝ) → Finset (Fin T.numVertices) :=
    fun y => Finset.univ.filter fun v => y v ≠ 0
  have hS : ∀ y ∈ T.complex.stdRealization, (∀ v ∈ s, y v ≠ 0) →
      S y ∈ faces T ∧ s ⊆ S y ∧ y ∈ AbstractSimplicialComplex.closedFace (S y) := by
    intro y hy hys
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 hy
    have hsS : s ⊆ S y := fun v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, hys v hv⟩
    refine ⟨mem_faces.2 (T.down_closed t ht _ (fun v hv => ?_) (hne.mono hsS)), hsS, hyt.1,
      fun v hv => ?_⟩
    · by_contra hvt
      exact (Finset.mem_filter.1 hv).2 (hyt.2 v hvt)
    · by_contra h
      exact hv (Finset.mem_filter.2 ⟨Finset.mem_univ v, h⟩)
  -- the lifts agree where their faces meet
  have hagree : ∀ {a b : Finset (Fin T.numVertices)} {y : Fin T.numVertices → ℝ},
      a ∈ faces T → b ∈ faces T → s ⊆ a → a ⊆ b →
      y ∈ AbstractSimplicialComplex.closedFace a → L a y = L b y := by
    intro a b y ha hb hsa hab hy
    exact (hL a ha hsa).1.eqOn ((hL b hb (hsa.trans hab)).1.mono (hsub hab))
      (hcont.mono (closedFace_subset_stdRealization ha)) (convex_closedFace a).isPreconnected
      (hsub hsa (faceCentre_mem hne))
      ((hL a ha hsa).2.trans (hL b hb (hsa.trans hab)).2.symm) hy
  set V := openStarB T s
  let y_ : M → Fin T.numVertices → ℝ := fun x => (T.toHomeomorph.symm x).1
  refine ⟨V.indicator fun x => L (S (y_ x)) (y_ x), fun x => ⟨fun hx => indicator_of_notMem hx _,
    fun hx => ?_⟩, ?_⟩
  · have hy0 : y_ x ∈ T.complex.stdRealization := (T.toHomeomorph.symm x).2
    have hy0s : ∀ v ∈ s, y_ x v ≠ 0 := by
      obtain ⟨p, hp, rfl⟩ := hx
      simpa [y_] using hp
    have hfy : f (y_ x) = x :=
      (hf (T.toHomeomorph.symm x)).trans (T.toHomeomorph.apply_symm_apply x)
    obtain ⟨hS0, hsS0, hyS0⟩ := hS _ hy0 hy0s
    obtain ⟨U, hU, hxU, e, he⟩ := hA x
    set c : Fin r → ℝ := fun i => B (e i x) (L (S (y_ x)) (y_ x))
    have hev : ∀ᶠ y in 𝓝 (y_ x), ∀ t ∈ faces T,
        S (y_ x) ⊆ t → y ∈ AbstractSimplicialComplex.closedFace t →
          L t y = ∑ i, c i • e i (f y) := by
      refine (eventually_all_finset _).2 fun t ht => ?_
      by_cases hSt : S (y_ x) ⊆ t
      · have h1 := (hL t ht (hsS0.trans hSt)).1.eventually_eq_sum
          (hcont.mono (closedFace_subset_stdRealization ht)) he hU (hsub hSt hyS0)
          (hfy.symm ▸ hxU)
        rw [hfy, ← hagree hS0 ht hsS0 hSt hyS0] at h1
        exact (eventually_nhdsWithin_iff.1 h1).mono fun y hy _ hyt => hy hyt
      · exact Eventually.of_forall fun y h => absurd h hSt
    have hS_mono : ∀ᶠ y in 𝓝 (y_ x), S (y_ x) ⊆ S y := by
      have h : ∀ᶠ y in 𝓝 (y_ x), ∀ v ∈ S (y_ x), y v ≠ 0 :=
        (eventually_all_finset _).2 fun v hv =>
          (continuous_apply (A := fun _ => ℝ) v).continuousAt.eventually_ne
            (Finset.mem_filter.1 hv).2
      exact h.mono fun y hy v hv => Finset.mem_filter.2 ⟨Finset.mem_univ v, hy v hv⟩
    have hW : IsOpen (V ∩ U) := (isOpen_openStar T s).inter hU
    have hmem : (∑ i, c i • (V ∩ U).indicator (e i)) ∈ parallelSections A (V ∩ U) :=
      Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (he.indicator_mem_parallelSections hW inter_subset_right i)
    have heq : V.indicator (fun z => L (S (y_ z)) (y_ z)) =ᶠ[𝓝 x]
        ∑ i, c i • (V ∩ U).indicator (e i) := by
      have hy : Tendsto y_ (𝓝 x) (𝓝 (y_ x)) :=
        (continuous_subtype_val.comp T.toHomeomorph.symm.continuous).tendsto x
      filter_upwards [hy.eventually (hev.and hS_mono), hW.mem_nhds ⟨hx, hxU⟩] with z hz hzW
      have hzs : ∀ v ∈ s, y_ z v ≠ 0 := fun v hv => (Finset.mem_filter.1 (hz.2 (hsS0 hv))).2
      obtain ⟨hSz, -, hzSz⟩ := hS _ (T.toHomeomorph.symm z).2 hzs
      have hfz : f (y_ z) = z :=
        (hf (T.toHomeomorph.symm z)).trans (T.toHomeomorph.apply_symm_apply z)
      rw [indicator_of_mem hzW.1, hz.1 _ hSz hz.2 hzSz, hfz, Finset.sum_apply]
      simp only [Pi.smul_apply, indicator_of_mem hzW]
    obtain ⟨h1, h2, h3⟩ := (hmem x).2 ⟨hx, hxU⟩
    refine ⟨heq.eq_of_nhds ▸ h1, h2.congr_of_eventuallyEq heq, fun v => ?_⟩
    rw [heq.eq_of_nhds]
    refine Eq.trans ?_ (h3 v)
    exact congrArg (fun L : TangentSpace I x →L[ℝ] 𝔸 => L v)
      (heq.mfderiv_eq (I := I) (I' := 𝓘(ℝ, 𝔸)))
  · have hz := closedFace_subset_stdRealization hs (faceCentre_mem hne)
    have hyz : y_ (f (faceCentre s)) = faceCentre s := by
      simp [y_, show f (faceCentre s) = T.toHomeomorph ⟨_, hz⟩ from hf ⟨_, hz⟩]
    obtain ⟨h1, h2, -⟩ := hS _ hz fun v hv => faceCentre_ne_zero hv
    rw [indicator_of_mem (centre_mem_openStarB hf hs), hyz]
    exact (hL _ h1 h2).2

variable {e : Finset (Fin T.numVertices) → Fin m → M → 𝔸}
  {g : Finset (Fin T.numVertices) → Finset (Fin T.numVertices) → Matrix (Fin m) (Fin m) ℝ}

/-- **The rank of a system of frames** is the rank of the local frames. -/
theorem IsFrameSystem.rank_eq_of_hasLocalFrames (hFS : IsFrameSystem A B T e g)
    (hA : HasLocalFrames A B r) [Nonempty M] : m = r := by
  obtain ⟨x₀⟩ := ‹Nonempty M›
  obtain ⟨v, -⟩ := exists_mem_openStar_singleton T x₀
  have hs : ({v} : Finset (Fin T.numVertices)) ∈ faces T :=
    mem_faces.2 (T.complex.singleton_mem v)
  classical
  let f : (Fin T.numVertices → ℝ) → M := fun y =>
    if h : y ∈ T.complex.stdRealization then T.toHomeomorph ⟨y, h⟩ else x₀
  have hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y := fun y => dif_pos y.2
  obtain ⟨U, hU, hxU, a, ha⟩ := hA (f (faceCentre {v}))
  set x := f (faceCentre {v})
  have hx : x ∈ openStarB T {v} := centre_mem_openStarB hf hs
  set C : Matrix (Fin r) (Fin m) ℝ := Matrix.of fun k j => B (a k x) (e {v} j x)
  have hmem : ∀ j, e {v} j ∈ parallelSections A (openStarB T {v}) := fun j =>
    (hFS.1 _ hs).2.1 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hC : ∀ j, ∑ k, C k j • a k x = e {v} j x := fun j =>
    ha.sum_smul_eq x hxU _ ((hmem j x).2 hx).1
  have h1 : C.transpose * C = 1 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.one_apply, ← (hFS.1 _ hs).2.2 x hx i j]
    conv_rhs => rw [← hC i, ← hC j, bilin_sum_smul_sum_smul (ha.orthonormal x hxU)]
    rfl
  have hD : ∀ k, ∃ d : Fin m → ℝ, ∑ j, d j • e {v} j x = a k x := by
    intro k
    obtain ⟨u, hu, hux⟩ := exists_parallelSection_openStar hA hf hs (ha.mem_span k x hxU)
    rw [← (hFS.1 _ hs).2.1] at hu
    obtain ⟨d, hd⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hu
    exact ⟨d, by rw [← hux, ← hd]; simp [x]⟩
  choose d hd using hD
  have h2 : C * Matrix.of (fun j k => d k j) = 1 := by
    ext i k
    rw [Matrix.mul_apply, Matrix.one_apply, ← ha.orthonormal x hxU i k, ← hd k, map_sum]
    exact Finset.sum_congr rfl fun j _ => by
      simp only [C, Matrix.of_apply, map_smul, smul_eq_mul, mul_comm]
  refine le_antisymm ?_ ?_
  · have h := (Matrix.rank_mul_le_right C.transpose C).trans (Matrix.rank_le_card_height C)
    rwa [h1, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at h
  · have h := (Matrix.rank_mul_le_left C (Matrix.of fun j k => d k j)).trans
      (Matrix.rank_le_card_width C)
    rwa [h2, Matrix.rank_one, Fintype.card_fin, Fintype.card_fin] at h

/-- **Frames over closed faces.**  The functions of a system of frames extend over the closed
faces as parallel lifts, orthonormal, with the same transition matrices. -/
theorem IsFrameSystem.exists_faceLift (hFS : IsFrameSystem A B T e g)
    (hA : HasLocalFrames A B r) (hf : ∀ y : T.complex.stdRealization, f y = T.toHomeomorph y) :
    ∃ τ : Finset (Fin T.numVertices) → Fin m → (Fin T.numVertices → ℝ) → 𝔸,
      (∀ s ∈ faces T, (∀ j,
          IsParallelLift A B r f (AbstractSimplicialComplex.closedFace s) (τ s j)) ∧
        ∀ y ∈ AbstractSimplicialComplex.closedFace s, ∀ i j,
          B (τ s i y) (τ s j y) = if i = j then 1 else 0) ∧
      ∀ s ∈ faces T, ∀ s' ∈ faces T, s ⊆ s' → ∀ y ∈ AbstractSimplicialComplex.closedFace s,
        ∀ j, τ s j y = ∑ i, g s s' i j • τ s' i y := by
  have hcont := continuousOn_of_eq_toHomeomorph hf
  have hmem : ∀ s ∈ faces T, ∀ j, e s j ∈ parallelSections A (openStarB T s) := fun s hs j =>
    (hFS.1 s hs).2.1 ▸ Submodule.subset_span ⟨j, rfl⟩
  have hτ : ∀ s j, ∃ σ : (Fin T.numVertices → ℝ) → 𝔸, s ∈ faces T →
      IsParallelLift A B r f (AbstractSimplicialComplex.closedFace s) σ ∧
        σ (faceCentre s) = e s j (f (faceCentre s)) := by
    intro s j
    by_cases hs : s ∈ faces T
    · obtain ⟨σ, h⟩ := exists_isParallelLift hA (isCompact_closedFace s) (convex_closedFace s)
        (hcont.mono (closedFace_subset_stdRealization hs))
        (faceCentre_mem (nonempty_of_mem_faces hs))
        ((hmem s hs j (f (faceCentre s))).2 (centre_mem_openStarB hf hs)).1
      exact ⟨σ, fun _ => h⟩
    · exact ⟨0, fun h => absurd h hs⟩
  choose τ hτ using hτ
  refine ⟨τ, fun s hs => ⟨fun j => (hτ s j hs).1, fun y hy i j => ?_⟩,
    fun s hs s' hs' hss y hy j => ?_⟩
  · rw [(hτ s i hs).1.bilin_eq (hτ s j hs).1 (hcont.mono (closedFace_subset_stdRealization hs))
      (convex_closedFace s).isPreconnected (faceCentre_mem (nonempty_of_mem_faces hs)) hy,
      (hτ s i hs).2, (hτ s j hs).2]
    exact (hFS.1 s hs).2.2 _ (centre_mem_openStarB hf hs) i j
  · set K := AbstractSimplicialComplex.closedFace s'
    have hK := hcont.mono (closedFace_subset_stdRealization hs')
    have hsub : AbstractSimplicialComplex.closedFace s ⊆ K :=
      fun z hz => ⟨hz.1, fun i hi => hz.2 i fun hi' => hi (hss hi')⟩
    have hR : IsParallelLift A B r f K fun z => ∑ i, g s s' i j • τ s' i z :=
      isParallelLift_sum_smul hA hK _ _ fun i _ => (hτ s' i hs').1
    -- the part of the face `s'` over the open star of `s`
    set W := K ∩ {z | ∀ v ∈ s, z v ≠ 0}
    have hW : IsPreconnected W := by
      refine Convex.isPreconnected ?_
      intro a ha b hb α β hα hβ hαβ
      refine ⟨convex_closedFace s' ha.1 hb.1 hα hβ hαβ, fun v hv => ?_⟩
      have h1 : 0 < a v := lt_of_le_of_ne (ha.1.1.1 v) (Ne.symm (ha.2 v hv))
      have h2 : 0 < b v := lt_of_le_of_ne (hb.1.1.1 v) (Ne.symm (hb.2 v hv))
      show α * a v + β * b v ≠ 0
      rcases hα.eq_or_lt with rfl | hα'
      · rw [show β = 1 by linarith]
        simpa using h2.ne'
      · exact (add_pos_of_pos_of_nonneg (mul_pos hα' h1) (mul_nonneg hβ h2.le)).ne'
    have hWK : W ⊆ K := inter_subset_left
    have hl : IsParallelLift A B r f W (e s j ∘ f) :=
      isParallelLift_parallelSections hA (hK.mono hWK) (isOpen_openStar T s) (hmem s hs j)
        fun z hz => apply_mem_openStarB hf (closedFace_subset_stdRealization hs' hz.1) hz.2
    have hz' : faceCentre s' ∈ W :=
      ⟨faceCentre_mem (nonempty_of_mem_faces hs'), fun v hv => faceCentre_ne_zero (hss hv)⟩
    have hz : faceCentre s ∈ W :=
      ⟨hsub (faceCentre_mem (nonempty_of_mem_faces hs)), fun v hv => faceCentre_ne_zero hv⟩
    have hW' := (hR.mono hWK).eqOn hl (hK.mono hWK) hW hz' (by
      show _ = e s j (f (faceCentre s'))
      rw [hFS.2 s hs s' hs' hss _ (centre_mem_openStarB hf hs') j]
      exact Finset.sum_congr rfl fun i _ => by rw [(hτ s' i hs').2]) hz
    exact (hτ s j hs).1.eqOn (hR.mono hsub) (hcont.mono (closedFace_subset_stdRealization hs))
      (convex_closedFace s).isPreconnected (faceCentre_mem (nonempty_of_mem_faces hs))
      ((hτ s j hs).2.trans hW'.symm) hy

end IsReidemeisterTorsion

end

end Gauge
