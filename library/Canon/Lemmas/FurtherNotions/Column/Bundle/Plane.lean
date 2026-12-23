/-
`I`-bundles over an embedded plane are products.
-/
import Canon.Lemmas.Manifold.ConnectedSum.Interior
import Canon.Lemmas.FurtherNotions.Column.Bundle.TopSection
import Canon.Lemmas.FurtherNotions.Column.Bundle.Transition
import Canon.Lemmas.Skein.Relative.CocorePush.Map
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# An `I`-bundle over a plane is a product

Let `p : W → F` and `s : F → W` be a smooth `I`-bundle with zero section over a surface `F`, and let
`D` be a smooth embedding of the plane in `F`.  This file shows that the bundle has a smooth
trivialisation over the image of `D` in which the zero section is the level `1/2`.  One end of every
fibre over the image can be chosen continuously, as the plane is simply connected.  The heights of
local trivialisations in which this end has height `1` are added with the weights of a smooth
partition of unity of the plane; on every fibre the sum is an increasing bijection onto `[0, 1]`.

## Main results

* `FurtherNotions.Column.exists_isLevelled_plane`: the trivialisation.
-/

open Set Bundle Manifold Filter Function
open scoped Manifold ContDiff Topology

noncomputable section

namespace FurtherNotions.Column

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  {F : Type*} [TopologicalSpace F] [ChartedSpace H' F] {p : W → F} {s : F → W}
  {D : EuclideanSpace ℝ (Fin 2) → F} {ι : Type*}

/-- The mean height: the heights of the trivialisations `e i`, added with the weights `ρ i`. -/
def meanHeight (D : EuclideanSpace ℝ (Fin 2) → F)
    (ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2)))
    (e : ι → Trivialization unitInterval p) (x : W) : ℝ :=
  ∑ᶠ i, ρ i (invFun D (p x)) * ((e i x).2 : ℝ)

variable {ρ : SmoothPartitionOfUnity ι 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))}
  {e : ι → Trivialization unitInterval p}

omit [ChartedSpace H W] [ChartedSpace H' F] in
/-- The mean height is a finite sum, over any finite set of indices which contains those with
nonzero weight. -/
theorem meanHeight_eq_sum (hD : Injective D) {x : W} {v : EuclideanSpace ℝ (Fin 2)} (hv : p x = D v)
    {S : Finset ι} (hS : ρ.finsupport v ⊆ S) :
    meanHeight D ρ e x = ∑ i ∈ S, ρ i v * ((e i x).2 : ℝ) := by
  have h1 : invFun D (p x) = v := by rw [hv, leftInverse_invFun hD v]
  rw [meanHeight, h1]
  refine finsum_eq_sum_of_support_subset _ fun i hi => ?_
  exact hS ((ρ.mem_finsupport v).2 fun h0 : ρ i v = 0 => hi (by simp [h0]))

/-- The mean height is smooth. -/
theorem contMDiffAt_meanHeight [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hp : ContMDiff I J ∞ p)
    (he : ∀ i, IsLevelled I J s (e i)) (hρ : ∀ i, ∀ v ∈ tsupport (ρ i), D v ∈ (e i).baseSet)
    {x : W} (hx : p x ∈ range D) : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (meanHeight D ρ e) x := by
  have hinj : Injective D := hD.isEmbedding.injective
  obtain ⟨v, hv⟩ := hx
  have hπ : ContMDiffAt I 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ (fun x => invFun D (p x)) x :=
    (Skein.CocorePush.contMDiffAt_invFun_of_isSmoothEmbedding hJ hD _ ⟨v, hv⟩).comp x (hp x)
  have hπx : invFun D (p x) = v := by rw [← hv, leftInverse_invFun hinj v]
  have h1 : ∀ i ∈ ρ.fintsupport v, ContMDiffAt I 𝓘(ℝ, ℝ) ∞
      (fun x => ρ i (invFun D (p x)) * ((e i x).2 : ℝ)) x := by
    intro i hi
    have hb : p x ∈ (e i).baseSet := hv ▸ hρ i v ((ρ.mem_fintsupport_iff v i).1 hi)
    have h2 : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun x => ((e i x).2 : ℝ)) x :=
      (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt.comp x
        ((he i).contMDiffOn.contMDiffAt ((e i).open_source.mem_nhds ((e i).mem_source.2 hb)))
    exact ((ρ i).contMDiff.contMDiffAt.comp x hπ).mul h2
  refine (ContMDiffAt.sum h1).congr_of_eventuallyEq ?_
  have h3 : ∀ᶠ y in 𝓝 x, p y ∈ range D := (hp.continuous.tendsto x).eventually
    ((Skein.isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD).isOpen_range.mem_nhds ⟨v, hv⟩)
  have h4 : ∀ᶠ y in 𝓝 x, ρ.finsupport (invFun D (p y)) ⊆ ρ.fintsupport v := by
    have h5 := ρ.eventually_finsupport_subset v
    rw [← hπx] at h5 ⊢
    exact hπ.continuousAt.eventually h5
  filter_upwards [h3, h4] with y hy hy4
  obtain ⟨w, hw⟩ := hy
  have hyw : invFun D (p y) = w := by rw [← hw, leftInverse_invFun hinj w]
  rw [hyw] at hy4
  rw [meanHeight_eq_sum hinj hw.symm hy4, hyw]

/-- **The mean height on a fibre.**  If the points `T v` have the height `1` in all trivialisations
with a weight at `v`, then on the fibre over `D v`, read in a trivialisation in which `T v` has the
height `1`, the mean height has positive derivative and the values `0` at `0` and `1` at `1`. -/
theorem hasDerivWithinAt_meanHeight (hD : Injective D) (he : ∀ i, IsLevelled I J s (e i))
    {v : EuclideanSpace ℝ (Fin 2)} {z : W} (hz : p z = D v)
    (hρ : ∀ i, ρ i v ≠ 0 → D v ∈ (e i).baseSet ∧ (e i z).2 = 1) {e' : Trivialization unitInterval p}
    (he' : IsLevelled I J s e') (hz' : D v ∈ e'.baseSet) (h1 : (e' z).2 = 1) :
    meanHeight D ρ e (e'.toOpenPartialHomeomorph.symm (D v, 0)) = 0 ∧
      meanHeight D ρ e (e'.toOpenPartialHomeomorph.symm (D v, 1)) = 1 ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧ HasDerivWithinAt (fun t => meanHeight D ρ e
        (e'.toOpenPartialHomeomorph.symm (D v, projIcc 0 1 zero_le_one t))) d (Icc 0 1) t := by
  have hsum : ∀ t : unitInterval, meanHeight D ρ e (e'.toOpenPartialHomeomorph.symm (D v, t)) =
      ∑ i ∈ ρ.finsupport v, ρ i v * (e'.coordChange (e i) (D v) t : ℝ) := fun t =>
    meanHeight_eq_sum hD (e'.proj_symm_apply' hz') subset_rfl
  have hone : ∑ i ∈ ρ.finsupport v, ρ i v = 1 := ρ.sum_finsupport v (mem_univ v)
  have hc : ∀ i ∈ ρ.finsupport v, e'.coordChange (e i) (D v) 0 = 0 ∧
      e'.coordChange (e i) (D v) 1 = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧
        HasDerivWithinAt (fun t => (e'.coordChange (e i) (D v) (projIcc 0 1 zero_le_one t) : ℝ)) d
          (Icc 0 1) t := by
    intro i hi
    have h2 := hρ i ((ρ.mem_finsupport v).1 hi)
    have h3 := he'.hasDerivWithinAt_coordChange (he i) (hz.symm ▸ hz') (hz.symm ▸ h2.1) h1 h2.2
    rwa [hz] at h3
  refine ⟨?_, ?_, fun t ht => ?_⟩
  · rw [hsum]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [(hc i hi).1]
    exact mul_zero _
  · rw [hsum, ← hone]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [(hc i hi).2.1]
    exact mul_one _
  · choose! d hd hdd using fun i (hi : i ∈ ρ.finsupport v) => (hc i hi).2.2 t ht
    refine ⟨∑ i ∈ ρ.finsupport v, ρ i v * d i, ?_, ?_⟩
    · obtain ⟨i, hi⟩ := ρ.exists_pos_of_mem (mem_univ v)
      refine Finset.sum_pos' (fun j hj => mul_nonneg (ρ.nonneg j v) (hd j hj).le) ⟨i, ?_, ?_⟩
      · exact (ρ.mem_finsupport v).2 hi.ne'
      · exact mul_pos hi (hd i ((ρ.mem_finsupport v).2 hi.ne'))
    · have h2 := HasDerivWithinAt.fun_sum fun i hi => (hdd i hi).const_mul (ρ i v)
      exact h2.congr (fun t _ => hsum _) (hsum _)

/-- **Heights make a trivialisation.**  Let `η` be a smooth function on the part of the total space
over the image of `D`.  Suppose that near every point of the plane `η`, read in a trivialisation on
the fibres, has positive derivative, the values `0` at `0` and `1` at `1`, and is `1/2` on the
section.  Then `p` and `η` are the coordinates of a smooth trivialisation over the image of `D`. -/
theorem exists_isLevelled_of_height [IsManifold J ∞ F] (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) (hp : ContMDiff I J ∞ p)
    (hs : ∀ y, p (s y) = y) {η : W → ℝ}
    (hη : ∀ x, p x ∈ range D → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ η x) (hηs : ∀ v, η (s (D v)) = 1 / 2)
    (hloc : ∀ v₀, ∃ e : Trivialization unitInterval p, IsLevelled I J s e ∧
      ∀ᶠ v in 𝓝 v₀, D v ∈ e.baseSet ∧ η (e.toOpenPartialHomeomorph.symm (D v, 0)) = 0 ∧
        η (e.toOpenPartialHomeomorph.symm (D v, 1)) = 1 ∧ ∀ t ∈ Icc (0 : ℝ) 1, ∃ d, 0 < d ∧
          HasDerivWithinAt (fun t => η (e.toOpenPartialHomeomorph.symm
            (D v, projIcc 0 1 zero_le_one t))) d (Icc 0 1) t) :
    ∃ e : Trivialization unitInterval p, IsLevelled I J s e ∧ e.baseSet = range D := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDo := Skein.isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have hDi := Skein.CocorePush.contMDiffAt_invFun_of_isSmoothEmbedding hJ hD
  choose e he hev using hloc
  choose V hVsub hVo hV using fun v₀ => eventually_nhds_iff.1 (hev v₀)
  -- the fibres in the trivialisations
  have hmono : ∀ b, ∀ v ∈ V b, StrictMonoOn (fun t => η ((e b).toOpenPartialHomeomorph.symm
      (D v, projIcc 0 1 zero_le_one t))) (Icc 0 1) ∧ (fun t => η
        ((e b).toOpenPartialHomeomorph.symm (D v, projIcc 0 1 zero_le_one t))) '' Icc 0 1 =
          Icc 0 1 := fun b v hv => by
    obtain ⟨-, h0, h1, hd⟩ := hVsub b v hv
    exact strictMonoOn_and_image_eq (by simpa using h0) (by simpa using h1) hd
  have hfib : ∀ b, ∀ v ∈ V b, ∀ x, p x = D v →
      x = (e b).toOpenPartialHomeomorph.symm (D v, projIcc 0 1 zero_le_one ((e b x).2 : ℝ)) := by
    intro b v hv x hx
    rw [projIcc_val, ← hx]
    exact ((e b).symm_apply_mk_proj ((e b).mem_source.2 (hx ▸ (hVsub b v hv).1))).symm
  have hη01 : ∀ x, p x ∈ range D → η x ∈ Icc (0 : ℝ) 1 := by
    rintro x ⟨v, hv⟩
    rw [← (hmono v v (hV v)).2, hfib v v (hV v) x hv.symm]
    exact ⟨_, (e v x).2.2, rfl⟩
  have huniq : ∀ x x', p x ∈ range D → p x = p x' → η x = η x' → x = x' := by
    rintro x x' ⟨v, hv⟩ hxx' h
    have h1 := hfib v v (hV v) x hv.symm
    have h2 := hfib v v (hV v) x' (hxx' ▸ hv.symm)
    rw [h1, h2] at h
    rw [h1, h2, (hmono v v (hV v)).1.injOn (e v x).2.2 (e v x').2.2 h]
  -- the smooth inverse near a point
  have hψ : ∀ b, ∃ ψ : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ, ContDiffOn ℝ ∞ ψ (V b ×ˢ Icc 0 1) ∧
      ∀ v ∈ V b, ∀ t ∈ Icc (0 : ℝ) 1, ψ (v, t) ∈ Icc (0 : ℝ) 1 ∧
        η ((e b).toOpenPartialHomeomorph.symm (D v, projIcc 0 1 zero_le_one (ψ (v, t)))) = t := by
    intro b
    refine exists_contDiffOn_fibreInverse (hVo b) (k := fun z =>
      η ((e b).toOpenPartialHomeomorph.symm (D z.1, projIcc 0 1 zero_le_one z.2))) ?_
      (fun v hv => ?_) (fun v hv => ?_) fun v hv => (hVsub b v hv).2.2.2
    · refine contMDiffOn_iff_contDiffOn.1 fun z hz => ?_
      have h1 : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) I ∞ (fun z =>
          (e b).toOpenPartialHomeomorph.symm (D z.1, projIcc 0 1 zero_le_one z.2))
          (V b ×ˢ Icc 0 1) :=
        (he b).contMDiffOn_symm.comp ((hD.contMDiff.comp contDiff_fst.contMDiff).contMDiffOn.prodMk
          (contMDiffOn_projIcc.comp contDiff_snd.contMDiff.contMDiffOn fun _ hz => hz.2))
          fun z hz => (e b).mem_target.2 (hVsub b z.1 hz.1).1
      refine (hη _ ?_).comp_contMDiffWithinAt z (h1 z hz)
      rw [(e b).proj_symm_apply' (hVsub b z.1 hz.1).1]
      exact mem_range_self z.1
    · simpa using (hVsub b v hv).2.1
    · simpa using (hVsub b v hv).2.2.1
  choose ψ hψs hψ using hψ
  -- the inverse
  have hex : ∀ q : F × unitInterval, ∃ x : W, q.1 ∈ range D → p x = q.1 ∧ η x = q.2 := by
    intro q
    by_cases hq : q.1 ∈ range D
    · obtain ⟨v, hv⟩ := hq
      refine ⟨_, fun _ => ⟨?_, (hψ v v (hV v) q.2 q.2.2).2⟩⟩
      rw [(e v).proj_symm_apply' (hVsub v v (hV v)).1, hv]
    · exact ⟨s q.1, fun h => absurd h hq⟩
  choose Ψ hΨ using hex
  have hΨs : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ Ψ (range D ×ˢ univ) := by
    rintro ⟨_, t⟩ ⟨⟨b, rfl⟩, -⟩
    set N : Set (F × unitInterval) := (D '' V b) ×ˢ univ with hN
    have hNo : IsOpen N := (hDo.isOpenMap _ (hVo b)).prod isOpen_univ
    have hbN : (D b, t) ∈ N := ⟨mem_image_of_mem D (hV b), mem_univ _⟩
    have h1 : ContMDiffOn (J.prod (𝓡∂ 1)) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2) × ℝ) ∞
        (fun q : F × unitInterval => (invFun D q.1, (q.2 : ℝ))) N := by
      rintro ⟨_, t'⟩ ⟨⟨v, -, rfl⟩, -⟩
      exact (((hDi _ (mem_range_self v)).comp (D v, t') contMDiffAt_fst).prodMk_space
        (contMDiff_subtypeVal_Icc.comp contMDiff_snd).contMDiffAt).contMDiffWithinAt
    have hm : MapsTo (fun q : F × unitInterval => (invFun D q.1, (q.2 : ℝ))) N
        (V b ×ˢ Icc 0 1) := by
      rintro ⟨_, t'⟩ ⟨⟨v, hv, rfl⟩, -⟩
      refine ⟨?_, t'.2⟩
      show invFun D (D v) ∈ V b
      rwa [leftInverse_invFun hinj v]
    have h2 : ContMDiffOn (J.prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
        (fun q : F × unitInterval => ψ b (invFun D q.1, (q.2 : ℝ))) N :=
      (hψs b).contMDiffOn.comp h1 hm
    have h3 : ContMDiffOn (J.prod (𝓡∂ 1)) I ∞ (fun q : F × unitInterval =>
        (e b).toOpenPartialHomeomorph.symm (q.1, projIcc 0 1 zero_le_one
          (ψ b (invFun D q.1, (q.2 : ℝ))))) N := by
      refine (he b).contMDiffOn_symm.comp
        (contMDiffOn_fst.prodMk (contMDiffOn_projIcc.comp h2 ?_)) ?_
      · exact fun q hq => (hψ b _ (hm hq).1 _ (hm hq).2).1
      · rintro ⟨_, t'⟩ ⟨⟨v, hv, rfl⟩, -⟩
        exact (e b).mem_target.2 (hVsub b v hv).1
    refine ((h3 _ hbN).contMDiffAt (hNo.mem_nhds hbN) |>.congr_of_eventuallyEq ?_).contMDiffWithinAt
    filter_upwards [hNo.mem_nhds hbN] with q hq
    obtain ⟨_, t'⟩ := q
    obtain ⟨⟨v, hv, rfl⟩, -⟩ := hq
    have h4 := hΨ (D v, t') (mem_range_self v)
    have h5 := hψ b v hv t' t'.2
    have h6 := (e b).proj_symm_apply' (x := projIcc 0 1 zero_le_one (ψ b (v, (t' : ℝ))))
      (hVsub b v hv).1
    refine huniq _ _ (by rw [h4.1]; exact mem_range_self v) ?_ ?_
    · rw [h4.1, leftInverse_invFun hinj v, h6]
    · rw [h4.2, leftInverse_invFun hinj v, h5.2]
  have htoFun : ContMDiffOn I (J.prod (𝓡∂ 1)) ∞
      (fun x => (p x, projIcc 0 1 zero_le_one (η x))) (p ⁻¹' range D) :=
    hp.contMDiffOn.prodMk (contMDiffOn_projIcc.comp (fun x hx => (hη x hx).contMDiffWithinAt) hη01)
  refine ⟨{
    toFun := fun x => (p x, projIcc 0 1 zero_le_one (η x))
    invFun := Ψ
    source := p ⁻¹' range D
    target := range D ×ˢ univ
    map_source' := fun x hx => ⟨hx, mem_univ _⟩
    map_target' := fun q hq => by
      show p (Ψ q) ∈ range D
      rw [(hΨ q hq.1).1]
      exact hq.1
    left_inv' := fun x hx => by
      have h1 := hΨ (p x, projIcc 0 1 zero_le_one (η x)) hx
      refine huniq _ _ (by rw [h1.1]; exact hx) h1.1 ?_
      rw [h1.2, projIcc_of_mem zero_le_one (hη01 x hx)]
    right_inv' := fun q hq => Prod.ext (hΨ q hq.1).1 (by rw [(hΨ q hq.1).2, projIcc_val])
    open_source := hDo.isOpen_range.preimage hp.continuous
    open_target := hDo.isOpen_range.prod isOpen_univ
    continuousOn_toFun := htoFun.continuousOn
    continuousOn_invFun := hΨs.continuousOn
    baseSet := range D
    open_baseSet := hDo.isOpen_range
    source_eq := rfl
    target_eq := rfl
    proj_toFun := fun _ _ => rfl }, ⟨htoFun, hΨs, ?_⟩, rfl⟩
  rintro _ ⟨v, rfl⟩
  refine ⟨hs (D v), ?_⟩
  show ((projIcc 0 1 zero_le_one (η (s (D v))) : unitInterval) : ℝ) = 1 / 2
  rw [hηs, projIcc_of_mem zero_le_one (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1)]

/-- **An `I`-bundle over an embedded plane is a product.**  A smooth `I`-bundle with zero section
over a surface has a smooth trivialisation over the image of every smooth embedding of the plane in
the surface, in which the zero section is the level `1/2`. -/
theorem exists_isLevelled_plane [IsManifold J ∞ F] (h : IsIBundleWithZeroSection I J p s)
    (hJ : Module.finrank ℝ E' = 2)
    (hD : IsSmoothEmbedding 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) J ∞ D) :
    ∃ e : Trivialization unitInterval p, IsLevelled I J s e ∧ e.baseSet = range D := by
  have hinj : Injective D := hD.isEmbedding.injective
  have hDo := Skein.isOpenEmbedding_of_isSmoothEmbedding_plane hJ hD
  have hfin : FiniteDimensional ℝ E' := Module.finite_of_finrank_pos (by omega)
  have hint : ∀ v, D v ∉ J.boundary F := fun v => by
    rw [← ModelWithCorners.compl_interior, notMem_compl_iff]
    exact (hD.isImmersion.isImmersionAt v).isInteriorPoint_of_finrank_eq (by simp)
      (by rw [hJ, finrank_euclideanSpace_fin])
  have hs : ∀ y, p (s y) = y := fun y => by
    obtain ⟨e, hy, -, -, he⟩ := h y
    exact (he y hy).1
  have hp : ContMDiff I J ∞ p := by
    intro x
    obtain ⟨e, hxe, he, -⟩ := h.exists_trivialization_mem_source x
    refine (contMDiffAt_fst.comp x
      (he.contMDiffAt (e.open_source.mem_nhds hxe))).congr_of_eventuallyEq ?_
    filter_upwards [e.open_source.mem_nhds hxe] with y hy
    exact (e.coe_fst hy).symm
  -- the upper ends and the trivialisations
  obtain ⟨T, hT⟩ := exists_continuousMap_boundary h ⟨D, hDo.continuous⟩ hDo.isOpen_range
    (eq_empty_of_forall_notMem (by rintro _ ⟨⟨v, rfl⟩, hv⟩; exact hint v hv)) mem_range_self
  choose e he heT using exists_isLevelled h hDo.continuous hint T.continuous (fun v => (hT v).1)
    fun v => (hT v).2
  choose V hVsub hVo hV using fun v₀ => eventually_nhds_iff.1 (heT v₀)
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
    isClosed_univ V hVo fun v _ => mem_iUnion.2 ⟨v, hV v⟩
  have hsupp : ∀ i v, ρ i v ≠ 0 → v ∈ V i := fun i v hv => hρ i (subset_tsupport _ hv)
  refine exists_isLevelled_of_height hJ hD hp hs (η := meanHeight D ρ e)
    (fun x hx => contMDiffAt_meanHeight hJ hD hp he (fun i v hv => (hVsub i v (hρ i hv)).1) hx)
    (fun v => ?_) fun v₀ => ⟨e v₀, he v₀, ?_⟩
  · rw [meanHeight_eq_sum hinj (hs (D v)) subset_rfl]
    have h1 : ∀ i ∈ ρ.finsupport v, ρ i v * ((e i (s (D v))).2 : ℝ) = ρ i v * (1 / 2) := by
      intro i hi
      rw [((he i).level _ (hVsub i v (hsupp i v ((ρ.mem_finsupport v).1 hi))).1).2]
    rw [Finset.sum_congr rfl h1, ← Finset.sum_mul, ρ.sum_finsupport v (mem_univ v), one_mul]
  · filter_upwards [(hVo v₀).mem_nhds (hV v₀)] with v hv
    exact ⟨(hVsub v₀ v hv).1, hasDerivWithinAt_meanHeight hinj he (hT v).1
      (fun i hi => hVsub i v (hsupp i v hi)) (he v₀) (hVsub v₀ v hv).1 (hVsub v₀ v hv).2⟩

end FurtherNotions.Column
