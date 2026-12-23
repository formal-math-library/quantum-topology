/-
Quotients of Banach manifolds by fibrewise constant retractions.
-/
import Canon.Lemmas.Geometry.Manifold.Slice.Idempotent
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Topology.Maps.OpenQuotient

/-!
# Quotients by fibrewise constant retractions

Let `q : N → M` be an open quotient map out of a Banach manifold and suppose that `M` is covered by
open sets `U i` such that over each of them the fibres of `q` have a smoothly varying
representative: a smooth map `r i` of `q ⁻¹' U i` with `q (r i z) = q z` which is constant on the
fibres. When the differentials of the `r i` at their fixed points have rank `n`, the space `M`
is a smooth manifold of dimension `n`, on which `q` is smooth with smooth sections
`s i` given by `s i (q z) = r i z`, so that a map out of `M` is smooth when its composite with `q`
is.

## Main statements

* `Manifold.IsRetractionCover`: the hypotheses on `q`, `U` and `r`.
* `Manifold.IsRetractionCover.exists_manifold`: the smooth structure of `M`.
* `Manifold.IsRetractionCover.exists_rank`: the rank is locally constant.
* `Manifold.IsRetractionCover.contMDiffOn_of_comp`,
  `Manifold.IsRetractionCover.contMDiff_of_comp_prod`: maps out of `M` and out of `P × M`.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H N] {M : Type*} [TopologicalSpace M]
  {ι : Type*}

/-- The map `q` is open and onto, and over each set of the cover `U` the smooth map `r i` picks
one point of each fibre. -/
structure IsRetractionCover (I : ModelWithCorners ℝ E H) (q : N → M) (U : ι → Set M)
    (r : ι → N → N) : Prop where
  /-- The space carries the quotient topology and the map is open. -/
  isOpenQuotientMap : IsOpenQuotientMap q
  /-- The sets are open. -/
  isOpen : ∀ i, IsOpen (U i)
  /-- The sets cover. -/
  exists_mem : ∀ m, ∃ i, m ∈ U i
  /-- The retractions are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn I I ∞ (r i) (q ⁻¹' U i)
  /-- The retractions preserve the fibres. -/
  apply_retraction : ∀ i z, q z ∈ U i → q (r i z) = q z
  /-- The retractions are constant on the fibres. -/
  retraction_eq : ∀ i z z', q z = q z' → q z ∈ U i → r i z = r i z'

namespace IsRetractionCover

variable {I : ModelWithCorners ℝ E H} {q : N → M} {U : ι → Set M} {r : ι → N → N}
  (h : IsRetractionCover I q U r)
include h

/-- The sets over which a retraction is defined are open. -/
theorem isOpen_preimage (i : ι) : IsOpen (q ⁻¹' U i) :=
  (h.isOpen i).preimage h.isOpenQuotientMap.continuous

/-- The retractions map their domains into themselves. -/
theorem mapsTo (i : ι) : MapsTo (r i) (q ⁻¹' U i) (q ⁻¹' U i) := fun z hz => by
  rw [mem_preimage, h.apply_retraction i z hz]
  exact hz

/-- The retractions are idempotent. -/
theorem retraction_retraction (i : ι) {z : N} (hz : q z ∈ U i) : r i (r i z) = r i z :=
  (h.retraction_eq i z (r i z) (h.apply_retraction i z hz).symm hz).symm

/-- The chosen representative of the fibre, `r i` of any point of it, is continuous. -/
theorem continuousOn_section (i : ι) :
    ContinuousOn (fun m => r i (Function.surjInv h.isOpenQuotientMap.surjective m)) (U i) := by
  intro m hm
  obtain ⟨z, rfl⟩ := h.isOpenQuotientMap.surjective m
  refine (h.isOpenQuotientMap.continuousAt_comp_iff.1 ?_).continuousWithinAt
  refine ((h.contMDiffOn i).continuousOn.continuousAt
    ((h.isOpen_preimage i).mem_nhds hm)).congr ?_
  filter_upwards [(h.isOpen_preimage i).mem_nhds hm] with w hw
  exact h.retraction_eq i w _ (Function.surjInv_eq h.isOpenQuotientMap.surjective (q w)).symm hw

variable [I.Boundaryless] [IsManifold I ∞ N] [CompleteSpace E] {n : ℕ}

/-- **The quotient by fibrewise constant retractions is a manifold.** When the differential of
each retraction at each of its fixed points has rank `n`, the space `M` has a smooth structure
of dimension `n` for which `q` is smooth, the maps `q z ↦ r i z` are smooth sections of `q`,
`q` is submersive at the fixed points, and the kernel of its differential is that of the
retraction. -/
theorem exists_manifold
    (hdim : ∀ i p, q p ∈ U i → r i p = p →
      FiniteDimensional ℝ (LinearMap.range (mfderiv I I (r i) p : E →L[ℝ] E).toLinearMap) ∧
        finrank ℝ (LinearMap.range (mfderiv I I (r i) p : E →L[ℝ] E).toLinearMap) = n) :
    ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M) (_ : IsManifold (𝓡 n) ∞ M),
      ContMDiff I (𝓡 n) ∞ q ∧
      (∀ i, ∃ s : M → N, ContMDiffOn (𝓡 n) I ∞ s (U i) ∧ (∀ m ∈ U i, q (s m) = m) ∧
        ∀ z, q z ∈ U i → s (q z) = r i z) ∧
      (∀ i z, q z ∈ U i → r i z = z → Function.Surjective (mfderiv I (𝓡 n) q z)) ∧
      ∀ i z, q z ∈ U i → ∀ v : E,
        (mfderiv I (𝓡 n) q z v = 0 ↔ mfderiv I I (r i) z v = 0) := by
  classical
  have hq := h.isOpenQuotientMap
  set g : M → N := Function.surjInv hq.surjective
  have hg : ∀ m, q (g m) = m := Function.surjInv_eq hq.surjective
  set s : ι → M → N := fun i m => r i (g m) with hs
  have hsq : ∀ i z, q z ∈ U i → s i (q z) = r i z := fun i z hz =>
    (h.retraction_eq i z (g (q z)) (hg _).symm hz).symm
  have hqs : ∀ i, ∀ m ∈ U i, q (s i m) = m := fun i m hm => by
    rw [hs, h.apply_retraction i (g m) (by rwa [hg]), hg]
  have hrs : ∀ i, ∀ m ∈ U i, r i (s i m) = s i m := fun i m hm =>
    h.retraction_retraction i (by rwa [hg])
  choose idx hidx using h.exists_mem
  set S : ι → Set N := fun i => {z | z ∈ q ⁻¹' U i ∧ r i z = z}
  have hsS : ∀ i, ∀ m ∈ U i, s i m ∈ S i := fun i m hm =>
    ⟨by rw [mem_preimage, hqs i m hm]; exact hm, hrs i m hm⟩
  have hD : ∀ m, Nonempty (SliceAt I (EuclideanSpace ℝ (Fin n)) (S (idx m)) (s (idx m) m)) := by
    intro m
    obtain ⟨hp, hfix⟩ := hsS _ m (hidx m)
    obtain ⟨hfd, hrank⟩ := hdim (idx m) _ hp hfix
    exact nonempty_sliceAt_fixedPoints (h.isOpen_preimage _) (h.contMDiffOn _) (h.mapsTo _)
      (fun z hz => h.retraction_retraction _ hz) hp hfix
      (show EuclideanSpace ℝ (Fin n) ≃L[ℝ] (LinearMap.range
          (mfderiv I I (r (idx m)) (s (idx m) m) : E →L[ℝ] E).toLinearMap : Submodule ℝ E) from
        let R : Submodule ℝ E :=
          LinearMap.range (mfderiv I I (r (idx m)) (s (idx m) m) : E →L[ℝ] E).toLinearMap
        haveI : FiniteDimensional ℝ R := hfd
        ContinuousLinearEquiv.ofFinrankEq (F := R)
          (finrank_euclideanSpace_fin.trans hrank.symm))
  have D := fun m => (hD m).some
  have hpar : ∀ m, ∀ v ∈ (D m).V, s (idx m) (q ((D m).param v)) = (D m).param v := fun m v hv =>
    (hsq _ _ ((D m).proj_param v hv).1.1.1).trans ((D m).proj_param v hv).1.1.2
  -- the charts
  let c : M → OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n)) := fun m =>
    { toFun := fun m' => (D m).proj (s (idx m) m')
      invFun := fun v => q ((D m).param v)
      source := U (idx m) ∩ s (idx m) ⁻¹' (D m).U
      target := (D m).V
      map_source' := fun m' hm' => ((D m).param_proj _ ⟨hsS _ m' hm'.1, hm'.2⟩).1
      map_target' := fun v hv => ⟨((D m).proj_param v hv).1.1.1, by
        rw [mem_preimage, hpar m v hv]
        exact ((D m).proj_param v hv).1.2⟩
      left_inv' := fun m' hm' => by
        rw [((D m).param_proj _ ⟨hsS _ m' hm'.1, hm'.2⟩).2, hqs _ m' hm'.1]
      right_inv' := fun v hv => by
        rw [hpar m v hv, ((D m).proj_param v hv).2]
      open_source := (h.continuousOn_section _).isOpen_inter_preimage (h.isOpen _) (D m).isOpen_U
      open_target := (D m).isOpen_V
      continuousOn_toFun := (D m).contMDiffOn_proj.continuousOn.comp
        ((h.continuousOn_section _).mono inter_subset_left) fun _ hm' => hm'.2
      continuousOn_invFun := hq.continuous.comp_continuousOn (D m).contMDiffOn_param.continuousOn }
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin n)) M :=
    { atlas := range c
      chartAt := c
      mem_chart_source := fun m => ⟨hidx m, (D m).mem_U⟩
      chart_mem_atlas := fun m => mem_range_self m }
  have hM : IsManifold (𝓡 n) ∞ M := by
    refine isManifold_of_contDiffOn (𝓡 n) ∞ M ?_
    rintro e e' ⟨m, rfl⟩ ⟨m', rfl⟩
    simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.id_comp,
      Function.comp_id, preimage_id, range_id, inter_univ]
    refine ContMDiffOn.contDiffOn ?_
    refine ((D m').contMDiffOn_proj.comp
      ((h.contMDiffOn (idx m')).comp ((D m).contMDiffOn_param.mono inter_subset_left)
        fun v hv => hv.2.1) fun v hv => ?_).congr fun v hv => ?_
    · have h2 : s (idx m') (q ((D m).param v)) ∈ (D m').U := hv.2.2
      rwa [hsq _ _ hv.2.1] at h2
    · exact congrArg (D m').proj (hsq (idx m') ((D m).param v) hv.2.1)
  -- the quotient map and the sections
  have hqsm : ContMDiff I (𝓡 n) ∞ q := by
    intro z
    refine contMDiffAt_iff_target.2 ⟨hq.continuous.continuousAt, ?_⟩
    have hzU : q z ∈ U (idx (q z)) := hidx _
    have h1 : ContMDiffAt I I ∞ (r (idx (q z))) z :=
      (h.contMDiffOn _).contMDiffAt ((h.isOpen_preimage _).mem_nhds hzU)
    have hzD : r (idx (q z)) z ∈ (D (q z)).U := hsq _ _ hzU ▸ (D (q z)).mem_U
    refine (((D (q z)).contMDiffOn_proj.contMDiffAt ((D (q z)).isOpen_U.mem_nhds hzD)).comp z
      h1).congr_of_eventuallyEq ?_
    filter_upwards [(h.isOpen_preimage _).mem_nhds hzU] with w hw
    exact congrArg (D (q z)).proj (hsq _ _ hw)
  have hssm : ∀ i, ContMDiffOn (𝓡 n) I ∞ (s i) (U i) := by
    intro i m hm
    refine ContMDiffAt.contMDiffWithinAt ?_
    have hc : ContMDiffAt (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ (c m) m :=
      (contMDiffOn_chart (I := 𝓡 n) (x := m)).contMDiffAt
        ((c m).open_source.mem_nhds (mem_chart_source (EuclideanSpace ℝ (Fin n)) m))
    have hmV : c m m ∈ (D m).V := (c m).map_source (mem_chart_source _ m)
    have hp : ContMDiffAt (𝓡 n) I ∞ (fun m' => (D m).param (c m m')) m :=
      ((D m).contMDiffOn_param.contMDiffAt ((D m).isOpen_V.mem_nhds hmV)).comp m hc
    have hpm : q ((D m).param (c m m)) = m := (c m).left_inv (mem_chart_source _ m)
    have hU' : q ((D m).param (c m m)) ∈ U i := by rw [hpm]; exact hm
    refine (((h.contMDiffOn i).contMDiffAt ((h.isOpen_preimage i).mem_nhds hU')).comp m
      hp).congr_of_eventuallyEq ?_
    filter_upwards [(c m).open_source.mem_nhds (mem_chart_source _ m),
      (h.isOpen i).mem_nhds hm] with m' hm' hm'U
    show s i m' = r i ((D m).param (c m m'))
    have h2 : q ((D m).param (c m m')) = m' := (c m).left_inv hm'
    rw [← hsq i _ (by rw [h2]; exact hm'U), h2]
  refine ⟨cs, hM, hqsm, fun i => ⟨s i, hssm i, hqs i, hsq i⟩, ?_, ?_⟩
  · -- submersive at the fixed points
    intro i z hz hfix w
    have hd := mfderiv_comp_apply_of_eq (g := q) (f := s i) (q z)
      (hqsm.mdifferentiableAt (x := z) (by simp))
      (((hssm i).contMDiffAt ((h.isOpen i).mem_nhds hz)).mdifferentiableAt (by simp))
      ((hsq i z hz).trans hfix) w
    have hev : q ∘ s i =ᶠ[𝓝 (q z)] id :=
      eventually_of_mem ((h.isOpen i).mem_nhds hz) (hqs i)
    rw [hev.mfderiv_eq, mfderiv_id] at hd
    exact ⟨_, hd.symm⟩
  · intro i z hz v
    have hqz := hqsm.mdifferentiableAt (x := z) (by simp)
    have hrz := ((h.contMDiffOn i).contMDiffAt
      ((h.isOpen_preimage i).mem_nhds hz)).mdifferentiableAt (by simp)
    have hev1 : s i ∘ q =ᶠ[𝓝 z] r i :=
      eventually_of_mem ((h.isOpen_preimage i).mem_nhds hz) (hsq i)
    have hev2 : q ∘ r i =ᶠ[𝓝 z] q :=
      eventually_of_mem ((h.isOpen_preimage i).mem_nhds hz) (h.apply_retraction i)
    have h1 := mfderiv_comp z
      (((hssm i).contMDiffAt ((h.isOpen i).mem_nhds hz)).mdifferentiableAt (by simp)) hqz
    have h2 := mfderiv_comp z (hqsm.mdifferentiableAt (x := r i z) (by simp)) hrz
    rw [hev1.mfderiv_eq] at h1
    rw [hev2.mfderiv_eq] at h2
    constructor
    · intro hv
      refine (DFunLike.congr_fun h1 v).trans ?_
      exact (congrArg (mfderiv (𝓡 n) I (s i) (q z)) hv).trans (map_zero _)
    · intro hv
      refine (DFunLike.congr_fun h2 v).trans ?_
      exact (congrArg (mfderiv I (𝓡 n) q (r i z)) hv).trans (map_zero _)

omit [I.Boundaryless] [IsManifold I ∞ N] [CompleteSpace E] in
/-- **Maps out of the quotient.** A map is smooth on an open set of `M` when its composite with
`q` is smooth over it, for any smooth structure of `M` with smooth sections of `q` over the
cover. -/
theorem contMDiffOn_of_comp {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [ChartedSpace H' M]
    {E'' H'' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
    {J : ModelWithCorners ℝ E'' H''} {P : Type*} [TopologicalSpace P] [ChartedSpace H'' P]
    (hsec : ∀ i, ∃ s : M → N, ContMDiffOn K I ∞ s (U i) ∧ ∀ m ∈ U i, q (s m) = m)
    {f : M → P} {V : Set M} (hV : IsOpen V) (hf : ContMDiffOn I J ∞ (f ∘ q) (q ⁻¹' V)) :
    ContMDiffOn K J ∞ f V := by
  intro m hm
  obtain ⟨i, hi⟩ := h.exists_mem m
  obtain ⟨s, hs, hqs⟩ := hsec i
  have hsm : s m ∈ q ⁻¹' V := by rw [mem_preimage, hqs m hi]; exact hm
  refine (((hf.contMDiffAt ((hV.preimage h.isOpenQuotientMap.continuous).mem_nhds hsm)).comp m
    (hs.contMDiffAt ((h.isOpen i).mem_nhds hi))).congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(h.isOpen i).mem_nhds hi] with m' hm'
  show f m' = f (q (s m'))
  rw [hqs m' hm']


omit [I.Boundaryless] [IsManifold I ∞ N] [CompleteSpace E] in
/-- The differential of one retraction at a fixed point of it is injective on the range of the
differential of another at the corresponding fixed point, with values in the range of the first. -/
theorem exists_injective_range (i j : ι) {p : N} (hi : q p ∈ U i) (hj : q p ∈ U j)
    (hfix : r i p = p) :
    ∃ L : LinearMap.range (mfderiv I I (r i) p : E →L[ℝ] E).toLinearMap →ₗ[ℝ]
        LinearMap.range (mfderiv I I (r j) (r j p) : E →L[ℝ] E).toLinearMap,
      Function.Injective L := by
  have hd : ∀ (k : ι) (z : N), q z ∈ U k → MDifferentiableAt I I (r k) z := fun k z hz =>
    ((h.contMDiffOn k).contMDiffAt ((h.isOpen_preimage k).mem_nhds hz)).mdifferentiableAt (by simp)
  have hqj : q (r j p) = q p := h.apply_retraction j p hj
  have hev : ∀ (k l : ι) (z : N), q z ∈ U k → q z ∈ U l → r k ∘ r l =ᶠ[𝓝 z] r k := by
    intro k l z hk hl
    filter_upwards [(h.isOpen_preimage k).mem_nhds hk, (h.isOpen_preimage l).mem_nhds hl]
      with w hwk hwl
    exact h.retraction_eq k _ _ (h.apply_retraction l w hwl)
      ((h.apply_retraction l w hwl).symm ▸ hwk)
  set P : E →L[ℝ] E := (mfderiv I I (r i) p : E →L[ℝ] E)
  set A : E →L[ℝ] E := (mfderiv I I (r j) p : E →L[ℝ] E)
  set B : E →L[ℝ] E := (mfderiv I I (r i) (r j p) : E →L[ℝ] E)
  set P' : E →L[ℝ] E := (mfderiv I I (r j) (r j p) : E →L[ℝ] E)
  have hBA : ∀ v, B (A v) = P v := fun v => by
    have h1 := mfderiv_comp_apply_of_eq (g := r i) (f := r j) p (hd i _ (hqj ▸ hi)) (hd j p hj)
      rfl v
    rw [(hev i j p hi hj).mfderiv_eq] at h1
    exact h1.symm
  have hA : ∀ v, P' (A v) = A v := fun v => by
    have h1 := mfderiv_comp_apply_of_eq (g := r j) (f := r j) p (hd j _ (hqj ▸ hj)) (hd j p hj)
      rfl v
    rw [(hev j j p hj hj).mfderiv_eq] at h1
    exact h1.symm
  have hP : ∀ v, P (P v) = P v := mfderiv_comp_self_of_idempotent (h.isOpen_preimage i)
    (h.contMDiffOn i) (fun z hz => h.retraction_retraction i hz) hi hfix
  refine ⟨A.toLinearMap.restrict (p := LinearMap.range P.toLinearMap)
    (q := LinearMap.range P'.toLinearMap) fun v _ => ⟨A v, hA v⟩, ?_⟩
  rintro ⟨_, a, rfl⟩ ⟨_, b, rfl⟩ hab
  have h1 : A (P a) = A (P b) := congrArg Subtype.val hab
  have h2 := congrArg B h1
  exact Subtype.ext ((hP a).symm.trans
    ((hBA _).symm.trans (h2.trans ((hBA _).trans (hP b)))))

/-- **The rank of the retractions.** When the differentials of the retractions at their fixed
points have finite rank, the rank is a locally constant function of the point of `M`. -/
theorem exists_rank
    (hfin : ∀ i p, q p ∈ U i → r i p = p →
      FiniteDimensional ℝ (LinearMap.range (mfderiv I I (r i) p : E →L[ℝ] E).toLinearMap)) :
    ∃ d : M → ℕ, IsLocallyConstant d ∧ ∀ i p, q p ∈ U i → r i p = p →
      finrank ℝ (LinearMap.range (mfderiv I I (r i) p : E →L[ℝ] E).toLinearMap) = d (q p) := by
  have hq := h.isOpenQuotientMap
  set g : M → N := Function.surjInv hq.surjective
  have hg : ∀ m, q (g m) = m := Function.surjInv_eq hq.surjective
  choose idx hidx using h.exists_mem
  let rk : ι → N → ℕ := fun i z =>
    finrank ℝ (LinearMap.range (mfderiv I I (r i) z : E →L[ℝ] E).toLinearMap)
  have hle : ∀ i j p, q p ∈ U i → q p ∈ U j → r i p = p → rk i p ≤ rk j (r j p) := by
    intro i j p hi hj hfix
    obtain ⟨L, hL⟩ := h.exists_injective_range i j hi hj hfix
    have := hfin j (r j p) (by rw [h.apply_retraction j p hj]; exact hj)
      (h.retraction_retraction j hj)
    exact LinearMap.finrank_le_finrank_of_injective hL
  have heq : ∀ i j p, q p ∈ U i → q p ∈ U j → r i p = p → rk i p = rk j (r j p) := by
    intro i j p hi hj hfix
    refine le_antisymm (hle i j p hi hj hfix) ?_
    have hqj : q (r j p) = q p := h.apply_retraction j p hj
    have h1 := hle j i (r j p) (by rw [hqj]; exact hj) (by rw [hqj]; exact hi)
      (h.retraction_retraction j hj)
    rwa [h.retraction_eq i (r j p) p hqj (by rw [hqj]; exact hi), hfix] at h1
  refine ⟨fun m => rk (idx m) (r (idx m) (g m)), ?_, fun i p hi hfix => ?_⟩
  · refine (IsLocallyConstant.iff_eventually_eq _).2 fun m => ?_
    set i := idx m
    have hmU : q (g m) ∈ U i := by rw [hg]; exact hidx m
    set p := r i (g m) with hpdef
    have hp : q p ∈ U i := by rw [hpdef, h.apply_retraction i _ hmU]; exact hmU
    have hpp : r i p = p := h.retraction_retraction i hmU
    have := hfin i p hp hpp
    let R : Submodule ℝ E := LinearMap.range (mfderiv I I (r i) p : E →L[ℝ] E).toLinearMap
    obtain ⟨d⟩ := nonempty_sliceAt_fixedPoints (F := R) (h.isOpen_preimage i) (h.contMDiffOn i)
      (h.mapsTo i) (fun z hz => h.retraction_retraction i hz) hp hpp
          (ContinuousLinearEquiv.refl ℝ R)
    filter_upwards [((h.continuousOn_section i).continuousAt ((h.isOpen i).mem_nhds
      (hidx m))).preimage_mem_nhds (d.isOpen_U.mem_nhds d.mem_U),
      (h.isOpen i).mem_nhds (hidx m)] with m' hm' hm'U
    set p' := r i (g m') with hp'def
    have hm'q : q (g m') ∈ U i := by rw [hg]; exact hm'U
    have hp' : q p' ∈ U i := by rw [hp'def, h.apply_retraction i _ hm'q]; exact hm'q
    have hp'p : r i p' = p' := h.retraction_retraction i hm'q
    have : FiniteDimensional ℝ R := hfin i p hp hpp
    have h1 : rk i p' = finrank ℝ R := (finrank_range_mfderiv_of_mem_slice (h.isOpen_preimage i)
      (h.contMDiffOn i) (h.mapsTo i) (fun z hz => h.retraction_retraction i hz) d hp' hp'p hm').2
    have hq' : q p' = m' := (h.apply_retraction i _ hm'q).trans (hg m')
    show rk (idx m') (r (idx m') (g m')) = finrank ℝ R
    rw [← h1, heq i (idx m') p' hp' (hq'.symm ▸ hidx m') hp'p,
      h.retraction_eq (idx m') p' (g m') (hq'.trans (hg m').symm) (hq'.symm ▸ hidx m')]
  · show rk i p = rk (idx (q p)) (r (idx (q p)) (g (q p)))
    rw [h.retraction_eq (idx (q p)) (g (q p)) p (hg _) (by rw [hg]; exact hidx _)]
    exact heq i (idx (q p)) p hi (hidx _) hfix

omit [I.Boundaryless] [IsManifold I ∞ N] [CompleteSpace E] in
/-- **Maps out of a product with the quotient.** A map out of `P × M` is smooth when its composite
with `id × q` is, for any smooth structure of `M` with smooth sections of `q` over the cover. -/
theorem contMDiff_of_comp_prod {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [TopologicalSpace H'] {K : ModelWithCorners ℝ E' H'} [ChartedSpace H' M]
    {E₁ H₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {I₁ : ModelWithCorners ℝ E₁ H₁} {P : Type*} [TopologicalSpace P] [ChartedSpace H₁ P]
    {E₂ H₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] [TopologicalSpace H₂]
    {J : ModelWithCorners ℝ E₂ H₂} {Q : Type*} [TopologicalSpace Q] [ChartedSpace H₂ Q]
    (hsec : ∀ i, ∃ s : M → N, ContMDiffOn K I ∞ s (U i) ∧ ∀ m ∈ U i, q (s m) = m)
    {f : P × M → Q} (hf : ContMDiff (I₁.prod I) J ∞ fun x : P × N => f (x.1, q x.2)) :
    ContMDiff (I₁.prod K) J ∞ f := by
  intro x
  obtain ⟨i, hi⟩ := h.exists_mem x.2
  obtain ⟨s, hs, hqs⟩ := hsec i
  refine ((hf (x.1, s x.2)).comp x (f := fun y : P × M => (y.1, s y.2))
    (contMDiffAt_fst.prodMk ((hs.contMDiffAt ((h.isOpen i).mem_nhds hi)).comp x
      contMDiffAt_snd))).congr_of_eventuallyEq ?_
  filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds ((h.isOpen i).mem_nhds hi)]
    with y hy
  exact congrArg (fun m => f (y.1, m)) (hqs _ hy).symm

end IsRetractionCover

end Manifold
