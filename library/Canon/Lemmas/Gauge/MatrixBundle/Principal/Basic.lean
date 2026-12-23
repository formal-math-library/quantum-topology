/-
Bundles given by transition functions present smooth principal bundles.
-/
import Canon.Gauge.MatrixBundle
import Canon.Lemmas.Gauge.SectionCoordinate
import Canon.Lemmas.Lie.RepresentationMaps
import Canon.Lemmas.Manifold.MobiusBand

/-!
# Principal bundles by transition functions

Let `K` be a compact Lie group with a faithful representation `ι`.  A `Gauge.MatrixBundle` of the
group of matrices `ι K` is a smooth principal `K`-bundle together with smooth sections over the
members of an open cover.

## Main definition

* `Gauge.MatrixBundle.Presents`: the principal bundle with these sections.

## Main results

* `Gauge.MatrixBundle.exists_presents`: every bundle by transition functions presents a smooth
  principal bundle.
-/

open Bundle MulOpposite Set Filter Function LieGroup
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

universe u w uM uK

namespace Gauge.MatrixBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type uM} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {K : Type uK} [TopologicalSpace K] [ChartedSpace F K] [Group K]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  (I' : ModelWithCorners ℝ E' H')

/-- The smooth sections `s i` of the principal bundle `B` over the members of the cover **present**
`B` by the transition functions of `P`: over the overlaps `s j = s i · g i j`. -/
structure Presents (ι : K →* 𝔸) (P : MatrixBundle.{w} I M (MonoidHom.mrange ι))
    (B : PrincipalBundle.{u} K M) [ChartedSpace H' B.E] (s : P.ι → M → B.E) : Prop where
  /-- The sections are smooth. -/
  contMDiffOn : ∀ i, ContMDiffOn I I' ∞ (s i) (P.baseSet i)
  /-- The sections are sections. -/
  proj_eq : ∀ i, ∀ x ∈ P.baseSet i, B.proj (s i x) = x
  /-- The sections differ by the transition functions. -/
  eq_smul : ∀ i j, ∀ x ∈ P.baseSet i ∩ P.baseSet j, ∀ g : K, ι g = P.transition i j x →
    s j x = op g • s i x

open Classical in
/-- The transition functions as functions to the Lie group. -/
def groupTransition {ι : K →* 𝔸} (P : MatrixBundle.{w} I M (MonoidHom.mrange ι)) (i j : P.ι)
    (x : M) : K :=
  if h : ∃ g, ι g = P.transition i j x then h.choose else 1

variable {ι : K →* 𝔸} {P : MatrixBundle.{w} I M (MonoidHom.mrange ι)} {i j k : P.ι} {x : M}

omit [TopologicalSpace K] in
/-- The values of the transition functions in the Lie group. -/
theorem map_groupTransition (hx : x ∈ P.baseSet i ∩ P.baseSet j) :
    ι (P.groupTransition i j x) = P.transition i j x := by
  have h : ∃ g, ι g = P.transition i j x := P.transition_mem i j x hx
  rw [groupTransition, dif_pos h]
  exact h.choose_spec

omit [TopologicalSpace K] in
/-- The comparison of a local section with itself. -/
theorem groupTransition_self (hinj : Injective ι) (hx : x ∈ P.baseSet i) :
    P.groupTransition i i x = 1 :=
  hinj (by rw [map_groupTransition ⟨hx, hx⟩, P.transition_self i x hx, map_one])

omit [TopologicalSpace K] in
/-- The cocycle condition. -/
theorem groupTransition_mul (hinj : Injective ι)
    (hx : x ∈ P.baseSet i ∩ P.baseSet j ∩ P.baseSet k) :
    P.groupTransition i j x * P.groupTransition j k x = P.groupTransition i k x :=
  hinj (by rw [map_mul, map_groupTransition hx.1, map_groupTransition ⟨hx.1.2, hx.2⟩,
    map_groupTransition ⟨hx.1.1, hx.2⟩, P.transition_mul i j k x hx])

variable [FiniteDimensional ℝ F] [LieGroup 𝓘(ℝ, F) ∞ K] [CompactSpace K] [T2Space K]
  [FiniteDimensional ℝ 𝔸]

/-- The transition functions are smooth functions to the Lie group. -/
theorem contMDiffAt_groupTransition (hι : Continuous ι) (hinj : Injective ι)
    (hx : x ∈ P.baseSet i ∩ P.baseSet j) : ContMDiffAt I 𝓘(ℝ, F) ∞ (P.groupTransition i j) x := by
  have ho := ((P.isOpen_baseSet i).inter (P.isOpen_baseSet j)).mem_nhds hx
  refine contMDiffAt_of_rep_comp hι hinj
    (((P.contMDiffOn_transition i j).contMDiffAt ho).congr_of_eventuallyEq ?_)
  filter_upwards [ho] with y hy
  exact map_groupTransition hy

/-- The bundle of a Lie group that is glued along the transition functions. -/
def principalCore (hι : Continuous ι) (hinj : Injective ι) (P : MatrixBundle.{w} I M
    (MonoidHom.mrange ι)) : FiberBundleCore P.ι M K where
  baseSet := P.baseSet
  isOpen_baseSet := P.isOpen_baseSet
  indexAt x := (P.exists_mem x).choose
  mem_baseSet_at x := (P.exists_mem x).choose_spec
  coordChange i j x h := P.groupTransition j i x * h
  coordChange_self i x hx h := by rw [groupTransition_self hinj hx, one_mul]
  continuousOn_coordChange i j := by
    have : ContinuousMul K := continuousMul_of_contMDiffMul 𝓘(ℝ, F) ∞
    refine ContinuousOn.mul (fun q hq => ?_) continuousOn_snd
    exact ((contMDiffAt_groupTransition (F := F) hι hinj ⟨hq.1.2, hq.1.1⟩).continuousAt.comp
      continuousAt_fst).continuousWithinAt
  coordChange_comp i j k x hx h := by
    rw [← mul_assoc, groupTransition_mul hinj ⟨⟨hx.2, hx.1.2⟩, hx.1.1⟩]

/-- The coordinate changes of the glued bundle are smooth. -/
theorem contMDiffOn_trivChange (hι : Continuous ι) (hinj : Injective ι) (i j : P.ι) :
    ContMDiffOn (I.prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      ((principalCore (F := F) hι hinj P).trivChange i j)
      ((principalCore (F := F) hι hinj P).trivChange i j).source := fun q hq => by
  have hq' := ((principalCore (F := F) hι hinj P).mem_trivChange_source i j q).1 hq
  have h : ContMDiffAt (I.prod 𝓘(ℝ, F)) 𝓘(ℝ, F) ∞
      (fun q : M × K => P.groupTransition j i q.1 * q.2) q :=
    ((contMDiffAt_groupTransition hι hinj ⟨hq'.2, hq'.1⟩).comp q contMDiffAt_fst).mul
      contMDiffAt_snd
  exact (contMDiffAt_fst.prodMk h).contMDiffWithinAt

/-- The right action of the group on the glued bundle. -/
@[reducible]
def gluedAction (hι : Continuous ι) (hinj : Injective ι) (P : MatrixBundle.{w} I M
    (MonoidHom.mrange ι)) : MulAction Kᵐᵒᵖ (principalCore (F := F) hι hinj P).TotalSpace where
  smul a p := ⟨p.1, (show K from p.2) * a.unop⟩
  one_smul p := congrArg (Bundle.TotalSpace.mk p.1) (mul_one (show K from p.2))
  mul_smul a b p :=
    congrArg (Bundle.TotalSpace.mk p.1) (mul_assoc (show K from p.2) b.unop a.unop).symm

/-- **Every bundle by transition functions presents a smooth principal bundle.** -/
theorem exists_presents (hι : Continuous ι) (hinj : Injective ι)
    (P : MatrixBundle.{w} I M (MonoidHom.mrange ι)) :
    ∃ (B : PrincipalBundle.{max uM uK} K M) (_ : ChartedSpace (ModelProd H F) B.E)
      (_ : IsManifold (I.prod 𝓘(ℝ, F)) ∞ B.E) (_ : B.IsSmooth I 𝓘(ℝ, F) (I.prod 𝓘(ℝ, F)))
      (s : P.ι → M → B.E), P.Presents (I.prod 𝓘(ℝ, F)) ι B s := by
  have : ContinuousMul K := continuousMul_of_contMDiffMul 𝓘(ℝ, F) ∞
  let Z := principalCore (F := F) hι hinj P
  let _ : ChartedSpace (ModelProd H F) Z.TotalSpace := Z.totalSpaceChartedSpace
  have hch := contMDiffOn_trivChange (F := F) (P := P) hι hinj
  have _ : IsManifold (I.prod 𝓘(ℝ, F)) ∞ Z.TotalSpace := Z.isManifold_totalSpace I 𝓘(ℝ, F) hch
  let _ := gluedAction (F := F) hι hinj P
  have hsnd (i : P.ι) (a : K) (p : Z.TotalSpace) :
      (Z.localTriv i (op a • p)).2 = (Z.localTriv i p).2 * a :=
    (mul_assoc (P.groupTransition i (Z.indexAt p.1) p.1) (show K from p.2) a).symm
  have htriv (i : P.ι) := Z.contMDiffOn_localTriv I 𝓘(ℝ, F) hch i
  have hsymm (i : P.ι) := Z.contMDiffOn_localTriv_symm I 𝓘(ℝ, F) hch i
  have hp : ContMDiff (I.prod 𝓘(ℝ, F)) I ∞ Z.proj := fun p =>
    contMDiffAt_fst.comp p ((htriv (Z.indexAt p.1)).contMDiffAt
      ((Z.localTriv _).open_source.mem_nhds (Z.mem_baseSet_at p.1)))
  have hsm : ContMDiff ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
      fun q : Z.TotalSpace × K => op q.2 • q.1 := by
    intro q
    set i := Z.indexAt q.1.1
    have hi : q.1.1 ∈ P.baseSet i := Z.mem_baseSet_at q.1.1
    have ho : IsOpen (Z.localTriv i).source := (Z.localTriv i).open_source
    have h1 : ContMDiffAt ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun r : Z.TotalSpace × K => Z.localTriv i r.1) q :=
      ((htriv i).contMDiffAt (ho.mem_nhds hi)).comp q contMDiffAt_fst
    have h2 : ContMDiffAt ((I.prod 𝓘(ℝ, F)).prod 𝓘(ℝ, F)) (I.prod 𝓘(ℝ, F)) ∞
        (fun r : Z.TotalSpace × K => ((Z.localTriv i r.1).1, (Z.localTriv i r.1).2 * r.2)) q :=
      h1.fst.prodMk (h1.snd.mul contMDiffAt_snd)
    have hi' : ((Z.localTriv i q.1).1, (Z.localTriv i q.1).2 * q.2) ∈ (Z.localTriv i).target :=
      (Z.mem_localTriv_target i _).2 hi
    refine (((hsymm i).contMDiffAt ((Z.localTriv i).open_target.mem_nhds hi')).comp q
      h2).congr_of_eventuallyEq ?_
    filter_upwards [(ho.preimage continuous_fst).mem_nhds hi] with r hr
    exact (((Z.localTriv i).toOpenPartialHomeomorph.left_inv (x := op r.2 • r.1) hr).symm.trans
      (congrArg _ (Prod.ext rfl (hsnd i r.2 r.1))))
  have _ : ContinuousSMul Kᵐᵒᵖ Z.TotalSpace :=
    ⟨hsm.continuous.comp (continuous_snd.prodMk (continuous_unop.comp continuous_fst))⟩
  have hs (i : P.ι) {x : M} (hi : x ∈ P.baseSet i) :
      Z.proj ((Z.localTriv i).toOpenPartialHomeomorph.symm (x, 1)) = x :=
    (Z.localTriv i).proj_symm_apply' hi
  let B : PrincipalBundle.{max uM uK} K M :=
    { E := Z.TotalSpace, proj := Z.proj, proj_smul := fun _ _ => rfl
      exists_trivialization := fun b =>
        ⟨Z.localTrivAt b, Z.mem_baseSet_at b, fun p _ a => hsnd _ a p⟩ }
  refine ⟨B, inferInstanceAs (ChartedSpace (ModelProd H F) Z.TotalSpace),
    inferInstanceAs (IsManifold (I.prod 𝓘(ℝ, F)) ∞ Z.TotalSpace), ⟨hp, fun b =>
      ⟨Z.localTrivAt b, Z.mem_baseSet_at b, fun p _ a => hsnd _ a p, htriv _, hsymm _⟩, hsm⟩,
    fun i x => (Z.localTriv i).toOpenPartialHomeomorph.symm (x, 1), ?_, ?_, ?_⟩
  · exact fun i => (hsymm i).comp (contMDiffOn_id.prodMk contMDiffOn_const) fun x hx =>
      (Z.mem_localTriv_target i _).2 hx
  · exact fun i x hx => hs i hx
  · intro i j x hx g hg
    have h1 : Z.localTriv i ((Z.localTriv j).toOpenPartialHomeomorph.symm (x, 1)) = (x, g) := by
      rw [Z.localTriv_localTriv_symm j i ((Z.mem_trivChange_source j i (x, 1)).2 ⟨hx.2, hx.1⟩)]
      refine Prod.ext rfl ((mul_one _).trans (hinj ?_))
      rw [map_groupTransition hx, hg]
    refine (Z.localTriv i).toOpenPartialHomeomorph.injOn
      ((Z.mem_localTriv_source i _).2 ((hs j hx.2).symm ▸ hx.1))
      ((Z.mem_localTriv_source i _).2 ((hs i hx.1).symm ▸ hx.1)) (h1.trans (Prod.ext ?_ ?_))
    · exact (hs i hx.1).symm
    · refine Eq.symm ((hsnd i g _).trans ?_)
      rw [(Z.localTriv i).apply_symm_apply' hx.1, one_mul]

end Gauge.MatrixBundle
