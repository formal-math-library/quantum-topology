/-
Flat bundles glued from potentials.
-/
import Canon.Lemmas.Gauge.FlatBundle.LocalForm
import Canon.Lemmas.Gauge.FlatHolonomy.HorizontalSection
import Canon.Lemmas.Gauge.SmoothAtlas
import Canon.Lemmas.Topology.PotentialCovering
import Mathlib.Geometry.Manifold.VectorBundle.Basic

/-!
# Flat bundles glued from potentials

Potentials on an open cover of a manifold with values in a Lie group, whose quotients are locally
constant, glue the trivial bundles over the members of the cover to a smooth principal bundle with
a flat connection.

## Main definition

* `PotentialCovering.Atlas.principalBundle`: the bundle.

## Main result

* `PotentialCovering.Atlas.exists_flatBundle`: the connection, with its horizontal sections.
-/

open Bundle MulOpposite Set Filter Topology
open scoped Manifold ContDiff

universe u v w

noncomputable section

namespace PotentialCovering.Atlas

variable {M : Type u} [TopologicalSpace M] {G : Type v} [TopologicalSpace G] [Group G]
  [ContinuousMul G] {ι : Type w} (A : Atlas ι M G)

/-- Right multiplication on the coordinates. -/
@[reducible] def rightAction : MulAction Gᵐᵒᵖ (A.core G).TotalSpace where
  smul a p := ⟨p.1, (show G from p.2) * a.unop⟩
  one_smul p := congrArg (TotalSpace.mk p.1) (mul_one (show G from p.2))
  mul_smul a b p := congrArg (TotalSpace.mk p.1) (mul_assoc (show G from p.2) b.unop a.unop).symm

attribute [local instance] rightAction

/-- The local trivialisations are equivariant. -/
theorem localTriv_smul_snd (i : ι) (a : Gᵐᵒᵖ) (p : (A.core G).TotalSpace) :
    ((A.core G).localTriv i (a • p)).2 = ((A.core G).localTriv i p).2 * a.unop :=
  (mul_assoc _ (show G from p.2) a.unop).symm

/-- The principal bundle glued from the potentials. -/
def principalBundle : PrincipalBundle.{max u v} G M where
  E := (A.core G).TotalSpace
  continuousSMul := ⟨by
    refine continuous_iff_continuousAt.2 fun q => ?_
    set t := (A.core G).localTrivAt q.2.1
    refine t.continuousAt_of_comp_left ?_ ((A.core G).mem_baseSet_at q.2.1) ?_
    · exact ((A.core G).continuous_proj.comp continuous_snd).continuousAt
    · have hq : q.2 ∈ t.source := (A.core G).mem_baseSet_at q.2.1
      have h2 : ContinuousAt (fun r : Gᵐᵒᵖ × (A.core G).TotalSpace => t r.2) q :=
        (t.continuousAt hq).comp continuousAt_snd
      exact (h2.fst.prodMk (h2.snd.mul
        (continuous_unop.continuousAt.comp continuousAt_fst))).congr
        (Eventually.of_forall fun r => Prod.ext rfl (A.localTriv_smul_snd _ r.1 r.2).symm)⟩
  proj := (A.core G).proj
  proj_smul _ _ := rfl
  exists_trivialization b := ⟨(A.core G).localTrivAt b, (A.core G).mem_baseSet_at b,
    fun p _ a => A.localTriv_smul_snd _ (op a) p⟩

/-- The trivialisations of the principal bundle. -/
def trivialization (i : ι) : Trivialization G A.principalBundle.proj := (A.core G).localTriv i

/-- The trivialisations are equivariant. -/
theorem trivialization_smul (i : ι) (p : A.principalBundle.E) (a : G) :
    (A.trivialization i (op a • p)).2 = (A.trivialization i p).2 * a :=
  A.localTriv_smul_snd i (op a) p

/-- The change of the group coordinate. -/
theorem trivialization_snd (i j : ι) (p : A.principalBundle.E) :
    (A.trivialization j p).2 = (A.pot j (A.principalBundle.proj p))⁻¹ *
      A.pot i (A.principalBundle.proj p) * (A.trivialization i p).2 := by
  have h : ∀ a b c s : G, a⁻¹ * b * s = a⁻¹ * c * (c⁻¹ * b * s) := fun a b c s => by group
  exact h _ _ _ _

/-- The section with the inverse potentials as coordinates. -/
def potentialSection (x : M) : A.principalBundle.E :=
  (⟨x, show G from (A.pot (A.indexAt x) x)⁻¹⟩ : (A.core G).TotalSpace)

/-- Translated by a potential the section has the coordinate `1`. -/
theorem trivialization_smul_potentialSection (i : ι) (x : M) :
    (A.trivialization i (op (A.pot i x) • A.potentialSection x)).2 = 1 := by
  rw [trivialization_smul]
  show (A.pot i x)⁻¹ * A.pot (A.indexAt x) x * (A.pot (A.indexAt x) x)⁻¹ * A.pot i x = 1
  group

variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM] {HM : Type*} [TopologicalSpace HM]
  (IM : ModelWithCorners ℝ EM HM) [ChartedSpace HM M]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [ChartedSpace H G] [LieGroup I ∞ G]

/-- The changes of coordinates are smooth. -/
theorem contMDiffOn_coordChange (i j : ι) : ContMDiffOn (IM.prod I) I ∞
    (fun z => (A.trivialization j ((A.trivialization i).toOpenPartialHomeomorph.symm z)).2)
    ((A.baseSet i ∩ A.baseSet j) ×ˢ univ) := by
  rintro ⟨y, s⟩ ⟨hy, -⟩
  have h : ContMDiffAt (IM.prod I) I ∞ (fun z : M × G => (A.pot j y)⁻¹ * A.pot i y * z.2) (y, s) :=
    contMDiffAt_const.mul contMDiffAt_snd
  refine (h.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [(A.pot_ratio i j y hy).prod_inl_nhds s] with z hz
  show (A.pot j z.1)⁻¹ * A.pot (A.indexAt z.1) z.1 *
    ((A.pot (A.indexAt z.1) z.1)⁻¹ * A.pot i z.1 * z.2) = _
  rw [← hz]
  group

variable (M G) in
/-- **The flat bundle glued from potentials.**  There are a smooth principal bundle with a flat
connection and a choice of a point in each fibre whose translates by the potentials are horizontal
sections. -/
theorem exists_flatBundle [IsManifold IM ∞ M] [FiniteDimensional ℝ E] (A : Atlas ι M G) :
    ∃ (P : PrincipalBundle.{max u v} G M) (_ : ChartedSpace (ModelProd HM H) P.E)
      (_ : IsManifold (IM.prod I) ∞ P.E) (hP : P.IsSmooth IM I (IM.prod I)) (q : M → P.E),
      ∃ Θ ∈ P.flatConnections I (IM.prod I) hP, (∀ x, P.proj (q x) = x) ∧
        ∀ i, PrincipalBundle.IsHorizontalSection IM (IM.prod I) Θ (A.baseSet i)
          fun x => op (A.pot i x) • q x := by
  obtain ⟨cs, hM, hP, hts⟩ := PrincipalBundle.exists_isSmooth_of_trivialization (IM := IM) (I := I)
    A.trivialization (fun x => ⟨_, A.mem_baseSet_at x⟩)
    (fun i p _ g => A.trivialization_smul i p g) (A.contMDiffOn_coordChange IM I)
  have hπ := hP.contMDiff_proj
  have hmem : ∀ i p, p ∈ (A.trivialization i).source ↔ A.principalBundle.proj p ∈ A.baseSet i :=
    fun i p => (A.trivialization i).mem_source
  let τ : ι → A.principalBundle.E → G := fun i p => (A.trivialization i p).2
  have hτ : ∀ i, ContMDiffOn (IM.prod I) I ∞ (τ i) (A.principalBundle.proj ⁻¹' A.baseSet i) :=
    fun i => contMDiff_snd.comp_contMDiffOn ((hts i).1.mono fun p hp => (hmem i p).2 hp)
  let Θ : ∀ p : A.principalBundle.E, TangentSpace (IM.prod I) p →L[ℝ] GroupLieAlgebra I G :=
    fun p => PrincipalBundle.trivializationForm I (IM.prod I)
      (τ (A.indexAt (A.principalBundle.proj p))) p
  have hΘ : ∀ i p, A.principalBundle.proj p ∈ A.baseSet i →
      Θ p = PrincipalBundle.trivializationForm I (IM.prod I) (τ i) p := fun i p hp => by
    set j := A.indexAt (A.principalBundle.proj p)
    have hj : A.principalBundle.proj p ∈ A.baseSet j := A.mem_baseSet_at _
    have e : (fun y => (τ j p)⁻¹ * τ j y) =ᶠ[𝓝 p] fun y => (τ i p)⁻¹ * τ i y := by
      filter_upwards [(hπ.continuous.tendsto p).eventually (A.pot_ratio i j _ ⟨hp, hj⟩)] with y hy
      simp only [τ, A.trivialization_snd i j, hy]
      group
    exact e.mfderiv_eq
  refine ⟨A.principalBundle, cs, hM, hP, A.potentialSection, Θ,
    PrincipalBundle.mem_flatConnections_of_locally hP fun b => ⟨A.baseSet (A.indexAt b),
      τ (A.indexAt b), A.isOpen_baseSet _, A.mem_baseSet_at b, hτ _, fun p hp =>
        ⟨hΘ _ p hp, fun g => A.trivialization_smul _ p g⟩⟩, fun _ => rfl, fun i => ?_⟩
  have hs : ContMDiffOn IM (IM.prod I) ∞ (fun x => op (A.pot i x) • A.potentialSection x)
      (A.baseSet i) := by
    refine ((hts i).2.comp (contMDiff_id.prodMk (contMDiff_const (c := (1 : G)))).contMDiffOn
      fun x hx => (A.trivialization i).mem_target.2 hx).congr fun x hx => ?_
    have hx' : op (A.pot i x) • A.potentialSection x ∈ (A.trivialization i).source :=
      (hmem i _).2 hx
    rw [Function.comp_apply, ← A.trivialization_smul_potentialSection i x]
    exact ((A.trivialization i).symm_apply_mk_proj hx').symm
  refine ⟨A.isOpen_baseSet i, hs, fun _ _ => rfl, fun x hx v => ?_⟩
  rw [hΘ i (op (A.pot i x) • A.potentialSection x) hx]
  exact PrincipalBundle.trivializationForm_mfderiv_eq_zero_of_eventually
    (((hτ i).contMDiffAt (((A.isOpen_baseSet i).preimage hπ.continuous).mem_nhds
      hx)).mdifferentiableAt (by simp))
    (Eventually.of_forall fun y => (A.trivialization_smul_potentialSection i y).trans
      (A.trivialization_smul_potentialSection i x).symm)
    ((hs.contMDiffAt ((A.isOpen_baseSet i).mem_nhds hx)).mdifferentiableAt (by simp)) v

end PotentialCovering.Atlas
