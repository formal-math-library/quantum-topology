/-
Quotients of manifolds by finite groups are orbifolds.
-/
import Mathlib.Geometry.Manifold.Metrizable
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Order.PiLex
import Mathlib.Topology.GDelta.Basic
import Canon.Lemmas.FurtherProofs.Orbifold.Space

/-!
# Quotients of manifolds by finite groups

The orbit space of a smooth action of a finite group whose points with a stabiliser form a null set
is an orbifold, with the manifold over it and the group elements as moves.

A measurable choice of one point in each orbit is made by an order: a manifold has countably many
continuous functions which separate its points, and the point with the least values is chosen.

## Main definitions

* `FurtherProofs.Orbifold.IsFiniteQuotient`: quotients by finite groups.
* `FurtherProofs.Orbifold.IsFiniteQuotient.orbifoldSpace`: the orbifold.

## Main result

* `FurtherProofs.Orbifold.exists_section_of_finite`: the measurable choice.
-/

open scoped Manifold ContDiff Topology
open Set Function Module MeasureTheory TopologicalSpace

noncomputable section

namespace FurtherProofs.Orbifold

section Choice

variable {G : Type*} [Group G] [Finite G] {N : Type*} [TopologicalSpace N] [MulAction G N]
  [ContinuousConstSMul G N] {X : Type*} [TopologicalSpace X] {p : N → X}

/-- The projection to the orbits of a finite group is a closed map. -/
theorem isClosedMap_of_finite (hp : IsOpenMap p) (hs : Surjective p)
    (h : ∀ {y z}, p y = p z ↔ ∃ g : G, g • y = z) : IsClosedMap p := by
  intro C hC
  have h1 : p '' C = (p '' (⋃ g : G, (g • · : N → N) ⁻¹' C)ᶜ)ᶜ := by
    ext x
    obtain ⟨y, rfl⟩ := hs x
    simp only [mem_compl_iff, mem_image, mem_iUnion, mem_preimage, not_exists, not_and]
    refine ⟨fun ⟨z, hz, e⟩ w hw hw' => ?_, fun hy => ?_⟩
    · obtain ⟨g, rfl⟩ := h.1 (hw'.trans e.symm)
      exact hw g hz
    · by_contra hn
      exact hy y (fun g hg => hn ⟨_, hg, (h.2 ⟨g, rfl⟩).symm⟩) rfl
  rw [h1]
  exact (hp _ (isClosed_iUnion_of_finite fun g =>
    hC.preimage (continuous_const_smul g)).isOpen_compl).isClosed_compl

/-- **One point in each orbit** of a finite group can be chosen in a measurable way. -/
theorem exists_section_of_finite [SecondCountableTopology N] [MetrizableSpace N]
    [MeasurableSpace N] [BorelSpace N] [MeasurableSpace X] [BorelSpace X] (hp : IsOpenMap p)
    (hs : Surjective p) (h : ∀ {y z}, p y = p z ↔ ∃ g : G, g • y = z) :
    ∃ l : X → N, Measurable l ∧ ∀ x, p (l x) = x := by
  rcases isEmpty_or_nonempty N with hN | hN
  · have : IsEmpty X := ⟨fun x => hN.false (hs x).choose⟩
    exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  let _ : MetricSpace N := metrizableSpaceMetric N
  let f : N → Lex (ℕ → ℝ) := fun y => toLex fun n => dist y (denseSeq N n)
  have hf : Injective f := by
    intro y z e
    have h1 (w : N) : dist y w = dist z w := by
      have hc : IsClosed {w | dist y w = dist z w} :=
        isClosed_eq (continuous_const.dist continuous_id) (continuous_const.dist continuous_id)
      exact (denseRange_denseSeq N).induction_on (p := fun w => dist y w = dist z w) w hc
        fun n => congrFun (toLex.injective e) n
    exact dist_eq_zero.1 ((h1 z).trans (dist_self z))
  have hfn (g : G) (n : ℕ) : Continuous fun y => dist (g • y) (denseSeq N n) :=
    (continuous_const_smul g).dist continuous_const
  let D : Set N := {y | ∀ g : G, f y ≤ f (g • y)}
  have hD : IsGδ Dᶜ := by
    have h1 : Dᶜ = ⋃ g : G, {y | f y = f (g • y)}ᶜ ∩ ⋂ n : ℕ,
        ({y | ∀ i < n, dist y (denseSeq N i) = dist (g • y) (denseSeq N i)}ᶜ ∪
          {y | dist (g • y) (denseSeq N n) ≤ dist y (denseSeq N n)}) := by
      ext y
      simp only [D, mem_compl_iff, mem_ofPred_eq, not_forall, mem_iUnion, mem_inter_iff, mem_iInter,
        mem_union]
      refine exists_congr fun g => ?_
      rw [le_iff_eq_or_lt, not_or]
      refine and_congr_right fun _ => (not_congr (b := ∃ n : ℕ, (∀ i < n,
        dist y (denseSeq N i) = dist (g • y) (denseSeq N i)) ∧
          dist y (denseSeq N n) < dist (g • y) (denseSeq N n)) Iff.rfl).trans ?_
      push Not
      refine forall_congr' fun n => ?_
      constructor
      · intro hn
        by_cases h2 : ∀ i < n, dist y (denseSeq N i) = dist (g • y) (denseSeq N i)
        · exact .inr (hn h2)
        · exact .inl (by simpa using h2)
      · rintro (⟨i, hi, h2⟩ | h2) h3
        · exact absurd (h3 i hi) h2
        · exact h2
    have h2 (n : ℕ) : Continuous fun y : N => dist y (denseSeq N n) :=
      continuous_id.dist continuous_const
    rw [h1]
    refine .iUnion fun g => .inter ?_ (.iInter fun n => .union ?_ ?_)
    · have h3 : {y | f y = f (g • y)} = {y | y = g • y} := by
        ext y
        exact hf.eq_iff
      rw [h3]
      exact (isClosed_eq continuous_id (continuous_const_smul g)).isOpen_compl.isGδ
    · have h3 : {y | ∀ i < n, dist y (denseSeq N i) = dist (g • y) (denseSeq N i)} =
          ⋂ i, ⋂ _ : i < n, {y | dist y (denseSeq N i) = dist (g • y) (denseSeq N i)} := by
        ext y
        simp
      rw [h3]
      exact (isClosed_iInter fun i => isClosed_iInter fun _ =>
        isClosed_eq (h2 i) (hfn g i)).isOpen_compl.isGδ
    · exact (isClosed_le (hfn g n) (h2 n)).isGδ
  have hex (x : X) : ∃ y ∈ D, p y = x := by
    obtain ⟨y, rfl⟩ := hs x
    obtain ⟨g, hg⟩ := Finite.exists_min fun g : G => f (g • y)
    exact ⟨g • y, fun k => by rw [← mul_smul]; exact hg _, h.2 ⟨g⁻¹, inv_smul_smul g y⟩⟩
  choose l hl hpl using hex
  have hu {y : N} (hy : y ∈ D) : l (p y) = y := by
    obtain ⟨g, hg⟩ := h.1 (hpl (p y))
    refine hf (le_antisymm ?_ ?_)
    · exact (hl (p y) g).trans_eq (congrArg f hg)
    · have h1 := hy g⁻¹
      rwa [← hg, inv_smul_smul, hg] at h1
  refine ⟨l, measurable_of_isClosed fun C hC => ?_, hpl⟩
  obtain ⟨U, hU, hU'⟩ := (isGδ_iff_eq_iInter_nat.1 hD)
  have h1 : l ⁻¹' C = ⋃ n, p '' (C ∩ (U n)ᶜ) := by
    ext x
    simp only [mem_preimage, mem_iUnion, mem_image, mem_inter_iff, mem_compl_iff]
    constructor
    · intro hx
      have h2 : l x ∉ ⋂ n, U n := fun h3 => (hU' ▸ h3 : l x ∈ Dᶜ) (hl x)
      obtain ⟨n, hn⟩ := not_forall.1 (fun h3 => h2 (mem_iInter.2 h3))
      exact ⟨n, l x, ⟨hx, hn⟩, hpl x⟩
    · rintro ⟨n, y, ⟨hy, hn⟩, rfl⟩
      have h2 : y ∈ D := by
        by_contra h3
        have h4 : y ∈ ⋂ n, U n := hU' ▸ h3
        exact hn (mem_iInter.1 h4 n)
      rwa [hu h2]
  rw [h1]
  exact .iUnion fun n => (isClosedMap_of_finite hp hs h _
    (hC.inter (hU n).isClosed_compl)).measurableSet

/-- **Near a point a finite group acts through the stabiliser.** -/
theorem exists_isOpen_stabilizer [T2Space N] (y : N) : ∃ W, IsOpen W ∧ y ∈ W ∧
    (∀ g : G, g • y = y → MapsTo (g • · : N → N) W W) ∧
    ∀ (g : G) (u : N), u ∈ W → g • u ∈ W → g • y = y := by
  have h1 (g : G) : ∃ U, IsOpen U ∧ y ∈ U ∧ (g • y ≠ y → ∀ u ∈ U, g • u ∉ U) := by
    by_cases hg : g • y = y
    · exact ⟨univ, isOpen_univ, mem_univ y, fun h => absurd hg h⟩
    · obtain ⟨U, V, hU, hV, hyU, hyV, hUV⟩ := t2_separation (Ne.symm hg)
      exact ⟨U ∩ (g • · : N → N) ⁻¹' V, hU.inter (hV.preimage (continuous_const_smul g)),
        ⟨hyU, hyV⟩, fun _ u hu hu' => hUV.le_bot ⟨hu'.1, hu.2⟩⟩
  choose U hU hyU hg using h1
  refine ⟨⋂ k : G, ⋂ _ : k • y = y, ⋂ g : G, (k • · : N → N) ⁻¹' U g, ?_, ?_, ?_, ?_⟩
  · exact isOpen_iInter_of_finite fun k => isOpen_iInter_of_finite fun _ =>
      isOpen_iInter_of_finite fun g => (hU g).preimage (continuous_const_smul k)
  · exact mem_iInter.2 fun k => mem_iInter.2 fun hk => mem_iInter.2 fun g => by
      simpa [hk] using hyU g
  · intro g hgy u hu
    simp only [mem_iInter, mem_preimage] at hu ⊢
    intro k hk i
    rw [← mul_smul]
    exact hu (k * g) (by rw [mul_smul, hgy, hk]) i
  · intro g u hu hu'
    simp only [mem_iInter, mem_preimage] at hu hu'
    by_contra hn
    have h2 := hu 1 (one_smul G y) g
    have h3 := hu' 1 (one_smul G y) g
    rw [one_smul] at h2 h3
    exact hg g hn u h2 h3

end Choice

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H]

/-- The map `p` is the projection of the manifold `N` to the orbits of a smooth action of the group
`G`, and the points with a stabiliser form a null set. -/
structure IsFiniteQuotient (I : ModelWithCorners ℝ E H) (G : Type*) [Group G] {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] [MulAction G N] {X : Type*} [TopologicalSpace X]
    (p : N → X) : Prop where
  contMDiff_smul (g : G) : ContMDiff I I ∞ (g • · : N → N)
  continuous : Continuous p
  isOpenMap : IsOpenMap p
  surjective : Surjective p
  eq_iff {y z : N} : p y = p z ↔ ∃ g : G, g • y = z
  null_fixed [MeasurableSpace E] [BorelSpace E] {g : G} (c : N) : g ≠ 1 → (finBasis ℝ E).addHaar
    {z ∈ (extChartAt I c).target | g • (extChartAt I c).symm z = (extChartAt I c).symm z} = 0

namespace IsFiniteQuotient

variable {I : ModelWithCorners ℝ E H} {G : Type} [Group G] [Finite G] {N : Type}
  [TopologicalSpace N] [ChartedSpace H N] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N]
  [MeasurableSpace N] [BorelSpace N] [MulAction G N] {X : Type*} [TopologicalSpace X] {p : N → X}
  (h : IsFiniteQuotient I G p)

include h in
omit [Finite G] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N]
  [BorelSpace N] in
theorem continuousConstSMul : ContinuousConstSMul G N := ⟨fun g => (h.contMDiff_smul g).continuous⟩

/-- An element of the group as a move. -/
def move (g : G) : OpenPartialHomeomorph N N :=
  have := h.continuousConstSMul
  (Homeomorph.smul g).toOpenPartialHomeomorph

omit [Finite G] [IsManifold I ∞ N] [T2Space N] [SigmaCompactSpace N] [MeasurableSpace N]
  [BorelSpace N] in
theorem move_apply (g : G) (y : N) : h.move g y = g • y := rfl

include h in
omit [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
private theorem exists_lift : ∃ l : X → N, (∀ x, p (l x) = x) ∧ Measurable[borel X, borel N] l := by
  borelize X
  borelize N
  have := h.continuousConstSMul
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have := Manifold.metrizableSpace I N
  obtain ⟨l, hl, hl'⟩ := exists_section_of_finite h.isOpenMap h.surjective h.eq_iff
  exact ⟨l, hl', hl⟩

/-- A point over each point of the quotient. -/
def lift (x : X) : N := h.exists_lift.choose x

omit [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
theorem proj_lift (x : X) : p (h.lift x) = x := h.exists_lift.choose_spec.1 x

omit [IsManifold I ∞ N] in
theorem measurable_lift [MeasurableSpace X] [BorelSpace X] : Measurable h.lift := by
  rw [BorelSpace.measurable_eq (α := X), BorelSpace.measurable_eq (α := N)]
  exact h.exists_lift.choose_spec.2

private theorem exists_enumeration (G : Type) [Group G] [Finite G] :
    ∃ e : ℕ → G, Surjective e ∧ e 0 = 1 := by
  obtain ⟨e, he⟩ := exists_surjective_nat G
  exact ⟨fun n => n.casesOn 1 e, fun g => (he g).elim fun n hn => ⟨n + 1, hn⟩, rfl⟩

omit [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
private theorem exists_smul_lift (y : N) :
    ∃ n, (exists_enumeration G).choose n • h.lift (p y) = y := by
  obtain ⟨g, hg⟩ := h.eq_iff.1 (h.proj_lift (p y))
  obtain ⟨n, rfl⟩ := (exists_enumeration G).choose_spec.1 g
  exact ⟨n, hg⟩

open scoped Classical in
/-- The element of the group which carries the chosen point of an orbit to another one; it is the
identity at the chosen point. -/
def base (y : N) : G := (exists_enumeration G).choose (Nat.find (h.exists_smul_lift y))

omit [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
open scoped Classical in
theorem base_smul_lift (y : N) : h.base y • h.lift (p y) = y := Nat.find_spec (h.exists_smul_lift y)

omit [IsManifold I ∞ N] [MeasurableSpace N] [BorelSpace N] in
open scoped Classical in
theorem base_lift (x : X) : h.base (h.lift x) = 1 := by
  have h1 : Nat.find (h.exists_smul_lift (h.lift x)) = 0 := by
    rw [Nat.find_eq_zero, (exists_enumeration G).choose_spec.2, one_smul, h.proj_lift]
  rw [base, h1, (exists_enumeration G).choose_spec.2]

omit [IsManifold I ∞ N] in
open scoped Classical in
theorem measurableSet_base (g : G) : MeasurableSet {y | h.base y = g} := by
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_sigmaCompact H N
  have := h.continuousConstSMul
  borelize X
  have h1 : Measurable fun y : N => Nat.find (h.exists_smul_lift y) := by
    refine measurable_find _ fun k => ?_
    exact isClosed_diagonal.measurableSet.preimage
      (((continuous_const_smul ((exists_enumeration G).choose k)).measurable.comp
        (h.measurable_lift.comp h.continuous.measurable)).prodMk measurable_id)
  exact (MeasurableSet.of_discrete (s := {n | (exists_enumeration G).choose n = g})).preimage h1

/-- **The quotient of a manifold by a finite group** is an orbifold. -/
@[implicit_reducible]
def orbifoldSpace : OrbifoldSpace I X where
  Cover := N
  proj := p
  continuous_proj := h.continuous
  isOpenMap_proj := h.isOpenMap
  Move := G
  move := h.move
  contMDiffOn_move g := (h.contMDiff_smul g).contMDiffOn
  contMDiffOn_move_symm g := (h.contMDiff_smul g⁻¹).contMDiffOn
  proj_move g y _ := (h.eq_iff.2 ⟨g, rfl⟩).symm
  regular := {y | ∀ g : G, g • y = y → g = 1}
  isOpen_regular := by
    have := h.continuousConstSMul
    have h1 : {y : N | ∀ g : G, g • y = y → g = 1} =
        ⋂ g : G, ⋂ _ : g ≠ 1, {y | g • y = y}ᶜ := by
      ext y
      simp only [mem_ofPred_eq, mem_iInter, mem_compl_iff]
      exact forall_congr' fun g => not_imp_not.symm
    rw [h1]
    exact isOpen_iInter_of_finite fun g => isOpen_iInter_of_finite fun _ =>
      (isClosed_eq (continuous_const_smul g) continuous_id).isOpen_compl
  move_mem_regular_iff g y _ := by
    refine ⟨fun hy k hk => ?_, fun hy k hk => ?_⟩
    · have h1 := hy (g * k * g⁻¹) (by
        rw [move_apply, ← mul_smul, inv_mul_cancel_right, mul_smul, hk])
      simpa using h1
    · have h1 := hy (g⁻¹ * k * g) (by
        rw [mul_assoc, mul_smul, mul_smul]
        exact (congrArg (g⁻¹ • ·) hk).trans (inv_smul_smul g y))
      simpa [mul_assoc] using congrArg (g * · * g⁻¹) h1
  null_compl_regular c := by
    refine measure_mono_null (t := ⋃ g : {g : G // g ≠ 1}, {z ∈ (extChartAt I c).target |
      (g : G) • (extChartAt I c).symm z = (extChartAt I c).symm z}) ?_
      (measure_iUnion_null fun g => h.null_fixed c g.2)
    rintro z ⟨hz, hz'⟩
    obtain ⟨g, hg⟩ := not_forall.1 hz'
    exact mem_iUnion.2 ⟨⟨g, fun h1 => hg fun _ => h1⟩, hz, (Classical.not_imp.1 hg).1⟩
  exists_orbit y := by
    have := h.continuousConstSMul
    obtain ⟨W, hW, hy, h1, h2⟩ := exists_isOpen_stabilizer (G := G) y
    refine ⟨W, hW, hy, (toFinite {g : G | g • y = y}).toFinset, fun g hg => ⟨subset_univ _, ?_⟩,
      ?_, ?_⟩
    · exact h1 g (by simpa using hg)
    · rintro u hu z ⟨hz, hz'⟩
      obtain ⟨g, rfl⟩ := h.eq_iff.1 (mem_singleton_iff.1 hz').symm
      exact ⟨g, by simpa using h2 g u hu hz, rfl⟩
    · intro u hu g _ k _ e
      have h3 := hu.2 (k⁻¹ * g) (by
        rw [mul_smul]
        exact (congrArg (k⁻¹ • ·) e).trans (inv_smul_smul k u))
      rwa [inv_mul_eq_one, eq_comm] at h3
  lift := h.lift
  proj_lift := h.proj_lift
  measurable_lift := by
    intro _ _
    exact h.measurable_lift
  base := h.base
  measurableSet_base := h.measurableSet_base
  lift_mem_source _ := mem_univ _
  move_base := h.base_smul_lift
  base_lift x := .of_forall fun y => by rw [h.base_lift, h.move_apply, one_smul]

end IsFiniteQuotient

end FurtherProofs.Orbifold
