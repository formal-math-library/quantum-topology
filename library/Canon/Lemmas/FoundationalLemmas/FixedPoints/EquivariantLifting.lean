import Canon.Lemmas.FoundationalLemmas.FixedPoints.StageCutoff
import Canon.Lemmas.FoundationalLemmas.FixedPoints.HomotopyLifting
import Mathlib.Topology.Algebra.MulAction

/-!
# Lifting cubes of equivariant maps out of Milnor's join

Let `G` be a compact group and `f : X → Y` an equivariant map that lifts the pairs
`(cube × slice, boundary × slice ∪ cube × previous stage)` up to homotopy.  An equivariant map on
the stage `n + 1` is a map on the slice whose restriction to the stage `n` is equivariant, so a
cube of equivariant maps `E G → Y`, lifted on the boundary, lifts stage by stage, and after the
deformation of the join into its stages this gives a lift of the whole cube.

## Main results

* `FoundationalLemmas.FixedPoints.exists_extension_stage`: the step.
* `FoundationalLemmas.FixedPoints.exists_lift_equivariant`: the lift.
-/

open Set Topology Function MilnorJoin unitInterval

noncomputable section

namespace FoundationalLemmas.FixedPoints

universe u v

variable {G : Type v} [Group G] [TopologicalSpace G]
variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] [MulAction G X] [MulAction G Y]

variable (G X) in
/-- The equivariant maps out of the infinite join, with the compact-open topology. -/
abbrev EquivariantMaps : Type max u v :=
  {φ : C(Point G, X) // ∀ (g : G) (e : Point G), φ (g • e) = g • φ e}

omit [TopologicalSpace G] in
/-- The translate of a point of a stage lies in it. -/
theorem smul_mem_stage_iff (g : G) {n : ℕ} {x : Point G} :
    g • x ∈ stage G n ↔ x ∈ stage G n :=
  forall₂_congr fun i _ => by rw [smul_weight]

omit [TopologicalSpace G] in
/-- The translate of a point of the stage `n + 1` by the inverse of its last coordinate lies in
the slice. -/
theorem inv_coord_smul_mem_slice {n : ℕ} {x : Point G} (hx : x ∈ stage G (n + 1)) :
    (x.coord n)⁻¹ • x ∈ slice G n := by
  refine ⟨(smul_mem_stage_iff _).2 hx, ?_⟩
  change ((x.coord n)⁻¹ • x).coord n = 1
  rw [smul_coord]
  split
  exacts [rfl, inv_mul_cancel _]

omit [TopologicalSpace G] in
/-- The last coordinate of a translate of a point of the slice off the stage before. -/
theorem coord_smul_of_mem_slice {n : ℕ} {x : Point G} (hx : x ∈ slice G n) (hn : x ∉ stage G n)
    (g : G) : (g • x).coord n = g := by
  rw [smul_coord_of_ne fun h => hn ((mem_stage_iff_weight hx.1).2 h), show x.coord n = 1 from hx.2,
    mul_one]

omit [MulAction G X] in
/-- Evaluation of a family of maps out of the join at the points of one stage is continuous. -/
theorem continuousOn_eval_stage [CompactSpace G] [T2Space G] {P : Type*} [TopologicalSpace P]
    (a : C(P, C(Point G, X))) (N : ℕ) :
    ContinuousOn (fun z : P × Point G => a z.1 z.2) (univ ×ˢ stage G N) := by
  have := isCompact_iff_compactSpace.1 (isCompact_stage (G := G) N)
  have := t2Space_point (G := G)
  let ι : C(stage G N, Point G) := ⟨Subtype.val, continuous_subtype_val⟩
  let a' : C(P, C(stage G N, X)) := ⟨fun p => (a p).comp ι,
    (ι.continuous_precomp).comp a.continuous⟩
  have h : Continuous fun z : P × stage G N => a' z.1 z.2 :=
    (a'.continuous.comp continuous_fst).eval continuous_snd
  rw [continuousOn_iff_continuous_domRestrict]
  exact h.comp ((continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk fun z => z.2.2) :
      Continuous fun z : univ ×ˢ stage G N => ((z.1.1, ⟨z.1.2, z.2.2⟩) : P × stage G N))

/-- A lift over the stage `n` of a cube of equivariant maps: a family of maps into `X` and a
homotopy from its image to the cube, equivariant and prescribed on the boundary. -/
def IsStageLift (f : X → Y) {k : ℕ} (a : C(Cube.boundary (Fin k), EquivariantMaps G X))
    (b : C(Fin k → I, EquivariantMaps G Y)) (n : ℕ) (Φ : (Fin k → I) × Point G → X)
    (Θ : ((Fin k → I) × Point G) × I → Y) : Prop :=
  ContinuousOn Φ (univ ×ˢ stage G n) ∧
  ContinuousOn Θ ((univ ×ˢ stage G n) ×ˢ univ) ∧
  ∀ x ∈ stage G n, ∀ y : Fin k → I,
    (∀ g : G, Φ (y, g • x) = g • Φ (y, x)) ∧
    (∀ (g : G) (t : I), Θ ((y, g • x), t) = g • Θ ((y, x), t)) ∧
    (∀ hy : y ∈ Cube.boundary (Fin k), Φ (y, x) = (a ⟨y, hy⟩).1 x) ∧
    (∀ t : I, y ∈ Cube.boundary (Fin k) → Θ ((y, x), t) = (b y).1 x) ∧
    Θ ((y, x), 0) = f (Φ (y, x)) ∧ Θ ((y, x), 1) = (b y).1 x

variable [IsTopologicalGroup G] [CompactSpace G] [T2Space G] [ContinuousSMul G X]
  [ContinuousSMul G Y]

omit [ContinuousSMul G Y] [MulAction G X] [MulAction G Y] in
/-- A map on a stage is continuous when its composite with the translations of the slice is. -/
theorem continuousOn_stage_succ {P W Z : Type*} [TopologicalSpace P] [TopologicalSpace W]
    [TopologicalSpace Z] [CompactSpace P] [T2Space P] [CompactSpace W] [T2Space W] {n : ℕ}
    {F : (P × Point G) × W → Z}
    (h : Continuous fun q : (P × (G × slice G n)) × W => F ((q.1.1, q.1.2.1 • q.1.2.2.1), q.2)) :
    ContinuousOn F ((univ ×ˢ stage G (n + 1)) ×ˢ univ) := by
  have := t2Space_point (G := G)
  have := isCompact_iff_compactSpace.1
    ((isCompact_stage (G := G) (n + 1)).of_isClosed_subset (isClosed_slice n) inter_subset_left)
  let q : (P × (G × slice G n)) × W →
      ((univ ×ˢ stage G (n + 1)) ×ˢ univ : Set ((P × Point G) × W)) :=
    fun z => ⟨((z.1.1, z.1.2.1 • z.1.2.2.1), z.2),
      ⟨⟨trivial, (smul_mem_stage_iff _).2 z.1.2.2.2.1⟩, trivial⟩⟩
  have hq : Continuous q := by
    refine Continuous.subtype_mk ?_ _
    exact ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_fst.comp (continuous_snd.comp continuous_fst)).smul
        (continuous_subtype_val.comp
          (continuous_snd.comp (continuous_snd.comp continuous_fst))))).prodMk continuous_snd
  have hqs : Surjective q := fun ⟨⟨⟨p, x⟩, w⟩, ⟨⟨_, hx⟩, _⟩⟩ =>
    ⟨((p, x.coord n, ⟨_, inv_coord_smul_mem_slice hx⟩), w), by
      simp only [q, smul_inv_smul]⟩
  rw [continuousOn_iff_continuous_domRestrict,
    (hq.isClosedMap.isQuotientMap hq hqs).continuous_iff]
  exact h

variable {f : C(X, Y)} (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) {k : ℕ}
  (a : C(Cube.boundary (Fin k), EquivariantMaps G X)) (b : C(Fin k → I, EquivariantMaps G Y))
  (hab : ∀ (y : Cube.boundary (Fin k)) (e : Point G), f ((a y).1 e) = (b y).1 e)

include hf hab in
/-- A lift over the stage `n` extends to the stage `n + 1`. -/
theorem exists_extension_stage {n : ℕ}
    (hpair : LiftsUpToHomotopy f ((Fin k → I) × slice G n)
      {p | p.1 ∈ Cube.boundary (Fin k) ∨ p.2.1 ∈ stage G n})
    {Φ : (Fin k → I) × Point G → X} {Θ : ((Fin k → I) × Point G) × I → Y}
    (h : IsStageLift f a b n Φ Θ) :
    ∃ Φ' Θ', IsStageLift f a b (n + 1) Φ' Θ' ∧ EqOn Φ' Φ (univ ×ˢ stage G n) ∧
      EqOn Θ' Θ ((univ ×ˢ stage G n) ×ˢ univ) := by
  classical
  obtain ⟨hΦ, hΘ, hp⟩ := h
  let A : Set ((Fin k → I) × slice G n) :=
    {p | p.1 ∈ Cube.boundary (Fin k) ∨ p.2.1 ∈ stage G n}
  let a₀ : A → X := fun z =>
    if hz : z.1.1 ∈ Cube.boundary (Fin k) then (a ⟨z.1.1, hz⟩).1 z.1.2.1 else Φ (z.1.1, z.1.2.1)
  let h₀ : A × I → Y := fun z =>
    if z.1.1.1 ∈ Cube.boundary (Fin k) then (b z.1.1.1).1 z.1.1.2.1
    else Θ ((z.1.1.1, z.1.1.2.1), z.2)
  have hcov : ∀ z : A, z.1.1 ∉ Cube.boundary (Fin k) → z.1.2.1 ∈ stage G n := fun z hz =>
    z.2.resolve_left hz
  have hP : IsClosed {z : A | z.1.1 ∈ Cube.boundary (Fin k)} :=
    (DeltaGeneratedQuillen.isClosed_boundary k).preimage
        (continuous_fst.comp continuous_subtype_val)
  have hS : IsClosed {z : A | z.1.2.1 ∈ stage G n} :=
    (isClosed_stage n).preimage
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hval : Continuous fun z : A => (z.1.1, z.1.2.1) :=
    (continuous_fst.comp continuous_subtype_val).prodMk
      (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
  have hvalI : Continuous fun z : A × I => (((z.1.1.1, z.1.1.2.1) : (Fin k → I) × Point G), z.2) :=
    (hval.comp continuous_fst).prodMk continuous_snd
  let aU : C(Cube.boundary (Fin k), C(Point G, X)) :=
    ⟨fun y => (a y).1, continuous_subtype_val.comp a.continuous⟩
  let bU : C(Fin k → I, C(Point G, Y)) :=
    ⟨fun y => (b y).1, continuous_subtype_val.comp b.continuous⟩
  have ha₀ : Continuous a₀ := by
    rw [← continuousOn_univ, show (univ : Set A) =
        {z | z.1.1 ∈ Cube.boundary (Fin k)} ∪ {z | z.1.2.1 ∈ stage G n} from
      (eq_univ_of_forall fun z => z.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hP hS
    · rw [continuousOn_iff_continuous_domRestrict]
      have h1 : Continuous fun z : {z : A | z.1.1 ∈ Cube.boundary (Fin k)} =>
          ((⟨z.1.1.1, z.2⟩ : Cube.boundary (Fin k)), z.1.1.2.1) :=
        ((continuous_fst.comp (hval.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp (hval.comp continuous_subtype_val))
      exact ((continuousOn_eval_stage aU (n + 1)).comp_continuous h1
        fun z => ⟨trivial, z.1.1.2.2.1⟩).congr fun z => by
          have hz : z.1.1.1 ∈ Cube.boundary (Fin k) := z.2
          simp [a₀, aU, hz, Set.domRestrict]
    · refine (hΦ.comp hval.continuousOn fun z hz => ⟨trivial, hz⟩).congr fun z hz => ?_
      change dite _ _ _ = _
      split
      · next hy => exact ((hp _ hz _).2.2.1 hy).symm
      · rfl
  have hh₀ : Continuous h₀ := by
    rw [← continuousOn_univ, show (univ : Set (A × I)) =
        {z | z.1.1.1 ∈ Cube.boundary (Fin k)} ∪ {z | z.1.1.2.1 ∈ stage G n} from
      (eq_univ_of_forall fun z => z.1.2).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (hP.preimage continuous_fst)
      (hS.preimage continuous_fst)
    · exact ((continuousOn_eval_stage bU (n + 1)).comp (hval.comp continuous_fst).continuousOn
        fun z _ => ⟨trivial, z.1.1.2.2.1⟩).congr fun z hz => if_pos hz
    · refine (hΘ.comp hvalI.continuousOn fun z hz => ⟨⟨trivial, hz⟩, trivial⟩).congr
        fun z hz => ?_
      change ite _ _ _ = _
      split
      · next hy => exact ((hp _ hz _).2.2.2.1 _ hy).symm
      · rfl
  obtain ⟨c, Γ, hc, hΓ0, hΓ1, hΓ⟩ := hpair ⟨a₀, ha₀⟩
    ⟨fun p => (b p.1).1 p.2.1, (continuousOn_eval_stage bU (n + 1)).comp_continuous
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
      fun p => ⟨trivial, p.2.2.1⟩⟩ ⟨h₀, hh₀⟩
    (fun z => by
      change ite _ _ _ = f (dite _ _ _)
      by_cases hy : z.1.1 ∈ Cube.boundary (Fin k)
      · rw [if_pos hy, dif_pos hy, hab]
      · rw [if_neg hy, dif_neg hy]
        exact (hp _ (hcov z hy) _).2.2.2.2.1)
    (fun z => by
      change ite _ _ _ = _
      split
      · rfl
      · next hy => exact (hp _ (hcov z hy) _).2.2.2.2.2)
  have hcS : ∀ (y : Fin k → I) (x : slice G n), x.1 ∈ stage G n → c (y, x) = Φ (y, x.1) := by
    intro y x hx
    refine (hc ⟨(y, x), Or.inr hx⟩).trans ?_
    change dite _ _ _ = _
    split
    · next hy => exact ((hp _ hx _).2.2.1 hy).symm
    · rfl
  have hΓS : ∀ (y : Fin k → I) (x : slice G n) (t : I), x.1 ∈ stage G n →
      Γ ((y, x), t) = Θ ((y, x.1), t) := by
    intro y x t hx
    refine (hΓ ⟨(y, x), Or.inr hx⟩ t).trans ?_
    change ite _ _ _ = _
    split
    · next hy => exact ((hp _ hx _).2.2.2.1 _ hy).symm
    · rfl
  let Φ' : (Fin k → I) × Point G → X := fun z =>
    if z.2 ∈ stage G n then Φ z else if h : z.2 ∈ stage G (n + 1) then
      z.2.coord n • c (z.1, ⟨_, inv_coord_smul_mem_slice h⟩) else Φ z
  let Θ' : ((Fin k → I) × Point G) × I → Y := fun z =>
    if z.1.2 ∈ stage G n then Θ z else if h : z.1.2 ∈ stage G (n + 1) then
      z.1.2.coord n • Γ ((z.1.1, ⟨_, inv_coord_smul_mem_slice h⟩), z.2) else Θ z
  have hΦ'q : ∀ (y : Fin k → I) (g : G) (x : slice G n), Φ' (y, g • x.1) = g • c (y, x) := by
    intro y g x
    simp only [Φ', smul_mem_stage_iff, (show x.1 ∈ stage G (n + 1) from x.2.1), dite_true]
    by_cases hx : x.1 ∈ stage G n
    · rw [if_pos hx, (hp _ hx _).1, hcS y x hx]
    · rw [if_neg hx]
      have e := coord_smul_of_mem_slice x.2 hx g
      exact congrArg₂ (fun (a : G) (s : slice G n) => a • c (y, s)) e
        (Subtype.ext (by simp only [e, inv_smul_smul]))
  have hΘ'q : ∀ (y : Fin k → I) (g : G) (x : slice G n) (t : I),
      Θ' ((y, g • x.1), t) = g • Γ ((y, x), t) := by
    intro y g x t
    simp only [Θ', smul_mem_stage_iff, (show x.1 ∈ stage G (n + 1) from x.2.1), dite_true]
    by_cases hx : x.1 ∈ stage G n
    · rw [if_pos hx, (hp _ hx _).2.1, hΓS y x t hx]
    · rw [if_neg hx]
      have e := coord_smul_of_mem_slice x.2 hx g
      exact congrArg₂ (fun (a : G) (s : slice G n) => a • Γ ((y, s), t)) e
        (Subtype.ext (by simp only [e, inv_smul_smul]))
  refine ⟨Φ', Θ', ⟨?_, ?_, fun x hx y => ?_⟩, fun z hz => if_pos hz.2, fun z hz => if_pos hz.1.2⟩
  · have h1 : ContinuousOn (fun z : ((Fin k → I) × Point G) × PUnit.{1} => Φ' z.1)
        ((univ ×ˢ stage G (n + 1)) ×ˢ univ) := by
      refine continuousOn_stage_succ ?_
      refine ((continuous_fst.comp (continuous_snd.comp continuous_fst)).smul
        (c.continuous.comp ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst))))).congr fun q => ?_
      exact (hΦ'q _ _ _).symm
    exact h1.comp (continuousOn_id.prodMk (continuousOn_const (c := PUnit.unit)))
      fun z hz => ⟨hz, trivial⟩
  · refine continuousOn_stage_succ ?_
    refine ((continuous_fst.comp (continuous_snd.comp continuous_fst)).smul
      (Γ.continuous.comp (((continuous_fst.comp continuous_fst).prodMk
        (continuous_snd.comp (continuous_snd.comp continuous_fst))).prodMk continuous_snd))).congr
      fun q => ?_
    exact (hΘ'q _ _ _ _).symm
  · obtain ⟨g, s, rfl⟩ : ∃ (g : G) (s : slice G n), g • s.1 = x :=
      ⟨x.coord n, ⟨_, inv_coord_smul_mem_slice hx⟩, smul_inv_smul _ _⟩
    refine ⟨fun g' => ?_, fun g' t => ?_, fun hy => ?_, fun t hy => ?_, ?_, ?_⟩
    · rw [← mul_smul, hΦ'q, hΦ'q, mul_smul]
    · rw [← mul_smul, hΘ'q, hΘ'q, mul_smul]
    · rw [hΦ'q, (a ⟨y, hy⟩).2, show c (y, s) = (a ⟨y, hy⟩).1 s.1 from
        (hc ⟨(y, s), Or.inl hy⟩).trans (dif_pos hy)]
    · rw [hΘ'q, (b y).2, show Γ ((y, s), t) = (b y).1 s.1 from
        (hΓ ⟨(y, s), Or.inl hy⟩ t).trans (if_pos hy)]
    · rw [hΘ'q, hΦ'q, hΓ0, hf]
    · rw [hΘ'q, hΓ1, (b y).2]
      rfl

include hf hab in
/-- A cube of equivariant maps into `Y`, lifted on the boundary, lifts up to a homotopy that is
constant on the boundary, after composition with the deformation of the join into its stages. -/
theorem exists_lift_equivariant
    (hpair : ∀ n, LiftsUpToHomotopy f ((Fin k → I) × slice G n)
      {p | p.1 ∈ Cube.boundary (Fin k) ∨ p.2.1 ∈ stage G n}) :
    ∃ (c : C(Fin k → I, EquivariantMaps G X)) (H : C(I × (Fin k → I), EquivariantMaps G Y)),
      (∀ (y : Cube.boundary (Fin k)) (e : Point G), (c y).1 e = (a y).1 (cutoff e)) ∧
      (∀ y e, (H (0, y)).1 e = f ((c y).1 e)) ∧
      (∀ y e, (H (1, y)).1 e = (b y).1 (cutoff e)) ∧
      ∀ (t : I) (y : Cube.boundary (Fin k)) (e : Point G),
        (H (t, y)).1 e = (b y).1 (cutoff e) := by
  classical
  let S : ℕ → Type _ := fun n =>
    {D : ((Fin k → I) × Point G → X) × (((Fin k → I) × Point G) × I → Y) //
      IsStageLift f a b n D.1 D.2}
  have hne : ∀ x : Point G, x ∉ stage G 0 := fun x hx => by
    simpa [finsum_eq_zero_of_forall_eq_zero fun i => hx i (Nat.zero_le i)] using x.sum_weight
  obtain ⟨D₀⟩ : Nonempty (S 0) := by
    rcases isEmpty_or_nonempty X with hX | hX
    · have : IsEmpty {p : (Fin k → I) × slice G 0 |
          p.1 ∈ Cube.boundary (Fin k) ∨ p.2.1 ∈ stage G 0} :=
        ⟨fun z => hne _ (z.2.elim (fun hy => isEmptyElim ((a ⟨_, hy⟩).1 z.1.2.1)) id)⟩
      obtain ⟨c, -⟩ := hpair 0 ⟨isEmptyElim, continuous_iff_continuousAt.2 isEmptyElim⟩
        ⟨fun p => (b p.1).1 p.2.1,
          (continuousOn_eval_stage (⟨fun y => (b y).1, continuous_subtype_val.comp b.continuous⟩ :
            C(Fin k → I, C(Point G, Y))) 1).comp_continuous
            (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
            fun p => ⟨trivial, p.2.2.1⟩⟩
        ⟨fun z => isEmptyElim z.1, continuous_iff_continuousAt.2 fun z => isEmptyElim z.1⟩
        isEmptyElim isEmptyElim
      exact isEmptyElim (c.1 (fun _ => 0, ⟨vertex 1, fun i hi => by
        simp [vertex, Pi.single_eq_of_ne (show i ≠ 0 by omega)], by simp [vertex]⟩))
    · exact ⟨⟨(fun _ => Classical.arbitrary X, fun z => (b z.1.1).1 z.1.2),
        fun z hz => absurd hz.2 (hne _), fun z hz => absurd hz.1.2 (hne _),
        fun x hx => absurd hx (hne x)⟩⟩
  have step := fun n (D : S n) => exists_extension_stage hf a b hab (hpair n) D.2
  choose Φn Θn hlift hΦn hΘn using step
  let D : ∀ n, S n := fun n => Nat.rec D₀ (fun n D => ⟨(Φn n D, Θn n D), hlift n D⟩) n
  have hmono : ∀ m n, m ≤ n → EqOn (D n).1.1 (D m).1.1 (univ ×ˢ stage G m) ∧
      EqOn (D n).1.2 (D m).1.2 ((univ ×ˢ stage G m) ×ˢ univ) := by
    intro m n hmn
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
    | succ n hmn ih =>
      exact ⟨fun z hz => (hΦn n (D n) ⟨trivial, stage_mono hmn hz.2⟩).trans (ih.1 hz),
        fun z hz => (hΘn n (D n) ⟨⟨trivial, stage_mono hmn hz.1.2⟩, trivial⟩).trans (ih.2 hz)⟩
  let N : Point G → ℕ := fun x => (exists_bound x).choose
  have hN : ∀ x, x ∈ stage G (N x) := fun x => (exists_bound x).choose_spec
  let Φ : (Fin k → I) × Point G → X := fun z => (D (N z.2)).1.1 z
  let Θ : ((Fin k → I) × Point G) × I → Y := fun z => (D (N z.1.2)).1.2 z
  have hΦeq : ∀ m (z : (Fin k → I) × Point G), z.2 ∈ stage G m → Φ z = (D m).1.1 z := fun m z hz =>
    ((hmono _ _ (le_max_left (N z.2) m)).1 ⟨trivial, hN z.2⟩).symm.trans
      ((hmono _ _ (le_max_right (N z.2) m)).1 ⟨trivial, hz⟩)
  have hΘeq : ∀ m (z : ((Fin k → I) × Point G) × I), z.1.2 ∈ stage G m → Θ z = (D m).1.2 z :=
    fun m z hz => ((hmono _ _ (le_max_left (N z.1.2) m)).2 ⟨⟨trivial, hN _⟩, trivial⟩).symm.trans
      ((hmono _ _ (le_max_right (N z.1.2) m)).2 ⟨⟨trivial, hz⟩, trivial⟩)
  have hΦsmul : ∀ y (g : G) x, Φ (y, g • x) = g • Φ (y, x) := fun y g x => by
    rw [hΦeq (N x) _ ((smul_mem_stage_iff g).2 (hN x))]
    exact ((D (N x)).2.2.2 x (hN x) y).1 g
  have hΘsmul : ∀ y (g : G) x t, Θ ((y, g • x), t) = g • Θ ((y, x), t) := fun y g x t => by
    rw [hΘeq (N x) _ ((smul_mem_stage_iff g).2 (hN x))]
    exact ((D (N x)).2.2.2 x (hN x) y).2.1 g t
  have hΦc : Continuous fun z : (Fin k → I) × Point G => Φ (z.1, cutoff z.2) :=
    continuous_comp_cutoff fun m => (D m).2.1.congr fun z hz => hΦeq m z hz.2
  have hΘc : Continuous fun z : (I × (Fin k → I)) × Point G =>
      Θ ((z.1.2, cutoff z.2), z.1.1) :=
    continuous_comp_cutoff (F := fun z : (I × (Fin k → I)) × Point G => Θ ((z.1.2, z.2), z.1.1))
      fun m => ((D m).2.2.1.comp
        (((continuous_snd.comp continuous_fst).prodMk continuous_snd).prodMk
          (continuous_fst.comp continuous_fst)).continuousOn
        fun z hz => ⟨⟨trivial, hz.2⟩, trivial⟩).congr fun z hz => hΘeq m _ hz.2
  refine ⟨⟨fun y => ⟨(ContinuousMap.curry ⟨_, hΦc⟩) y, fun g e => ?_⟩,
      (ContinuousMap.curry ⟨_, hΦc⟩).continuous.subtype_mk _⟩,
    ⟨fun q => ⟨(ContinuousMap.curry ⟨_, hΘc⟩) q, fun g e => ?_⟩,
      (ContinuousMap.curry ⟨_, hΘc⟩).continuous.subtype_mk _⟩, ?_, ?_, ?_, ?_⟩
  · change Φ (y, cutoff (g • e)) = g • Φ (y, cutoff e)
    rw [cutoff_smul, hΦsmul]
  · change Θ ((q.2, cutoff (g • e)), q.1) = g • Θ ((q.2, cutoff e), q.1)
    rw [cutoff_smul, hΘsmul]
  · exact fun y e => ((D _).2.2.2 _ (hN (cutoff e)) y.1).2.2.1 y.2
  · exact fun y e => ((D _).2.2.2 _ (hN (cutoff e)) y).2.2.2.2.1
  · exact fun y e => ((D _).2.2.2 _ (hN (cutoff e)) y).2.2.2.2.2
  · exact fun t y e => ((D _).2.2.2 _ (hN (cutoff e)) y.1).2.2.2.1 t y.2

end FoundationalLemmas.FixedPoints
