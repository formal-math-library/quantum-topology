import Canon.Lemmas.HigherFusion.Ribbon.EndsClass
import Canon.Lemmas.Tangle.GraphBraid.Basic

/-!
# Configurations on the middle line and graphs of moving points

A configuration of standardly framed points of the middle line is straightened by standing still,
and for such straightenings the collars of a family add nothing: the class of a member is the
class of the member itself in the box.  For the graphs of moving points that are standard at the
faces this class does not change when the points move with the parameter, and a braid of graphs
with the same strands and framings is a member of it.

## Main definitions

* `HigherFusion.Ribbon.PointConfig.IsLine`: configurations on the line with the standard framing,
  with their straightenings.
* `HigherFusion.Ribbon.EndMoves.IsStandard`, `HigherFusion.Ribbon.EndMoves.HasClass`.
* `HigherFusion.Ribbon.linePairs`, `HigherFusion.Ribbon.lineWord`: signed points of a line in
  increasing order, and their word.

## Main results

* `HigherFusion.Ribbon.IsEndsClass.of_line`: the class between configurations on the line.
* `HigherFusion.Ribbon.EndMoves.HasClass.of_family`,
  `HigherFusion.Ribbon.EndMoves.HasClass.isClassOf_graphBraid`.
-/

open Set Filter Topology Function
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace HigherFusion.Ribbon

open TangleB

variable {m n : ℕ} {M : Set (EuclideanThree × ℝ)} {v ν : EuclideanThree × ℝ → EuclideanThree}

namespace IsCollared

variable {Γ₀ : EndMoves m} {Γ₁ : EndMoves n} (hC : IsCollared M v ν Γ₀ Γ₁)
include hC

/-- Near the bottom face the collared family is the graphs of the bottom points. -/
theorem mem_bottom {y : EuclideanThree × ℝ} (h : height y.1 ∈ Icc (0 : ℝ) (1 / 6)) :
    y ∈ collared M Γ₀ Γ₁ ↔ ∃ i, y = Γ₀.lift i (height y.1, y.2) := by
  refine ⟨fun hm => ?_, fun hi => .inr (.inl ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hi⟩)⟩
  rcases hC.local_part hm with ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩ | ⟨-, hh, -⟩
  exacts [hi, absurd hh.1 (by linarith [h.2]), absurd hh.1 (by linarith [h.2])]

/-- Near the top face it is the graphs of the top points. -/
theorem mem_top {y : EuclideanThree × ℝ} (h : height y.1 ∈ Icc (5 / 6 : ℝ) 1) :
    y ∈ collared M Γ₀ Γ₁ ↔ ∃ i, y = Γ₁.lift i (height y.1, y.2) := by
  refine ⟨fun hm => ?_, fun hi => .inr (.inr ⟨⟨by linarith [h.1], by linarith [h.2]⟩, hi⟩)⟩
  rcases hC.local_part hm with ⟨-, hh, -⟩ | ⟨⟨-, hi⟩, -, -⟩ | ⟨-, hh, -⟩
  exacts [absurd hh.2 (by linarith [h.1]), hi, absurd hh.2 (by linarith [h.1])]

/-- Between them it is the family. -/
theorem mem_middle {y : EuclideanThree × ℝ} (h : height y.1 ∈ Ioo (1 / 6 : ℝ) (5 / 6)) :
    y ∈ collared M Γ₀ Γ₁ ↔ y ∈ M := by
  refine ⟨fun hm => ?_, fun hm => .inl ⟨hm, by linarith [h.1], by linarith [h.2]⟩⟩
  rcases hm with hm | hm | hm
  · exact hm.1
  · exact (hC.agree₀.symm.subset ⟨⟨by linarith [h.1], hm.1.2⟩, hm.2⟩).1
  · exact (hC.agree₁.symm.subset ⟨⟨hm.1.1, by linarith [h.2]⟩, hm.2⟩).1

end IsCollared

section Fields

variable (Γ₀ : EndMoves m) (Γ₁ : EndMoves n) (w : EuclideanThree × ℝ → EuclideanThree)
  (f₀ : Fin m → ℝ × ℝ → EuclideanThree) (f₁ : Fin n → ℝ × ℝ → EuclideanThree)
  {y : EuclideanThree × ℝ}

/-- Near the bottom face the fields are those of the bottom points. -/
theorem collaredField_bottom {i : Fin m} (h : height y.1 ≤ 1 / 6)
    (hi : y = Γ₀.lift i (height y.1, y.2)) :
    collaredField Γ₀ Γ₁ w f₀ f₁ y = f₀ i (height y.1, y.2) := by
  rw [collaredField, if_pos h]
  conv_lhs => rw [hi]
  exact Γ₀.field_lift f₀ i _

/-- Near the top face they are those of the top points. -/
theorem collaredField_top {i : Fin n} (h : 5 / 6 ≤ height y.1)
    (hi : y = Γ₁.lift i (height y.1, y.2)) :
    collaredField Γ₀ Γ₁ w f₀ f₁ y = f₁ i (height y.1, y.2) := by
  rw [collaredField, if_neg (by linarith), if_pos h]
  conv_lhs => rw [hi]
  exact Γ₁.field_lift f₁ i _

/-- Between them they are those of the family. -/
theorem collaredField_middle (h : height y.1 ∈ Ioo (1 / 6 : ℝ) (5 / 6)) :
    collaredField Γ₀ Γ₁ w f₀ f₁ y = w y := by
  rw [collaredField, if_neg h.1.not_ge, if_neg h.2.not_ge]

end Fields

/-! ### Configurations on the line -/

/-- The configuration stands on the middle line with the standard framing. -/
def PointConfig.IsLine (P : PointConfig m) : Prop :=
  ∀ i, (P.point i).2 = 0 ∧ P.frame i = (0, -1)

/-- A configuration on the line is straightened by standing still. -/
def PointConfig.IsLine.straightening {P : PointConfig m} (hP : P.IsLine) : Straightening P where
  moves :=
    { point := fun i _ => P.point i
      frame := fun i _ => P.frame i
      speed := fun i _ => P.speed i
      point_contDiff := fun _ => contDiff_const
      frame_continuous := fun _ => continuous_const
      speed_continuous := fun _ => continuous_const
      frame_ne := fun i _ => P.frame_ne i
      speed_ne := fun i _ => P.speed_ne i
      point_injective := fun _ => P.point_injective
      point_mem := fun i _ => P.point_mem i }
  base i := (P.point i).1
  speed_eq _ _ := rfl
  still _ _ _ _ := ⟨rfl, rfl⟩
  fixed _ _ _ _ := ⟨rfl, rfl⟩
  standard i _ _ _ := ⟨Prod.ext rfl (hP i).1, (hP i).2⟩

/-- Points of a line with signs, downwards as `true`, in increasing order. -/
def linePairs (x s : Fin m → ℝ) : List (ℝ × Bool) :=
  ((Finset.univ : Finset (Fin m)).image fun i => toLex (x i, decide (s i < 0))).sort.map ofLex

/-- The word of signed points of a line. -/
def lineWord (x s : Fin m → ℝ) : List Bool :=
  (linePairs x s).map Prod.snd

/-- The members of the list are the points. -/
theorem mem_linePairs {x s : Fin m → ℝ} {p : ℝ × Bool} :
    p ∈ linePairs x s ↔ ∃ i, p = (x i, decide (s i < 0)) := by
  simp [linePairs, eq_comm]

/-- Distinct points increase along the list. -/
theorem pairwise_linePairs {x s : Fin m → ℝ} (hx : Injective x) :
    (linePairs x s).Pairwise fun p q => p.1 < q.1 := by
  rw [linePairs, List.pairwise_map]
  refine (Finset.sortedLT_sort _).pairwise.imp_of_mem fun {p q} hp hq h => ?_
  simp only [Finset.mem_sort, Finset.mem_image, Finset.mem_univ, true_and] at hp hq
  obtain ⟨i, rfl⟩ := hp
  obtain ⟨j, rfl⟩ := hq
  rcases Prod.Lex.lt_iff.1 h with h | ⟨h1, h2⟩
  · exact h
  · obtain rfl := hx h1
    exact absurd h2 (lt_irrefl _)

/-- Strictly increasing changes of the coordinate keep the word. -/
theorem lineWord_comp {x s : Fin m → ℝ} {g : ℝ → ℝ} (hg : StrictMono g) :
    lineWord (g ∘ x) s = lineWord x s := by
  classical
  set A := (Finset.univ : Finset (Fin m)).image fun i => toLex (x i, decide (s i < 0))
  let φ : Lex (ℝ × Bool) → Lex (ℝ × Bool) := fun p => toLex (g (ofLex p).1, (ofLex p).2)
  have key : ((Finset.univ : Finset (Fin m)).image fun i =>
      toLex ((g ∘ x) i, decide (s i < 0))).sort = A.sort.map φ := by
    refine (Finset.sortedLT_sort _).pairwise.eq_of_mem_iff
      (A.sortedLT_sort.pairwise.map φ fun p q h => ?_) fun p => by simp [A, φ]
    rcases Prod.Lex.lt_iff.1 h with h | ⟨h1, h2⟩
    · exact Prod.Lex.lt_iff.2 (.inl (hg h))
    · exact Prod.Lex.lt_iff.2 (.inr ⟨congrArg g h1, h2⟩)
  rw [lineWord, lineWord, linePairs, linePairs, key]
  simp [φ, A, List.map_map, comp_def]

/-- The word of a standing straightening. -/
theorem PointConfig.IsLine.word_straightening {P : PointConfig m} (hP : P.IsLine) :
    hP.straightening.word = lineWord (fun i => (P.point i).1) P.speed := by
  rw [lineWord, linePairs, List.map_map]
  rfl

/-- Its collars stand still. -/
theorem PointConfig.IsLine.comap_lift {P : PointConfig m} (hP : P.IsLine) {τ : ℝ × ℝ → ℝ}
    (hτ : ContDiff ℝ ∞ τ) (i : Fin m) (q : ℝ × ℝ) :
    (hP.straightening.moves.comap τ hτ).lift i q = (P.above i q.1, q.2) ∧
      (hP.straightening.moves.comap τ hτ).velocity i q = P.speed i • toBox.symm (0, 0, 1) ∧
      (hP.straightening.moves.comap τ hτ).normalVector i q =
        toBox.symm ((P.frame i).1, (P.frame i).2, 0) := by
  have hc : (hP.straightening.moves.comap τ hτ).point i = fun _ => P.point i := rfl
  exact ⟨by simp [EndMoves.lift, hc, PointConfig.above],
    by simp [EndMoves.velocity, EndMoves.comap, PointConfig.IsLine.straightening], rfl⟩

variable {P₀ : PointConfig m} {P₁ : PointConfig n}

/-- **Between configurations on the line the collars add nothing.** -/
theorem IsEndsClass.of_line (h₀ : P₀.IsLine) (h₁ : P₁.IsLine) {u : ℝ}
    {f : FramedHom h₀.straightening.word h₁.straightening.word}
    (hf : IsEndsClass M v ν h₀.straightening h₁.straightening u f) :
    IsCurveClass (slice M u) 1 1 (fun x => v (x, u)) (fun x => ν (x, u)) f := by
  set Γ₀ := h₀.straightening.bottom
  set Γ₁ := h₁.straightening.top
  have hC : IsCollared M v ν Γ₀ Γ₁ :=
    hf.1.isCollared _ isBottomFn_standard _ isTopFn_standard _ _
  have key : ∀ x, height x ∈ Icc (0 : ℝ) 1 → ((x, u) ∈ collared M Γ₀ Γ₁ ↔ (x, u) ∈ M) ∧
      ((x, u) ∈ collared M Γ₀ Γ₁ →
        v (x, u) = collaredField Γ₀ Γ₁ v Γ₀.velocity Γ₁.velocity (x, u) ∧
        ν (x, u) = collaredField Γ₀ Γ₁ ν Γ₀.normalVector Γ₁.normalVector (x, u)) := by
    intro x hx
    rcases le_or_gt (height x) (1 / 6) with h | h
    · have hh : height (x, u).1 ∈ Ioo (-1 : ℝ) (1 / 4) :=
        ⟨by simp only; linarith [hx.1], by simp only; linarith⟩
      have hl : ∀ i, Γ₀.lift i (height x, u) = (P₀.above i (height x), u) ∧
          Γ₀.velocity i (height x, u) = P₀.speed i • toBox.symm (0, 0, 1) ∧
          Γ₀.normalVector i (height x, u) = toBox.symm ((P₀.frame i).1, (P₀.frame i).2, 0) :=
        fun i => h₀.comap_lift _ i _
      refine ⟨(hC.mem_bottom ⟨hx.1, h⟩).trans ⟨fun ⟨i, hi⟩ => (hf.1.along₀.1 _ hh).2
        ⟨i, congrArg Prod.fst (hi.trans (hl i).1)⟩, fun hm => ((hf.1.along₀.1 _ hh).1 hm).imp
        fun i hi =>
          (Prod.ext hi rfl : (x, u) = (P₀.above i (height x), u)).trans (hl i).1.symm⟩,
        fun hm => ?_⟩
      obtain ⟨i, hi⟩ := (hC.mem_bottom ⟨hx.1, h⟩).1 hm
      have he : x = P₀.above i (height x) := congrArg Prod.fst (hi.trans (hl i).1)
      obtain ⟨e1, e2⟩ := hf.1.along₀.2 (x, u) ((hf.1.along₀.1 _ hh).2 ⟨i, he⟩) hh i he
      rw [collaredField_bottom Γ₀ Γ₁ v _ _ h hi, collaredField_bottom Γ₀ Γ₁ ν _ _ h hi, e1, e2]
      exact ⟨(hl i).2.1.symm, (hl i).2.2.symm⟩
    rcases le_or_gt (5 / 6) (height x) with h' | h'
    · have hh : height (x, u).1 ∈ Ioo (3 / 4 : ℝ) 2 :=
        ⟨by simp only; linarith, by simp only; linarith [hx.2]⟩
      have hl : ∀ i, Γ₁.lift i (height x, u) = (P₁.above i (height x), u) ∧
          Γ₁.velocity i (height x, u) = P₁.speed i • toBox.symm (0, 0, 1) ∧
          Γ₁.normalVector i (height x, u) = toBox.symm ((P₁.frame i).1, (P₁.frame i).2, 0) :=
        fun i => h₁.comap_lift _ i _
      refine ⟨(hC.mem_top ⟨h', hx.2⟩).trans ⟨fun ⟨i, hi⟩ => (hf.1.along₁.1 _ hh).2
        ⟨i, congrArg Prod.fst (hi.trans (hl i).1)⟩, fun hm => ((hf.1.along₁.1 _ hh).1 hm).imp
        fun i hi =>
          (Prod.ext hi rfl : (x, u) = (P₁.above i (height x), u)).trans (hl i).1.symm⟩,
        fun hm => ?_⟩
      obtain ⟨i, hi⟩ := (hC.mem_top ⟨h', hx.2⟩).1 hm
      have he : x = P₁.above i (height x) := congrArg Prod.fst (hi.trans (hl i).1)
      obtain ⟨e1, e2⟩ := hf.1.along₁.2 (x, u) ((hf.1.along₁.1 _ hh).2 ⟨i, he⟩) hh i he
      rw [collaredField_top Γ₀ Γ₁ v _ _ h' hi, collaredField_top Γ₀ Γ₁ ν _ _ h' hi, e1, e2]
      exact ⟨(hl i).2.1.symm, (hl i).2.2.symm⟩
    · exact ⟨hC.mem_middle ⟨h, h'⟩, fun _ => ⟨(collaredField_middle Γ₀ Γ₁ v _ _ ⟨h, h'⟩).symm,
        (collaredField_middle Γ₀ Γ₁ ν _ _ ⟨h, h'⟩).symm⟩⟩
  exact hf.2.congr (Set.ext fun x => and_congr_left fun hx => (key x hx).1)
    (fun x hx hh => ((key x hh).2 hx).1.symm) fun x hx hh => ((key x hh).2 hx).2.symm

/-! ### Graphs of moving points -/

namespace EndMoves

variable (Γ : EndMoves n)

/-- At both faces the points are on the middle line with the standard framing. -/
def IsStandard : Prop :=
  ∀ i u, ((Γ.point i (0, u)).2 = 0 ∧ Γ.frame i (0, u) = (0, -1)) ∧
    (Γ.point i (1, u)).2 = 0 ∧ Γ.frame i (1, u) = (0, -1)

/-- The class of the member over `u` of the graphs in the box. -/
def HasClass (u : ℝ) {a b : List Bool} (f : FramedHom a b) : Prop :=
  IsCurveClass (slice (Γ.graphSet (Ioo (-1) 2)) u) 1 1 (fun x => Γ.field Γ.velocity (x, u))
    (fun x => Γ.field Γ.normalVector (x, u)) f

variable {Γ}

/-- Standard graphs are a family with standard faces. -/
theorem IsStandard.isBoxFamily (hΓ : Γ.IsStandard) :
    IsBoxFamily (Γ.graphSet (Ioo (-1) 2)) 1 1 (-1) 2 ∧
      IsFibreField (Γ.graphSet (Ioo (-1) 2)) (Γ.field Γ.velocity) ∧
      IsFramingField (Γ.graphSet (Ioo (-1) 2)) 1 (Γ.field Γ.velocity)
        (Γ.field Γ.normalVector) := by
  have hr := Γ.isRawFamily
  have hface : ∀ y ∈ Γ.graphSet (Ioo (-1) 2), height y.1 = 0 ∨ height y.1 = 1 →
      (toBox y.1).2.1 = 0 ∧ Γ.field Γ.normalVector y = endVector := by
    rintro y ⟨-, i, hi⟩ hy
    have hp : (Γ.point i (height y.1, y.2)).2 = 0 ∧ Γ.frame i (height y.1, y.2) = (0, -1) := by
      rcases hy with e | e <;> rw [e]
      exacts [(hΓ i y.2).1, (hΓ i y.2).2]
    constructor
    · conv_lhs => rw [hi]
      simpa [EndMoves.lift] using hp.1
    · conv_lhs => rw [hi, Γ.field_lift, EndMoves.normalVector, hp.2]
      exact toBox.injective (by simp [toBox_endVector])
  exact ⟨{ toIsCurveFamily := hr.family
           width_pos := one_pos
           inside := fun y hy _ => hr.inside y hy
           on_line := fun y hy h => (hface y hy h).1 },
    hr.tangent, ⟨hr.continuous, fun y hy _ => hr.normal y hy, fun y hy h => (hface y hy h).2⟩⟩

/-- **The class is constant when the points move with the parameter.** -/
theorem HasClass.of_family {a b : List Bool} {f : FramedHom a b} (hf : Γ.HasClass 0 f)
    (hΓ : Γ.IsStandard) : Γ.HasClass 1 f :=
  IsCurveClass.of_family hΓ.isBoxFamily.1 hΓ.isBoxFamily.2.1 hΓ.isBoxFamily.2.2 hf

/-- The derivative of a moving point along the heights. -/
theorem hasDerivAt_point (Γ : EndMoves n) (i : Fin n) (z u : ℝ) :
    HasDerivAt (fun t => Γ.point i (t, u)) (fderiv ℝ (Γ.point i) (z, u) (1, 0)) z :=
  (((Γ.point_contDiff i).differentiable (by simp) (z, u)).hasFDerivAt).comp_hasDerivAt z
    ((hasDerivAt_id z).prodMk (hasDerivAt_const z u))

/-- Members with the same points, framings and speeds have the same class. -/
theorem HasClass.congr {a b : List Bool} {f : FramedHom a b} {u u' : ℝ} {Γ' : EndMoves n}
    (hf : Γ.HasClass u f) (hp : ∀ i z, Γ'.point i (z, u') = Γ.point i (z, u))
    (hq : ∀ i z, Γ'.frame i (z, u') = Γ.frame i (z, u))
    (hs : ∀ i, Γ'.speed i u' = Γ.speed i u) : Γ'.HasClass u' f := by
  have hl : ∀ (x : EuclideanThree) i z, (x, u) = Γ.lift i (z, u) ↔ (x, u') = Γ'.lift i (z, u') :=
    fun x i z => by simp [EndMoves.lift, hp i z]
  have hd : ∀ i z, Γ'.velocity i (z, u') = Γ.velocity i (z, u) := fun i z => by
    have := ((Γ'.hasDerivAt_point i z u').congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hp i t).symm)).unique (Γ.hasDerivAt_point i z u)
    simp [EndMoves.velocity, this, hs i]
  have key : ∀ x, (x, u) ∈ Γ.graphSet (Ioo (-1) 2) → ∃ i, (x, u) = Γ.lift i (height x, u) ∧
      (x, u') = Γ'.lift i (height x, u') := fun x ⟨_, i, hi⟩ => ⟨i, hi, (hl x i _).1 hi⟩
  refine IsCurveClass.congr hf (Set.ext fun x => and_congr_left fun _ => and_congr_right fun _ =>
    exists_congr fun i => hl x i _) (fun x hx _ => ?_) fun x hx _ => ?_
  all_goals
    obtain ⟨i, hi, hi'⟩ := key x hx
    conv_lhs => rw [hi, Γ.field_lift]
    conv_rhs => rw [hi', Γ'.field_lift]
  · exact (hd i _).symm
  · simp [EndMoves.normalVector, hq i]

/-- **A braid of graphs in the class.**  A braid of graphs with the strands of a member, listed in
any order, and with their framings up to positive factors is a member of the class. -/
theorem HasClass.isClassOf_graphBraid {a b : List Bool} {f : FramedHom a b} {u : ℝ} {N : ℕ}
    {P : Fin N → ℝ → ℝ × ℝ} {θ : Fin N → ℝ → ℝ} (hf : Γ.HasClass u f) (hΓ : Γ.IsStandard)
    (h : IsGraphBraid 1 1 P) (hθ : IsGraphFraming 1 θ) (d : Fin N → Bool) (e : Fin N → Fin n)
    (he : Surjective e) (hp : ∀ k z, Γ.point (e k) (z, u) = P k z)
    (hq : ∀ k, ∀ z ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
      Γ.frame (e k) (z, u) = c • (Real.sin (θ k z), -Real.cos (θ k z)))
    (hd : ∀ k, d k = decide (Γ.speed (e k) u < 0)) :
    f.IsClassOf (FramedTangleB.graphBraid h hθ d) := by
  set T := FramedTangleB.graphBraid h hθ d
  have hF := hΓ.isBoxFamily
  -- a point of the braid is the lift of its strand
  have hlift : ∀ k z, toBox.symm ((P k z).1, (P k z).2, z) = (Γ.lift (e k) (z, u)).1 :=
    fun k z => by
    simp [EndMoves.lift, hp]
  have hval : ∀ (F : Fin n → ℝ × ℝ → EuclideanThree) k z,
      Γ.field F (toBox.symm ((P k z).1, (P k z).2, z), u) = F (e k) (z, u) := fun F k z => by
    rw [hlift k z, show ((Γ.lift (e k) (z, u)).1, u) = Γ.lift (e k) (z, u) from rfl]
    exact Γ.field_lift F _ _
  have hvel : ∀ k z, toBox (Γ.velocity (e k) (z, u)) =
      Γ.speed (e k) u • ((deriv (P k) z).1, (deriv (P k) z).2, (1 : ℝ)) := fun k z => by
    have := ((Γ.hasDerivAt_point (e k) z u).congr_of_eventuallyEq
      (Eventually.of_forall fun t => (hp k t).symm)).deriv
    simp [EndMoves.velocity, ← this]
  have hpres : IsPresentation T (slice (Γ.graphSet (Ioo (-1) 2)) u) 1 1
      (fun x => Γ.field Γ.velocity (x, u)) (fun x => Γ.field Γ.normalVector (x, u)) := by
    refine ⟨rfl, rfl, ?_, fun k t ht => ?_, fun j => j.elim0, fun k t ht w hw r hr => ?_,
      fun j => j.elim0⟩
    · ext p
      rw [show p ∈ T.carrier ↔ _ from h.mem_carrier_tangle d]
      constructor
      · rintro ⟨k, z, hz, rfl⟩
        refine ⟨toBox.symm ((P k z).1, (P k z).2, z), ⟨⟨?_, e k, ?_⟩, ?_⟩,
          toBox.apply_symm_apply _⟩
        · simp only [← toBox_snd_snd, toBox.apply_symm_apply]
          exact ⟨by linarith [hz.1], by linarith [hz.2]⟩
        · simp only [← toBox_snd_snd, toBox.apply_symm_apply]
          exact Prod.ext (hlift k z) rfl
        · simpa [← toBox_snd_snd] using hz
      · rintro ⟨x, ⟨⟨-, i, hi⟩, hx⟩, rfl⟩
        obtain ⟨k, rfl⟩ := he i
        refine ⟨k, height x, hx, ?_⟩
        rw [show x = (Γ.lift (e k) (height x, u)).1 from congrArg Prod.fst hi]
        simp [EndMoves.lift, hp, ← toBox_snd_snd]
    · obtain ⟨z, hz⟩ : ∃ z, z = (1 : ℝ) * (if d k then 1 - t else t) := ⟨_, rfl⟩
      show 0 < ⟪toBox.symm (deriv (h.arc (d k) k) t),
        Γ.field Γ.velocity (toBox.symm (h.arc (d k) k t), u)⟫
      rw [h.deriv_arc, h.arc_apply, ← hz, hval]
      set D := toBox.symm ((deriv (P k) z).1, (deriv (P k) z).2, (1 : ℝ)) with hD
      rw [show Γ.velocity (e k) (z, u) = Γ.speed (e k) u • D from
        toBox.injective (by rw [hvel, map_smul, hD, toBox.apply_symm_apply]), map_smul,
        real_inner_smul_left, real_inner_smul_right, ← mul_assoc]
      have h0 : D ≠ 0 := fun e => by
        have := congrArg height e
        simp [hD, ← toBox_snd_snd] at this
      refine mul_pos ?_ (real_inner_self_pos.2 h0)
      rw [hd]
      rcases (Γ.speed_ne (e k) u).lt_or_gt with hs | hs
      · simp [hs]
      · simp [hs, hs.le.not_gt]
    · obtain ⟨z, hz⟩ : ∃ z, z = (1 : ℝ) * (if d k then 1 - t else t) := ⟨_, rfl⟩
      have hz' : z ∈ Icc (0 : ℝ) 1 := hz ▸ h.height_mem (d k) ht
      change w ∈ segment ℝ (toBox (Γ.field Γ.normalVector (toBox.symm (h.arc (d k) k t), u)))
        (T.arcFrame k t) at hw
      rw [h.arc_apply, ← hz, hval, FramedTangleB.graphBraid_arcFrame, ← hz] at hw
      obtain ⟨c, hc, hc'⟩ := hq k z hz'
      have hn : toBox (Γ.normalVector (e k) (z, u)) =
          c • (Real.sin (θ k z), -Real.cos (θ k z), (0 : ℝ)) := by
        simp [EndMoves.normalVector, hc']
      rw [hn] at hw
      obtain ⟨α, β, hα, hβ, hαβ, rfl⟩ := hw
      change _ = r • deriv (h.arc (d k) k) t at hr
      rw [h.deriv_arc, ← hz, smul_smul, smul_smul, ← add_smul] at hr
      have h3 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) hr
      simp only [Prod.smul_snd, smul_eq_mul, mul_zero, mul_one] at h3
      rw [← h3, zero_smul, smul_eq_zero] at hr
      rcases hr with hr | hr
      · rcases hα.lt_or_eq with hα' | hα'
        · nlinarith [mul_pos hα' hc]
        · rw [← hα', zero_mul, zero_add] at hr
          linarith [hαβ]
      · have h1 := congrArg Prod.fst hr
        have h2 := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) hr
        simp only [Prod.fst_zero, Prod.snd_zero, neg_eq_zero] at h1 h2
        have := Real.sin_sq_add_cos_sq (θ k z)
        rw [h1, h2] at this
        norm_num at this
  exact hpres.isClassOf (hF.1.isFramedCurve hF.2.1 hF.2.2 u) hf

end EndMoves

end HigherFusion.Ribbon
