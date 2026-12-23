/-
Two short barrels side by side in the values of closed diagrams.
-/
import Canon.Lemmas.Lasagna.Twist.Neck.Models
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.Composite
import Canon.Lemmas.FurtherNotions.Models.Twist.Neck.SphereValue
import Canon.Lemmas.Lasagna.TwoHandle.Neck.ChartBalls

/-!
# Two spheres

In `gl₂` homology a small closed sphere without dots has the value zero, and one with a single dot
may be taken out of a diagram.

## Main definitions and results

* `Lasagna.TubeNeck.sideBall`: a ball about one of the two short barrels of half the size.
* `Lasagna.TubeNeck.of_evaluate_eq_zero_of_sphere`: the undotted sphere.
* `Lasagna.TubeNeck.exists_remove_dotted_sphere`: the sphere with one dot.
-/

open scoped Manifold ContDiff Topology DirectSum Pointwise
open Set Metric Function

noncomputable section

namespace Lasagna.TubeNeck

/-- Dots are numbered as the only ball. -/
local instance : LinearOrder (Option Empty) := optionOrder Empty

/-- The links of a single dot. -/
abbrev dotLinks : Option Empty → SphereLink := fun o => o.elim roundUnknot fun e => e.elim

/-- The bidegrees of a single dot. -/
abbrev dotDegree : Option Empty → ℤ × ℤ := fun o => o.elim (0, ((2 : ℕ) : ℤ) - 1) fun e => e.elim

variable {k : Type} [Field k] {A : Theory.{0} k 2}

/-- The labels of a single dot. -/
def dotLabel (x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)) :
    ∀ o, A.space (dotLinks o) (dotDegree o)
  | none => x
  | some e => e.elim

/-- The centre of a short barrel of half the size. -/
def sideCentre (b : Bool) : Space := (sideSign b * (2 / 5)) • axis

/-- A ball about that barrel. -/
def sideBall (b : Bool) : Ball (Manifold.Orientation.euclidean 4) :=
  Ball.affine (sideCentre b) (79 / 200) (by norm_num)

theorem sideBall_apply (b : Bool) (p : Space) :
    (sideBall b).toFun p = sideCentre b + (79 / 200 : ℝ) • p := rfl

theorem injective_sideBall (b : Bool) : Injective (sideBall b).toFun := fun p q h =>
  smul_right_injective Space (by norm_num : (79 / 200 : ℝ) ≠ 0) (add_left_cancel h)

theorem image_sideBall (b : Bool) : (sideBall b).image = closedBall (sideCentre b) (79 / 200) :=
  Ball.image_affine _ _

theorem image_ball_sideBall (b : Bool) :
    (sideBall b).toFun '' ball 0 1 = ball (sideCentre b) (79 / 200) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_ball_zero_iff] at hp
    rw [sideBall_apply, mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg (by norm_num)]
    linarith
  · intro hx
    rw [mem_ball, dist_eq_norm] at hx
    refine ⟨(200 / 79 : ℝ) • (x - sideCentre b), ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num)]
      linarith
    · rw [sideBall_apply, smul_smul]
      norm_num

theorem norm_sideCentre (b : Bool) : ‖sideCentre b‖ = 2 / 5 := by
  rcases sideSign_cases b with h | h <;>
    simp [sideCentre, axis, h, norm_smul]

/-- The ball lies in the open unit ball. -/
theorem sideBall_subset (b : Bool) : (sideBall b).image ⊆ ball 0 1 := by
  rw [image_sideBall]
  refine closedBall_subset_ball' ?_
  rw [dist_zero_right, norm_sideCentre]
  norm_num

/-- The two balls are disjoint. -/
theorem disjoint_sideBalls (b : Bool) :
    Disjoint (closedBall (sideCentre b) (79 / 200)) (closedBall (sideCentre (!b)) (79 / 200)) := by
  refine closedBall_disjoint_closedBall ?_
  rw [dist_eq_norm, sideCentre, sideCentre, ← sub_smul, norm_smul]
  cases b <;> norm_num [sideSign, axis]

/-- The barrel seen in its ball. -/
theorem pairSphereSet_eq_sideBall (b : Bool) :
    pairSphereSet b = (sideBall b).toFun '' ((fun x => (100 / 79 : ℝ) • x) '' barrel 0) := by
  rw [pairSphereSet, image_image]
  refine image_congr fun x _ => ?_
  rw [sideBall_apply, smul_smul, sideCentre]
  norm_num

theorem norm_smul_lt_one_of_mem_barrel {x : Space} (hx : x ∈ barrel 0) :
    ‖(100 / 79 : ℝ) • x‖ < 1 := by
  have h := norm_sq_le_of_mem_hyperBarrel le_rfl ((barrel_eq 0).subset hx).1
  rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
  nlinarith [norm_nonneg x]

/-- The barrel lies inside its ball. -/
theorem pairSphereSet_subset (b : Bool) : pairSphereSet b ⊆ ball (sideCentre b) (79 / 200) := by
  rw [pairSphereSet_eq_sideBall, ← image_ball_sideBall]
  refine image_mono ?_
  rintro _ ⟨x, hx, rfl⟩
  exact mem_ball_zero_iff.2 (norm_smul_lt_one_of_mem_barrel hx)

theorem barrel_scale : (100 / 79 : ℝ) ^ 2 * ((0 + 1 / 2) ^ 2 + 9 / 25) < 1 := by norm_num

/-- An undotted barrel in the unit ball has the value zero. -/
theorem evaluate_barrel (hA : A.HasUnlinkValues)
    (D : Diagram (fun e : Empty => (e.elim : SphereLink)) emptySphereLink)
    (hc : D.surface.carrier = (fun x => (100 / 79 : ℝ) • x) '' barrel 0) :
    A.evaluate D (fun e : Empty => e.elim) (fun e => e.elim) = 0 := by
  obtain ⟨x, hx⟩ := hA.exists_isDot
  obtain ⟨U, hUc, hUf, hUn⟩ := exists_flatDiscDiagram
  have hp : (100 / 79 : ℝ) • (1 / 2 : ℝ) • axis ∈ D.surface.carrier := by
    rw [hc]
    refine mem_image_of_mem _ ⟨by simp [axis_apply.2.2.2], ?_⟩
    rw [show ((1 / 2 : ℝ) • axis) 0 = 1 / 2 by simp [axis_apply.1],
      profile_end le_rfl (by norm_num)]
    simp [axis_apply.2.1, axis_apply.2.2.1]
  have hb : D.surface.boundary = ∅ := by
    rw [D.boundary_eq']
    simp [OrientedFramedLink.empty, OrientedFramedLink.carrier]
  obtain ⟨F, hF, -, -, hFn⟩ :=
    D.exists_isDottedOn hp (hb ▸ notMem_empty _) isOpen_univ (mem_univ _)
  obtain ⟨E, hEb, hES⟩ := F.exists_rename (L' := fun _ : Unit => roundUnknot)
    (Equiv.ofUnique Unit (Option Empty)) (fun _ => rfl)
  let y := A.evaluate U (fun e : Empty => e.elim) (fun e => e.elim)
  have hdot := A.of_evaluate_eq_of_disc hF hFn hUc hUf hUn (fun e : Empty => e.elim) fun e => e.elim
  have hlow := Theory.evaluate_low_barrel hA le_rfl (by norm_num) barrel_scale (E := E)
    (by rw [hEb, ← hc]; exact hF.inter) (by rw [hES, hEb, ← hc]; exact hF.carrier)
    (p := U.surface.degree 2 fun e : Empty => e.elim)
    (by rw [Theory.degree_disc hUc]; norm_num) y
  refine DirectSum.of_injective (β := fun q => A.space emptySphereLink q) _
    (((hdot.symm.trans ?_).trans hlow).trans (map_zero _).symm)
  exact (A.of_evaluate_eq_of_subsingleton (Equiv.ofUnique (Option Empty) Unit)
    (fun i => by rw [hEb]; exact congrArg F.ball (Subsingleton.elim _ i)) hES
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim])
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim])
    fun i => by rcases i with _ | e; exacts [HEq.rfl, e.elim]).symm

variable {κ : Type} [Fintype κ] [LinearOrder κ] {L : κ → SphereLink}

/-- **An undotted sphere** makes the value zero. -/
theorem of_evaluate_eq_zero_of_sphere (hA : A.HasUnlinkValues) (b : Bool)
    (D : Diagram L emptySphereLink)
    (hout : ∀ i, Disjoint (D.ball i).image (closedBall (sideCentre b) (79 / 200)))
    (hS : D.surface.carrier ∩ closedBall (sideCentre b) (79 / 200) = pairSphereSet b)
    (d : κ → ℤ × ℤ) (v : ∀ i, A.space (L i) (d i)) :
    DirectSum.of (fun q => A.space emptySphereLink q) (D.surface.degree 2 d) (A.evaluate D d v) =
      0 := by
  have hsph : ∀ p, (sideBall b).sphereMap p ∉ D.surface.carrier := fun p hp => by
    have him : (sideBall b).sphereMap p ∈ (sideBall b).image :=
      mem_image_of_mem _ (sphere_subset_closedBall p.2)
    have h := pairSphereSet_subset b (hS.subset ⟨hp, (image_sideBall b).subset him⟩)
    rw [← image_ball_sideBall] at h
    obtain ⟨q, hq, e⟩ := h
    rw [mem_ball_zero_iff, injective_sideBall b e] at hq
    exact hq.ne (mem_sphere_zero_iff_norm.1 p.2)
  have hcross : D.surface.Crosses (sideBall b) emptySphereLink := by
    refine ⟨?_, fun v hv => hv.elim, by simp [OrientedFramedLink.empty]⟩
    rw [show emptySphereLink.carrier = ∅ by
      simp [OrientedFramedLink.empty, OrientedFramedLink.carrier], image_empty]
    exact eq_empty_of_forall_notMem fun x ⟨hx, p, e⟩ => hsph p (e ▸ hx)
  obtain ⟨D₁, D₂, hins, -, -, -, -, -, hc₁, -, -⟩ :=
    D.exists_insertion_of_crosses_outer (sideBall b) emptySphereLink (sideBall_subset b)
      (fun i => by rw [image_sideBall]; exact hout i) hcross
  have h0 := evaluate_barrel hA D₁ ((injective_sideBall b).image_injective (by
    rw [hc₁, image_sideBall, hS, pairSphereSet_eq_sideBall]))
  rw [A.of_evaluate_eq_of_insertion_outer D₁ D₂ D hins d v, MultilinearMap.map_coord_zero _ none h0,
    map_zero]

/-- **A sphere with one dot** may be taken out. -/
theorem exists_remove_dotted_sphere (hA : A.HasUnlinkValues)
    {x : A.space roundUnknot (0, ((2 : ℕ) : ℤ) - 1)} (hx : A.IsDot x) (b : Bool)
    (D : Diagram (Sum.elim dotLinks L) emptySphereLink)
    (hin : (D.ball (.inl none)).image ⊆ ball (sideCentre b) (79 / 200))
    (hout : ∀ i, Disjoint (D.ball (.inr i)).image (closedBall (sideCentre b) (79 / 200)))
    (hinter : (D.ball (.inl none)).toFun '' closedBall 0 1 ∩ pairSphereSet b =
      (D.ball (.inl none)).toFun '' flatDisc)
    (hS : D.surface.carrier ∩ closedBall (sideCentre b) (79 / 200) =
      pairSphereSet b \ (D.ball (.inl none)).toFun '' ball 0 1) :
    ∃ D₃ : Diagram L emptySphereLink, (∀ i, D₃.ball i = D.ball (.inr i)) ∧
      D₃.surface.carrier = D.surface.carrier \ ball (sideCentre b) (79 / 200) ∧
      ∀ (d : κ → ℤ × ℤ) (w : ∀ i, A.space (Sum.elim dotLinks L i) (Sum.elim dotDegree d i)),
        w (.inl none) = x →
        letI := sumOrder (Option Empty) κ
        DirectSum.of (fun q => A.space emptySphereLink q)
            (D.surface.degree 2 (Sum.elim dotDegree d)) (A.evaluate D (Sum.elim dotDegree d) w) =
          DirectSum.of (fun q => A.space emptySphereLink q) (D₃.surface.degree 2 d)
            (A.evaluate D₃ d fun i => w (.inr i)) := by
  obtain ⟨D₁, D₃, hb₁, hc₁, hb₃, hc₃, hval⟩ := A.exists_split_off D (sideBall b)
    (sideBall_subset b)
    (by rintro (_ | e); exacts [(image_ball_sideBall b).symm ▸ hin, e.elim])
    (fun i => by rw [image_sideBall]; exact hout i) fun p hp => by
      have him : (sideBall b).sphereMap p ∈ (sideBall b).image :=
        mem_image_of_mem _ (sphere_subset_closedBall p.2)
      have h := pairSphereSet_subset b (hS.subset ⟨hp, (image_sideBall b).subset him⟩).1
      rw [← image_ball_sideBall] at h
      obtain ⟨q, hq, e⟩ := h
      rw [mem_ball_zero_iff, injective_sideBall b e] at hq
      exact hq.ne (mem_sphere_zero_iff_norm.1 p.2)
  refine ⟨D₃, hb₃, by rw [hc₃, image_ball_sideBall], fun d w hw => ?_⟩
  obtain ⟨E, hEb, hES⟩ := D₁.exists_rename (L' := fun _ : Unit => roundUnknot)
    (Equiv.ofUnique Unit (Option Empty)) (fun _ => rfl)
  have himage : ∀ s ⊆ closedBall (0 : Space) 1,
      (sideBall b).toFun '' ((E.ball ()).toFun '' s) = (D.ball (.inl none)).toFun '' s := by
    intro s hs
    rw [hEb, image_image]
    exact image_congr fun q hq => (hb₁ none q (hs hq)).symm
  have hinter' : (E.ball ()).toFun '' closedBall 0 1 ∩ (fun x => (100 / 79 : ℝ) • x) '' barrel 0 =
      (E.ball ()).toFun '' flatDisc := (injective_sideBall b).image_injective (by
    rw [image_inter (injective_sideBall b), ← pairSphereSet_eq_sideBall, himage _ subset_rfl,
      himage _ fun q hq => mem_closedBall_zero_iff.2 hq.1, hinter])
  have hc' : E.surface.carrier = (fun x => (100 / 79 : ℝ) • x) '' barrel 0 \
      (E.ball ()).toFun '' ball 0 1 := (injective_sideBall b).image_injective (by
    rw [image_sdiff (injective_sideBall b), ← pairSphereSet_eq_sideBall,
      himage _ ball_subset_closedBall, hES, hc₁, image_sideBall, hS])
  refine (hval dotDegree d w 1 ?_).trans (one_smul _ _)
  rw [one_smul]
  refine Eq.trans (Eq.symm ?_)
    (Theory.evaluate_dotted_barrel hA le_rfl (by norm_num) barrel_scale hinter' hc' hx)
  refine A.of_evaluate_eq_of_subsingleton (Equiv.ofUnique (Option Empty) Unit)
    (fun i => by rw [hEb]; exact congrArg D₁.ball (Subsingleton.elim _ i)) hES
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim])
    (fun i => by rcases i with _ | e; exacts [rfl, e.elim]) fun i => ?_
  rcases i with _ | e
  · exact heq_of_eq hw.symm
  · exact e.elim

end Lasagna.TubeNeck

end
