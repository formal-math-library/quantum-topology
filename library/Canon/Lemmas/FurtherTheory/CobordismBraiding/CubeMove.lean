/-
An isotopy of the square run over the height of a cube.
-/
import Canon.FiniteTypeFoundations.BottomTopTangle.Surgery
import Canon.Lemmas.FiniteTypeFoundations.Cobordism.SumModel
import Canon.Lemmas.FiniteTypeFoundations.Examples.CubeCobordism

/-!
# Moves of the cube

An isotopy `Φ` of the plane, constant outside the square, moves the points of the cube in their
horizontal planes when its time is a function `μ` of the height.  Undoing this move and then making
the end of `Φ` at every height gives the homeomorphism `IsSquareIsotopy.straighten` of the cube.
It is the end of `Φ` where `μ` is `0` and the identity where `μ` is `1`, and it straightens the
strands which `Φ` moves by translations.
-/

open Set Topology FiniteTypeFoundations
open scoped unitInterval

noncomputable section

namespace FurtherTheory.FootSlide

/-- An isotopy of the plane that begins with the identity and is constant outside the square. -/
structure IsSquareIsotopy (Φ : C(I × (ℝ × ℝ), ℝ × ℝ)) : Prop where
  bijective : ∀ τ, Function.Bijective fun p => Φ (τ, p)
  zero : ∀ p, Φ (0, p) = p
  fixed : ∀ τ p, 1 ≤ max |p.1| |p.2| → Φ (τ, p) = p

variable {Φ : C(I × (ℝ × ℝ), ℝ × ℝ)}

/-- A square isotopy keeps the open square. -/
theorem IsSquareIsotopy.max_lt_one_iff (h : IsSquareIsotopy Φ) (τ : I) (p : ℝ × ℝ) :
    max |(Φ (τ, p)).1| |(Φ (τ, p)).2| < 1 ↔ max |p.1| |p.2| < 1 := by
  constructor <;> intro hp <;> by_contra hc <;> rw [not_lt] at hc
  · rw [h.fixed τ p hc] at hp
    exact hp.not_ge hc
  · have e : Φ (τ, p) = p := (h.bijective τ).1 (h.fixed τ _ hc)
    rw [e] at hc
    exact hp.not_ge hc

/-- The point `q` moved in its horizontal plane, at the time `μ z` at the height `z`. -/
def levelMove (Φ : C(I × (ℝ × ℝ), ℝ × ℝ)) (μ : C(ℝ, I)) (q : Space) : Space :=
  !₂[(Φ (μ (q 2), (q 0, q 1))).1, (Φ (μ (q 2), (q 0, q 1))).2, q 2]

theorem continuous_levelMove (μ : C(ℝ, I)) : Continuous (levelMove Φ μ) := by
  unfold levelMove
  fun_prop

/-- A point lies in the cube when its projections do. -/
theorem mem_standardCube_iff {q : Space} :
    q ∈ standardCube ↔ max |q 0| |q 1| ≤ 1 ∧ |q 2| ≤ 1 := by
  rw [max_le_iff, and_assoc]
  rfl

/-- A point lies in the open cube when its projections do. -/
theorem mem_openCube_iff {q : Space} :
    q ∈ openCube ↔ max |q 0| |q 1| < 1 ∧ |q 2| < 1 := by
  rw [max_lt_iff, and_assoc]
  rfl

theorem IsSquareIsotopy.levelMove_mem (h : IsSquareIsotopy Φ) (μ : C(ℝ, I)) {q : Space}
    (hq : q ∈ standardCube) : levelMove Φ μ q ∈ standardCube := by
  rw [mem_standardCube_iff] at hq ⊢
  refine ⟨?_, hq.2⟩
  rcases hq.1.lt_or_eq with hlt | heq
  · exact ((h.max_lt_one_iff (μ (q 2)) (q 0, q 1)).2 hlt).le
  · show max |(Φ (μ (q 2), (q 0, q 1))).1| |(Φ (μ (q 2), (q 0, q 1))).2| ≤ 1
    rw [h.fixed _ _ heq.ge]
    exact heq.le

/-- The moves of the cube are homeomorphisms. -/
def IsSquareIsotopy.cubeMove (h : IsSquareIsotopy Φ) (μ : C(ℝ, I)) : standardCube ≃ₜ standardCube :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun q => ⟨levelMove Φ μ q, h.levelMove_mem μ q.2⟩)
      ⟨fun q q' e => by
        have e' : levelMove Φ μ q = levelMove Φ μ q' := congrArg Subtype.val e
        have e2 : (q : Space) 2 = (q' : Space) 2 :=
          show levelMove Φ μ q 2 = levelMove Φ μ q' 2 by rw [e']
        have e0 : (Φ (μ ((q : Space) 2), ((q : Space) 0, (q : Space) 1))).1 =
            (Φ (μ ((q' : Space) 2), ((q' : Space) 0, (q' : Space) 1))).1 :=
          show levelMove Φ μ q 0 = levelMove Φ μ q' 0 by rw [e']
        have e1 : (Φ (μ ((q : Space) 2), ((q : Space) 0, (q : Space) 1))).2 =
            (Φ (μ ((q' : Space) 2), ((q' : Space) 0, (q' : Space) 1))).2 :=
          show levelMove Φ μ q 1 = levelMove Φ μ q' 1 by rw [e']
        rw [← e2] at e0 e1
        have := Prod.mk.inj ((h.bijective _).1 (Prod.ext e0 e1))
        exact Subtype.ext (space_ext this.1 this.2 e2),
      fun q => by
        obtain ⟨p, hp⟩ := (h.bijective (μ ((q : Space) 2))).2 ((q : Space) 0, (q : Space) 1)
        have hp' : Φ (μ ((q : Space) 2), p) = ((q : Space) 0, (q : Space) 1) := hp
        have hq := mem_standardCube_iff.1 q.2
        have hm : max |p.1| |p.2| ≤ 1 := by
          by_contra hc
          rw [h.fixed _ _ (not_le.1 hc).le] at hp'
          rw [hp'] at hc
          exact hc hq.1
        refine ⟨⟨!₂[p.1, p.2, (q : Space) 2], mem_standardCube_iff.2 ⟨hm, hq.2⟩⟩, Subtype.ext ?_⟩
        exact space_ext (congrArg Prod.fst hp') (congrArg Prod.snd hp') rfl⟩)
    ((continuous_levelMove μ).comp continuous_subtype_val |>.subtype_mk _)

/-- The homeomorphism of the cube which undoes the move at the times `μ` and then makes the end of
the isotopy at every height. -/
def IsSquareIsotopy.straighten (h : IsSquareIsotopy Φ) (μ : C(ℝ, I)) :
    standardCube ≃ₜ standardCube :=
  (h.cubeMove μ).symm.trans (h.cubeMove (ContinuousMap.const ℝ 1))

variable (h : IsSquareIsotopy Φ) (μ : C(ℝ, I))
include h

/-- Every point of the cube is moved. -/
theorem IsSquareIsotopy.exists_eq (q : standardCube) : ∃ x : ℝ × ℝ,
    (q : Space) = !₂[(Φ (μ ((q : Space) 2), x)).1, (Φ (μ ((q : Space) 2), x)).2, (q : Space) 2] ∧
      (h.straighten μ q : Space) = !₂[(Φ (1, x)).1, (Φ (1, x)).2, (q : Space) 2] := by
  let y := (h.cubeMove μ).symm q
  have hy : levelMove Φ μ y = q := congrArg Subtype.val ((h.cubeMove μ).apply_symm_apply q)
  have hy2 : (y : Space) 2 = (q : Space) 2 := show levelMove Φ μ y 2 = (q : Space) 2 by rw [hy]
  refine ⟨((y : Space) 0, (y : Space) 1), ?_, ?_⟩
  · rw [← hy2]
    exact hy.symm
  · rw [← hy2]
    rfl

/-- **Straightening** carries a point moved at its time to the point moved at the time one. -/
theorem IsSquareIsotopy.straighten_eq {q : standardCube} {x : ℝ × ℝ}
    (h0 : (q : Space) 0 = (Φ (μ ((q : Space) 2), x)).1)
    (h1 : (q : Space) 1 = (Φ (μ ((q : Space) 2), x)).2) :
    (h.straighten μ q : Space) = !₂[(Φ (1, x)).1, (Φ (1, x)).2, (q : Space) 2] := by
  obtain ⟨x', hx, hx'⟩ := h.exists_eq μ q
  have e0 : (q : Space) 0 = (Φ (μ ((q : Space) 2), x')).1 := congrArg (fun v : Space => v 0) hx
  have e1 : (q : Space) 1 = (Φ (μ ((q : Space) 2), x')).2 := congrArg (fun v : Space => v 1) hx
  obtain rfl : x' = x :=
    (h.bijective _).1 (Prod.ext (e0.symm.trans h0) (e1.symm.trans h1))
  exact hx'

theorem IsSquareIsotopy.straighten_two (q : standardCube) :
    (h.straighten μ q : Space) 2 = (q : Space) 2 := by
  obtain ⟨x, -, hx⟩ := h.exists_eq μ q
  rw [hx]
  rfl

/-- At the heights with the time one nothing moves. -/
theorem IsSquareIsotopy.straighten_of_eq_one {q : standardCube} (hq : μ ((q : Space) 2) = 1) :
    h.straighten μ q = q := by
  obtain ⟨x, hx, hx'⟩ := h.exists_eq μ q
  rw [hq] at hx
  exact Subtype.ext (hx'.trans hx.symm)

/-- On the vertical faces nothing moves. -/
theorem IsSquareIsotopy.straighten_of_rim {q : standardCube}
    (hq : 1 ≤ max |(q : Space) 0| |(q : Space) 1|) : h.straighten μ q = q := by
  have e : ∀ τ, Φ (τ, ((q : Space) 0, (q : Space) 1)) = ((q : Space) 0, (q : Space) 1) :=
    fun τ => h.fixed τ _ hq
  refine Subtype.ext ((h.straighten_eq μ (x := ((q : Space) 0, (q : Space) 1)) ?_ ?_).trans ?_) <;>
    rw [e]
  exact space_ext rfl rfl rfl

/-- At the heights with the time zero the end of the isotopy is made. -/
theorem IsSquareIsotopy.straighten_of_eq_zero {q : standardCube} (hq : μ ((q : Space) 2) = 0) :
    (h.straighten μ q : Space) = !₂[(Φ (1, ((q : Space) 0, (q : Space) 1))).1,
      (Φ (1, ((q : Space) 0, (q : Space) 1))).2, (q : Space) 2] := by
  refine h.straighten_eq μ ?_ ?_ <;> rw [hq, h.zero]

/-- Straightening keeps the open cube. -/
theorem IsSquareIsotopy.straighten_mem_openCube {q : standardCube} :
    (h.straighten μ q : Space) ∈ openCube ↔ (q : Space) ∈ openCube := by
  obtain ⟨x, hx, hx'⟩ := h.exists_eq μ q
  rw [mem_openCube_iff, mem_openCube_iff, h.straighten_two]
  refine and_congr_left fun _ => ?_
  have e1 : max |(h.straighten μ q : Space) 0| |(h.straighten μ q : Space) 1| < 1 ↔
      max |x.1| |x.2| < 1 := by
    rw [hx']
    exact h.max_lt_one_iff 1 x
  have e2 : max |(q : Space) 0| |(q : Space) 1| < 1 ↔ max |x.1| |x.2| < 1 := by
    rw [hx]
    exact h.max_lt_one_iff _ x
  rw [e1, e2]

/-- The boundary of the cube straightened. -/
def IsSquareIsotopy.straightenBoundary : modelSurface 0 0 ≃ₜ modelSurface 0 0 where
  toFun p := ⟨h.straighten μ ⟨p, (mem_modelSurface_zero.1 p.2).1⟩, mem_modelSurface_zero.2
    ⟨Subtype.prop _, fun hc =>
      (mem_modelSurface_zero.1 p.2).2 ((h.straighten_mem_openCube μ).1 hc)⟩⟩
  invFun p := ⟨(h.straighten μ).symm ⟨p, (mem_modelSurface_zero.1 p.2).1⟩, mem_modelSurface_zero.2
    ⟨Subtype.prop _, fun hc => (mem_modelSurface_zero.1 p.2).2 <| by
      have := (h.straighten_mem_openCube μ).2 hc
      rwa [Homeomorph.apply_symm_apply] at this⟩⟩
  left_inv p := Subtype.ext (congrArg (fun q : standardCube => (q : Space))
    ((h.straighten μ).symm_apply_apply ⟨p, (mem_modelSurface_zero.1 p.2).1⟩))
  right_inv p := Subtype.ext (congrArg (fun q : standardCube => (q : Space))
    ((h.straighten μ).apply_symm_apply ⟨p, (mem_modelSurface_zero.1 p.2).1⟩))
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

theorem IsSquareIsotopy.coe_straightenBoundary {p : modelSurface 0 0} {q : standardCube}
    (hq : (q : Space) = p) :
    (IsSquareIsotopy.straightenBoundary h μ p : Space) = h.straighten μ q := by
  obtain rfl : q = ⟨p, (mem_modelSurface_zero.1 p.2).1⟩ := Subtype.ext hq
  rfl

end FurtherTheory.FootSlide

end
