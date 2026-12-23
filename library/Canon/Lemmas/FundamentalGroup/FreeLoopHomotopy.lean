/-
Free homotopy invariance of the conjugacy class of a free loop, and its value on based loops.
-/
import Canon.Lemmas.FundamentalGroup.FreeLoop

/-!
# Free loops and the fundamental group: homotopy invariance

Further lemmas on `FundamentalGroup.RepresentsLoop g γ`.

* `FundamentalGroup.RepresentsLoop.of_homotopic`, `FundamentalGroup.representsLoop_congr`:
  freely homotopic loops are represented by the same elements.
* `FundamentalGroup.representsLoop_fromPath`: the class of a based loop `p` represents every
  circle map that runs along `p`.
* `FundamentalGroup.RepresentsLoop.joined`: a represented loop lies in the path component of the
  base point.
* `FundamentalGroup.representsLoop_one_iff`, `FundamentalGroup.representsLoop_const_iff`: the
  trivial element and the constant loops.
-/

open CategoryTheory Topology unitInterval

namespace FundamentalGroup

variable {X : Type*} [TopologicalSpace X]

/-- A homotopy `F` from `γ` to `γ'` conjugates the class of the loop around `γ` to the class of
the loop around `γ'`, by the track of the point `1` of the circle. -/
theorem circleClass_comp_evalAt {γ γ' : C(Circle, X)} (F : γ.Homotopy γ') :
    toArrow (circleClass γ) ≫
        FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt 1)) =
      FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt 1)) ≫
        toArrow (circleClass γ') := by
  have h := Path.Homotopic.map_trans_evalAt F (circleLoop (ContinuousMap.id Circle))
  exact Quotient.sound h

/-- Freely homotopic loops are represented by the same elements of the fundamental group: if
`g` represents `γ` and `γ` is homotopic to `γ'`, then `g` represents `γ'`. -/
theorem RepresentsLoop.of_homotopic {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (h : RepresentsLoop g γ) (hγ : γ.Homotopic γ') : RepresentsLoop g γ' := by
  obtain ⟨F⟩ := hγ
  obtain ⟨q, hq⟩ := representsLoop_iff_exists_hom.1 h
  refine representsLoop_iff_exists_hom.2
    ⟨q ≫ FundamentalGroupoid.fromPath (Path.Homotopic.Quotient.mk (F.evalAt 1)), ?_⟩
  have key := circleClass_comp_evalAt F
  rw [← hq] at key
  rw [Groupoid.inv_eq_inv, IsIso.inv_comp, Category.assoc, ← Groupoid.inv_eq_inv q]
  simp only [Category.assoc] at key
  rw [key, IsIso.inv_hom_id_assoc]

/-- Whether an element of the fundamental group represents a free loop depends only on the free
homotopy class of the loop. -/
theorem representsLoop_congr {x₀ : X} {g : FundamentalGroup X x₀} {γ γ' : C(Circle, X)}
    (hγ : γ.Homotopic γ') : RepresentsLoop g γ ↔ RepresentsLoop g γ' :=
  ⟨fun h => h.of_homotopic hγ, fun h => h.of_homotopic hγ.symm⟩

/-- The class of a loop `p` based at `x` represents every circle map `c` that runs along `p`,
that is with `c (exp (2πit)) = p t` for all `t` in the unit interval. -/
theorem representsLoop_fromPath {x : X} (p : Path x x) (c : C(Circle, X))
    (hc : ∀ t : I, c (Circle.exp (2 * Real.pi * t)) = p t) :
    RepresentsLoop (fromPath (Path.Homotopic.Quotient.mk p)) c := by
  have hx : c 1 = x := by
    have := hc 0
    simpa using this
  subst hx
  have hp : circleLoop c = p := by
    ext t
    exact hc t
  rw [← hp]
  exact representsLoop_circleClass c

/-- A free loop that is represented by some element of the fundamental group at `x₀` lies in
the path component of `x₀`. -/
theorem RepresentsLoop.joined {x₀ : X} {g : FundamentalGroup X x₀} {γ : C(Circle, X)}
    (h : RepresentsLoop g γ) : Joined x₀ (γ 1) := by
  obtain ⟨q, -⟩ := h
  exact ⟨q⟩

/-- The trivial element of the fundamental group at `x₀` represents exactly the free loops in
the path component of `x₀` that are homotopic to a constant map. -/
theorem representsLoop_one_iff {x₀ : X} {γ : C(Circle, X)} :
    RepresentsLoop (1 : FundamentalGroup X x₀) γ ↔ Joined x₀ (γ 1) ∧ γ.Nullhomotopic := by
  constructor
  · intro h
    exact ⟨h.joined, h.eq_one_iff_nullhomotopic.1 rfl⟩
  · rintro ⟨⟨q⟩, hγ⟩
    have h' : RepresentsLoop ((fundamentalGroupMulEquivOfPath q).symm (circleClass γ)) γ :=
      ⟨q, by rw [MulEquiv.apply_symm_apply]; rfl⟩
    have h1 := h'.eq_one_iff_nullhomotopic.2 hγ
    rwa [h1] at h'

/-- A constant loop at a point `c` is represented only by the trivial element, and only at base
points in the path component of `c`. -/
theorem representsLoop_const_iff {x₀ : X} {g : FundamentalGroup X x₀} (c : X) :
    RepresentsLoop g (ContinuousMap.const Circle c) ↔ Joined x₀ c ∧ g = 1 := by
  have hnull : (ContinuousMap.const Circle c).Nullhomotopic := ⟨c, ContinuousMap.Homotopic.refl _⟩
  constructor
  · intro h
    exact ⟨h.joined, h.eq_one_iff_nullhomotopic.2 hnull⟩
  · rintro ⟨hj, rfl⟩
    exact representsLoop_one_iff.2 ⟨hj, hnull⟩

end FundamentalGroup
