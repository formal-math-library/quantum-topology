/-
The jump across the curves of a state is a coboundary.
-/
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Regions
import Canon.Published3.CombinatorialMap.ChainComplex

/-!
# The jump across the curves of a state

The regions of a sphere cut along curves and the curves between them are the vertices and the edges
of a graph, whose darts are the sides of the curves.  The map `Canon.Flyping.State.curveJump` takes
a function of the regions with values in `ZMod 2` to the sums of its values on the two sides of the
curves.  It is the official coboundary of this graph with coefficients in `ZMod 2`.

## Main results

* `coboundary_apply_eq_curveJump`: the two maps agree, for every combinatorial map on this graph.
* `exists_regionMap`: there is such a map as soon as there is a curve.
-/

open Canon.Flyping Equiv

namespace Published3.Links.CurveJump

/-- Every map of a finite set is constant exactly on the cycles of some permutation. -/
theorem exists_perm_sameCycle_iff {D V : Type*} [Finite D] (f : D → V) :
    ∃ σ : Perm D, ∀ d d', σ.SameCycle d d' ↔ f d = f d' := by
  classical
  have h : ∀ v, ∃ τ : Perm {d // f d = v}, ∀ x y, τ.SameCycle x y := fun v => by
    have := Fintype.ofFinite {d // f d = v}
    obtain ⟨τ, hτ, -⟩ := (Finset.univ : Finset {d // f d = v}).exists_cycleOn
    exact ⟨τ, fun x y => hτ.2 (by simp) (by simp)⟩
  choose τ hτ using h
  let e := Equiv.sigmaFiberEquiv f
  let σ : Perm D := e.permCongr (Perm.sigmaCongrRight τ)
  have hσ : ∀ (i : ℤ) (d : D), (σ ^ i) d = ((τ (f d) ^ i) ⟨d, rfl⟩).1 := fun i d => by
    have h1 : σ ^ i = e.permCongr (Perm.sigmaCongrRight (τ ^ i)) := by
      rw [show σ = e.permCongrHom (Perm.sigmaCongrRightHom _ τ) from rfl, ← map_zpow, ← map_zpow]
      rfl
    rw [h1]
    rfl
  refine ⟨σ, fun d d' => ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨i, rfl⟩
    rw [hσ]
    exact ((τ (f d) ^ i) ⟨d, rfl⟩).2.symm
  · obtain ⟨i, hi⟩ := hτ (f d) ⟨d, rfl⟩ ⟨d', h.symm⟩
    exact ⟨i, by rw [hσ, hi]⟩

universe u

variable {C : Type u} {F : Frame C} (S : State F)

/-- The chords exchange the two sides of a curve. -/
theorem sameCycle_chord {x y : S.SideItem} (h : (S.link * S.chord).SameCycle x y) :
    (S.link * S.chord).SameCycle (S.chord x) (S.chord y) := by
  have h1 := h.conj (g := S.chord)
  have hc : S.chord * S.chord = 1 := Equiv.ext S.chord_chord
  have hl : S.link * S.link = 1 := Equiv.ext S.linkFun_linkFun
  rwa [show S.chord * (S.link * S.chord) * S.chord⁻¹ = (S.link * S.chord)⁻¹ by
    rw [mul_inv_rev, inv_eq_of_mul_eq_one_right hc, inv_eq_of_mul_eq_one_right hl, mul_assoc,
      mul_assoc, hc, mul_one], Perm.sameCycle_inv] at h1

/-- The other side of a curve. -/
def otherSide : Perm S.CurveSide :=
  Function.Involutive.toPerm (Quotient.map S.chord fun _ _ => sameCycle_chord S) fun d => by
    induction d using Quotient.inductionOn with | _ x => exact congrArg _ (S.chord_chord x)

/-- The curve of a side. -/
def sideNode : S.CurveSide → S.TopNode :=
  Quotient.lift S.node <| by
    have hstep (z) : S.node ((S.link * S.chord) z) = S.node z :=
      (S.node_link _).trans (S.node_chord z)
    rintro x _ ⟨i, rfl⟩
    induction i using Int.induction_on generalizing x with
    | zero => rfl
    | succ j ih => rw [zpow_add_one, Perm.mul_apply, ← ih, hstep]
    | pred j ih =>
      rw [zpow_sub_one, Perm.mul_apply, ← ih, ← hstep ((S.link * S.chord)⁻¹ x)]
      exact congrArg S.node ((S.link * S.chord).apply_symm_apply x).symm

/-- The two sides of a curve are sides of one curve. -/
theorem sideNode_otherSide (d : S.CurveSide) : sideNode S (otherSide S d) = sideNode S d := by
  induction d using Quotient.inductionOn with | _ x => exact S.node_chord x

/-- The two sides of a curve differ. -/
theorem otherSide_ne (d : S.CurveSide) : otherSide S d ≠ d := by
  induction d using Quotient.inductionOn with | _ x => ?_
  exact fun h => not_sameCycle_apply S.chord_chord S.linkFun_linkFun S.chord_ne S.link_ne x
    (Quotient.exact h.symm)

/-- A curve has only these two sides. -/
theorem sideNode_eq_iff (d d' : S.CurveSide) :
    sideNode S d = sideNode S d' ↔ d' = d ∨ d' = otherSide S d := by
  constructor
  · induction d, d' using Quotient.inductionOn₂ with | _ x y => ?_
    exact fun h => (S.curveSide_eq_or h).imp Eq.symm Eq.symm
  · rintro (rfl | rfl)
    exacts [rfl, (sideNode_otherSide S d).symm]

/-- The sum of a function over the two sides of a curve is its jump there. -/
theorem add_otherSide_eq_curveJump (r : S.TopRegion → ZMod 2) (d : S.CurveSide) :
    r (S.sideRegion d) + r (S.sideRegion (otherSide S d)) = State.curveJump r (sideNode S d) := by
  induction d using Quotient.inductionOn with | _ x => ?_
  refine Eq.trans (congrArg (r (S.regionAt (S.before x)) + ·) (congrArg r ?_))
    (S.curveJump_node r x).symm
  have h := S.regionAt_before_chord (S.chord x)
  rwa [S.chord_chord] at h

variable {S} [Finite S.CurveSide]

/-- **The jump across the curves is the official coboundary with coefficients in `ZMod 2`**, for
every combinatorial map whose vertices are the regions, whose edges are the curves and whose darts
are the sides of the curves. -/
theorem coboundary_apply_eq_curveJump {Φ : Type*}
    (M : CombinatorialMapB S.CurveSide S.TopRegion S.TopNode Φ) (hv : M.vert = S.sideRegion)
    (he : M.edge = sideNode S) (r : S.TopRegion → ZMod 2) (d : S.CurveSide) :
    (CombinatorialMap.coboundary (ZMod 2) M r).1 d = State.curveJump r (M.edge d) := by
  have hflip : M.flip d = otherSide S d :=
    (((M.edge_eq_iff d (otherSide S d)).1 (by rw [he, sideNode_otherSide])).resolve_left
      (otherSide_ne S d)).symm
  have h : (CombinatorialMap.coboundary (ZMod 2) M r).1 d =
      r (M.vert (M.flip d)) - r (M.vert d) := rfl
  rw [h, he, ← add_otherSide_eq_curveJump, hflip, hv, CharTwo.sub_eq_add, add_comm]

omit [Finite S.CurveSide] in
/-- On the sphere every region has a curve at its boundary, as soon as there is a curve. -/
theorem sideRegion_surjective [Fintype C] (hF : F.IsSpherical) [Nonempty S.TopNode] :
    Function.Surjective S.sideRegion := by
  classical
  obtain ⟨x, -⟩ := S.node_surjective (Classical.arbitrary _)
  intro T
  by_contra hT
  have hne (d) : S.sideRegion d ≠ T := fun h => hT ⟨d, h⟩
  have hr (y) : (Pi.single T 1 : S.TopRegion → ZMod 2) (S.regionAt (S.before y)) = 0 :=
    Pi.single_eq_of_ne (hne ⟦y⟧) _
  have h := S.eq_of_forall_before_eq_after hF (Pi.single T 1) (fun y => by
    rw [S.regionAt_after, hr, hr]) T (S.regionAt (S.before x))
  rw [hr, Pi.single_eq_same] at h
  exact one_ne_zero h

/-- On the sphere, as soon as there is a curve, some combinatorial map has the regions as vertices,
the curves as edges and the sides of the curves as darts. -/
theorem exists_regionMap [Fintype C] (hF : F.IsSpherical) [Nonempty S.TopNode] :
    ∃ (Φ : Type u) (M : CombinatorialMapB S.CurveSide S.TopRegion S.TopNode Φ),
      M.vert = S.sideRegion ∧ M.edge = sideNode S := by
  obtain ⟨σ, hσ⟩ := exists_perm_sameCycle_iff S.sideRegion
  refine ⟨Quotient (Perm.SameCycle.setoid (σ⁻¹ * otherSide S)),
    { rot := σ
      flip := otherSide S
      vert := S.sideRegion
      edge := sideNode S
      face := Quotient.mk (Perm.SameCycle.setoid (σ⁻¹ * otherSide S))
      flip_flip := Function.Involutive.toPerm_involutive _
      flip_ne := ?_
      vert_surjective := sideRegion_surjective hF
      edge_surjective := ?_
      face_surjective := Quotient.mk_surjective
      vert_eq_iff := fun d d' => (hσ d d').symm
      edge_eq_iff := ?_
      face_eq_iff := fun _ _ => Quotient.eq }, rfl, rfl⟩
  · exact otherSide_ne S
  · intro γ
    obtain ⟨x, rfl⟩ := S.node_surjective γ
    exact ⟨⟦x⟧, rfl⟩
  · exact sideNode_eq_iff S

end Published3.Links.CurveJump
