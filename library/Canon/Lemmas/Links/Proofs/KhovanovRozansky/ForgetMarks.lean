import Canon.Bridge.Proofs.KhovanovRozansky.HomologyTotal

/-!
# Erasing the marks of a link diagram in two versions

`KhovanovRozansky.LinkMarking.forget` and `Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget`
erase the superfluous marks of a marked link diagram in its complex of matrix factorizations. Both
keep one mark on each arc between two crossings and make the marks there equal. On a component
without crossings the first keeps the odd generator of the arc that closes it and reads the powers
of its marks in the algebra `ℚ[x] / xⁿ` of a circle without marks. The second keeps the odd
generator of the first arc, and one mark.

The chains of a marked diagram are those of its translation
(`Canon.Bridge.KhovanovRozansky.chainEquiv`), and the map that takes the mark left on each circle to
the algebra of the circle (`Canon.Bridge.KhovanovRozansky.projection`) commutes with the
differentials and is bijective on homology. Between these two the erasings agree up to one sign for
the marking: on all chains when each component without crossings has one mark, and on the homology
classes for every number of marks.

## Main results

* `Published.Links.ForgetMarks.exists_forget_eq_add`: on cycles of the factorizations the two
  erasings agree up to a boundary.
* `Published.Links.ForgetMarks.represents_forget`: on homology classes they agree.
* `Published.Links.ForgetMarks.projection_forget_iff`: the markings for which they agree on all
  chains.
-/

noncomputable section

namespace Published.Links.ForgetMarks

open Canon.Bridge.KhovanovRozansky
open _root_.KhovanovRozansky (LinkMarking minimalMarking Represents)
open Canon.LinkHomology.KhovanovRozansky (resolutionParity complexCycles factorizationDifferential)
open Canon.LinkHomology.KhovanovRozansky.LinkMarking (circleRow isOnCircle_circleRow circleRow_get)

/-- Of two choices of an arc on each circle, the projections of a cycle of the factorizations differ
by a boundary. -/
theorem exists_forgetAlong_sub_eq {D : Canon.LinkDiagram}
    {μ : Canon.LinkHomology.KhovanovRozansky.LinkMarking D} (n : ℕ)
    {σ σ' : Fin D.numFreeCircles → Fin μ.arcs.length} (hσ : μ.IsCircleChoice σ)
    (hσ' : μ.IsCircleChoice σ') {v : μ.Chain} (hv : μ.totalDifferential n v = 0) :
    ∃ x, μ.forgetAlong σ' v - μ.forgetAlong σ v = factorizationDifferential n D x := by
  classical
  suffices H : ∀ t : Finset (Fin D.numFreeCircles), ∃ x, μ.forgetAlong (t.piecewise σ' σ) v -
      μ.forgetAlong σ v = factorizationDifferential n D x by
    simpa using H Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert k t hk ih =>
    obtain ⟨x, hx⟩ := ih
    have hch : μ.IsCircleChoice (t.piecewise σ' σ) := fun f => by
      by_cases hf : f ∈ t <;> simp [hf, hσ f, hσ' f]
    obtain ⟨i₀, h₀⟩ := hch k
    obtain ⟨i₁, h₁⟩ := hσ' k
    have h := Canon.LinkHomology.KhovanovRozansky.LinkMarking.forgetAlong_update_sub n hch h₀ h₁ hv
    rw [Finset.piecewise_insert, ← sub_add_sub_cancel _ (μ.forgetAlong (t.piecewise σ' σ) v), hx, h,
      ← map_add]
    exact ⟨_, rfl⟩

variable {X : Σ P : Diagram.PD, P.Orientation} {m : LinkMarking X} (n : ℕ) (hm : AllLoopsMarked m)

/-- On a component without crossings the arc that closes it is the first one exactly when the
component has one mark. -/
theorem closingChoice_eq_circleRow_iff (l : Fin X.1.loops) :
    closingChoice hm l = circleRow (toLinkMarking X.2 m) hm l ↔ m.loopMarks l = 1 := by
  have h := arcs_closingChoice hm l
  have h' := congrArg Prod.snd (circleRow_get (toLinkMarking X.2 m) hm l)
  constructor
  · intro e
    rw [e, h'] at h
    have := congrArg Fin.val
      (eq_of_heq (Sigma.mk.inj (Sum.inr_injective (MvPolynomial.X_injective h))).2)
    have h0 := hm l
    simp at this
    omega
  · intro e
    refine Canon.LinkHomology.KhovanovRozansky.LinkMarking.arc_ext _ (h.trans (Eq.trans ?_ h'.symm))
    refine congrArg MvPolynomial.X (congrArg Sum.inr (Sigma.ext rfl (heq_of_eq (Fin.ext ?_))))
    show m.loopMarks l - 1 = 0
    rw [e]

/-- Erasing marks by `KhovanovRozansky.LinkMarking.forget` agrees with erasing them by
`Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget` on the cycles of the factorizations, up to
a boundary and one sign for the marking, when all components without crossings are marked. -/
theorem exists_forget_eq_add {v : m.Chain n} (hv : m.factorDifferential n v = 0) :
    ∃ x, closingSign m • m.forget n v =
      projection X n ((toLinkMarking X.2 m).forget hm (chainEquiv m n hm v)) +
        (minimalMarking X).factorDifferential n x := by
  obtain ⟨x, hx⟩ := exists_forgetAlong_sub_eq n (isOnCircle_circleRow (toLinkMarking X.2 m) hm)
    (isCircleChoice_closingChoice hm) (v := chainEquiv m n hm v)
    ((chainEquiv_factorDifferential m n hm v).symm.trans (by rw [hv, map_zero]))
  refine ⟨projection X n x, ?_⟩
  rw [← projection_factorizationDifferential, ← hx, ← map_add, ← projection_forgetAlong n hm v]
  exact congrArg _ (add_sub_cancel _ _).symm

/-- **Erasing marks agrees on homology.** Let all components without crossings of a link diagram be
marked. The class that a cycle of the marked diagram represents after
`KhovanovRozansky.LinkMarking.forget` is, up to one sign for the marking, the class that it
represents after `Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget`, carried over by the
isomorphism of the two link homologies. -/
theorem represents_forget {i j : ℤ} {v : m.Chain n}
    (h : m.IsCycle n (resolutionParity (X.1.toLinkDiagram X.2)) i j v) :
    ∃ w : complexCycles n (X.1.toLinkDiagram X.2) i j,
      (w : Canon.LinkHomology.KhovanovRozansky.CubeChain _) =
        (toLinkMarking X.2 m).forget hm (chainEquiv m n hm v) ∧
      Represents n X (resolutionParity (X.1.toLinkDiagram X.2)) i j (m.forget n v)
        ((closingSign m : ℚ) • homologyEquiv n X i j (Submodule.Quotient.mk w)) :=
  ⟨⟨_, translatedForget_mem_complexCycles n hm h⟩, rfl, exists_represents_forget hm h⟩

/-- When a component without crossings has several marks, there is a chain that only one of the two
versions of erasing marks takes to zero. -/
theorem exists_forget_ne (hn : 0 < n) {l : Fin X.1.loops} (hl : m.loopMarks l ≠ 1) :
    ∃ v : m.Chain n, m.forget n v ≠ 0 ∧
      (toLinkMarking X.2 m).forget hm (chainEquiv m n hm v) = 0 := by
  classical
  let μ₀ : (minimalMarking X).Index n
    | .inl _ => ((false, Sum.inl 0) : Bool × (Fin 2 ⊕ Fin 2))
    | .inr (.inl _) => (0 : Fin 2)
    | .inr (.inr _) => (⟨0, hn⟩ : Fin n)
  have hμ₀ : _root_.KhovanovRozansky.LinkMarking.loopExponent n μ₀ = 0 := by
    simp [_root_.KhovanovRozansky.LinkMarking.loopExponent, μ₀]
  refine ⟨Finsupp.single (m.survivor n hm μ₀) 1, fun h => ?_, ?_⟩
  · have h' := DFunLike.congr_fun h μ₀
    rw [_root_.KhovanovRozansky.LinkMarking.forget_apply hm, Finsupp.single_eq_same, map_one,
      hμ₀] at h'
    simp at h'
  · funext s S
    show (toLinkMarking X.2 m).collapse (orderSign m n ((chainIndexEquiv m n hm).symm (s, _)) •
      ringEquiv m (Finsupp.single (m.survivor n hm μ₀) 1
        ((chainIndexEquiv m n hm).symm (s, _)))) = 0
    rw [Finsupp.single_apply, if_neg, map_zero, smul_zero, map_zero]
    intro e
    have he := congrArg Prod.snd ((Equiv.eq_symm_apply _).1 e)
    obtain ⟨a, ha⟩ : ∃ a, arcEquiv m a = closingChoice hm l := ⟨_, rfl⟩
    have hmem : markedArcRow m a ∈ (chainState m n (m.survivor n hm μ₀)).2 :=
      (markedArcRow_mem_chainState m n).2 (if_pos ((isClosingArc_iff hm a).2 ⟨l, ha.symm⟩))
    rw [show (chainState m n (m.survivor n hm μ₀)).2 = _ from he] at hmem
    obtain ⟨r, -, hr⟩ := Finset.mem_image.1 hmem
    replace hr : (toLinkMarking X.2 m).keptAlong (circleRow (toLinkMarking X.2 m) hm) r =
      Fin.natAdd _ (closingChoice hm l) := hr.trans (congrArg (Fin.natAdd _) ha)
    induction r using Fin.addCases with
    | left r =>
      rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_castAdd] at hr
      have h₁ := congrArg Fin.val hr
      have h₂ := r.2
      have h₃ : (Canon.VirtualTangleDiagram.ofLinkDiagram (X.1.toLinkDiagram X.2)).numCrossings =
        (X.1.toLinkDiagram X.2).numCrossings := rfl
      simp only [Fin.val_castAdd, Fin.val_natAdd] at h₁
      omega
    | right k =>
      rw [Canon.LinkHomology.KhovanovRozansky.LinkMarking.keptAlong_natAdd] at hr
      have hk := (Fin.natAdd_inj _).1 hr
      obtain rfl : k = l := (isOnCircle_circleRow (toLinkMarking X.2 m) hm k).eq
        (hk ▸ isCircleChoice_closingChoice hm l)
      exact hl ((closingChoice_eq_circleRow_iff hm k).1 hk.symm)

/-- `KhovanovRozansky.LinkMarking.forget` and
`Canon.LinkHomology.KhovanovRozansky.LinkMarking.forget` agree on all chains, up to one sign for the
marking, exactly when each component without crossings has one mark. -/
theorem projection_forget_iff (hn : 0 < n) :
    (∀ v, projection X n ((toLinkMarking X.2 m).forget hm (chainEquiv m n hm v)) =
      closingSign m • m.forget n v) ↔ ∀ l, m.loopMarks l = 1 := by
  constructor
  · intro h l
    by_contra hl
    obtain ⟨v, hv, hv'⟩ := exists_forget_ne n hm hn hl
    have e := congrArg (closingSign m • ·) (h v)
    simp only [hv', map_zero, smul_zero, smul_smul, closingSign_mul_self, one_smul] at e
    exact hv e.symm
  · intro h v
    rw [← projection_forgetAlong n hm v,
      funext fun l => (closingChoice_eq_circleRow_iff hm l).2 (h l)]
    rfl

end Published.Links.ForgetMarks
