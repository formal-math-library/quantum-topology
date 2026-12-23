/-
The programs of the third move in the local model.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelChecks
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceThirdModelSection

/-!
# The chains of the third move

From the top of each of two adjacent triangles a step of the model goes down to its triple edge and
back, and three steps join the two triple edges.  The conditions under which their maps are
involutions and tell the kernels at the tops apart are decided here, in packed numbers.

* `GlFoam.BraidModel.tripleStep`, `GlFoam.BraidModel.edgeStep`,
  `GlFoam.BraidModel.retractSteps`: the steps.
* `GlFoam.BraidModel.chainFits_programs`: where they lead.
* `GlFoam.BraidModel.isRoundTrip_tripleStep`, `GlFoam.BraidModel.isRoundTrip_edgeStep`: the
  involutions.
* `GlFoam.BraidModel.isJointlyInjective_top`: the tops.
-/

namespace GlFoam.BraidModel

/-- The state with thick edges at the first triangle, or at the second. -/
def topState (l : Bool) : ℕ :=
  if l then 7 else 14

/-- Down from the top of a triangle to its triple edge. -/
def tripleStep (l : Bool) : Step :=
  if l then (digonStep true).back
  else ⟨[(7, false), (18, true), (10, true), (8, true), (11, true), (20, true), (14, false),
    (19, false)], 1, false⟩

/-- The web with the triple edge of a triangle. -/
def tripleWeb (l : Bool) : List ℕ :=
  (tripleStep l).web (stateWeb (topState l))

/-- The three steps from the first triple edge to the second. -/
def edgeStep : Fin 3 → Step
  | 0 => ⟨[(7, false), (18, true), (10, true), (8, true), (11, true), (20, true), (12, true),
      (15, true), (13, false), (19, false)], 1, false⟩
  | 1 => ⟨(digonStep true).walk, 2, false⟩
  | 2 => ⟨[(2, false), (1, true), (16, true), (4, true), (18, true), (10, true), (17, false),
      (0, false)], 1, true⟩

/-- Down at the middle crossing of a triangle, through the pinch and down at the last. -/
def retractSteps (l : Bool) : List Step :=
  [⟨squareWalk (if l then 1 else 2), 1, true⟩, digonStep l, (digonStep l).back,
    ⟨squareWalk (if l then 2 else 3), 1, true⟩]

/-- The web with the triple edge of a triangle, packed. -/
def packedTriple (l : Bool) : ℕ :=
  bif l then 0x111111112020011120211032102 else 0x111111202111002220301020011

/-- The packed webs with the triple edges. -/
theorem unpack_packedTriple : ∀ l, unpack (packedTriple l) = tripleWeb l := by
  have h : ∀ l, topState l < 16 ∧
      leadsTo [tripleStep l] (packedState (topState l)) (packedTriple l) = true := by
    decide +kernel
  exact fun l => (leads_of_unpack (unpack_packedState _ (h l).1) rfl (h l).2).2.symm

/-- The steps fit. -/
theorem chainFits_programs :
    (∀ l, chainFits [tripleStep l] (stateWeb (topState l)) = true ∧
      chainFits [(tripleStep l).back] (tripleWeb l) = true ∧
      lastWeb [(tripleStep l).back] (tripleWeb l) = stateWeb (topState l) ∧
      chainFits (retractSteps l) (stateWeb (topState l)) = true) ∧
    chainFits [edgeStep 0, edgeStep 1, edgeStep 2] (tripleWeb true) = true ∧
    lastWeb [edgeStep 0, edgeStep 1, edgeStep 2] (tripleWeb true) = tripleWeb false ∧
    chainFits [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back] (tripleWeb false) = true ∧
    lastWeb [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back] (tripleWeb false) =
      tripleWeb true := by
  have top : ∀ l, topState l < 16 ∧
      leadsTo [tripleStep l] (packedState (topState l)) (packedTriple l) = true ∧
      leadsTo [(tripleStep l).back] (packedTriple l) (packedState (topState l)) = true ∧
      leadsTo (retractSteps l) (packedState (topState l)) (packedState (if l then 1 else 2)) =
        true := by
    decide +kernel
  have T := unpack_packedTriple
  have A := leads_of_unpack (T true) (T false) (P := [edgeStep 0, edgeStep 1, edgeStep 2])
    (by decide +kernel)
  have B := leads_of_unpack (T false) (T true)
    (P := [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back]) (by decide +kernel)
  refine ⟨fun l => ?_, A.1, A.2, B⟩
  obtain ⟨hs, h₁, h₂, h₃⟩ := top l
  have S := unpack_packedState _ hs
  have C := leads_of_unpack (T l) S h₂
  exact ⟨(leads_of_unpack S (T l) h₁).1, C.1, C.2, (leads_of_unpack S rfl h₃).1⟩

/-- The walks of the steps go both ways. -/
theorem goesBothWays_programs :
    (∀ l, ∀ t ∈ [tripleStep l, (tripleStep l).back] ++ retractSteps l, t.GoesBothWays) ∧
      ∀ i, (edgeStep i).GoesBothWays ∧ (edgeStep i).back.GoesBothWays := by
  decide +kernel

/-- A packed round trip fits and is one. -/
theorem isRoundTrip_of_leadsTo {P : List Step} {w : ℕ} {g : List ℕ} (hg : unpack w = g)
    (h : (leadsTo P w w && quickTrip w P) = true) :
    chainFits P g = true ∧ isRoundTrip g P = true := by
  subst hg
  rw [Bool.and_eq_true] at h
  exact (of_leadsTo h.1).imp_right fun e => isRoundTrip_of_quickTrip e h.2

/-- **Up from a triple edge and down again is a round trip.** -/
theorem isRoundTrip_tripleStep : ∀ l,
    chainFits [(tripleStep l).back, tripleStep l] (tripleWeb l) = true ∧
      isRoundTrip (tripleWeb l) [(tripleStep l).back, tripleStep l] = true := by
  refine fun l => isRoundTrip_of_leadsTo (unpack_packedTriple l) ?_
  revert l
  decide +kernel

/-- **The way between the triple edges and the way back are round trips**, in both orders. -/
theorem isRoundTrip_edgeStep :
    (chainFits [edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back, (edgeStep 1).back,
        (edgeStep 0).back] (tripleWeb true) = true ∧
      isRoundTrip (tripleWeb true) [edgeStep 0, edgeStep 1, edgeStep 2, (edgeStep 2).back,
        (edgeStep 1).back, (edgeStep 0).back] = true) ∧
    chainFits [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back, edgeStep 0, edgeStep 1,
        edgeStep 2] (tripleWeb false) = true ∧
      isRoundTrip (tripleWeb false) [(edgeStep 2).back, (edgeStep 1).back, (edgeStep 0).back,
        edgeStep 0, edgeStep 1, edgeStep 2] = true :=
  ⟨isRoundTrip_of_leadsTo (unpack_packedTriple true) (by decide +kernel),
    isRoundTrip_of_leadsTo (unpack_packedTriple false) (by decide +kernel)⟩

/-- **Down to the triple edge and down through the pinch tell vectors at a top apart.** -/
theorem isJointlyInjective_top : ∀ l,
    isJointlyInjective (stateWeb (topState l)) [tripleStep l] (retractSteps l) = true := by
  have h : ∀ l, topState l < 16 ∧
      quickJoint (packedState (topState l)) [tripleStep l] (retractSteps l) = true := by
    decide +kernel
  exact fun l => unpack_packedState _ (h l).1 ▸ isJointlyInjective_of_quickJoint (h l).2

end GlFoam.BraidModel
