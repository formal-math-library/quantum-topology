/-
The contraction over the suspended tetrahedral graph, summed over the colours.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.EdgeVectors
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SuspendedTetrahedron.Frame

/-!
# The sum over the colours of the suspended tetrahedral graph

The contraction over the suspended tetrahedral graph is a product of two tetrahedral symbols, one
for each apex, summed over dual families along the four edges between them.  With the dimensions of
the colours and summed over all colours it is the cube of the dimension of the category.

## Main results

* `FurtherTheory.SuspendedTetrahedron.vertexEdgeFactor_eq`: the contraction for given colours.
* `FurtherTheory.SuspendedTetrahedron.sum_vertexEdgeFactor`: the sum over the colours.
-/

noncomputable section

namespace FurtherTheory.SuspendedTetrahedron

open CategoryTheory MonoidalCategory TensorCat TensorCat.Shadow TensorNetwork ShadowFrames
  TetrahedralSymbol
  Geometry.SimplicialComplex Geometry.SimplicialComplex.TriangleModel
  Geometry.SimplicialComplex.ShadowModels

universe w v u

/-- The number of the edge between two corners of the tetrahedron. -/
def pairIndex : Fin 4 → Fin 4 → Fin 6 :=
  ![![0, 2, 0, 1], ![2, 0, 4, 3], ![0, 4, 0, 5], ![1, 3, 5, 0]]

/-- The leg from one corner to another at the apex `0`. -/
def apexLeg {ι : Type*} (φ : Fin 6 → ι) (i j : Fin 4) : ι × Bool :=
  (φ (pairIndex i j), decide (i < j))

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
  {T : Geometry.SimplicialComplex ℝ E} {p : Fin 6 → E} (h : IsListed T suspensionTriangles p)
  {ι : Type*} {col : Finset E → ι} {φ : Fin 6 → ι}

section Legs

variable (hcol : ∀ t ∈ suspensionTriangles, col (t.image p) = φ (edgeIndex t))

include hcol

/-- The legs at the apex `0`. -/
theorem germLeg_apex_zero (j : Fin 4) (l : Fin 3) :
    germLeg (regionOrientation h) col (p 0) (p (ring j))
      ((mirrorFrame h).side (p 0) (p (ring j)) l) = apexLeg φ j (planarTarget j l) := by
  have e : (mirrorFrame h).side (p 0) (p (ring j)) l = p (mirrorSide 0 (ring j) l) := by
    simp only [mirrorFrame, IsListed.frame, h.number_apply]
  rw [e, germLeg_eq h hcol (by clear e; revert j l; decide +kernel)]
  have e' : ∀ j l, edgeIndex {0, ring j, mirrorSide 0 (ring j) l} = pairIndex j (planarTarget j l) ∧
      decide (suspensionSign ![0, ring j, mirrorSide 0 (ring j) l] = 1) =
        decide (j < planarTarget j l) := by decide +kernel
  rw [(e' j l).1, (e' j l).2, apexLeg]

/-- The legs between the apexes, at the edges to the apex `5`. -/
theorem germLeg_ring (j : Fin 4) (l : Fin 3) :
    germLeg (regionOrientation h) col (p (ring j)) (p 5)
      ((mirrorFrame h).side (p (ring j)) (p 5) l) = apexLeg φ j (planarTarget j l) := by
  have e : (mirrorFrame h).side (p (ring j)) (p 5) l = p (mirrorSide (ring j) 5 l) := by
    simp only [mirrorFrame, IsListed.frame, h.number_apply]
  rw [e, germLeg_eq h hcol (by clear e; revert j l; decide +kernel)]
  have e' : ∀ j l, edgeIndex {ring j, 5, mirrorSide (ring j) 5 l} =
      pairIndex j (planarTarget j l) ∧ decide (suspensionSign
        ![ring j, 5, mirrorSide (ring j) 5 l] = 1) = decide (j < planarTarget j l) := by
    decide +kernel
  rw [(e' j l).1, (e' j l).2, apexLeg]

/-- The legs at the apex `5`, away from the last corner. -/
theorem germLeg_apex_five {j : Fin 4} (hj : j ≠ 3) (l : Fin 3) :
    germLeg (regionOrientation h) col (p 5) (p (ring j))
      ((mirrorFrame h).side (p 5) (p (ring j)) l) =
        negLeg (apexLeg φ j (planarTarget j l.rev)) := by
  have e : (mirrorFrame h).side (p 5) (p (ring j)) l = p (mirrorSide 5 (ring j) l) := by
    simp only [mirrorFrame, IsListed.frame, h.number_apply]
  rw [e, germLeg_eq h hcol (by clear e hj; revert j l; decide +kernel)]
  have e' : ∀ j l, j ≠ 3 → edgeIndex {5, ring j, mirrorSide 5 (ring j) l} =
      pairIndex j (planarTarget j l.rev) ∧ decide (suspensionSign
        ![5, ring j, mirrorSide 5 (ring j) l] = 1) = !decide (j < planarTarget j l.rev) := by
    decide +kernel
  rw [(e' j l hj).1, (e' j l hj).2, apexLeg, negLeg]

end Legs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {k : Type w} [Field k] [Preadditive C] [Linear k C]
  {θ : 𝟭 C ≅ 𝟭 C} {V : ι → C} {r : ι → k} {K : Type*}
  (u : ∀ x y z : ι × Bool, K → multiplicitySpace V x y z)
  (u' : ∀ x y z : ι × Bool, K → multiplicitySpace V (negLeg z) (negLeg y) (negLeg x))

omit [BraidedCategory C] in
theorem recast_family {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z')
    (m : K) : (recast V (u x y z m) : multiplicitySpace V x' y' z') = u x' y' z' m := by
  subst hx hy hz
  exact recast_self V _

omit [BraidedCategory C] in
theorem recast_dual_family {x y z x' y' z' : ι × Bool} (hx : x = x') (hy : y = y') (hz : z = z')
    (m : K) :
    (recast V (u' x y z m) : multiplicitySpace V (negLeg z') (negLeg y') (negLeg x')) =
      u' x' y' z' m := by
  subst hx hy hz
  exact recast_self V _

variable (r col) in
/-- The vectors of the germs for a member of each family at each edge. -/
abbrev germs (P : FirstEnds (mirrorFrame h) → K) (w x : E) :
    germSpace V (regionOrientation h) (mirrorFrame h) col w x :=
  germVectorOf k V r (regionOrientation h) (mirrorFrame h) col (fun e => u _ _ _ (P e))
    (fun e => u' _ _ _ (P e)) w x

section Vectors

variable (hcol : ∀ t ∈ suspensionTriangles, col (t.image p) = φ (edgeIndex t))

include hcol

/-- The vectors at the apex `0`. -/
theorem recast_germs_zero (P : FirstEnds (mirrorFrame h) → K) (j : Fin 4) :
    (recast V (germs (k := k) h col r u u' P (p 0) (p (ring j))) :
      multiplicitySpace V (apexLeg φ j (planarTarget j 0)) (apexLeg φ j (planarTarget j 1))
        (apexLeg φ j (planarTarget j 2))) = u _ _ _ (P (edge h (.inl j))) :=
  (congrArg (recast V) (germVectorOf_first _ _ (edge h (.inl j)))).trans <|
    recast_family u (germLeg_apex_zero h hcol j 0) (germLeg_apex_zero h hcol j 1)
      (germLeg_apex_zero h hcol j 2) _

/-- The vectors between the apexes at the edges to `5`. -/
theorem recast_germs_ring_five (P : FirstEnds (mirrorFrame h) → K) (j : Fin 4) :
    (recast V (germs (k := k) h col r u u' P (p (ring j)) (p 5)) :
      multiplicitySpace V (apexLeg φ j (planarTarget j 0)) (apexLeg φ j (planarTarget j 1))
        (apexLeg φ j (planarTarget j 2))) = u _ _ _ (P (edge h (.inr j))) :=
  (congrArg (recast V) (germVectorOf_first _ _ (edge h (.inr j)))).trans <|
    recast_family u (germLeg_ring h hcol j 0) (germLeg_ring h hcol j 1) (germLeg_ring h hcol j 2) _

omit hcol in
/-- The listings of the frame. -/
theorem side_mirrorFrame (i j : Fin 6) :
    (mirrorFrame h).side (p i) (p j) = fun l => p (mirrorSide i j l) := by
  ext l
  simp only [mirrorFrame, IsListed.frame, h.number_apply]

/-- The vectors between the apexes at the edges to `0`. -/
theorem recast_germs_ring_zero (P : FirstEnds (mirrorFrame h) → K) (j : Fin 4) :
    (recast V (germs (k := k) h col r u u' P (p (ring j)) (p 0)) :
      multiplicitySpace V (negLeg (apexLeg φ j (planarTarget j 2)))
        (negLeg (apexLeg φ j (planarTarget j 1))) (negLeg (apexLeg φ j (planarTarget j 0)))) =
      u' _ _ _ (P (edge h (.inl j))) := by
  refine (recast_germVectorOf_second _ _ (edge h (.inl j)) ?_).trans ?_
  · simp only [edge, side_mirrorFrame]
    ext l
    fin_cases l <;> exact congrArg p (by revert j; decide +kernel)
  · exact recast_dual_family u' (germLeg_apex_zero h hcol j 0) (germLeg_apex_zero h hcol j 1)
      (germLeg_apex_zero h hcol j 2) _

/-- The vectors at the apex `5` that are listed in the opposite order. -/
theorem recast_germs_five (P : FirstEnds (mirrorFrame h) → K) {j : Fin 4} (hj : j ≠ 3) :
    (recast V (germs (k := k) h col r u u' P (p 5) (p (ring j))) :
      multiplicitySpace V (negLeg (apexLeg φ j (planarTarget j 2)))
        (negLeg (apexLeg φ j (planarTarget j 1))) (negLeg (apexLeg φ j (planarTarget j 0)))) =
      u' _ _ _ (P (edge h (.inr j))) := by
  refine (recast_germVectorOf_second _ _ (edge h (.inr j)) ?_).trans ?_
  · simp only [edge, side_mirrorFrame]
    ext l
    fin_cases l <;> exact congrArg p (by revert j; decide +kernel)
  · exact recast_dual_family u' (germLeg_ring h hcol j 0) (germLeg_ring h hcol j 1)
      (germLeg_ring h hcol j 2) _

/-- The last vector at the apex `5`. -/
theorem recast_germs_five_three (P : FirstEnds (mirrorFrame h) → K) :
    (recast V (germs (k := k) h col r u u' P (p 5) (p (ring 3))) :
      multiplicitySpace V (negLeg (apexLeg φ 3 2)) (negLeg (apexLeg φ 3 0))
        (negLeg (apexLeg φ 3 1))) =
      swapFirst k V r (swapLast k V r (u' (apexLeg φ 3 2) (apexLeg φ 3 1) (apexLeg φ 3 0)
        (P (edge h (.inr 3))))) := by
  refine (recast_germVectorOf_second_turn _ _ (edge h (.inr 3)) ?_).trans ?_
  · simp only [edge, side_mirrorFrame]
    ext l
    fin_cases l <;> exact congrArg p (by decide +kernel)
  · have key : ∀ {x y z x' y' z' : ι × Bool} (_ : x = x') (_ : y = y') (_ : z = z') (m : K),
        (recast V (swapFirst k V r (swapLast k V r (u' x y z m))) :
          multiplicitySpace V (negLeg x') (negLeg z') (negLeg y')) =
            swapFirst k V r (swapLast k V r (u' x' y' z' m)) := by
      rintro x y z _ _ _ rfl rfl rfl m
      exact recast_self V _
    exact key (germLeg_ring h hcol 3 0) (germLeg_ring h hcol 3 1) (germLeg_ring h hcol 3 2) _

omit hcol in
/-- The numberings of the frame. -/
theorem quadNumbering_mirrorFrame (i : Fin 6) :
    (mirrorFrame h).quadNumbering (p i) = fun q => p (mirrorQuad i q) := by
  ext q
  simp only [mirrorFrame, IsListed.frame, h.number_apply]

/-- The value at the apex `0`. -/
theorem quadValueOf_zero (P : FirstEnds (mirrorFrame h) → K) :
    quadValueOf k θ V (regionOrientation h) (mirrorFrame h) col (germs (k := k) h col r u u' P)
        (p 0) =
      normalisedSixJ k θ V (u (φ 0, true) (φ 1, true) (φ 2, true) (P (edge h (.inl 0))))
        (u (φ 2, false) (φ 3, true) (φ 4, true) (P (edge h (.inl 1))))
        (u (φ 4, false) (φ 5, true) (φ 0, false) (P (edge h (.inl 2))))
        (u (φ 5, false) (φ 3, false) (φ 1, false) (P (edge h (.inl 3)))) := by
  refine (quadValueOf_eq _ (quadNumbering_mirrorFrame h 0) (germLeg_apex_zero h hcol 0 0)
    (germLeg_apex_zero h hcol 0 1) (germLeg_apex_zero h hcol 0 2) (germLeg_apex_zero h hcol 1 1)
    (germLeg_apex_zero h hcol 1 2) (germLeg_apex_zero h hcol 2 1)).trans ?_
  congr 1
  exacts [recast_germs_zero h u u' hcol P 0, recast_germs_zero h u u' hcol P 1,
    recast_germs_zero h u u' hcol P 2, recast_germs_zero h u u' hcol P 3]

/-- The value at the apex `5`. -/
theorem quadValueOf_five (P : FirstEnds (mirrorFrame h) → K) :
    quadValueOf k θ V (regionOrientation h) (mirrorFrame h) col (germs (k := k) h col r u u' P)
        (p 5) =
      normalisedSixJ k θ V (u' (φ 2, false) (φ 3, true) (φ 4, true) (P (edge h (.inr 1))))
        (u' (φ 0, true) (φ 1, true) (φ 2, true) (P (edge h (.inr 0))))
        (u' (φ 4, false) (φ 5, true) (φ 0, false) (P (edge h (.inr 2))))
        (swapFirst k V r (swapLast k V r
          (u' (φ 5, false) (φ 3, false) (φ 1, false) (P (edge h (.inr 3)))))) := by
  refine (quadValueOf_eq _ (quadNumbering_mirrorFrame h 5)
    (germLeg_apex_five h hcol (j := 1) (by decide) 0)
    (germLeg_apex_five h hcol (j := 1) (by decide) 1)
    (germLeg_apex_five h hcol (j := 1) (by decide) 2)
    (germLeg_apex_five h hcol (j := 0) (by decide) 1)
    (germLeg_apex_five h hcol (j := 0) (by decide) 2)
    (germLeg_apex_five h hcol (j := 2) (by decide) 1)).trans ?_
  congr 1
  exacts [recast_germs_five h u u' hcol P (j := 1) (by decide),
    recast_germs_five h u u' hcol P (j := 0) (by decide),
    recast_germs_five h u u' hcol P (j := 2) (by decide), recast_germs_five_three h u u' hcol P]

/-- The values between the apexes. -/
theorem pairValueOf_ring (P : FirstEnds (mirrorFrame h) → K) (j : Fin 4) :
    pairValueOf k θ V (regionOrientation h) (mirrorFrame h) col (germs (k := k) h col r u u' P)
        (p (ring j)) =
      multiplicityPairing k θ V (u (apexLeg φ j (planarTarget j 0)) (apexLeg φ j (planarTarget j 1))
          (apexLeg φ j (planarTarget j 2)) (P (edge h (.inr j))))
        (u' (apexLeg φ j (planarTarget j 0)) (apexLeg φ j (planarTarget j 1))
          (apexLeg φ j (planarTarget j 2)) (P (edge h (.inl j)))) := by
  have e : (mirrorFrame h).pairNumbering (p (ring j)) = fun q => p (![5, 0] q) := by
    ext q
    simp only [mirrorFrame, IsListed.frame]
  refine (pairValueOf_eq _ e (germLeg_ring h hcol j)).trans ?_
  congr 1
  exacts [recast_germs_ring_five h u u' hcol P j, recast_germs_ring_zero h u u' hcol P j]

end Vectors

section Sum

/-- A sum over choices, the first one apart. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] [Fintype K] {n : ℕ} (g : (Fin (n + 1) → K) → M) :
    ∑ a, g a = ∑ p, ∑ a, g (Matrix.vecCons p a) := by
  rw [← (Fin.consEquiv fun _ => K).sum_comp, Fintype.sum_prod_type]
  rfl

/-- A sum over four choices. -/
theorem sum_four {M : Type*} [AddCommMonoid M] [Fintype K] (g : (Fin 4 → K) → M) :
    ∑ a, g a = ∑ p, ∑ q, ∑ s, ∑ t, g ![p, q, s, t] := by
  simp only [sum_cons, Fintype.sum_unique]
  rfl

/-- A sum over the choices on two parts. -/
theorem sum_parts {M X A B : Type*} [AddCommMonoid M] [Fintype K] [Fintype X] [DecidableEq X]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] (e : A ⊕ B ≃ X)
    (g : (A → K) → (B → K) → M) :
    ∑ P : X → K, g (fun a => P (e (.inl a))) (fun b => P (e (.inr b))) = ∑ m, ∑ q, g q m := by
  rw [← (e.arrowCongr (Equiv.refl K)).sum_comp,
    ← (Equiv.sumArrowEquivProdArrow A B K).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C]
  (hcol : ∀ t ∈ suspensionTriangles, col (t.image p) = φ (edgeIndex t)) [Fintype K]
  (hθ : IsRibbon θ) (hr : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (h0 : ∀ i, r i ≠ 0)
  (hu : ∀ x y z, IsDualPair (pairForm k (tripleCap (legPairing θ V x) (legPairing θ V y)
    (legPairing θ V z))) (u x y z) (u' x y z))

include hu in
/-- The pairings between the apexes carry the vectors of one apex to the other. -/
theorem sum_multiplicityPairing_mul {a b c d e f : ι × Bool} (m : Fin 4 → K) :
    ∑ q : Fin 4 → K, (multiplicityPairing k θ V (u a b c (m 0)) (u' a b c (q 0)) *
        multiplicityPairing k θ V (u (negLeg c) d e (m 1)) (u' (negLeg c) d e (q 1)) *
        multiplicityPairing k θ V (u (negLeg e) f (negLeg a) (m 2))
          (u' (negLeg e) f (negLeg a) (q 2)) *
        multiplicityPairing k θ V (u (negLeg f) (negLeg d) (negLeg b) (m 3))
          (u' (negLeg f) (negLeg d) (negLeg b) (q 3))) *
        normalisedSixJ k θ V (u a b c (q 0)) (u (negLeg c) d e (q 1))
          (u (negLeg e) f (negLeg a) (q 2)) (u (negLeg f) (negLeg d) (negLeg b) (q 3)) =
      normalisedSixJ k θ V (u a b c (m 0)) (u (negLeg c) d e (m 1))
        (u (negLeg e) f (negLeg a) (m 2)) (u (negLeg f) (negLeg d) (negLeg b) (m 3)) := by
  rw [sum_four]
  simp only [Matrix.cons_val, multiplicityPairing_eq_pairForm,
    sum_mul_apply (hu _ _ _) (isLinearMap_normalisedSixJ_fourth V θ _ _ _),
    sum_mul_apply (hu _ _ _) (isLinearMap_normalisedSixJ_third V θ _ _ _),
    sum_mul_apply (hu _ _ _) (isLinearMap_normalisedSixJ_second V θ _ _ _)]
  simpa only [one_mul] using sum_mul_apply (hu _ _ _)
    (isLinearMap_normalisedSixJ_first V θ _ _ _) 1 (u a b c (m 0))

include hcol hθ hr h0 hu in
/-- **The contraction over the suspended tetrahedral graph** of two tetrahedral symbols. -/
theorem vertexEdgeFactor_eq :
    vertexEdgeFactor k θ V r (regionOrientation h) (mirrorFrame h) col =
      ∑ p, ∑ q, ∑ s, ∑ t,
        normalisedSixJ k θ V (u (φ 0, true) (φ 1, true) (φ 2, true) p)
          (u (φ 2, false) (φ 3, true) (φ 4, true) q) (u (φ 4, false) (φ 5, true) (φ 0, false) s)
            (u (φ 5, false) (φ 3, false) (φ 1, false) t) *
          normalisedSixJ k θ V (u' (φ 2, false) (φ 3, true) (φ 4, true) q)
            (u' (φ 0, true) (φ 1, true) (φ 2, true) p)
              (u' (φ 4, false) (φ 5, true) (φ 0, false) s)
                (turn θ (u' (φ 5, false) (φ 3, false) (φ 1, false) t ≫
                  (α_ (V (φ 1)) (V (φ 3)) (V (φ 5))).inv)) := by
  let _ := Fintype.ofBijective _ (edge_bijective h)
  let _ := Fintype.ofBijective _ (node_bijective h)
  let n := Equiv.ofBijective _ (edge_bijective h)
  rw [vertexEdgeFactor_eq_sum (fun _ _ => ncard_branches_of_isSingularEdge h)
    (fun e => u _ _ _) (fun e => u' _ _ _) fun e => hu _ _ _]
  let A := fun q : Fin 4 → K =>
    normalisedSixJ k θ V (u (φ 0, true) (φ 1, true) (φ 2, true) (q 0))
      (u (φ 2, false) (φ 3, true) (φ 4, true) (q 1)) (u (φ 4, false) (φ 5, true) (φ 0, false) (q 2))
      (u (φ 5, false) (φ 3, false) (φ 1, false) (q 3))
  let B := fun m : Fin 4 → K =>
    normalisedSixJ k θ V (u' (φ 2, false) (φ 3, true) (φ 4, true) (m 1))
      (u' (φ 0, true) (φ 1, true) (φ 2, true) (m 0))
      (u' (φ 4, false) (φ 5, true) (φ 0, false) (m 2))
      (swapFirst k V r (swapLast k V r (u' (φ 5, false) (φ 3, false) (φ 1, false) (m 3))))
  let G := fun q m : Fin 4 → K => (∏ j : Fin 4, multiplicityPairing k θ V
    (u (apexLeg φ j (planarTarget j 0)) (apexLeg φ j (planarTarget j 1))
      (apexLeg φ j (planarTarget j 2)) (m j))
    (u' (apexLeg φ j (planarTarget j 0)) (apexLeg φ j (planarTarget j 1))
      (apexLeg φ j (planarTarget j 2)) (q j))) * (A q * B m)
  have hP : ∀ P : FirstEnds (mirrorFrame h) → K,
      ∏ n, nodeValue k θ V (regionOrientation h) (mirrorFrame h) col
        (germs (k := k) h col r u u' P) n =
          G (fun j => P (n (.inl j))) (fun j => P (n (.inr j))) := by
    intro P
    rw [← (node_bijective h).prod_comp, Fintype.prod_sum_type, Fin.prod_univ_two]
    simp only [node, nodeValue, pairValueOf_ring h u u' hcol]
    exact congrArg _ (congrArg₂ _ (quadValueOf_zero h u u' hcol P) (quadValueOf_five h u u' hcol P))
  refine (Finset.sum_congr rfl fun P _ => hP P).trans ((sum_parts n G).trans ?_)
  have hG : ∀ m, ∑ q, G q m = A m * B m := fun m => by
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) ((Finset.sum_mul ..).symm.trans
      (congrArg (· * B m) (sum_multiplicityPairing_mul (θ := θ) u u' hu (a := (φ 0, true))
        (b := (φ 1, true)) (c := (φ 2, true)) (d := (φ 3, true)) (e := (φ 4, true))
        (f := (φ 5, true)) m)))
    simp only [G]
    rw [Fin.prod_univ_four, ← mul_assoc]
    rfl
  simp only [hG]
  rw [sum_four]
  simp only [A, B, swapFirst_swapLast hθ hr h0, Matrix.cons_val]
  rfl

end Sum

section Colours

variable [MonoidalPreadditive C] [MonoidalLinear k C] [IsFusion k C] [Fintype ι] (hθ : IsRibbon θ)
  (hr : ∀ i, θ.hom.app (V i) = r i ^ 2 • 𝟙 (V i)) (h0 : ∀ i, r i ≠ 0) (o : HomOrthogonal V)
  (hs : ∀ i (f : V i ⟶ V i), ∃ a : k, f = a • 𝟙 (V i))
  (hdec : ∀ Z : C, Nonempty (CategoryTheory.Semisimple.Decomposition V Z)) (h1 : ∀ i, 𝟙 (V i) ≠ 0)

include hθ hr h0 o hs hdec h1

/-- **The sum over the colours of the suspended tetrahedral graph**, for any frame. -/
theorem sum_vertexEdgeFactor {c : Finset E → Fin 6}
    (hc : ∀ t ∈ suspensionTriangles, c (t.image p) = edgeIndex t) (F : T.GermFrame) :
    ∑ φ : Fin 6 → ι, (∏ i, ribbonScalarDim k θ (V (φ i))) *
        vertexEdgeFactor k θ V r (regionOrientation h) F (fun t => φ (c t)) =
      (∑ i, ribbonScalarDim k θ (V i) ^ 2) ^ 3 := by
  obtain ⟨n, u, u', hu⟩ := exists_isDualPair_legs (k := k) θ V
  rw [← sum_normalisedSixJ_mul_eq hθ o hs hdec h1 hu]
  have e : ∀ φ : Fin 6 → ι, vertexEdgeFactor k θ V r (regionOrientation h) F (fun t => φ (c t)) =
      vertexEdgeFactor k θ V r (regionOrientation h) (mirrorFrame h) (fun t => φ (c t)) := fun φ =>
    vertexEdgeFactor_eq_of_frames hθ hr h0 h.finite_faces
      (fun _ _ => ncard_branches_of_isSingularEdge h)
      (fun _ _ _ hst => congrArg φ (edgeIndex_eq_of_sameCorner h hc hst)) _ _
  simp only [e, fun φ : Fin 6 → ι => vertexEdgeFactor_eq h u u' (col := fun t => φ (c t)) (φ := φ)
    (fun t ht => congrArg φ (hc t ht)) hθ hr h0 hu]
  simp only [sum_cons, Fintype.sum_unique, Fin.prod_univ_six]
  rfl

end Colours

end FurtherTheory.SuspendedTetrahedron

end
