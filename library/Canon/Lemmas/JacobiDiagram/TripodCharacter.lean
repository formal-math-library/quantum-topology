import Canon.Lemmas.JacobiDiagram.EndsWeight
import Canon.Lemmas.JacobiDiagram.SpaceForms

/-!
# The tripod character of the algebra of Jacobi diagrams on three points

The algebra map from the algebra of Jacobi diagrams with legs coloured by `Fin 3` to the dual
numbers that sends the empty diagram to `1`, a diagram with six half-edges to its tripod sign
times `ε`, and every other diagram to `0`. It tells the tripod with the legs `0, 1, 2` in this
cyclic order from its mirror image and from zero.
-/

open JacobiDiagram JacobiDiagram.HalfEdge

namespace JacobiDiagram

variable {X : TangleSkeleton}

/-- The tripod sign depends only on the half-edges in use and on their pairing. -/
theorem tripodSign_congr {D D' : JacobiDiagram X (Fin 3)} (hends : ∀ e, e ∈ D'.ends ↔ e ∈ D.ends)
    (hpair : ∀ e ∈ D.ends, D'.pair e = D.pair e) : D'.tripodSign = D.tripodSign := by
  by_cases hD : ∃ v, D.HasOnlyVertex v
  · obtain ⟨v, hv⟩ := hD
    have hv' : D'.HasOnlyVertex v := fun w k => by rw [hends]; exact hv w k
    have hm : ∀ k, inner v k ∈ D.ends := fun k => (hv v k).2 rfl
    rw [tripodSign_of_hasOnlyVertex hv, tripodSign_of_hasOnlyVertex hv', vertexSign, vertexSign,
      hpair _ (hm 0), hpair _ (hm 1), hpair _ (hm 2)]
  · have hD' : ¬ ∃ v, D'.HasOnlyVertex v := fun ⟨v, hv⟩ =>
      hD ⟨v, fun w k => by rw [← hends]; exact hv w k⟩
    rw [tripodSign_of_not hD, tripodSign_of_not hD']

/-- The cyclic sign of three optional colours is `0` as soon as one of them is `none`. -/
theorem cyclicSign_eq_zero_of_none : ∀ a b c : Option (Fin 3),
    a = none ∨ b = none ∨ c = none → cyclicSign a b c = 0 := by decide

/-- In a diagram with at most four half-edges, a trivalent vertex has a half-edge whose partner
is a half-edge of a trivalent vertex again. -/
theorem exists_colour?_pair_eq_none {G : JacobiDiagram X (Fin 3)} {v : ℕ}
    (hv : inner v 0 ∈ G.ends) (hcard : G.ends.card ≤ 4) :
    ∃ k : Fin 3, (G.pair (inner v k)).colour? = none := by
  classical
  by_contra hno
  have hleg : ∀ k : Fin 3, (G.pair (inner v k)).colour? ≠ none := fun k h => hno ⟨k, h⟩
  have hm : ∀ k : Fin 3, inner v k ∈ G.ends := fun k => G.inner_mem v 0 k hv
  have hsub : ({inner v 0, inner v 1, inner v 2} : Finset (HalfEdge X (Fin 3))) ⊆ G.ends := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl <;> exact hm _
  have h3 : ({inner v 0, inner v 1, inner v 2} : Finset (HalfEdge X (Fin 3))).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp),
      Finset.card_singleton]
  have hle : (G.ends \ {inner v 0, inner v 1, inner v 2}).card ≤ 1 := by
    rw [Finset.card_sdiff_of_subset hsub, h3]
    omega
  have hmem : ∀ k : Fin 3, G.pair (inner v k) ∈ G.ends \ {inner v 0, inner v 1, inner v 2} := by
    intro k
    refine Finset.mem_sdiff.2 ⟨pair_mem_ends_of_mem G (hm k), fun h => ?_⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h <;> exact hleg k (by rw [h]; rfl)
  have h01 := Finset.card_le_one.1 hle _ (hmem 0) _ (hmem 1)
  have h := congrArg G.pair h01
  rw [G.pair_pair, G.pair_pair] at h
  exact absurd (HalfEdge.inner.inj h).2 (by decide)

/-- A disjoint union of two non-empty diagrams with six half-edges in all is not a tripod. -/
theorem IsDisjUnion.tripodSign_eq_zero {D E F : JacobiDiagram X (Fin 3)} (h : IsDisjUnion D E F)
    (hD : D.ends ≠ ∅) (hE : E.ends ≠ ∅) (hF : F.ends.card = 6) : F.tripodSign = 0 := by
  classical
  by_cases hv : ∃ v, F.HasOnlyVertex v
  swap
  · exact tripodSign_of_not hv
  obtain ⟨v, hv⟩ := hv
  have hFe : F.ends = D.ends ∪ E.ends := by
    ext e
    rw [Finset.mem_union]
    exact h.2.1 e
  have hcard : D.ends.card + E.ends.card = 6 := by
    rw [← hF, hFe, Finset.card_union_of_disjoint h.1]
  have hD1 := card_ends_ne_one D
  have hE1 := card_ends_ne_one E
  have hD0 : D.ends.card ≠ 0 := fun h0 => hD (Finset.card_eq_zero.1 h0)
  have hE0 : E.ends.card ≠ 0 := fun h0 => hE (Finset.card_eq_zero.1 h0)
  have key : ∀ G : JacobiDiagram X (Fin 3), G.ends.card ≤ 4 → inner v 0 ∈ G.ends →
      (∀ e ∈ G.ends, F.pair e = G.pair e) → F.tripodSign = 0 := by
    intro G hG hv0 hpair
    obtain ⟨k, hk⟩ := exists_colour?_pair_eq_none hv0 hG
    have hk' : (F.pair (inner v k)).colour? = none := by
      rw [hpair _ (G.inner_mem v 0 k hv0)]
      exact hk
    rw [tripodSign_of_hasOnlyVertex hv, vertexSign]
    apply cyclicSign_eq_zero_of_none
    fin_cases k
    · exact Or.inl hk'
    · exact Or.inr (Or.inl hk')
    · exact Or.inr (Or.inr hk')
  rcases (h.2.1 _).1 ((hv v 0).2 rfl) with hv0 | hv0
  · exact key D (by omega) hv0 h.2.2.1
  · exact key E (by omega) hv0 h.2.2.2

end JacobiDiagram

namespace JacobiAlgebra

variable (R : Type*) [CommRing R]

/-- The weight of a diagram with legs coloured by `Fin 3`: `1` if it is empty, its tripod sign
times `ε` if it has six half-edges, and `0` otherwise. -/
noncomputable def tripodWeight (D : JacobiDiagram (.twist 0) (Fin 3)) : DualNumber R :=
  if D.ends.card = 0 then 1 else
    if D.ends.card = 6 then (D.tripodSign : R) • DualNumber.eps else 0

variable {R} in
/-- The tripod weight of a diagram depends only on the half-edges in use and on their pairing. -/
theorem tripodWeight_congr {D D' : JacobiDiagram (.twist 0) (Fin 3)}
    (hends : ∀ e, e ∈ D'.ends ↔ e ∈ D.ends) (hpair : ∀ e ∈ D.ends, D'.pair e = D.pair e) :
    tripodWeight R D' = tripodWeight R D := by
  rw [tripodWeight, tripodWeight, Finset.ext hends, tripodSign_congr hends hpair]

variable {R} in
/-- The tripod weight of a diagram without half-edges is `1`. -/
theorem tripodWeight_of_ends_eq_empty {D : JacobiDiagram (.twist 0) (Fin 3)} (h : D.ends = ∅) :
    tripodWeight R D = 1 := by
  rw [tripodWeight, if_pos (by rw [h]; rfl)]

variable {R} in
/-- The tripod weight of a diagram that has half-edges and whose tripod sign is `0` vanishes. -/
theorem tripodWeight_of_tripodSign_eq_zero {D : JacobiDiagram (.twist 0) (Fin 3)}
    (h0 : D.ends.card ≠ 0) (h : D.tripodSign = 0) : tripodWeight R D = 0 := by
  rw [tripodWeight, if_neg h0, h, Int.cast_zero, zero_smul, ite_self]

variable {R} in
/-- The product of the tripod weights of two diagrams that both have half-edges is `0`. -/
theorem tripodWeight_mul_tripodWeight {D E : JacobiDiagram (.twist 0) (Fin 3)}
    (hD : D.ends.card ≠ 0) (hE : E.ends.card ≠ 0) : tripodWeight R D * tripodWeight R E = 0 := by
  rw [tripodWeight, tripodWeight, if_neg hD, if_neg hE]
  split_ifs
  · rw [smul_mul_smul_comm, DualNumber.eps_mul_eps, smul_zero]
  · rw [mul_zero]
  · rw [zero_mul]
  · rw [zero_mul]

/-- The algebra map induced by the tripod weight on the free algebra sends a linear combination of
diagrams to the same linear combination of their tripod weights. -/
theorem lift_tripodWeight_linearCombination (r : JacobiDiagram (.twist 0) (Fin 3) →₀ R) :
    FreeAlgebra.lift R (tripodWeight R) (Finsupp.linearCombination R (FreeAlgebra.ι R) r) =
      Finsupp.linearCombination R (tripodWeight R) r := by
  rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
  refine congrArg (fun f => Finsupp.linearCombination R f r) (funext fun D => ?_)
  simp only [Function.comp_apply, AlgHom.toLinearMap_apply, FreeAlgebra.lift_ι_apply]

/-- The algebra map induced by the tripod weight on the free algebra takes the same value on two
elements related by `AlgRel`. -/
theorem tripodWeight_rel {x y : FreeAlgebra R (JacobiDiagram (.twist 0) (Fin 3))}
    (h : AlgRel R (Fin 3) x y) :
    FreeAlgebra.lift R (tripodWeight R) x = FreeAlgebra.lift R (tripodWeight R) y := by
  classical
  cases h with
  | @union D E F hu =>
    simp only [map_mul, FreeAlgebra.lift_ι_apply]
    have hF : F.ends = D.ends ∪ E.ends := by
      ext e
      rw [Finset.mem_union]
      exact hu.2.1 e
    by_cases hD : D.ends = ∅
    · rw [tripodWeight_of_ends_eq_empty hD, one_mul]
      refine (tripodWeight_congr (fun e => ?_) hu.2.2.2).symm
      rw [hF, hD, Finset.empty_union]
    by_cases hE : E.ends = ∅
    · rw [tripodWeight_of_ends_eq_empty hE, mul_one]
      refine (tripodWeight_congr (fun e => ?_) hu.2.2.1).symm
      rw [hF, hE, Finset.union_empty]
    have hD0 : D.ends.card ≠ 0 := fun h0 => hD (Finset.card_eq_zero.1 h0)
    have hE0 : E.ends.card ≠ 0 := fun h0 => hE (Finset.card_eq_zero.1 h0)
    have hF0 : F.ends.card ≠ 0 := by
      rw [hF, Finset.card_union_of_disjoint hu.1]
      omega
    rw [tripodWeight_mul_tripodWeight hD0 hE0]
    by_cases h6 : F.ends.card = 6
    · exact (tripodWeight_of_tripodSign_eq_zero hF0 (hu.tripodSign_eq_zero hD hE h6)).symm
    · rw [tripodWeight, if_neg hF0, if_neg h6]
  | @empty D hD =>
    rw [FreeAlgebra.lift_ι_apply, map_one, tripodWeight_of_ends_eq_empty hD]
  | @relator r hr =>
    rw [map_zero, lift_tripodWeight_linearCombination]
    cases hr with
    | @iso D D' h =>
      have hs := tripodSign_eq_of_isIso h
      obtain ⟨σ, hσ, -⟩ := h
      simp only [map_sub, Finsupp.linearCombination_single, one_smul]
      rw [tripodWeight, tripodWeight, hσ.card_ends, hs, sub_self]
    | @as D D' _ h =>
      have hs := tripodSign_add_of_isAS h
      obtain ⟨v, hv, hσ⟩ := h
      have h3 := three_le_card_ends hv
      simp only [map_add, Finsupp.linearCombination_single, one_smul]
      have h0 : ¬ D.ends.card = 0 := by omega
      simp only [tripodWeight, hσ.card_ends, if_neg h0]
      split_ifs
      · rw [← add_smul, ← Int.cast_add, hs, Int.cast_zero, zero_smul]
      · rw [add_zero]
    | @ihx D₁ D₂ D₃ _ h =>
      obtain ⟨h₁, h₂, h₃⟩ := tripodSign_of_isIHX h
      obtain ⟨u, w, huw, hp, h12, h23⟩ := h
      have hmem : HalfEdge.inner u 0 ∈ D₁.ends := by
        by_contra hn
        rw [← JacobiDiagram.pair_eq_self, hp] at hn
        exact huw (HalfEdge.inner.inj hn).1.symm
      have h3 := three_le_card_ends hmem
      have c2 := h12.card_ends
      have c3 := h23.card_ends
      simp only [map_add, Finsupp.linearCombination_single, one_smul]
      rw [tripodWeight_of_tripodSign_eq_zero (by omega) h₁,
        tripodWeight_of_tripodSign_eq_zero (by omega) h₂,
        tripodWeight_of_tripodSign_eq_zero (by omega) h₃, add_zero, add_zero]
    | @stu S T U h =>
      obtain ⟨v, j, -⟩ := h
      rcases j with ⟨j, hj⟩ | ⟨j, hj⟩
      · change j < 0 at hj; omega
      · change j < 0 at hj; omega

/-- The algebra map from the algebra of Jacobi diagrams on three points to the dual numbers
sending the empty diagram to `1`, a diagram with six half-edges to its tripod sign times `ε` and
every other diagram to `0`. -/
noncomputable def tripodCharacter : JacobiAlgebra R (Fin 3) →ₐ[R] DualNumber R :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (tripodWeight R), fun _ _ h => tripodWeight_rel R h⟩

/-- The tripod character sends the class of a diagram to its tripod weight. -/
theorem tripodCharacter_diagram (D : JacobiDiagram (.twist 0) (Fin 3)) :
    tripodCharacter R (RingQuot.mkAlgHom R (AlgRel R (Fin 3)) (FreeAlgebra.ι R D)) =
      tripodWeight R D := by
  rw [tripodCharacter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The character of a diagram with six half-edges, one trivalent vertex among them. -/
theorem tripodCharacter_of_hasOnlyVertex {D : JacobiDiagram (.twist 0) (Fin 3)} {v : ℕ}
    (hv : D.HasOnlyVertex v) (h6 : D.ends.card = 6) :
    tripodCharacter R (RingQuot.mkAlgHom R (AlgRel R (Fin 3)) (FreeAlgebra.ι R D)) =
      (D.vertexSign v : R) • DualNumber.eps := by
  rw [tripodCharacter_diagram, tripodWeight, if_neg (by omega), if_pos h6,
    tripodSign_of_hasOnlyVertex hv]

end JacobiAlgebra
