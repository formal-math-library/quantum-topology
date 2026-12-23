import Canon.Lemmas.FurtherNotions.FilledBordism.MovingIntervals
import Canon.Lemmas.FurtherNotions.FilledBordism.UnitFaces

/-!
# Closed cells strictly between their intervals

The intervals of a closed cell may be made smaller, so that its points lie strictly between them.

## Main results

* `FurtherNotions.exists_between`: every closed cell is isomorphic to one that lies strictly between its
  intervals in the first directions.
-/

open CategoryTheory Opposite Simplicial HigherCat HigherCat.NUpleSimplicialSpace Bundle HigherBord
  Set

noncomputable section

namespace FurtherNotions

section Intervals

variable {k : ℕ} (I : IntSimplex k 0) (i : Fin (k + 1)) (s : ExtSimplex 0)

/-- The intervals `I`, with the ends inside the box moved inwards. -/
def shrink : IntSimplex k 0 where
  a i s := if i = 0 then I.a i s else (2 * I.a i s + I.b i s) / 3
  b i s := if i = Fin.last k then I.b i s else (I.a i s + 2 * I.b i s) / 3
  smooth_a i := by
    split_ifs
    · exact I.smooth_a i
    · exact ⟨fun _ => _, contDiff_const, fun s =>
        congrArg (fun s => (2 * I.a i s + I.b i s) / 3) (ExtSimplex.eq_vertex_zero s).symm⟩
  smooth_b i := by
    split_ifs
    · exact I.smooth_b i
    · exact ⟨fun _ => _, contDiff_const, fun s =>
        congrArg (fun s => (I.a i s + 2 * I.b i s) / 3) (ExtSimplex.eq_vertex_zero s).symm⟩
  lt i s := by
    have h := I.lt i s
    split_ifs <;> linarith
  a_mono i j h s := by
    have h₁ := I.a_mono i j h s
    have h₂ := I.b_mono i j h s
    have h₃ := I.lt j s
    split_ifs with hi hj hj
    · exact h₁
    · linarith
    · exact absurd (Fin.le_zero_iff.1 (hj ▸ h)) hi
    · linarith
  b_mono i j h s := by
    have h₁ := I.a_mono i j h s
    have h₂ := I.b_mono i j h s
    have h₃ := I.lt i s
    split_ifs with hi hj hj
    · exact h₂
    · exact absurd (Fin.last_le_iff.1 (hi ▸ h)) hj
    · linarith
    · linarith

theorem shrink_a_zero : (shrink I).a 0 s = I.a 0 s := by simp [shrink]

theorem shrink_b_last : (shrink I).b (Fin.last k) s = I.b (Fin.last k) s := if_pos rfl

theorem le_shrink_a : I.a i s ≤ (shrink I).a i s := by
  have h := I.lt i s
  change _ ≤ ite _ _ _
  split_ifs <;> linarith

theorem shrink_b_le : (shrink I).b i s ≤ I.b i s := by
  have h := I.lt i s
  change ite _ _ _ ≤ _
  split_ifs <;> linarith

theorem shrink_b_zero_lt (hk : k ≠ 0) : (shrink I).b 0 s < I.b 0 s := by
  have h := I.lt 0 s
  have h₀ : (0 : Fin (k + 1)) ≠ Fin.last k := fun h => hk (congrArg Fin.val h).symm
  exact (if_neg h₀).trans_lt (by linarith)

theorem lt_shrink_a_last (hk : k ≠ 0) : I.a (Fin.last k) s < (shrink I).a (Fin.last k) s := by
  have h := I.lt (Fin.last k) s
  have h₀ : Fin.last k ≠ 0 := fun h => hk (congrArg Fin.val h)
  exact lt_of_lt_of_eq (by linarith) (if_neg h₀).symm

/-- A single interval stays. -/
theorem shrink_eq_self (hk : k = 0) : shrink I = I := by
  subst hk
  exact IntSimplex.ext (funext fun i => funext fun s => if_pos (Fin.eq_zero i))
    (funext fun i => funext fun s => if_pos (Fin.eq_zero i))

end Intervals

variable {X : Type} {F : Type} {E : X → Type} [TopologicalSpace X] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [∀ x, AddCommGroup (E x)] [∀ x, Module ℝ (E x)]
  [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
  [VectorBundle ℝ F E] {n k : ℕ}

/-- **Every closed cell is isomorphic to one strictly between its intervals**, with the same points
and the same outer ends of the intervals. -/
theorem exists_between {p : (((PBordStrBdryGamma F E n (1 + k)).obj (1 : ℕ)).obj
      (op (loopIndex k (zeroIndex 1)))) _⦋0⦌}
    (hp : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (1 + k)) (zeroIndex 1) p) :
    ∃ (q : (((PBordStrBdryGamma F E n (1 + k)).obj (1 : ℕ)).obj
        (op (loopIndex k (zeroIndex 1)))) _⦋0⦌)
      (hq : closedCells.HasUnitFaces k (PBordStrBdryGamma F E n (1 + k)) (zeroIndex 1) q),
      q.1 = (fun i => shrink (p.1.1 i), p.1.2) ∧
      (∀ z ∈ q.1.2 0, ∀ i : Fin (1 + k), (i : ℕ) < k → (loopIndex k (zeroIndex 1) i).len ≠ 0 →
        (q.1.1 i).b 0 (ExtSimplex.vertex 0) < z.1.1.2.1 i ∧
        z.1.1.2.1 i < (q.1.1 i).a (Fin.last _) (ExtSimplex.vertex 0)) ∧
      Nonempty ((hoCat.mk (ClosedCells.obj hq) :
        hoCat (closedCells k (n := 1) (PBordStrBdryGamma F E n (1 + k)))) ≅
          hoCat.mk (ClosedCells.obj hp)) := by
  have hJ (i : Fin (1 + k)) (j : Fin ((loopIndex k (zeroIndex 1) i).len + 1)) (s : ExtSimplex 1) :
      (p.1.1 i).a j (ExtSimplex.vertex 0) ≤
        (movingIntervals p (fun i => shrink (p.1.1 i)) i).a j s ∧
      (movingIntervals p (fun i => shrink (p.1.1 i)) i).b j s ≤
        (p.1.1 i).b j (ExtSimplex.vertex 0) := by
    have hs : ExtSimplex.map (fun _ : Fin 2 => (0 : Fin 1)) s = ExtSimplex.vertex 0 :=
      Subsingleton.elim _ _
    have hw0 := Real.smoothTransition.nonneg (ExtSimplex.affine ![0, 1] s)
    have hw1 := Real.smoothTransition.le_one (ExtSimplex.affine ![0, 1] s)
    have ha := le_shrink_a (p.1.1 i) j (ExtSimplex.vertex 0)
    have hb := shrink_b_le (p.1.1 i) j (ExtSimplex.vertex 0)
    simp only [movingIntervals, IntSimplex.conv, IntSimplex.spatial_a, IntSimplex.spatial_b, hs]
    constructor <;> nlinarith
  have hs (s : ExtSimplex 0) : s = ExtSimplex.vertex 0 := ExtSimplex.eq_vertex_zero s
  obtain ⟨q, e, hq, he⟩ := exists_edge_movingIntervals p (fun i => shrink (p.1.1 i))
    fun i j s h h₁ h₂ => ⟨j, by
      rw [IntSimplex.spatial_a, IntSimplex.spatial_b, hs (ExtSimplex.map _ s)]
      exact ⟨(hJ i j s).1.trans h₁, h₂.trans (hJ i j s).2⟩⟩
  have hq₁ : q.1 = (fun i => shrink (p.1.1 i), p.1.2) := by
    refine hq.trans (Prod.ext rfl (funext fun β => inter_eq_left.2 fun z hz i => ?_))
    have hz := p.subset_box β hz i
    exact ⟨(shrink_a_zero _ _).trans_lt hz.1, hz.2.trans_eq (shrink_b_last _ _).symm⟩
  have hne {z : GraphInf F E (1 + k) 0} (hz : z ∈ p.1.2 0) {i : Fin (1 + k)} (hi : (i : ℕ) < k)
      (j : Fin ((loopIndex k (zeroIndex 1) i).len + 1)) : z.1.1.2.1 i ∉
        Ioo ((p.1.1 i).a j (ExtSimplex.vertex 0)) ((p.1.1 i).b j (ExtSimplex.vertex 0)) := by
    have h := notMem_Ioo_of_hasUnitFaces hp hz hi j
    rwa [hs z.1.1.2.2] at h
  have h₁ : q.1.1 = fun i => shrink (p.1.1 i) := congrArg Prod.fst hq₁
  have h₂ : q.1.2 = p.1.2 := (congrArg Prod.snd hq₁ :)
  have hqa : AvoidsIntervals q := fun z hz i hi j hz' => by
    rw [h₁, hs z.1.1.2.2] at hz'
    exact hne (h₂ ▸ hz) hi j
      ⟨(le_shrink_a _ _ _).trans_lt hz'.1, hz'.2.trans_le (shrink_b_le _ _ _)⟩
  refine ⟨q, hqa.hasUnitFaces, hq₁, fun z hz i hi hk => ?_,
    nonempty_iso_of_avoidsIntervals _ hp e fun z hz i hi j hz' => ?_⟩
  · rw [h₂] at hz
    have hb := p.subset_box 0 hz i
    rw [hs z.1.1.2.2] at hb
    rw [h₁]
    refine ⟨(shrink_b_zero_lt _ _ hk).trans_le (not_lt.1 fun h => hne hz hi 0 ⟨hb.1, h⟩),
      (not_lt.1 fun h => hne hz hi (Fin.last _) ⟨h, hb.2⟩).trans_lt (lt_shrink_a_last _ _ hk)⟩
  · have h₃ : e.edge.1.1 = movingIntervals p fun i => shrink (p.1.1 i) := congrArg Prod.fst he
    have h₄ := ((congrFun (congrArg Prod.snd he) 0).subset hz).1
    rw [h₃] at hz'
    exact hne h₄ hi j ⟨(hJ i j _).1.trans_lt hz'.1, hz'.2.trans_le (hJ i j _).2⟩

end FurtherNotions
