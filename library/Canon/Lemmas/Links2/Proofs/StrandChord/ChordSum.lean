import Canon.Lemmas.Links2.Proofs.StrandChord.FourTerm
import Canon.Other.Proofs.FiniteType.ChordAlgebra

/-!
# The algebra of chord diagrams on strands

The proofs form the algebra of chord diagrams on `m` strands (`Canon.FiniteType.ChordSum R m`) as
the direct sum over `n` of the spaces of framed chord diagrams with `n` chords, multiplied by
stacking. It is the official algebra of chord diagrams `StrandChord.ChordAlgebra R (Fin m)`, over
every commutative ring.

## Main statements

* `Published2.Links.StrandWords.ofOther_stack`: stacked diagrams are the same in both.
* `Published2.Links.StrandWords.chordSumEquiv`: the isomorphism of algebras, which sends the class
  of a diagram to its class (`chordSumHom_lof`, `ofFramed_ofDiagram`).
-/

noncomputable section

namespace Published2.Links.StrandWords

open StrandChord StrandChord.Diagram
open Canon.FiniteType (Skeleton ChordWord FourTermData FramedChordSpace SatisfiesFourTerm ChordSum
  count_append_left)

variable {ι α β : Type*} [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] {m n : ℕ}

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] in
theorem getElem?_stack_inr (v : List β) (w : List α) (i : ℕ) (b : β) :
    (v.map (Sum.inr : β → α ⊕ β) ++ w.map Sum.inl)[i]? = some (Sum.inr b) ↔ v[i]? = some b := by
  rw [List.getElem?_append]
  split_ifs with h
  · simp
  · rw [List.getElem?_eq_none (l := v) (by simpa using h)]
    simp

omit [DecidableEq ι] [Fintype ι] [DecidableEq α] [DecidableEq β] in
theorem getElem?_stack_inl (v : List β) (w : List α) (i : ℕ) (a : α) :
    (v.map (Sum.inr : β → α ⊕ β) ++ w.map Sum.inl)[i]? = some (Sum.inl a) ↔
      ∃ j, w[j]? = some a ∧ j + v.length = i := by
  rw [List.getElem?_append]
  split_ifs with h
  · rw [List.length_map] at h
    simp only [List.getElem?_map, Option.map_eq_some_iff, reduceCtorEq, and_false, exists_false,
      false_iff, not_exists, not_and]
    omega
  · rw [List.length_map] at h ⊢
    simp only [List.getElem?_map, Option.map_eq_some_iff, Sum.inl.injEq, exists_eq_right]
    constructor
    · exact fun h' => ⟨_, h', by omega⟩
    · rintro ⟨j, hj, rfl⟩
      rwa [Nat.add_sub_cancel]

/-- Words put one after the other on each strand draw the stacked diagrams, the diagram of the
words that come first at the bottom. -/
theorem ofWords_stack {w : ι → List α} {v : ι → List β} (hw : ∀ a, ∑ s, (w s).count a = 2)
    (hv : ∀ b, ∑ s, (v s).count b = 2) :
    ofWords (fun s => (v s).map (Sum.inr : β → α ⊕ β) ++ (w s).map Sum.inl) =
      ofWords w * ofWords v := by
  apply ext_chords
  rw [chords_mul]
  ext c
  induction c using Sym2.ind with
  | _ x y =>
    rw [mk_mem_chords_ofWords (w := fun s => (v s).map (Sum.inr : β → α ⊕ β) ++ (w s).map Sum.inl)
      (by
        rintro (a | b)
        · exact (Finset.sum_congr rfl fun s _ => (count_append_left Sum.inl_injective
            (fun _ _ => Sum.inr_ne_inl) _ _ _).2).trans (hw a)
        · exact (Finset.sum_congr rfl fun s _ => (count_append_left Sum.inr_injective
            (fun _ _ => Sum.inl_ne_inr) _ _ _).1).trans (hv b)),
      Finset.mem_union, mk_mem_chords_ofWords hv, Finset.mem_image]
    simp only [count_ofWords hv]
    constructor
    · rintro ⟨hxy, a | b, hx, hy⟩
      · right
        obtain ⟨i, hi, hix⟩ := (getElem?_stack_inl _ _ _ _).1 hx
        obtain ⟨j, hj, hjy⟩ := (getElem?_stack_inl _ _ _ _).1 hy
        refine ⟨s((x.1, i), (y.1, j)), (mk_mem_chords_ofWords hw).2 ⟨?_, a, hi, hj⟩, ?_⟩
        · intro h
          obtain ⟨h1, rfl⟩ := Prod.mk.inj h
          exact hxy (Prod.ext h1 (by rw [← hix, ← hjy, h1]))
        · rw [Sym2.map_mk]
          simp only [hix, hjy]
      · exact Or.inl ⟨hxy, b, (getElem?_stack_inr _ _ _ _).1 hx, (getElem?_stack_inr _ _ _ _).1 hy⟩
    · rintro (⟨hxy, b, hx, hy⟩ | ⟨d, hd, hdc⟩)
      · exact ⟨hxy, Sum.inr b, (getElem?_stack_inr _ _ _ _).2 hx, (getElem?_stack_inr _ _ _ _).2 hy⟩
      · induction d using Sym2.ind with
        | _ u z =>
          obtain ⟨huz, a, hu, hz⟩ := (mk_mem_chords_ofWords hw).1 hd
          have hne : (u.1, u.2 + (v u.1).length) ≠ (z.1, z.2 + (v z.1).length) := by
            intro h
            obtain ⟨h1, h2⟩ := Prod.mk.inj h
            rw [h1] at h2
            exact huz (Prod.ext h1 (Nat.add_right_cancel h2))
          rw [Sym2.map_mk, Sym2.eq_iff] at hdc
          rcases hdc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hne, Sum.inl a, (getElem?_stack_inl _ _ _ _).2 ⟨_, hu, rfl⟩,
              (getElem?_stack_inl _ _ _ _).2 ⟨_, hz, rfl⟩⟩
          · exact ⟨hne.symm, Sum.inl a, (getElem?_stack_inl _ _ _ _).2 ⟨_, hz, rfl⟩,
              (getElem?_stack_inl _ _ _ _).2 ⟨_, hu, rfl⟩⟩

theorem ofOther_stack {k : ℕ} (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n)
    (D' : Canon.FiniteType.ChordDiagram (Skeleton.strands m) k) :
    ofOther (D.stack D') = ofOther D * ofOther D' := by
  obtain ⟨w, rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D
  obtain ⟨w', rfl⟩ := Canon.FiniteType.ChordDiagram.mk_surjective D'
  rw [Canon.FiniteType.ChordDiagram.stack_mk, ofOther_diagram]
  exact ofWords_stack (count_strandWord w) (count_strandWord w')

theorem ofOther_empty : ofOther (Canon.FiniteType.ChordDiagram.empty (Skeleton.strands m)) = 1 := by
  apply ext_chords
  rw [chords_one, ← Finset.card_eq_zero]
  exact degree_ofOther _

/-- The class of a framed chord diagram on strands of the proofs in the algebra of chord
diagrams. -/
def ofFramed (R : Type*) [CommRing R] (m n : ℕ) :
    FramedChordSpace R (Skeleton.strands m) n →ₗ[R] ChordAlgebra R (Fin m) :=
  FramedChordSpace.lift _ (satisfiesFourTerm_ofOther R)

variable (R : Type*) [CommRing R]

@[simp]
theorem ofFramed_ofDiagram (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n) :
    ofFramed R m n (FramedChordSpace.ofDiagram R D) = ChordAlgebra.of R (Fin m) (ofOther D) :=
  FramedChordSpace.lift_ofDiagram _ _ D

theorem ofFramed_stack {k : ℕ} (a : FramedChordSpace R (Skeleton.strands m) n)
    (b : FramedChordSpace R (Skeleton.strands m) k) :
    ofFramed R m (n + k) (FramedChordSpace.stack a b) = ofFramed R m n a * ofFramed R m k b := by
  induction a using FramedChordSpace.induction_on with
  | diagram D =>
    induction b using FramedChordSpace.induction_on with
    | diagram D' => simp [ofOther_stack]
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy, mul_add]
    | smul r x hx => simp only [map_smul, hx, mul_smul_comm]
  | zero => simp
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy, add_mul]
  | smul r x hx => simp only [map_smul, LinearMap.smul_apply, hx, smul_mul_assoc]

theorem ofFramed_one : ofFramed R m 0 FramedChordSpace.one = 1 := by
  rw [FramedChordSpace.one, ofFramed_ofDiagram, ofOther_empty, map_one]

/-- The finite sums of framed chord diagrams on strands of the proofs, in the algebra of chord
diagrams; it is the isomorphism `chordSumEquiv`. -/
def chordSumHom (R : Type*) [CommRing R] (m : ℕ) : ChordSum R m →ₐ[R] ChordAlgebra R (Fin m) :=
  DirectSum.toAlgebra R _ (fun n => ofFramed R m n) (ofFramed_one R) fun a b => ofFramed_stack R a b

@[simp]
theorem chordSumHom_lof (x : FramedChordSpace R (Skeleton.strands m) n) :
    chordSumHom R m (DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n x) =
      ofFramed R m n x :=
  DirectSum.toAddMonoid_of (fun n => (ofFramed R m n).toAddMonoidHom) n x

/-- The class in the proofs of a diagram on strands. -/
def framedOf (D : Diagram (Fin m)) : ChordSum R m :=
  DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) D.degree
    (FramedChordSpace.ofDiagram R (exists_ofOther_eq D rfl).choose)

theorem framedOf_ofOther (D : Canon.FiniteType.ChordDiagram (Skeleton.strands m) n) :
    framedOf R (ofOther D) = DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n
      (FramedChordSpace.ofDiagram R D) := by
  have h : ∀ {k : ℕ} (E : Canon.FiniteType.ChordDiagram (Skeleton.strands m) k),
      ofOther E = ofOther D → DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) k
        (FramedChordSpace.ofDiagram R E) =
      DirectSum.lof R ℕ (FramedChordSpace R (Skeleton.strands m)) n
        (FramedChordSpace.ofDiagram R D) := by
    intro k E hE
    obtain rfl : k = n := by rw [← degree_ofOther E, hE, degree_ofOther]
    rw [ofOther_injective hE]
  exact h _ (exists_ofOther_eq (ofOther D) rfl).choose_spec

/-- The linear map from the algebra of chord diagrams back to the sums of the proofs. -/
def chordSumInv : ChordAlgebra R (Fin m) →ₗ[R] ChordSum R m :=
  ChordAlgebra.liftLinear R (framedOf R) fun _ hq => eq_of_isFourTermQuad _ (fun n T => by
    simp only [framedOf_ofOther, ← map_sub, ← map_sum]
    rw [FramedChordSpace.satisfiesFourTerm_ofDiagram R T, map_zero]) hq

theorem chordSumInv_chordSumHom (x : ChordSum R m) : chordSumInv R (chordSumHom R m x) = x := by
  refine LinearMap.congr_fun (f := chordSumInv R ∘ₗ (chordSumHom R m).toLinearMap)
    (g := LinearMap.id) (DirectSum.linearMap_ext R fun n => FramedChordSpace.linearMap_ext
      fun D => ?_) x
  simp [chordSumInv, ChordAlgebra.liftLinear_of, framedOf_ofOther]

theorem chordSumHom_surjective : Function.Surjective (chordSumHom R m) := by
  rw [← AlgHom.coe_toLinearMap, ← LinearMap.range_eq_top, eq_top_iff,
    ← ChordAlgebra.span_range_of, Submodule.span_le]
  rintro _ ⟨D, rfl⟩
  obtain ⟨D', hD⟩ := exists_ofOther_eq D rfl
  exact ⟨DirectSum.lof R ℕ _ _ (FramedChordSpace.ofDiagram R D'), by simp [hD]⟩

/-- The algebra of chord diagrams on `m` strands of the proofs, the finite sums of classes of chord
words modulo the four-term relations multiplied by stacking, is the algebra of chord diagrams on
the strands `Fin m`. -/
def chordSumEquiv (R : Type*) [CommRing R] (m : ℕ) : ChordSum R m ≃ₐ[R] ChordAlgebra R (Fin m) :=
  AlgEquiv.ofBijective (chordSumHom R m)
    ⟨Function.LeftInverse.injective (chordSumInv_chordSumHom R), chordSumHom_surjective R⟩

end Published2.Links.StrandWords
