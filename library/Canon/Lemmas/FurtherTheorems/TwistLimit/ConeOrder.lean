/-
The homological orders of the cones between consecutive powers of the full twist.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.BarComplex
import Canon.Lemmas.FurtherTheorems.TwistLimit.Limit

/-!
# The cones of the maps between the complexes of the full twists

Let `C k` be the complex of `k` full twists on `n` strands.  The cone of every chain map
`C k ⟶ C (k + 1)` that is an isomorphism in degree `0` has homological order at least
`2 k (n - 1) + 1`.  Under a categorified projector `B` the map becomes a homotopy equivalence, so
its cone sits between the cones of `C k ⟶ B ⊗ C k` and `C (k + 1) ⟶ B ⊗ C (k + 1)`.  These are
turnbacks on full twists.

## Main results

* `FurtherTheorems.TwistLimit.isContractibleOn_stack_of_top`: the columns of a stack.
* `FurtherTheorems.TwistLimit.isContractibleOn_top_twistKom`: one turnback on full twists.
* `FurtherTheorems.TwistLimit.le_homologicalOrder_mappingCone`: the order of the cone.
-/

open CategoryTheory Limits HomologicalComplex BarNatan BarNatan.TwistedSum FoamCat
open FurtherTheorems.SequenceLimit

noncomputable section

namespace FurtherTheorems.TwistLimit

variable {R : Type} [CommRing R]

attribute [local instance] additive_mapMat

/-- A stack is contractible from the degree `m` on if the lower complex, with a summand of the upper
one on top, is so from the degree on that the summand leaves over. -/
theorem isContractibleOn_stack_of_top {a b c : ℕ} {X : TangleKom R (b + c)}
    {Y : TangleKom R (a + b)} {m : ℤ} (h : ∀ p (x : (X.1.X p).ι),
      (((stackTop a ((X.1.X p).X x)).mapMat_.mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Y.1).IsContractibleOn (Set.Ici (m - p))) :
    (X.stack Y).1.IsContractibleOn (Set.Ici m) := by
  refine isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (.inl rfl) (1 : Fin 2)
    (fun p q hpq hp => ?_) fun w => ?_
  · simp only [ComplexShape.up_Rel, Set.mem_Ici] at hpq hp ⊢
    omega
  · have degrees := sum_eq_add_restDegree (stackFamily X.1 Y.1) 1 w
    rw [Fin.sum_univ_two] at degrees
    obtain ⟨e⟩ := nonempty_slotOne_complexIso Y.1 (chosenObj (stackFamily X.1 Y.1) w) _ rfl
    refine ((h _ (w 0).2).of_homotopyEquiv (.ofIso e.symm)).mono fun q hq => ?_
    simp only [Set.mem_ofPred_eq, Set.mem_Ici] at hq ⊢
    omega

variable {n : ℕ}

/-- There are turnbacks only on two strands or more. -/
theorem two_le_of_hasTurnback {X : ShiftedDotted R (n + n)}
    (hX : HasTurnback X.smoothing.toDiagram) : 2 ≤ n := by
  obtain ⟨i, hi, -⟩ := exists_iso_stack_capDiagram X hX.both.1
  omega

/-- **One turnback on top of `k` full twists** leaves a complex that is contractible in the degrees
above `-2 k (n - 1)`: a cap that passes through the twists pushes everything that deep. -/
theorem isContractibleOn_top_twistKom (k : ℕ) {X : ShiftedDotted R (n + n)}
    (hX : HasTurnback X.smoothing.toDiagram) :
    (((stackTop n X).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (twistKom R n k).1).IsContractibleOn (Set.Ioi (-(2 * k * (n - 1) : ℤ))) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le (two_le_of_hasTurnback hX)
  have depth := CrossingFamily.hasDepth_of_caps (upFamily R (2 + l)) (.inl rfl)
    (upFamily_capMoves.hasModel_cap_fullTwist (.inl rfl) (by norm_num) k (fullTwistWord _ k)
      (map_val_fullTwistWord _ k))
  obtain ⟨M, ⟨e⟩, -, deep⟩ := depth 0 X hX
  obtain ⟨η⟩ := nonempty_stackComplex_oneSummand_top (.inl rfl) X
    ((upFamily R _).word (.inl rfl) (fullTwistWord _ k)) (boundedAbove_oneSummand 0 X)
    ((upFamily R _).boundedAbove_word _ _)
  have hM : M.IsContractibleOn (Set.Ioi (-(2 * k * ((2 + l : ℕ) - 1) : ℤ))) := by
    refine .of_isZero fun p hp => ?_
    have : IsEmpty (M.X p).ι := ⟨fun x => ?_⟩
    · exact isZero_mat_of_isEmpty _
    · have hle := (deep p x).1.1
      rw [show k * (2 * (2 + l) - 2) = 2 * k * (1 + l) by
        rw [show 2 * (2 + l) - 2 = 2 * (1 + l) by omega]; ring] at hle
      rw [Set.mem_Ioi] at hp
      push_cast at hp hle
      linarith
  have hword : (twistKom R (2 + l) k).1 = (upFamily R _).word (.inl rfl) (fullTwistWord _ k) :=
    (upFamily_word _).symm
  rw [hword]
  exact hM.of_homotopyEquiv (e.symm.trans (.ofIso η))

/-- **The cones between consecutive full twists.**  Every chain map from the complex of `k` full
twists to that of `k + 1` full twists that is an isomorphism in degree `0` has a cone of homological
order at least `2 k (n - 1) + 1`. -/
theorem le_homologicalOrder_mappingCone [Nontrivial R] {k : ℕ}
    (f : (twistKom R n k).1 ⟶ (twistKom R n (k + 1)).1) (hf : IsIso (f.f 0)) :
    ((2 * k * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
      homologicalOrder (CochainComplex.mappingCone f) := by
  -- straight strands and turnbacks in the complexes of the twists
  have twist : ∀ k, ∃ (T : TangleKom R (n + n)) (_ : Splitting (straightKom R n).1 T.1
      (twistKom R n k).1), ∀ p (b : (T.1.X p).ι),
        p < 0 ∧ HasTurnback ((T.1.X p).X b).smoothing.toDiagram := fun k => by
    obtain ⟨⟨p, x⟩, hp, shift, identity, rest⟩ :=
      exists_identity_braidWordComplex (R := R) (fullTwistWord n k)
    cases hp
    exact exists_straightSplitting shift identity (isZero_braidWordComplex_X _) rest
  -- and in a categorified projector
  obtain ⟨B, hB, -⟩ := exists_isCategorifiedProjector_cochain R n
  obtain ⟨x, shift, identity, rest⟩ := hB.exists_identity_zero
  obtain ⟨T, s, hT⟩ := exists_straightSplitting shift identity hB.isZero_of_pos fun y hy => by
    refine ⟨lt_of_not_ge fun h => ?_, rest y hy⟩
    obtain ⟨p, y⟩ := y
    obtain rfl | hp := eq_or_lt_of_le (show 0 ≤ p from h)
    · exact hy (by rw [hB.subsingleton_zero.elim y x])
    · exact (isEmpty_of_isZero (hB.isZero_of_pos p hp)).false y
  have turnbacks : ∀ {j : ℕ} {m : ℤ}, (2 ≤ n → -(2 * j * (n - 1) : ℤ) ≤ m) →
      (T.stack (twistKom R n j)).1.IsContractibleOn (Set.Ici m) := fun hm =>
    isContractibleOn_stack_of_top fun p b =>
      (isContractibleOn_top_twistKom _ (hT p b).2).mono fun q hq => by
        have := hm (two_le_of_hasTurnback (hT p b).2)
        have := (hT p b).1
        simp only [Set.mem_Ici, Set.mem_Ioi] at hq ⊢
        omega
  -- the triangle of `f` and the inclusions in the stacks under the projector
  let P : TangleKom R (n + n) := ⟨B, hB.boundedAbove⟩
  obtain ⟨T₁, s₁, hT₁⟩ := twist k
  obtain ⟨T₂, s₂, hT₂⟩ := twist (k + 1)
  obtain ⟨φ, hφ⟩ :=
    homotopyEquivalences_stackHom_of_isIso (X := P) hB.cup_contractible s₁ hT₁ s₂ hT₂ f hf
  obtain ⟨ε₁⟩ := nonempty_homotopyEquiv_mappingCone_unitMap (B := P) s (twistKom R n k) φ
  obtain ⟨ε₂⟩ := nonempty_homotopyEquiv_mappingCone_unitMap (B := P) s (twistKom R n (k + 1))
    (.refl _)
  have triangle : f ≫ unitMap (B := P) s (twistKom R n (k + 1)) ≫ 𝟙 _ =
      unitMap (B := P) s (twistKom R n k) ≫ φ.hom := by
    rw [Category.comp_id, unitMap_naturality, hφ]
  have h := isContractibleOn_cone_left f _ (.ofEq triangle) (m := -(2 * k * (n - 1)) - 1)
    ((turnbacks fun hn => ?_).of_homotopyEquiv ε₂.symm)
    ((turnbacks fun _ => by omega).of_homotopyEquiv ε₁.symm)
  · refine isContractibleOn_Ioi_iff.1 (h.mono fun i hi => ?_)
    simp only [Set.mem_Ici, Set.mem_Ioi] at hi ⊢
    omega
  · have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    push_cast
    linarith

end FurtherTheorems.TwistLimit

end
