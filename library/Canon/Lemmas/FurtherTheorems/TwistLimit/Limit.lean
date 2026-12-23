/-
The complexes of the powers of the full twist and their limit.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Decategorification.NonzeroSummands
import Canon.Lemmas.BarNatan.JonesWenzl.TwistConvergence
import Canon.Lemmas.BarNatan.JonesWenzl.TwistSummands
import Canon.Lemmas.FoamCategories.Kirby.ShiftLaws
import Canon.Lemmas.FurtherTheorems.TwistLimit.IdentitySummand

/-!
# The limit of the complexes of the powers of the full twist

The identity tangle is included in the complex of one full twist.  Put on top of the complex of a
power of the full twist, this inclusion is a chain map to the complex of the next power, an
isomorphism in degree `0` with a cone of turnbacks on the complex of the power, which lie deep.
For every sequence of chain maps that are isomorphisms in degree `0` each categorified projector
`B` is a limit: the unit of `B` includes the complex `C` of a power in `B ⊗ C`, again with
turnbacks on `C` as quotient, and `B ⊗ C` is homotopy equivalent to `B`.

## Main results

* `FurtherTheorems.TwistLimit.exists_hom_twistKom`: the chain maps.
* `FurtherTheorems.TwistLimit.isSequenceLimit_projector`: the limit.
-/

open CategoryTheory Limits HomologicalComplex BarNatan BarNatan.TwistedSum FoamCat
open FurtherTheorems.SequenceLimit

noncomputable section

namespace FurtherTheorems.TwistLimit

variable {R : Type} [CommRing R] {n : ℕ}

section Unit

variable {B T : TangleKom R (n + n)} (s : Splitting (straightKom R n).1 T.1 B.1)

/-- A complex included in its stack under a complex that contains straight strands. -/
def unitMap (Y : TangleKom R (n + n)) : Y.1 ⟶ (B.stack Y).1 :=
  (stackUnitAboveIso Y).inv ≫ stackHom s.incl (𝟙 Y.1)

/-- The inclusion by straight strands is natural. -/
theorem unitMap_naturality {Y Y' : TangleKom R (n + n)} (f : Y.1 ⟶ Y'.1) :
    f ≫ unitMap s Y' = unitMap s Y ≫ stackHom (𝟙 B.1) f := by
  have h : f ≫ (stackUnitAboveIso Y').inv =
      (stackUnitAboveIso Y).inv ≫ stackHom (𝟙 (straightKom R n).1) f := by
    rw [Iso.comp_inv_eq, Category.assoc, ← stackUnitAboveIso_naturality, Iso.inv_hom_id_assoc]
  rw [unitMap, unitMap, reassoc_of% h, Category.assoc, stackHom_comp, stackHom_comp,
    Category.id_comp, Category.comp_id, Category.comp_id, Category.id_comp]

/-- The cone of the inclusion by straight strands is the rest of the upper complex on the lower
one. -/
theorem nonempty_homotopyEquiv_mappingCone_unitMap (Y : TangleKom R (n + n))
    {L : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ} (e : HomotopyEquiv (B.stack Y).1 L) :
    Nonempty (HomotopyEquiv (CochainComplex.mappingCone (unitMap s Y ≫ e.hom)) (T.stack Y).1) := by
  have h := nonempty_homotopyEquiv_mappingCone_incl ((stackSplittingTop (.inl rfl) s
    (straightKom R n).2 T.2 B.2 Y.2).congr (stackUnitAboveIso Y) (.refl _) (.refl _)) e
  have e' : unitMap s Y = (stackUnitAboveIso Y).inv ≫ stackHom s.incl (𝟙 Y.1) ≫ 𝟙 _ := by
    rw [Category.comp_id, unitMap]
  rw [e']
  exact h

/-- The inclusion by straight strands is an isomorphism in the degrees in which the quotient
vanishes. -/
theorem isIso_unitMap_f {Y : TangleKom R (n + n)} {i : ℤ} (h : IsZero ((T.stack Y).1.X i)) :
    IsIso ((unitMap s Y).f i) := by
  have e := isIso_incl_f ((stackSplittingTop (.inl rfl) s (straightKom R n).2 T.2 B.2 Y.2).congr
    (stackUnitAboveIso Y) (.refl _) (.refl _)) h
  have e' : unitMap s Y = (stackUnitAboveIso Y).inv ≫ stackHom s.incl (𝟙 Y.1) ≫ 𝟙 _ := by
    rw [Category.comp_id, unitMap]
  rw [e']
  exact e

end Unit

variable (R) in
/-- The complex of a braid word, as a complex of tangles bounded above. -/
abbrev braidKom (w : List (Fin (n - 1))) : TangleKom R (n + n) :=
  ⟨braidWordComplex R w, boundedAbove_braidWordComplex R w⟩

variable (R n) in
/-- The complex of a power of the full twist, as a complex of tangles bounded above. -/
abbrev twistKom (k : ℕ) : TangleKom R (n + n) := braidKom R (fullTwistWord n k)

/-- The degrees of a stack. -/
theorem isZero_stack_X {X : TangleKom R (n + n)} {Y : TangleKom R (n + n)} {p q r : ℤ}
    (hX : ∀ i, p < i → IsZero (X.1.X i)) (hY : ∀ i, q < i → IsZero (Y.1.X i)) (hr : p + q < r) :
    IsZero ((X.stack Y).1.X r) := by
  have : IsEmpty ((X.stack Y).1.X r).ι := ⟨fun w => by
    obtain ⟨w, hw⟩ := w
    have h₁ : ((w 0).1 : ℤ) ≤ p := not_lt.1 fun h => (w 0).1.2 (hX _ h)
    have h₂ : ((w 1).1 : ℤ) ≤ q := not_lt.1 fun h => (w 1).1.2 (hY _ h)
    rw [Fin.sum_univ_two] at hw
    omega⟩
  exact isZero_mat_of_isEmpty _

/-- Turnbacks in negative degrees on the complex of the `k`-th power of the full twist on `n`
strands are contractible from degree `-2 k (n - 1)` on. -/
theorem isContractibleOn_stack_twistKom {T : TangleKom R (n + n)}
    (hT : ∀ p (b : (T.1.X p).ι), p < 0 ∧ HasTurnback ((T.1.X p).X b).smoothing.toDiagram) {m : ℤ}
    {k : ℕ} (hk : 2 ≤ n → -((k * (2 * n - 2) : ℕ) : ℤ) ≤ m) :
    (T.stack (twistKom R n k)).1.IsContractibleOn (Set.Ici m) := by
  refine isContractibleOn_boundedAboveOperation isSlotAdditive_stackOp (Or.inl rfl)
    (1 : Fin 2) (fun p q h hp => by
      simp only [ComplexShape.up_Rel, Set.mem_Ici] at h hp ⊢
      omega) fun w => ?_
  obtain ⟨η⟩ := nonempty_slotOne_complexIso (twistKom R n k).1
    (chosenObj (stackFamily T.1 (twistKom R n k).1) w) ((T.1.X (w 0).1).X (w 0).2) rfl
  obtain ⟨hw, ht⟩ := hT _ (w 0).2
  obtain ⟨i, hi, -⟩ := exists_iso_stack_capDiagram ((T.1.X (w 0).1).X (w 0).2) ht.both.1
  refine (isContractibleOn_stackTop_fullTwist k _ ht fun q hq => ?_).of_homotopyEquiv
    (HomotopyEquiv.ofIso η.symm)
  have hr : restDegree (stackFamily T.1 (twistKom R n k).1) 1
      (slotRest (stackFamily T.1 (twistKom R n k).1) 1 w) = (w 0).1 :=
    Finset.sum_eq_single_of_mem (⟨0, by decide⟩ : {l : Fin 2 // l ≠ 1}) (Finset.mem_univ _)
      fun l _ hne => absurd (Subtype.ext (show l.1 = (0 : Fin 2) from
        (Fin.eq_zero_or_eq_succ l.1).resolve_right fun ⟨j, hj⟩ =>
          l.2 (hj.trans (congrArg Fin.succ (Subsingleton.elim j 0))))) hne
  have := hk (by omega)
  simp only [Set.mem_ofPred_eq, Set.mem_Ici, hr] at hq
  omega

/-- The complexes of two braid words stack to that of the joint word. -/
theorem nonempty_iso_stack_braidKom (v : List (Fin (n - 1))) : ∀ u : List (Fin (n - 1)),
    Nonempty (((braidKom R u).stack (braidKom R v)).1 ≅ (braidKom R (u ++ v)).1)
  | [] => nonempty_stackComplex_id_left (.inl rfl) _ (braidKom R []).2 (braidKom R v).2
  | i :: u => by
    obtain ⟨e⟩ := nonempty_iso_stack_braidKom v u
    let X : TangleKom R (n + n) := ⟨_, boundedAbove_crossingComplex R (n := n) (i : ℕ) (by omega)⟩
    exact ⟨(stackComplexAssocIso (.inl rfl) X.2 (braidKom R u).2 (braidKom R v).2).symm ≪≫
      stackMapIso (X := X) (Y := (braidKom R u).stack (braidKom R v)) (Iso.refl _) e⟩

/-- Straight strands as a subcomplex of the complex of a braid word, with turnbacks as quotient. -/
theorem exists_braidSplitting [Nontrivial R] (w : List (Fin (n - 1))) :
    ∃ (T : TangleKom R (n + n)) (_ : Splitting (straightKom R n).1 T.1 (braidKom R w).1),
      ∀ p (b : (T.1.X p).ι), p < 0 ∧ HasTurnback ((T.1.X p).X b).smoothing.toDiagram := by
  obtain ⟨⟨p, x⟩, hp, hs, hI, hx⟩ := exists_identity_braidWordComplex (R := R) w
  obtain rfl : p = 0 := hp
  exact exists_straightSplitting hs hI (isZero_braidWordComplex_X _) hx

/-- **The connecting maps**: the inclusion of the identity tangle in the complex of one full twist,
put on top of the complex of `k` full twists, is a chain map to the complex of `k + 1` full twists.
It is an isomorphism in degree `0`, and its cone has order at least `2 k (n - 1) + 1`. -/
theorem exists_hom_twistKom [Nontrivial R] (k : ℕ) :
    ∃ f : (twistKom R n k).1 ⟶ (twistKom R n (k + 1)).1, IsIso (f.f 0) ∧
      ((2 * k * (n - 1) + 1 : ℤ) : WithBot (WithTop ℤ)) ≤
        homologicalOrder (CochainComplex.mappingCone f) := by
  obtain ⟨T, s, hT⟩ := exists_braidSplitting (R := R) (fullTwistWord n 1)
  obtain ⟨e⟩ := nonempty_iso_stack_braidKom (R := R) (fullTwistWord n k) (fullTwistWord n 1)
  rw [← fullTwistWord_succ] at e
  refine ⟨unitMap (B := twistKom R n 1) s (twistKom R n k) ≫ e.hom, ?_, ?_⟩
  · have := isIso_unitMap_f (B := twistKom R n 1) s (Y := twistKom R n k) (i := 0)
      (isZero_stack_X (p := -1) (q := 0) (fun p hp => ?_) (isZero_braidWordComplex_X _)
        (by norm_num))
    · rw [comp_f]
      infer_instance
    · have : IsEmpty (T.1.X p).ι := ⟨fun b => by have := (hT p b).1; omega⟩
      exact isZero_mat_of_isEmpty _
  · obtain ⟨ε⟩ := nonempty_homotopyEquiv_mappingCone_unitMap (B := twistKom R n 1) s
      (twistKom R n k) (.ofIso e)
    refine isContractibleOn_Ioi_iff.1 (IsContractibleOn.of_homotopyEquiv ?_ ε.symm)
    refine (isContractibleOn_stack_twistKom hT (m := -(2 * k * (n - 1))) fun hn => ?_).mono
      fun i hi => ?_
    · rw [Nat.cast_mul, Nat.cast_sub (by omega)]
      push_cast
      exact le_of_eq (by ring)
    · simp only [Set.mem_Ici, Set.mem_Ioi] at hi ⊢
      omega

/-- **Every categorified projector is a limit of the twist complexes**, for every sequence of chain
maps between them that are isomorphisms in degree `0`. -/
theorem isSequenceLimit_projector [Nontrivial R] {B : TangleKom R (n + n)}
    (hB : IsCategorifiedProjector (Or.inl rfl) B.1)
    (f : ∀ k, (twistKom R n k).1 ⟶ (twistKom R n (k + 1)).1) (hf : ∀ k, IsIso ((f k).f 0)) :
    IsSequenceLimit (fun k => (twistKom R n k).1) f B.1 := by
  obtain ⟨z, hs, hz, hy⟩ := hB.exists_identity_zero
  obtain ⟨T, s, hT⟩ := exists_straightSplitting hs hz hB.isZero_of_pos fun ⟨p, y⟩ hne => ⟨by
    rcases lt_trichotomy p 0 with hp | rfl | hp
    · exact hp
    · exact absurd (by rw [hB.subsingleton_zero.elim y z]) hne
    · exact ((isEmpty_of_isZero (hB.isZero_of_pos p hp)).false y).elim, hy _ hne⟩
  choose T' s' hT' using fun k => exists_braidSplitting (R := R) (fullTwistWord n k)
  choose φ hφ using fun k => homotopyEquivalences_stackHom_of_isIso hB.cup_contractible (s' k)
    (hT' k) (s' (k + 1)) (hT' (k + 1)) (f k) (hf k)
  obtain ⟨⟨p, x⟩, hp, hs, hI, hx⟩ := exists_identity_braidWordComplex (R := R) (fullTwistWord n 0)
  obtain rfl : p = 0 := hp
  obtain ⟨e₀⟩ := nonempty_homotopyEquiv_stack_of_cup (.inl rfl) B.2 hB.cup_contractible
    (twistKom R n 0).2 (isZero_braidWordComplex_X _) ⟨x, hs, hI, fun y h => (hx y h).2⟩
  let e : ∀ k, HomotopyEquiv (B.stack (twistKom R n k)).1 B.1 := fun k =>
    Nat.rec e₀ (fun k e => (φ k).symm.trans e) k
  refine ⟨fun k => unitMap s (twistKom R n k) ≫ (e k).hom, fun k => ?_,
    forall_le_homologicalOrder_iff.2 fun m => ⟨(-m).toNat, fun k hk => ?_⟩⟩
  · rw [← Category.assoc, unitMap_naturality, Category.assoc, ← hφ]
    exact ⟨((Homotopy.ofEq (Category.assoc _ _ _).symm).trans
      (((φ k).homotopyHomInvId.compRight (e k).hom).trans
        (.ofEq (Category.id_comp _)))).compLeft _⟩
  · obtain ⟨ε⟩ := nonempty_homotopyEquiv_mappingCone_unitMap s (twistKom R n k) (e k)
    exact (isContractibleOn_stack_twistKom hT fun hn => by
      have := Nat.le_mul_of_pos_right k (show 0 < 2 * n - 2 by omega)
      omega).of_homotopyEquiv ε.symm

end FurtherTheorems.TwistLimit

end
