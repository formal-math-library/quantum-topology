import Mathlib.CategoryTheory.Triangulated.Orthogonal

/-!
# Families of objects without morphisms of negative degree

Let `M` be a family of objects of a triangulated category such that there are no morphisms of
negative degree between its members and every nonzero morphism between its members is an
isomorphism. Every iterated extension of shifts of members of `M` can be reordered so that the
larger shifts come first. So the morphisms between a direct summand of such an extension and the
shifts of members of `M` decide which shifts are needed to build the summand.

## Main results

* `extensionClosure_sup_le`: the reordering of iterated extensions.
* `IsSimpleMinded.retractClosure_of_hom_eq_zero`, `IsSimpleMinded.retractClosure_of_eq_zero_hom`:
  the shifts needed for a direct summand.
-/

open CategoryTheory Limits Pretriangulated ObjectProperty ZeroObject

namespace ComparisonTheorems.GeometricCanonicalBasis

variable {C : Type*} [Category* C] [HasShift C ℤ] {ι : Type*} {M : ι → C} {s : Set ℤ}

/-- The zero objects and the shifts of members of the family `M` by numbers in `s`. -/
def shiftsIn (M : ι → C) (s : Set ℤ) : ObjectProperty C := fun X =>
  IsZero X ∨ ∃ c, ∃ k ∈ s, Nonempty (X ≅ (M c)⟦k⟧)

instance [HasZeroObject C] : (shiftsIn M s).ContainsZero where
  exists_zero := ⟨0, isZero_zero C, .inl (isZero_zero C)⟩

instance : (shiftsIn M s).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro X Y e (h | ⟨c, k, hk, ⟨e'⟩⟩)
    · exact .inl (h.of_iso e.symm)
    · exact .inr ⟨c, k, hk, ⟨e.symm ≪≫ e'⟩⟩

/-- The shift of `M c` by an element of `s` is one of the objects `shiftsIn M s`. -/
theorem shiftsIn_shift (c : ι) {k : ℤ} (hk : k ∈ s) : shiftsIn M s ((M c)⟦k⟧) :=
  .inr ⟨c, k, hk, ⟨Iso.refl _⟩⟩

/-- A property of the shifts of the family by elements of `s` holds for all of `shiftsIn M s`. -/
theorem shiftsIn_le {P : ObjectProperty C} [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    (h : ∀ c, ∀ k ∈ s, P ((M c)⟦k⟧)) : shiftsIn M s ≤ P := by
  rintro Y (hY | ⟨c, k, hk, ⟨e⟩⟩)
  · exact P.prop_of_isZero hY
  · exact P.prop_of_iso e.symm (h c k hk)

variable [Preadditive C]

/-- A family of objects without morphisms of negative degree between its members, and without
nonzero morphisms between its members that are not isomorphisms. -/
structure IsSimpleMinded (M : ι → C) : Prop where
  eq_zero (b c : ι) (n : ℤ) (f : M b ⟶ (M c)⟦n⟧) : n < 0 → f = 0
  isIso (b c : ι) (f : M b ⟶ M c) : f ≠ 0 → IsIso f

variable [∀ n : ℤ, (shiftFunctor C n).Additive]

/-- There are no nonzero morphisms from a higher to a lower shift within a simple-minded family. -/
theorem IsSimpleMinded.shift_eq_zero (hM : IsSimpleMinded M) {b c : ι} {m n : ℤ} (h : n < m)
    (f : (M b)⟦m⟧ ⟶ (M c)⟦n⟧) : f = 0 := by
  let e := (shiftFunctorAdd' C (n - m) m n (by lia)).app (M c)
  obtain ⟨g, hg⟩ := (shiftFunctor C m).map_surjective (f ≫ e.hom)
  rw [hM.eq_zero b c (n - m) g (by lia), Functor.map_zero] at hg
  rw [← cancel_mono e.hom, ← hg, zero_comp]

/-- A nonzero morphism between equal shifts of members of a simple-minded family is invertible. -/
theorem IsSimpleMinded.isIso_shift (hM : IsSimpleMinded M) {b c : ι} {m : ℤ}
    (f : (M b)⟦m⟧ ⟶ (M c)⟦m⟧) (hf : f ≠ 0) : IsIso f := by
  obtain ⟨g, rfl⟩ := (shiftFunctor C m).map_surjective f
  have := hM.isIso b c g fun h => hf (by rw [h, Functor.map_zero])
  infer_instance

variable [HasZeroObject C] [Pretriangulated C]

section ExtensionClosure

variable {P Q : ObjectProperty C}

/-- The iterated extensions of objects satisfying `P`. -/
def extensionClosure (P : ObjectProperty C) : ObjectProperty C := fun X =>
  ∃ n, P.extensionProductIter n X

/-- The extension closure contains the objects that it is built from. -/
theorem le_extensionClosure : P ≤ extensionClosure P := fun _ h => ⟨0, h⟩

/-- A larger class of objects has a larger extension closure. -/
theorem extensionClosure_mono (h : P ≤ Q) : extensionClosure P ≤ extensionClosure Q :=
  fun X ⟨n, hX⟩ => ⟨n, monotone_extensionProductIter h n X hX⟩

/-- A class that is closed under extensions contains the extension closure of each part of it. -/
theorem extensionClosure_le [Q.IsTriangulatedClosed₂] [Q.IsClosedUnderIsomorphisms] (h : P ≤ Q) :
    extensionClosure P ≤ Q := fun X ⟨n, hX⟩ =>
  extensionProductIter_le_of_isTriangulatedClosed₂ P h n X hX

instance [P.ContainsZero] : (extensionClosure P).ContainsZero where
  exists_zero := let ⟨Z, hZ, h⟩ := P.exists_prop_of_containsZero; ⟨Z, hZ, le_extensionClosure _ h⟩

instance [P.IsClosedUnderIsomorphisms] : (extensionClosure P).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro X Y e ⟨n, hX⟩
    refine ⟨n, ?_⟩
    obtain - | n := n
    · exact P.prop_of_iso e hX
    · rw [extensionProductIter_succ] at hX ⊢
      exact (extensionProduct _ _).prop_of_iso e hX

variable [IsTriangulated C]

instance [P.IsClosedUnderIsomorphisms] : (extensionClosure P).IsTriangulatedClosed₂ :=
  .mk' fun _ hT ⟨n, hn⟩ ⟨m, hm⟩ =>
    ⟨n + (m + 1), extensionProductIter_add' P rfl ▸ ⟨_, _, _, _, _, hT, hn, hm⟩⟩

/-- An inclusion `Q * P ≤ P * Q` of classes of extensions passes to iterated extensions of `Q`. -/
theorem extensionProduct_iter_le (h : extensionProduct Q P ≤ extensionProduct P Q) (n : ℕ) :
    extensionProduct (Q.extensionProductIter n) P ≤
      extensionProduct P (Q.extensionProductIter n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [extensionProductIter_succ, extensionProduct_assoc]
    refine (monotone_extensionProduct_right _ ih).trans ?_
    rw [← extensionProduct_assoc, ← extensionProduct_assoc]
    exact monotone_extensionProduct_left _ h

/-- An inclusion `Q * P ≤ P * Q` of classes of extensions passes to iterated extensions of `P`. -/
theorem extensionProduct_iter_le' (h : extensionProduct Q P ≤ extensionProduct P Q) (n : ℕ) :
    extensionProduct Q (P.extensionProductIter n) ≤
      extensionProduct (P.extensionProductIter n) Q := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [extensionProductIter_succ, ← extensionProduct_assoc]
    refine (monotone_extensionProduct_left _ h).trans ?_
    rw [extensionProduct_assoc, extensionProduct_assoc]
    exact monotone_extensionProduct_right _ ih

/-- If every extension of an object of `P` by one of `Q` is also an extension of an object of `Q` by
one of `P`, then in an iterated extension the objects of `P` can be moved to the front. -/
theorem extensionClosure_sup_le [P.IsClosedUnderIsomorphisms] [Q.IsClosedUnderIsomorphisms]
    [P.ContainsZero] [Q.ContainsZero] (h : extensionProduct Q P ≤ extensionProduct P Q) :
    extensionClosure (P ⊔ Q) ≤ extensionProduct (extensionClosure P) (extensionClosure Q) := by
  have h1 : extensionProduct (extensionClosure Q) (extensionClosure P) ≤
      extensionProduct (extensionClosure P) (extensionClosure Q) := by
    rintro X ⟨A, B, f, g, d, hT, ⟨n, hA⟩, m, hB⟩
    obtain ⟨A', B', f', g', d', hT', hA', hB'⟩ :=
      extensionProduct_iter_le' (extensionProduct_iter_le h n) m X ⟨A, B, f, g, d, hT, hA, hB⟩
    exact ⟨A', B', f', g', d', hT', ⟨m, hA'⟩, n, hB'⟩
  have h2 : (extensionProduct (extensionClosure P) (extensionClosure Q)).IsTriangulatedClosed₂ :=
    .mk' fun T hT hA hB => by
      have hX : extensionProduct (extensionProduct (extensionClosure P) (extensionClosure Q))
          (extensionProduct (extensionClosure P) (extensionClosure Q)) T.obj₂ :=
        ⟨_, _, _, _, _, hT, hA, hB⟩
      rw [extensionProduct_assoc, ← extensionProduct_assoc (extensionClosure Q)] at hX
      replace hX := monotone_extensionProduct_right _ (monotone_extensionProduct_left _ h1) _ hX
      rw [extensionProduct_assoc, ← extensionProduct_assoc (extensionClosure P)] at hX
      exact monotone_extensionProduct_left _
        (extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) _
        (monotone_extensionProduct_right _
          (extensionProduct_le_of_isTriangulatedClosed₂ le_rfl le_rfl) _ hX)
  exact extensionClosure_le (sup_le (le_extensionClosure.trans (le_extensionProduct_left _))
    (le_extensionClosure.trans (le_extensionProduct_right _)))

end ExtensionClosure

namespace IsSimpleMinded

variable (hM : IsSimpleMinded M)

include hM

/-- An extension of a larger shift by a smaller one either splits or is zero. -/
theorem extensionProduct_le (a : ℤ) :
    extensionProduct (shiftsIn M (Set.Iic a)) (shiftsIn M (Set.Ioi a)) ≤
      extensionProduct (shiftsIn M (Set.Ioi a)) (shiftsIn M (Set.Iic a)) := by
  rintro X ⟨A, B, f, g, d, hT, hA, hB⟩
  by_cases hd : d = 0
  · obtain ⟨e, -⟩ := exists_iso_binaryBiproduct_of_distTriang _ hT hd
    exact (extensionProduct _ _).prop_of_iso (biprod.braiding B A ≪≫ e.symm)
      ⟨_, _, _, _, _, binaryBiproductTriangle_distinguished B A, hB, hA⟩
  suffices IsIso d from le_extensionProduct_left _ _
    (.inl (Triangle.isZero₂_of_isIso₃ _ hT this))
  obtain hA | ⟨b, m, hm, ⟨e⟩⟩ := hA
  · exact (hd ((Functor.map_isZero _ hA).eq_of_tgt _ _)).elim
  obtain hB | ⟨c, n, hn, ⟨e'⟩⟩ := hB
  · exact (hd (hB.eq_of_src _ _)).elim
  let i := (shiftFunctor C (1 : ℤ)).mapIso e ≪≫
    ((shiftFunctorAdd' C m 1 (m + 1) rfl).app (M b)).symm
  have hi : e'.inv ≫ d ≫ i.hom ≠ 0 := by
    rwa [ne_eq, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]
  obtain rfl : n = m + 1 := by
    by_contra h
    exact hi (hM.shift_eq_zero (lt_of_le_of_ne (Int.add_one_le_iff.2 (lt_of_le_of_lt hm hn))
      (Ne.symm h)) _)
  have := hM.isIso_shift _ hi
  have := IsIso.of_isIso_comp_left e'.inv (d ≫ i.hom)
  exact IsIso.of_isIso_comp_right d i.hom

variable [IsTriangulated C]

/-- An iterated extension of shifts can be reordered: the shifts by more than `a` come first. -/
theorem exists_triangle (a : ℤ) {X : C} (hX : extensionClosure (shiftsIn M Set.univ) X) :
    extensionProduct (extensionClosure (shiftsIn M (Set.Ioi a)))
      (extensionClosure (shiftsIn M (Set.Iic a))) X := by
  refine extensionClosure_sup_le (hM.extensionProduct_le a) X
    (extensionClosure_mono (fun Y hY => ?_) X hX)
  obtain hY | ⟨c, k, -, e⟩ := hY
  · exact .inl (.inl hY)
  · obtain hk | hk := lt_or_ge a k
    · exact .inl (.inr ⟨c, k, hk, e⟩)
    · exact .inr (.inr ⟨c, k, hk, e⟩)

/-- A direct summand of an iterated extension of shifts is a direct summand of an iterated extension
of shifts by more than `a`, if it has no morphisms to the other shifts. -/
theorem retractClosure_of_hom_eq_zero (a : ℤ) {X : C}
    (hX : (extensionClosure (shiftsIn M Set.univ)).retractClosure X)
    (h : ∀ c, ∀ n ≤ a, ∀ f : X ⟶ (M c)⟦n⟧, f = 0) :
    (extensionClosure (shiftsIn M (Set.Ioi a))).retractClosure X := by
  obtain ⟨Y, hY, ⟨r⟩⟩ := hX
  obtain ⟨U, V, f, g, d, hT, hU, hV⟩ := hM.exists_triangle a hY
  have h0 : extensionClosure (shiftsIn M (Set.Iic a)) ≤ (singleton X).rightOrthogonal :=
    extensionClosure_le <| shiftsIn_le fun c n hn Z f hZ => by
      obtain ⟨⟩ := hZ
      exact h c n hn f
  obtain ⟨x : X ⟶ U, hx : r.i = x ≫ f⟩ := Triangle.coyoneda_exact₂ _ hT r.i (h0 V hV _ ⟨()⟩)
  exact ⟨U, hU, ⟨⟨x, f ≫ r.r, by rw [← Category.assoc, ← hx, r.retract]⟩⟩⟩

/-- A direct summand of an iterated extension of shifts is a direct summand of an iterated extension
of shifts by at most `a`, if it has no morphisms from the other shifts. -/
theorem retractClosure_of_eq_zero_hom (a : ℤ) {X : C}
    (hX : (extensionClosure (shiftsIn M Set.univ)).retractClosure X)
    (h : ∀ c, ∀ n > a, ∀ f : (M c)⟦n⟧ ⟶ X, f = 0) :
    (extensionClosure (shiftsIn M (Set.Iic a))).retractClosure X := by
  obtain ⟨Y, hY, ⟨r⟩⟩ := hX
  obtain ⟨U, V, f, g, d, hT, hU, hV⟩ := hM.exists_triangle a hY
  have h0 : extensionClosure (shiftsIn M (Set.Ioi a)) ≤ (singleton X).leftOrthogonal :=
    extensionClosure_le <| shiftsIn_le fun c n hn Z f hZ => by
      obtain ⟨⟩ := hZ
      exact h c n hn f
  obtain ⟨x : V ⟶ X, hx : r.r = g ≫ x⟩ := Triangle.yoneda_exact₂ _ hT r.r (h0 U hU _ ⟨()⟩)
  exact ⟨V, hV, ⟨⟨r.i ≫ g, x, by rw [Category.assoc, ← hx, r.retract]⟩⟩⟩

end IsSimpleMinded

end ComparisonTheorems.GeometricCanonicalBasis
