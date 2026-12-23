/-
Algebras of conormal tori with matched generators.
-/
import Canon.Lemmas.FurtherProofs.KnotContact.Counts.ConormalChain
import Canon.Lemmas.FurtherProofs.KnotContact.Isotopy.LeadingDiscs
import Canon.Lemmas.FurtherProofs.KnotContact.Windows.Matching

/-!
# Leading discs and the algebra of a conormal torus

A disc with one letter gives a unit times this letter.  So a cobordism matches the generators of
two Legendrian algebras if at each chord above there is one disc with the chord below that
corresponds to it, and all others have shorter letters.

## Main results

* `KnotContact.IsFramedDifferential.mem_below`, `KnotContact.IsFramedDifferential.exists_unit`:
  the letters of a differential.
* `KnotContact.isStableTameIsomorphic_of_hasLeadingDisc`: algebras with matched generators are
  stable tame isomorphic.
-/

open NgDGA
open scoped LaurentPolynomial

noncomputable section

namespace KnotContact

namespace DiscKind.Count

variable {X Y : Type} {𝒟 : DiscKind X Y} (C : 𝒟.Count) {w : Y → ℕ} {a : X} {y : Y}

/-- The part of the value that is due to one disc. -/
private def part (i : C.toDiscCount.disc a) : FreeAlgebra Coefficient Y :=
  (fibreScalar ((C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)) * ∏ j, torusScalar (C.arc i j)) •
    (List.ofFn fun j => FreeAlgebra.ι Coefficient (𝒟.chord (C.disc i) j)).prod

private theorem wordFree_value :
    wordFree fibreScalar torusScalar (C.toDiscCount.value a) =
      ∑ i : C.toDiscCount.disc a, C.part i := by
  rw [DiscCount.value, map_sum]
  exact Finset.sum_congr rfl fun i _ => wordFree_alternatingWord _ _ _ _ _

private theorem part_mem_below {i : C.toDiscCount.disc a} {n : ℕ}
    (h : ∀ j, w (𝒟.chord (C.disc i) j) < n) : C.part i ∈ below Coefficient w n :=
  Subalgebra.smul_mem _ (Subalgebra.list_prod_mem _ fun x hx => by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hx
    exact ι_mem_below (h j)) _

/-- A value with letters of small rank. -/
theorem wordFree_value_mem_below {n : ℕ}
    (h : ∀ (i : C.index a) j, w (𝒟.chord (C.disc i) j) < n) :
    wordFree fibreScalar torusScalar (C.toDiscCount.value a) ∈ below Coefficient w n := by
  rw [wordFree_value]
  exact sum_mem fun i _ => C.part_mem_below (h i)

/-- The factor of a disc is a unit. -/
theorem isUnit_scalar (i : C.toDiscCount.disc a) : IsUnit
    (fibreScalar ((C.sign i : ℤ) • LaurentPolynomial.T (C.fibre i)) *
      ∏ j, torusScalar (C.arc i j)) := by
  refine IsUnit.mul (IsUnit.map _ ?_) (IsUnit.prod_univ_iff.2 fun j => ?_)
  · rw [zsmul_eq_mul]
    exact ((C.sign i).isUnit.map (Int.castRingHom _)).mul (LaurentPolynomial.isUnit_T _)
  · exact (Group.isUnit (C.arc i j)).map torusScalar

variable {C} in
/-- The value of a count with a leading disc. -/
theorem HasLeadingDisc.exists_unit (h : C.HasLeadingDisc w a y) : ∃ u : Coefficientˣ,
    wordFree fibreScalar torusScalar (C.toDiscCount.value a) -
      (u : Coefficient) • FreeAlgebra.ι Coefficient y ∈ below Coefficient w (w y) := by
  classical
  obtain ⟨i, ⟨h1, h2⟩, h3⟩ := h
  obtain ⟨u, hu⟩ := C.isUnit_scalar i
  have h4 : (List.ofFn fun j => FreeAlgebra.ι Coefficient (𝒟.chord (C.disc i) j)).prod =
      FreeAlgebra.ι Coefficient y := by
    simp only [h2, List.ofFn_const, h1, List.replicate_one, List.prod_singleton]
  have h5 : C.part i = (u : Coefficient) • FreeAlgebra.ι Coefficient y :=
    congrArg₂ (· • ·) hu.symm h4
  refine ⟨u, ?_⟩
  rw [wordFree_value, ← h5,
    ← Finset.add_sum_erase _ _ (Finset.mem_univ (α := C.toDiscCount.disc a) i), add_sub_cancel_left]
  exact sum_mem fun i' hi' => C.part_mem_below (h3 i' (Finset.ne_of_mem_erase hi'))

end DiscKind.Count

namespace IsFramedDifferential

variable {K : SpaceKnot} {J : Phase → Phase →L[ℝ] Phase}
  {d : ReebChord K → FreeAlgebra Coefficient (ReebChord K)} {w : ReebChord K → ℕ}

/-- The letters of the discs are those of the differential. -/
theorem mem_below (h : IsFramedDifferential K J d) {c : ReebChord K} {n : ℕ}
    (hc : ∀ D : ConeDisc K J, D.positive = c → D.IsRigid → ∀ i, w (D.negative i) < n) :
    d c ∈ below Coefficient w n := by
  obtain ⟨N, hN, cap, path, C, rfl⟩ := h.exists_count
  exact C.wordFree_value_mem_below fun i j => hc _ (C.top_eq i) (C.isRigid i) j

/-- One disc with one letter gives a unit times this letter. -/
theorem exists_unit (h : IsFramedDifferential K J d) {D : ConeDisc K J} (hD : D.IsRigid)
    (h1 : D.arity = 1) {y : ReebChord K} (hy : ∀ i, D.negative i = y)
    (hE : ∀ E : ConeDisc K J, E.positive = D.positive → E.IsRigid →
      D.IsSame E ∨ ∀ i, w (E.negative i) < w y) : ∃ u : Coefficientˣ,
        d D.positive - (u : Coefficient) • FreeAlgebra.ι Coefficient y ∈
          below Coefficient w (w y) := by
  obtain ⟨N, hN, cap, path, C, rfl⟩ := h.exists_count
  obtain ⟨i, hi⟩ := C.exists_isSame D hD
  have hi' := (ConeDisc.isSame_iff _ _).2 hi
  obtain ⟨_, _, _, _, _, h2, _, h3, _⟩ := id hi'
  refine DiscKind.Count.HasLeadingDisc.exists_unit (C := C)
    ⟨i, ⟨h2.trans h1, fun j => (h3 j).1.symm.trans (hy _)⟩, fun i' hi'' => ?_⟩
  refine (hE _ (C.top_eq i') (C.isRigid i')).resolve_left fun h4 => hi'' ?_
  exact (C.injective i i' ((HalfMap.isMoved_equivalence _).trans hi
    ((ConeDisc.isSame_iff _ _).1 h4))).symm

end IsFramedDifferential

/-- **Legendrian algebras with matched generators.**  Some chords of the two knots correspond, and
the others form pairs of one rank.  Suppose that a cobordism has leading discs at the first ones,
that the differential of the first chord of a pair is a unit times the second one up to letters of
smaller rank, and that all other letters are of smaller rank.  Then the algebras are stable tame
isomorphic. -/
theorem isStableTameIsomorphic_of_hasLeadingDisc {K₀ K₁ : SpaceKnot} {p₀ p₁ : Space}
    {J₀ J₁ : Phase → Phase →L[ℝ] Phase}
    {d₀ : ReebChord K₀ → FreeAlgebra Coefficient (ReebChord K₀)}
    {d₁ : ReebChord K₁ → FreeAlgebra Coefficient (ReebChord K₁)}
    (h₀ : Windows.IsSemifree ReebChord.degree d₀) (h₁ : Windows.IsSemifree ReebChord.degree d₁)
    {C : Cobordism K₀ p₀ J₀ K₁ p₁ J₁} {W : C.ArcRule}
    {cap₁ : ∀ c : ReebChord K₁, FramedCapping J₁ c}
    {cap₀ : ∀ c : ReebChord K₀, FramedCapping J₀ c} {F : (C.knotKind W cap₁ cap₀).Count}
    (hF : ∀ c, Cobordism.chainMap F (d₁ c) = signedDer ReebChord.degree d₀
      (Cobordism.chainMap F (FreeAlgebra.ι Coefficient c)))
    {I Q₁ Q₀ : Type*} [Finite I] [Finite Q₁] [Finite Q₀] (e₁ : I ⊕ (Q₁ ⊕ Q₁) ≃ ReebChord K₁)
    (e₀ : I ⊕ (Q₀ ⊕ Q₀) ≃ ReebChord K₀) {w₁ : ReebChord K₁ → ℕ} {w₀ : ReebChord K₀ → ℕ}
    (hw : ∀ i, w₁ (e₁ (.inl i)) = w₀ (e₀ (.inl i)))
    (hw₁ : ∀ q, w₁ (e₁ (.inr (.inr q))) = w₁ (e₁ (.inr (.inl q))))
    (hw₀ : ∀ q, w₀ (e₀ (.inr (.inr q))) = w₀ (e₀ (.inr (.inl q))))
    (hlead : ∀ i, F.HasLeadingDisc w₀ (e₁ (.inl i)) (e₀ (.inl i)))
    (hsmall : ∀ q (i : F.index (e₁ (.inr q))) j,
      w₀ ((C.knotKind W cap₁ cap₀).chord (F.disc i) j) < w₁ (e₁ (.inr q)))
    (h₁I : ∀ i, d₁ (e₁ (.inl i)) ∈ below Coefficient w₁ (w₁ (e₁ (.inl i))))
    (h₀I : ∀ i, d₀ (e₀ (.inl i)) ∈ below Coefficient w₀ (w₀ (e₀ (.inl i))))
    (h₁x : ∀ q, ∃ u : Coefficientˣ, d₁ (e₁ (.inr (.inl q))) -
      (u : Coefficient) • FreeAlgebra.ι Coefficient (e₁ (.inr (.inr q))) ∈
        below Coefficient w₁ (w₁ (e₁ (.inr (.inr q)))))
    (h₀x : ∀ q, ∃ u : Coefficientˣ, d₀ (e₀ (.inr (.inl q))) -
      (u : Coefficient) • FreeAlgebra.ι Coefficient (e₀ (.inr (.inr q))) ∈
        below Coefficient w₀ (w₀ (e₀ (.inr (.inr q)))))
    (h₁y : ∀ q, d₁ (e₁ (.inr (.inr q))) ∈ below Coefficient w₁ (w₁ (e₁ (.inr (.inr q)))))
    (h₀y : ∀ q, d₀ (e₀ (.inr (.inr q))) ∈ below Coefficient w₀ (w₀ (e₀ (.inr (.inr q))))) :
    IsStableTameIsomorphic ReebChord.degree d₁ ReebChord.degree d₀ := by
  choose u₁ hu₁ using h₁x
  choose u₀ hu₀ using h₀x
  choose c hc using fun i => (hlead i).exists_unit
  let ε : Coefficient →+* ℤ := (AddMonoidAlgebra.lift ℤ ℤ (Fin 3 →₀ ℤ) 1).toRingHom
  have := ε.charZero
  refine Windows.isStableTameIsomorphic_of_matching ε h₁ h₀ (Cobordism.chainMap_ι_mem_homog F) hF
    e₁ e₀ (a := u₁) (b := u₀) (c := c) (w := w₁) (w' := w₀) (fun i => (hw i).symm) hw₁ hw₀ h₁I
    (fun q => hw₁ q ▸ hu₁ q) h₁y h₀I (fun q => hw₀ q ▸ hu₀ q) h₀y (fun i => ?_) fun q => ?_ <;>
    rw [Cobordism.chainMap, FreeAlgebra.lift_ι_apply]
  · exact hw i ▸ hc i
  · exact F.wordFree_value_mem_below (hsmall q)

end KnotContact

end
