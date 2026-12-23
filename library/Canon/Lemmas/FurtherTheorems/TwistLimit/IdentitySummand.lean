/-
Complexes of tangles with the identity tangle in degree zero and turnbacks below.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.SummandSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.ConeSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.SlotSplitting
import Canon.Lemmas.BarNatan.JonesWenzl.TwistModel
import Canon.Lemmas.FoamCategories.Kirby.StackUnitNaturality
import Canon.Lemmas.FurtherTheorems.SequenceLimit.Limit
import Canon.Lemmas.FurtherNotions.OneSidedTurnbacks

/-!
# The identity tangle as a subcomplex

A complex of tangles that has the identity tangle in degree `0` and turnbacks in negative degrees,
as the complexes of negative braids and the categorified projectors have, contains straight strands
as a degreewise split subcomplex.  A chain map between two such complexes that is an isomorphism in
degree `0` becomes a homotopy equivalence under a complex that cups make contractible.

## Main results

* `FurtherTheorems.TwistLimit.exists_straightSplitting`: straight strands as a subcomplex.
* `FurtherTheorems.TwistLimit.homotopyEquivalences_stackHom_of_isIso`: chain maps under a complex that
  cups make contractible.
-/

open CategoryTheory Limits HomologicalComplex BarNatan BarNatan.TwistedSum FoamCat
open FurtherTheorems.SequenceLimit

noncomputable section

namespace FurtherTheorems.TwistLimit

variable {R : Type} [CommRing R] {n : ℕ}

/-- **Straight strands as a subcomplex**: if the identity tangle is the one summand in degree `0`
and all other summands are turnbacks in negative degrees, straight strands are a degreewise split
subcomplex, with the turnbacks as quotient. -/
theorem exists_straightSplitting {K : CochainComplex (Mat_ (ShiftedDotted R (n + n))) ℤ}
    {x : (K.X 0).ι} (hs : ((K.X 0).X x).shift = 0) (hI : IsIdentityTangle ((K.X 0).X x))
    (hpos : ∀ p, 0 < p → IsZero (K.X p)) (hx : ∀ y : Σ p, (K.X p).ι, y ≠ ⟨0, x⟩ →
      y.1 < 0 ∧ HasTurnback ((K.X y.1).X y.2).smoothing.toDiagram) :
    ∃ (T : TangleKom R (n + n)) (_ : Splitting (straightKom R n).1 T.1 K),
      ∀ p (b : (T.1.X p).ι), p < 0 ∧ HasTurnback ((T.1.X p).X b).smoothing.toDiagram := by
  obtain ⟨e⟩ := nonempty_iso_id hI hs
  obtain ⟨A, T, s, e₀, φ, -, hφ, hT, -⟩ := exists_topSplitting K 0 x fun j b => by
    by_cases hj : (ComplexShape.up ℤ).Rel 0 j
    · exact congrFun (congrFun ((hpos j (by
        simp only [ComplexShape.up_Rel] at hj; omega)).eq_of_tgt (K.d 0 j) 0) x) b
    · rw [K.shape 0 j hj]; rfl
  have hT' : ∀ p (b : (T.X p).ι), p < 0 ∧ HasTurnback ((T.X p).X b).smoothing.toDiagram :=
    fun p b => by
      rw [hT]
      exact hx ⟨p, φ p b⟩ fun h => by
        obtain ⟨rfl, h⟩ := Sigma.mk.inj h
        exact hφ b (eq_of_heq h)
  refine ⟨⟨T, 0, fun p hp => ?_⟩, s.congr (e₀ ≪≫ oneSummandMapIso 0 e) (.refl _) (.refl _), hT'⟩
  have : IsEmpty (T.X p).ι := ⟨fun b => absurd (hT' p b).1 (not_lt.2 hp.le)⟩
  exact isZero_mat_of_isEmpty _

/-- The inclusion of a split subcomplex is an isomorphism where the quotient vanishes. -/
theorem isIso_incl_f {C : Type*} [Category C] [Preadditive C] {c : ComplexShape ℤ}
    {A B M : HomologicalComplex (Mat_ C) c} (s : Splitting A B M) {i : ℤ} (h : IsZero (B.X i)) :
    IsIso (s.incl.f i) :=
  ⟨s.ret i, s.incl_ret i, by
    have h' := s.total i
    rwa [h.eq_of_tgt (s.proj.f i) 0, zero_comp, add_zero] at h'⟩

section Stack

variable {a b c : ℕ}

/-- **Stacked homotopy equivalences** are homotopy equivalences. -/
theorem homotopyEquivalences_stackHom {X X' : TangleKom R (b + c)} {Y Y' : TangleKom R (a + b)}
    {f : X.1 ⟶ X'.1} {g : Y.1 ⟶ Y'.1} (hf : homotopyEquivalences _ _ f)
    (hg : homotopyEquivalences _ _ g) : homotopyEquivalences _ _ (stackHom f g) := by
  obtain ⟨e, rfl⟩ := hf
  obtain ⟨e', rfl⟩ := hg
  obtain ⟨h₁⟩ := nonempty_homotopy_stackHom e.homotopyHomInvId e'.homotopyHomInvId
  obtain ⟨h₂⟩ := nonempty_homotopy_stackHom e.homotopyInvHomId e'.homotopyInvHomId
  exact ⟨{
    hom := stackHom e.hom e'.hom
    inv := stackHom e.inv e'.inv
    homotopyHomInvId := (Homotopy.ofEq (stackHom_comp _ _ _ _)).trans
      (h₁.trans (.ofEq (stackHom_id X Y)))
    homotopyInvHomId := (Homotopy.ofEq (stackHom_comp _ _ _ _)).trans
      (h₂.trans (.ofEq (stackHom_id X' Y'))) }, rfl⟩

end Stack

section Absorb

variable {d : ℕ} {X : TangleKom R (n + d)} (hcup : ∀ (i : ℕ) (h : i + 1 < n), IsContractibleComplex
    (stackComplex (.inl rfl) X.1 (diagramComplex R _ (Smoothing.ofDiagram (cupDiagram n i h)))
      X.2 (boundedAbove_diagramComplex R _ _)))

include hcup

/-- Under a complex that cups make contractible the inclusion of straight strands with turnbacks as
quotient becomes a homotopy equivalence. -/
theorem homotopyEquivalences_stackHom_incl {K T : TangleKom R (n + n)}
    (s : Splitting (straightKom R n).1 T.1 K.1)
    (hT : ∀ p (b : (T.1.X p).ι), HasTurnback ((T.1.X p).X b).smoothing.toDiagram) :
    homotopyEquivalences _ _ (stackHom (𝟙 X.1) s.incl) := by
  obtain ⟨E⟩ := nonempty_homotopyEquiv_mappingCone_incl
    (stackSplittingBot (.inl rfl) s (straightKom R n).2 T.2 K.2 X.2) (.refl _)
  obtain ⟨H⟩ := FurtherNotions.isContractibleComplex_stackComplex_bot (.inl rfl) X.2 T.2 fun p y =>
    isContractibleOn_stackBot_of_topArc (.inl rfl) X.2 hcup _ (hT p y).both.2
  refine (homotopyEquivalences_of_forall _ fun m =>
    (IsContractibleOn.of_homotopy H _).of_homotopyEquiv E.symm).of_homotopy (.ofEq ?_)
  exact Category.comp_id _

/-- **A chain map that is an isomorphism in degree `0`** becomes a homotopy equivalence under a
complex that cups make contractible, for complexes with straight strands in degree `0` and
turnbacks below. -/
theorem homotopyEquivalences_stackHom_of_isIso {K K' T T' : TangleKom R (n + n)}
    (s : Splitting (straightKom R n).1 T.1 K.1)
    (hT : ∀ p (b : (T.1.X p).ι), p < 0 ∧ HasTurnback ((T.1.X p).X b).smoothing.toDiagram)
    (s' : Splitting (straightKom R n).1 T'.1 K'.1)
    (hT' : ∀ p (b : (T'.1.X p).ι), p < 0 ∧ HasTurnback ((T'.1.X p).X b).smoothing.toDiagram)
    (f : K.1 ⟶ K'.1) (hf : IsIso (f.f 0)) : homotopyEquivalences _ _ (stackHom (𝟙 X.1) f) := by
  have h₀ : ∀ {T : TangleKom R (n + n)}, (∀ p (b : (T.1.X p).ι), p < 0 ∧
      HasTurnback ((T.1.X p).X b).smoothing.toDiagram) → IsZero (T.1.X 0) := fun {T} hT =>
    haveI : IsEmpty (T.1.X 0).ι := ⟨fun b => lt_irrefl _ (hT 0 b).1⟩
    isZero_mat_of_isEmpty _
  have h₁ := isIso_incl_f s (h₀ hT)
  have h₂ := isIso_incl_f s' (h₀ hT')
  -- the induced isomorphism of straight strands
  let θ : (straightKom R n).1 ⟶ (straightKom R n).1 :=
    { f := fun i => s.incl.f i ≫ f.f i ≫ s'.ret i
      comm' := fun _ _ _ => comp_zero.trans zero_comp.symm }
  have hz : ∀ i, i ≠ 0 → IsZero ((straightKom R n).1.X i) := fun i hi => isZero_oneSummand _ hi
  have h₃ : s'.ret 0 ≫ s'.incl.f 0 = 𝟙 _ := by
    rw [← s'.total 0, (h₀ hT').eq_of_tgt (s'.proj.f 0) 0, zero_comp, add_zero]
  have hθ : θ ≫ s'.incl = s.incl ≫ f := by
    ext1 i
    by_cases hi : i = 0
    · subst hi
      change (s.incl.f 0 ≫ f.f 0 ≫ s'.ret 0) ≫ s'.incl.f 0 = s.incl.f 0 ≫ f.f 0
      rw [Category.assoc, Category.assoc, h₃, Category.comp_id]
    · exact (hz i hi).eq_of_src _ _
  have (i : ℤ) : IsIso (θ.f i) := by
    by_cases hi : i = 0
    · subst hi
      have : IsIso (s'.ret 0) := ⟨s'.incl.f 0, h₃, s'.incl_ret 0⟩
      exact inferInstanceAs (IsIso (s.incl.f 0 ≫ f.f 0 ≫ s'.ret 0))
    · exact ⟨0, (hz i hi).eq_of_src _ _, (hz i hi).eq_of_src _ _⟩
  have : IsIso θ := Hom.isIso_of_components _
  refine MorphismProperty.of_precomp _ (stackHom (𝟙 X.1) s.incl) _
    (homotopyEquivalences_stackHom_incl hcup s fun p b => (hT p b).2) ?_
  rw [stackHom_comp, ← hθ, ← stackHom_comp]
  exact MorphismProperty.comp_mem _ _ _ (homotopyEquivalences_stackHom ⟨.refl X.1, rfl⟩
    (homotopyEquivalences.of_isIso θ))
      (homotopyEquivalences_stackHom_incl hcup s' fun p b => (hT' p b).2)

end Absorb

end FurtherTheorems.TwistLimit

end
