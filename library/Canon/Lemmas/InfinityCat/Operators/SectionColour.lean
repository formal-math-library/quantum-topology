import Canon.InfinityCat.Dualisable
import Canon.Lemmas.InfinityCat.Operators.ColourSquares
import Canon.Lemmas.InfinityCat.Operators.TensorTriple
import Canon.Lemmas.DerivedGeometry.PerfectStacks.LineBundleDual
import Canon.Lemmas.DerivedGeometry.PerfectStacks.PowerAlgebra

/-!
# Edges out of the empty tuple as maps out of the unit

An edge over the map from `{*}` to `{*, 1}` is a map out of the unit of the monoidal homotopy
category, and a symmetric monoidal functor makes it invertible exactly when it makes the edge
coCartesian.  A tensor power of an object is its power in the monoidal homotopy category.

See more: Lurie, *Higher algebra*, Remark 2.1.2.18.

## Main results

* `InfinityCat.Operators.exists_unitMap_of_edge`: the map of an edge out of the empty tuple.
* `InfinityCat.Operators.nonempty_iso_linePower_of_isTensorOf`: tensor powers.
-/

universe w v u

open CategoryTheory SSet Simplicial MonoidalCategory

namespace InfinityCat.Operators

open DerivedGeometry.PerfectStacks SymmetricMonoidalInfinityCategory

/-- Operations with disjoint selections into one object combine to a universal operation into
its power if they are universal. -/
theorem exists_universal_linePower {E : Type v} [Category.{w} E] {P : E ⥤ FinPtd.{u}}
    (hP : IsOperatorCategory P) {a : E} (X : Colours hP) :
    ∀ (k : ℕ) (π : Fin k → (a ⟶ X.1)), (∀ i, IsUniversalArrow P (π i)) →
      (∀ i j, i ≠ j → Disjoint (selection (π i)) (selection (π j))) →
      ∃ f : a ⟶ (linePower X k).1, IsUniversalArrow P f ∧
        ∀ q, selection f q = none ↔ ∀ i, selection (π i) q = none := by
  intro k
  induction k with
  | zero =>
    exact fun π _ _ => ⟨unitOp hP a, isUniversalArrow_unitOp hP a, fun q =>
      iff_of_true (by rw [selection_unitOp]; rfl) fun i => i.elim0⟩
  | succ k ih =>
    intro π hπ hd
    obtain ⟨f, hf, hfs⟩ := ih (fun i => π i.succ)
      (fun i => hπ _) fun i j h => hd _ _ fun e => h (Fin.succ_injective _ e)
    have H : Disjoint (selection (π 0)) (selection f) := fun q => by
      by_cases h : ∀ i : Fin k, selection (π i.succ) q = none
      · exact Or.inr ((hfs q).2 h)
      · obtain ⟨i, hi⟩ := not_forall.1 h
        exact (hd 0 i.succ (Fin.succ_ne_zero i).symm q).elim Or.inl fun e => absurd e hi
    refine ⟨combine hP (π 0) f H, isUniversalArrow_combine hP H (hπ 0) hf, fun q => ?_⟩
    refine (Eq.congr_left (congrFun (selection_combine hP (π 0) f H) q)).trans ?_
    change Option.or _ _ = none ↔ _
    rw [Option.or_eq_none_iff, hfs q, Fin.forall_fin_succ]

variable {C : SymmetricMonoidalInfinityCategory.{u}}

/-- A tensor power of an object is its power in the monoidal homotopy category. -/
theorem nonempty_iso_linePower_of_isTensorOf {n : ℕ} {x t : C.total _⦋0⦌}
    (h : InfinityCat.IsTensorOf C.proj (fun _ : Fin n => x) t)
    (hx : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk x) = FinPtd.of 1)
    (ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1) :
    Nonempty (colourMk t ht ≅
      linePower (C := Colours (isOperatorCategory_homotopyIndex C)) (colourMk x hx) n) := by
  obtain ⟨a, ha, e, he, hpe⟩ := h
  choose e' he' hpe' using ha
  let X : Colours (isOperatorCategory_homotopyIndex C) := colourMk x hx
  let T : Colour (homotopyIndex C.proj) := ⟨Truncated.HomotopyCategory.mk t, ht⟩
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a ⟶ T.1 :=
    edgeClass C e
  let π : Fin n → (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a ⟶ X.1) :=
    fun i => edgeClass C (e' i)
  have h' := isStronglyCocartesian_edgeClass (FinPtd.fold.{u} n) e he hpe
  have hi := fun i => isStronglyCocartesian_edgeClass (FinPtd.rho.{u} n i) (e' i) (he' i) (hpe' i)
  have := h'.toIsHomLift
  have hd := IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} n) (edgeClass C e)
  have hs : ∀ i, selection (π i) = eqToHom hd ≫ FinPtd.rho.{u} n i := fun i =>
    selection_of_isHomLift (π i) (hi i).toIsHomLift
  obtain ⟨f, hf, hfs⟩ := exists_universal_linePower (isOperatorCategory_homotopyIndex C) X n π
    (fun i => isUniversalArrow_of_isStronglyCocartesian (hi i)) fun i j hij => by
      rw [hs i, hs j]
      exact (disjoint_rho hij).comp _
  refine ⟨descIso (f := c) (g := f) (isUniversalArrow_of_isStronglyCocartesian h') hf ?_⟩
  rw [selection_of_isHomLift c h'.toIsHomLift]
  funext q
  have key : ∀ {m : FinPtd.{u}} (e : m = FinPtd.of n) (r : Fin m.card),
      ∃ i, (eqToHom e ≫ FinPtd.rho.{u} n i) r ≠ none ∧
        (eqToHom e ≫ FinPtd.fold.{u} n) r = some (0 : Fin 1) := by
    rintro m rfl r
    refine ⟨r, ?_, rfl⟩
    change (if r = r then some (0 : Fin 1) else none) ≠ none
    simp
  obtain ⟨i, hq, hq'⟩ := key hd q
  rcases hfq : selection f q with _ | b
  · exact absurd (((hfs q).1 hfq) i) (by rw [hs i]; exact hq)
  · exact hq'.trans (congrArg some (Subsingleton.elim (α := Fin 1) 0 b))

/-- **An edge out of the empty tuple is a map out of the unit**, made invertible by a symmetric
monoidal functor exactly when the functor makes the edge coCartesian. -/
theorem exists_unitMap_of_edge {a t : C.total _⦋0⦌} (s : Edge a t)
    (hs : C.proj.app _ s.edge = (NFin.fold 0).edge) :
    ∃ (ht : (homotopyIndex C.proj).obj (Truncated.HomotopyCategory.mk t) = FinPtd.of 1)
      (σ : 𝟙_ (Colours (isOperatorCategory_homotopyIndex C)) ⟶ colourMk t ht),
      ∀ {D : SymmetricMonoidalInfinityCategory.{u}} {f : C.total ⟶ D.total}
        (hf : IsSymmetricMonoidalFunctor C D f),
        IsIso ((colourMap hf).map σ) ↔ IsCoCartesianEdge D.proj (f.app _ s.edge) := by
  have hl : (homotopyIndex C.proj).IsHomLift (FinPtd.fold.{u} 0) (edgeClass C s) :=
    isHomLift_homMk (projNerve C) s _ hs
  have ht := IsHomLift.codomain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0) (edgeClass C s)
  have ha := IsHomLift.domain_eq (homotopyIndex C.proj) (FinPtd.fold.{u} 0) (edgeClass C s)
  let hP := isOperatorCategory_homotopyIndex C
  let T : Colour (homotopyIndex C.proj) := ⟨Truncated.HomotopyCategory.mk t, ht⟩
  let c : Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a ⟶ T.1 :=
    edgeClass C s
  let σ : unitColour hP ⟶ T := desc (isUniversalArrow_unitOp hP _) c (funext fun q =>
    (Fin.cast (congrArg FinPtd.card ha) q).elim0)
  refine ⟨ht, σ, fun {D f} hf => ?_⟩
  let R := ofSymMon hf
  have hu := R.preservesUniversal _ (isUniversalArrow_unitOp hP
    (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a))
  have hc : R.functor.map c = R.functor.map (unitOp hP _) ≫ R.functor.map σ.1 := by
    rw [← Functor.map_comp, fac_desc]
  refine ⟨fun h => ?_, fun h => ?_⟩
  · refine isCoCartesianEdge_of_isUniversalArrow (s.map f) ?_
    have : IsIso (R.functor.map σ.1) := ⟨(inv ((colourMap hf).map σ)).1,
      congrArg Subtype.val (IsIso.hom_inv_id ((colourMap hf).map σ)),
      congrArg Subtype.val (IsIso.inv_hom_id ((colourMap hf).map σ))⟩
    have h' : IsUniversalArrow (homotopyIndex D.proj) (R.functor.map c) :=
      hc ▸ hu.comp (isUniversalArrow_of_isIso _)
    exact h'
  · have h' : IsUniversalArrow (homotopyIndex D.proj) (R.op (x := T) c) :=
      isUniversalArrow_edgeClass D (e := s.map f) h
    have hsel : selection (R.op (x := unitColour hP) (unitOp hP
        (Truncated.HomotopyCategory.mk (V := (truncation 2).obj C.total) a))) =
          selection (R.op (x := T) c) := by
      rw [selection_op, selection_op]
      exact congrArg (_ ≫ ·) (funext fun q => (Fin.cast (congrArg FinPtd.card ha) q).elim0)
    let i := descIso (x := R.colour (unitColour hP)) (y := R.colour T) hu h' hsel
    have e : (colourMap hf).map σ = i.hom :=
      colourHom_ext (x := R.colour (unitColour hP)) (y := R.colour T) hu
        (hc.symm.trans (fac_descIso (x := R.colour (unitColour hP)) (y := R.colour T)
          (hf := hu) (hg := h') (h := hsel)).symm)
    rw [e]
    exact i.isIso_hom

end InfinityCat.Operators
