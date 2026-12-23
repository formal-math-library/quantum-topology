/-
Composites of planar arc diagrams in which every arc that enters a hole ends in it.
-/
import Canon.BarNatan.DottedOperationAbove
import Canon.Khovanov.ColouredTangle.CableArcs
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.RefineHole

/-!
# Pinned composites

Diagrams are put into the holes of a planar arc diagram.  When every marked point of their outer
circles runs to one of their own holes, the arcs of the composite are read off at once: an arc of
the outer diagram is led on at both ends, and an arc inside a hole stays.

## Main results

* `FurtherTheory.ColouredLink.nonempty_aboveComplexOp_pinned`: the operation of the composite.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_refine`: only one hole is refined.
* `FurtherTheory.ColouredLink.nonempty_homotopyEquiv_refineCable`: the same for cables.
-/

namespace FurtherTheory

namespace ColouredLink

open BarNatan BarNatan.ArcDiagram CategoryTheory

section Operation

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k : ℕ} {ι : Type} {ks : ι → ℕ}
  [Fintype ι] [LinearOrder ι] (D : ArcDiagram ι ks k) (hD : D.IsDrawable) (hc : StepsByOne sh)
  {Ω Ω' : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh}

/-- The operation keeps complexes bounded above. -/
theorem boundedAbove_aboveComplexOp (hΩ : ∀ i, boundedAbove (Ω i)) :
    boundedAbove (D.aboveComplexOp hD hc Ω hΩ) :=
  boundedAbove_boundedAboveOperation _ (isSlotAdditive_shiftedDotOp R D hD) hc _ _

/-- Equivalent complexes in the holes give equivalent complexes. -/
theorem nonempty_homotopyEquiv_aboveComplexOp (hΩ : ∀ i, boundedAbove (Ω i))
    (hΩ' : ∀ i, boundedAbove (Ω' i)) (h : ∀ i, Nonempty (HomotopyEquiv (Ω i) (Ω' i))) :
    Nonempty (HomotopyEquiv (D.aboveComplexOp hD hc Ω hΩ) (D.aboveComplexOp hD hc Ω' hΩ')) :=
  nonempty_homotopyEquiv_boundedAboveOperation hΩ hΩ' (isSlotAdditive_shiftedDotOp R D hD) hc h

end Operation

section Pinned

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k : ℕ} {ι ι' : Type} {ks : ι → ℕ}
  {ks' : ι' → ℕ} {κ : ι → Type} {ls : ∀ i, κ i → ℕ} (σ : (Σ i, κ i) ≃ ι')
  (h : ∀ x, ls x.1 x.2 = ks' (σ x))

/-- A marked point of a diagram in the hole `i`, as one of the composite. -/
def innerEnd (i : ι) (y : Σ j, Fin (ls i j)) : ArcEnd ι' ks' k :=
  Sum.inr ⟨σ ⟨i, y.1⟩, Fin.cast (h ⟨i, y.1⟩) y.2⟩

/-- Where a marked point of the outer diagram is led to in the composite. -/
def pinnedEnd (pin : ∀ i, Fin (ks i) → Σ j, Fin (ls i j)) : ArcEnd ι ks k → ArcEnd ι' ks' k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨i, p⟩ => innerEnd σ h i (pin i p)

variable [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] [∀ i, Fintype (κ i)]
  [∀ i, LinearOrder (κ i)]

/-- **The operation of a pinned composite** is that of the outer diagram on those of the inner
ones. -/
theorem nonempty_aboveComplexOp_pinned (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (E : ∀ i, ArcDiagram (κ i) (ls i) (ks i)) (hE : ∀ i, (E i).IsDrawable)
    (pin : ∀ i, Fin (ks i) → Σ j, Fin (ls i j))
    (hpin : ∀ i p, (E i).pair (Sum.inl p) = Sum.inr (pin i p))
    (T : ArcDiagram ι' ks' k) (hT : T.IsDrawable)
    (houter : ∀ x, T.pair (pinnedEnd σ h pin x) = pinnedEnd σ h pin (D.pair x))
    (hinner : ∀ i y y', (E i).pair (Sum.inr y) = Sum.inr y' →
      T.pair (innerEnd σ h i y) = innerEnd σ h i y')
    (hloops : T.loops = D.loops + ∑ i, (E i).loops) (hc : StepsByOne sh)
    (Ω : ∀ i j, HomologicalComplex (Mat_ (ShiftedDotted R (ls i j))) sh)
    (hΩ : ∀ i j, boundedAbove (Ω i j))
    (Ω' : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (ks' c))) sh)
    (hΩ' : ∀ c, boundedAbove (Ω' c)) (hΩΩ' : ∀ x, HEq (Ω x.1 x.2) (Ω' (σ x))) :
    Nonempty (T.aboveComplexOp hT hc Ω' hΩ' ≅
      D.aboveComplexOp hD hc (fun i => (E i).aboveComplexOp (hE i) hc (Ω i) (hΩ i))
        fun _ => boundedAbove_boundedAboveOperation _ _ _ _ _) := by
  have h' : ∀ c, ls (σ.symm c).1 (σ.symm c).2 = ks' c := fun c =>
    (h (σ.symm c)).trans (congrArg ks' (σ.apply_symm_apply c))
  have hj : ∀ i y, joinEnd (k := k) σ h' (Sum.inr ⟨⟨i, y.1⟩, y.2⟩) = innerEnd σ h i y :=
    fun _ _ => rfl
  have hout : ∀ q, joinEnd σ h' (Sum.inl q) = pinnedEnd (k := k) σ h pin (Sum.inl q) :=
    fun _ => rfl
  have hp : ∀ x, T.pair (joinEnd σ h' x) = joinEnd σ h' ((D.subst E).pair x) := by
    rintro (q | ⟨⟨i, j⟩, p⟩)
    · rw [hout, houter]
      rcases hq : D.pair (Sum.inl q) with q' | ⟨i, p⟩
      · rw [subst_pair_eq_of_iterate D E (Sum.inl q) (Sum.inl q') 0
          (congrArg (fun x => (Sum.inl x : SubstEnd ι ks k κ ls)) hq)]
        rfl
      · rw [subst_pair_outer_inner hq (hpin i p)]
        rfl
    · rw [hj i ⟨j, p⟩]
      rcases hy : (E i).pair (Sum.inr ⟨j, p⟩) with r | y
      · have hr : pin i r = ⟨j, p⟩ := Sum.inr_injective
          ((hpin i r).symm.trans ((congrArg (E i).pair hy.symm).trans ((E i).pair_pair _)))
        rw [← hr]
        refine (houter (Sum.inr ⟨i, r⟩)).trans ?_
        rcases hD' : D.pair (Sum.inr ⟨i, r⟩) with q | ⟨i', r'⟩
        · rw [subst_pair_inner_outer hy hD']
          rfl
        · rw [subst_pair_inner_inner hy hD' (hpin i' r')]
          rfl
      · rw [hinner i _ y hy, subst_pair_inner_self hy]
        rfl
  exact nonempty_boundedAboveOperation_compose (R := R) D hD E hE σ h' T hT hp
    (hloops.trans (subst_loops_of_forall_exists_inner fun i p => ⟨pin i p, hpin i p⟩).symm) hc Ω hΩ
    Ω' hΩ' fun c => (hΩΩ' (σ.symm c)).trans (congr_arg_heq Ω' (σ.apply_symm_apply c))

end Pinned

section Refine

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k : ℕ} {ι ι' κ : Type} {ks : ι → ℕ}
  {ks' : ι' → ℕ} {ls : κ → ℕ} {i₀ : ι} (σ : {i // i ≠ i₀} ⊕ κ ≃ ι')
  (h : ∀ x, Sum.elim (fun i : {i // i ≠ i₀} => ks i.1) ls x = ks' (σ x))

/-- A marked point of the diagram in the refined hole, as one of the refined diagram. -/
def newEnd (y : Σ j, Fin (ls j)) : ArcEnd ι' ks' k :=
  Sum.inr ⟨σ (Sum.inr y.1), Fin.cast (h (Sum.inr y.1)) y.2⟩

/-- Where a marked point of the outer diagram is led to in the refined diagram. -/
def refinedEnd [DecidableEq ι] (pin : Fin (ks i₀) → Σ j, Fin (ls j)) :
    ArcEnd ι ks k → ArcEnd ι' ks' k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨i, p⟩ =>
    if hi : i = i₀ then newEnd σ h (pin (Fin.cast (congrArg ks hi) p))
    else Sum.inr ⟨σ (Sum.inl ⟨i, hi⟩), Fin.cast (h (Sum.inl ⟨i, hi⟩)) p⟩

/-- At the refined hole a marked point is led on by the diagram there. -/
theorem refinedEnd_self [DecidableEq ι] (pin : Fin (ks i₀) → Σ j, Fin (ls j)) (p : Fin (ks i₀)) :
    refinedEnd (k := k) σ h pin (Sum.inr ⟨i₀, p⟩) = newEnd σ h (pin p) :=
  dif_pos rfl

/-- At the other holes it stays. -/
theorem refinedEnd_of_ne [DecidableEq ι] (pin : Fin (ks i₀) → Σ j, Fin (ls j)) {i : ι}
    (hi : i ≠ i₀) (p : Fin (ks i)) : refinedEnd (k := k) σ h pin (Sum.inr ⟨i, p⟩) =
      Sum.inr ⟨σ (Sum.inl ⟨i, hi⟩), Fin.cast (h (Sum.inl ⟨i, hi⟩)) p⟩ :=
  dif_neg hi

/-- The holes inside the holes of the outer diagram. -/
abbrev slotKind (κ : Type) {J : Type} : Option J → Type
  | none => κ
  | some _ => Fin 1

/-- Their sizes. -/
abbrev slotSize (ls : κ → ℕ) {J : Type} (m : J → ℕ) : ∀ o : Option J, slotKind κ o → ℕ
  | none => ls
  | some j => fun _ => m j

variable [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] [Fintype κ] [LinearOrder κ]

/-- **Refining one hole**: when the complex in a hole is that of a pinned diagram, the operation is
that of the refined diagram. -/
theorem nonempty_homotopyEquiv_refine (D : ArcDiagram ι ks k) (hD : D.IsDrawable)
    (B : ArcDiagram κ ls (ks i₀)) (hB : B.IsDrawable) (pin : Fin (ks i₀) → Σ j, Fin (ls j))
    (hpin : ∀ p, B.pair (Sum.inl p) = Sum.inr (pin p)) (T : ArcDiagram ι' ks' k)
    (hT : T.IsDrawable)
    (houter : ∀ x, T.pair (refinedEnd σ h pin x) = refinedEnd σ h pin (D.pair x))
    (hinner : ∀ y y', B.pair (Sum.inr y) = Sum.inr y' →
      T.pair (newEnd σ h y) = newEnd σ h y')
    (hloops : T.loops = D.loops + B.loops) (hc : StepsByOne sh)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks i))) sh) (hΩ : ∀ i, boundedAbove (Ω i))
    (Γ : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (ls j))) sh) (hΓ : ∀ j, boundedAbove (Γ j))
    (Ω' : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (ks' c))) sh)
    (hΩ' : ∀ c, boundedAbove (Ω' c)) (hold : ∀ i, HEq (Ω i.1) (Ω' (σ (Sum.inl i))))
    (hnew : ∀ j, HEq (Γ j) (Ω' (σ (Sum.inr j))))
    (α : Nonempty (HomotopyEquiv (Ω i₀) (B.aboveComplexOp hB hc Γ hΓ))) :
    Nonempty (HomotopyEquiv (T.aboveComplexOp hT hc Ω' hΩ') (D.aboveComplexOp hD hc Ω hΩ)) := by
  let f : Option {i // i ≠ i₀} ≃ ι :=
    { toFun := fun
        | none => i₀
        | some j => j.1
      invFun := fun i => if hi : i = i₀ then none else some ⟨i, hi⟩
      left_inv := by
        rintro (_ | j)
        · exact dif_pos rfl
        · exact dif_neg j.2
      right_inv := fun i => by
        by_cases hi : i = i₀
        · simp [hi]
        · simp [hi] }
  let _ : LinearOrder (Option {i // i ≠ i₀}) :=
    inferInstanceAs (LinearOrder (WithBot {i // i ≠ i₀}))
  let _ : ∀ o : Option {i // i ≠ i₀}, Fintype (slotKind κ o) := fun
    | none => inferInstanceAs (Fintype κ)
    | some _ => inferInstanceAs (Fintype (Fin 1))
  let _ : ∀ o : Option {i // i ≠ i₀}, LinearOrder (slotKind κ o) := fun
    | none => inferInstanceAs (LinearOrder κ)
    | some _ => inferInstanceAs (LinearOrder (Fin 1))
  let τ : (Σ o : Option {i // i ≠ i₀}, slotKind κ o) ≃ ι' :=
    Equiv.trans
      { toFun := fun
          | ⟨none, y⟩ => Sum.inr y
          | ⟨some j, _⟩ => Sum.inl j
        invFun := Sum.elim (fun j => ⟨some j, (0 : Fin 1)⟩) fun y => ⟨none, y⟩
        left_inv := by
          rintro ⟨_ | j, y⟩
          · rfl
          · exact congrArg (Sigma.mk (some j)) (Subsingleton.elim (α := Fin 1) _ _)
        right_inv := by rintro (j | y) <;> rfl } σ
  let m : {i // i ≠ i₀} → ℕ := fun i => ks i.1
  have hτ : ∀ x : Σ o : Option {i // i ≠ i₀}, slotKind κ o,
      slotSize ls m x.1 x.2 = ks' (τ x) := fun
    | ⟨none, y⟩ => h (Sum.inr y)
    | ⟨some j, _⟩ => h (Sum.inl j)
  let E : ∀ o : Option {i // i ≠ i₀}, ArcDiagram (slotKind κ o) (slotSize ls m o) (ks (f o)) := fun
    | none => B
    | some j => radial (ks j.1)
  have hE : ∀ o, (E o).IsDrawable := fun
    | none => hB
    | some j => isDrawable_radial (ks j.1)
  let pin' : ∀ o : Option {i // i ≠ i₀}, Fin (ks (f o)) → Σ j, Fin (slotSize ls m o j) := fun
    | none => pin
    | some _ => fun p => ⟨(0 : Fin 1), p⟩
  have hpin' : ∀ o p, (E o).pair (Sum.inl p) = Sum.inr (pin' o p) := fun
    | none => hpin
    | some _ => fun _ => rfl
  let Γ' : ∀ o (j : slotKind κ o),
      HomologicalComplex (Mat_ (ShiftedDotted R (slotSize ls m o j))) sh := fun
    | none => Γ
    | some i => fun _ => Ω i.1
  have hΓ' : ∀ o j, boundedAbove (Γ' o j) := fun
    | none => hΓ
    | some i => fun _ => hΩ i.1
  let D₁ : ArcDiagram (Option {i // i ≠ i₀}) (fun o => ks (f o)) k := D.reindex f.symm
  have hD₁ : D₁.IsDrawable := hD.reindex f.symm
  have hx : ∀ x : ArcEnd (Option {i // i ≠ i₀}) (fun o => ks (f o)) k,
      pinnedEnd τ hτ pin' x = refinedEnd σ h pin (renamedEnd f x) := by
    rintro (q | ⟨_ | j, p⟩)
    · rfl
    · exact (refinedEnd_self σ h pin p).symm
    · exact (refinedEnd_of_ne σ h pin j.2 p).symm
  have hout : ∀ x, T.pair (pinnedEnd τ hτ pin' x) = pinnedEnd τ hτ pin' (D₁.pair x) := fun x => by
    rw [hx, hx, pair_renamedEnd, houter]
  have hin : ∀ o (y y' : Σ j, Fin (slotSize ls m o j)), (E o).pair (Sum.inr y) = Sum.inr y' →
      T.pair (innerEnd τ hτ o y) = innerEnd τ hτ o y' := by
    rintro (_ | j) y y' hy
    · exact hinner y y' hy
    · exact absurd hy Sum.inl_ne_inr
  have hl : T.loops = D₁.loops + ∑ o, (E o).loops := by
    rw [hloops, Fintype.sum_option]
    exact congrArg (D.loops + ·) ((congrArg (B.loops + ·)
      (Finset.sum_eq_zero fun j _ => rfl)).trans (add_zero _)).symm
  have hΓΩ : ∀ x : Σ o : Option {i // i ≠ i₀}, slotKind κ o, HEq (Γ' x.1 x.2) (Ω' (τ x)) := by
    rintro ⟨_ | j, y⟩
    · exact hnew y
    · exact hold j
  obtain ⟨e₁⟩ := nonempty_aboveComplexOp_pinned (R := R) τ hτ D₁ hD₁ E hE pin' hpin' T hT hout hin
    hl hc Γ' hΓ' Ω' hΩ' hΓΩ
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_reindexHoles f D hD D₁ hD₁ rfl hc Ω hΩ
  have hα : ∀ o, Nonempty (HomotopyEquiv (Ω (f o))
      ((E o).aboveComplexOp (hE o) hc (Γ' o) (hΓ' o))) := by
    rintro (_ | j)
    · exact α
    · exact (nonempty_boundedAboveOperation_radial (R := R) (isDrawable_radial (ks j.1)) hc
        (Ω j.1) (hΩ j.1)).map fun r => HomotopyEquiv.ofIso r.symm
  obtain ⟨e₃⟩ := nonempty_homotopyEquiv_boundedAboveOperation (F := D₁.shiftedDotOp hD₁)
    (fun o => hΩ (f o)) (fun o => boundedAbove_boundedAboveOperation ((E o).shiftedDotOp (hE o))
      (isSlotAdditive_shiftedDotOp R (E o) (hE o)) hc (Γ' o) (hΓ' o))
    (isSlotAdditive_shiftedDotOp R D₁ hD₁) hc hα
  exact ⟨(HomotopyEquiv.ofIso e₁).trans (e₃.symm.trans (HomotopyEquiv.ofIso e₂.symm))⟩

end Refine

section Cable

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k m : ℕ} {ι ι' κ : Type} {ks ks' : ι → ℕ}
  {kt kt' : ι' → ℕ} {ls ls' : κ → ℕ} {i₀ : ι} (hks : ∀ i, ks' i = ks i * m)
  (hkt : ∀ i, kt' i = kt i * m) (hls : ∀ j, ls' j = ls j * m) (σ : {i // i ≠ i₀} ⊕ κ ≃ ι')
  (h : ∀ x, Sum.elim (fun i : {i // i ≠ i₀} => ks i.1) ls x = kt (σ x))
  [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι'] [Fintype κ] [LinearOrder κ]

/-- **Refining one hole of a cable**: it is enough that the diagram is refined. -/
theorem nonempty_homotopyEquiv_refineCable (D : ArcDiagram ι ks k)
    (hD : (D.cable m hks).IsDrawable) (B : ArcDiagram κ ls (ks i₀))
    (B' : ArcDiagram κ ls' (ks' i₀)) (hB : HEq B' (B.cable m hls)) (hB' : B'.IsDrawable)
    (pin : Fin (ks i₀) → Σ j, Fin (ls j)) (hpin : ∀ p, B.pair (Sum.inl p) = Sum.inr (pin p))
    (T : ArcDiagram ι' kt k) (hT : (T.cable m hkt).IsDrawable)
    (houter : ∀ x, T.pair (refinedEnd σ h pin x) = refinedEnd σ h pin (D.pair x))
    (hinner : ∀ y y', B.pair (Sum.inr y) = Sum.inr y' →
      T.pair (newEnd σ h y) = newEnd σ h y')
    (hloops : T.loops = D.loops + B.loops) (hc : StepsByOne sh)
    (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks' i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i))
    (Γ : ∀ j, HomologicalComplex (Mat_ (ShiftedDotted R (ls' j))) sh) (hΓ : ∀ j, boundedAbove (Γ j))
    (Ω' : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (kt' c))) sh)
    (hΩ' : ∀ c, boundedAbove (Ω' c)) (hold : ∀ i, HEq (Ω i.1) (Ω' (σ (Sum.inl i))))
    (hnew : ∀ j, HEq (Γ j) (Ω' (σ (Sum.inr j))))
    (α : Nonempty (HomotopyEquiv (Ω i₀) (B'.aboveComplexOp hB' hc Γ hΓ))) :
    Nonempty (HomotopyEquiv ((T.cable m hkt).aboveComplexOp hT hc Ω' hΩ')
      ((D.cable m hks).aboveComplexOp hD hc Ω hΩ)) := by
  obtain rfl : ks' = fun i => ks i * m := funext hks
  obtain rfl : kt' = fun i => kt i * m := funext hkt
  obtain rfl : ls' = fun i => ls i * m := funext hls
  obtain rfl := eq_of_heq hB
  have h' : ∀ x, Sum.elim (fun i : {i // i ≠ i₀} => ks i.1 * m) (fun j => ls j * m) x =
      kt (σ x) * m := by
    rintro (i | j)
    · exact congrArg (· * m) (h (Sum.inl i))
    · exact congrArg (· * m) (h (Sum.inr j))
  let up (z : (Σ j, Fin (ls j)) × Fin m) : Σ j, Fin (ls j * m) :=
    ⟨z.1.1, finProdFinEquiv (z.1.2, z.2)⟩
  let pin' (q : Fin (ks i₀ * m)) : Σ j, Fin (ls j * m) :=
    up (pin (finProdFinEquiv.symm q).1, (finProdFinEquiv.symm q).2)
  have hup : ∀ r t, pin' (finProdFinEquiv (r, t)) = up (pin r, t) := fun r t =>
    congrArg (fun z : Fin (ks i₀) × Fin m => up (pin z.1, z.2))
      (finProdFinEquiv.symm_apply_apply (r, t))
  have hpin' : ∀ q, (B.cable m hls).pair (Sum.inl q) = Sum.inr (pin' q) := fun q => by
    obtain ⟨⟨r, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    have e : (Sum.inl (finProdFinEquiv (r, t)) : ArcEnd κ (fun j => ls j * m) (ks i₀ * m)) =
        cableEnd m hls (Sum.inl r, t.rev) := by
      rw [cableEnd_inl_val, Fin.rev_rev]
    rw [e, cable_pair_cableEnd, hpin, Fin.rev_rev, hup]
    rfl
  have hnew' : ∀ (y : Σ j, Fin (ls j)) (t : Fin m),
      cableEnd (k := k) m hkt (newEnd σ h y, t) =
        newEnd (ks := fun i => ks i * m) σ h' (up (y, t)) := fun y t =>
    congrArg Sum.inr (congrArg (Sigma.mk (σ (Sum.inr y.1))) (Fin.ext rfl))
  have hx : ∀ (x : ArcEnd ι ks k) (t : Fin m), refinedEnd σ h' pin' (cableEnd m hks (x, t)) =
      cableEnd m hkt (refinedEnd σ h pin x, t) := by
    rintro (q | ⟨i, p⟩) t
    · rfl
    · by_cases hi : i = i₀
      · subst hi
        rw [refinedEnd_self, hnew', ← hup]
        exact refinedEnd_self (ks := fun i => ks i * m) σ h' pin' (finProdFinEquiv (p, t))
      · rw [refinedEnd_of_ne σ h pin hi]
        exact (refinedEnd_of_ne (ks := fun i => ks i * m) σ h' pin' hi _).trans
          (congrArg Sum.inr (congrArg (Sigma.mk (σ (Sum.inl ⟨i, hi⟩))) (Fin.ext rfl)))
  refine nonempty_homotopyEquiv_refine σ h' (D.cable m hks) hD (B.cable m hls) hB' pin' hpin'
    (T.cable m hkt) hT (fun x => ?_) (fun y y' hy => ?_) ?_ hc Ω hΩ Γ hΓ Ω' hΩ' hold hnew α
  · obtain ⟨⟨x, t⟩, rfl⟩ := (cableEnd m hks).surjective x
    rw [hx, cable_pair_cableEnd, houter, cable_pair_cableEnd, hx]
  · obtain ⟨j, q⟩ := y
    obtain ⟨⟨r, t⟩, rfl⟩ := finProdFinEquiv.surjective q
    have e := (cable_pair_cableEnd m hls B (Sum.inr ⟨j, r⟩) t).symm.trans hy
    rcases hr : B.pair (Sum.inr ⟨j, r⟩) with u | z
    · rw [hr] at e
      exact absurd e Sum.inl_ne_inr
    · rw [hr] at e
      obtain rfl := Sum.inr_injective e
      refine ((congrArg _ (hnew' ⟨j, r⟩ t).symm).trans (cable_pair_cableEnd m hkt T _ t)).trans ?_
      rw [hinner _ z hr, hnew']
      rfl
  · exact (congrArg (m * ·) hloops).trans (Nat.mul_add _ _ _)

end Cable

section Rename

variable {R : Type} [CommRing R] {sh : ComplexShape ℤ} {k m : ℕ} {ι ι' : Type} {ks ks' : ι → ℕ}
  {kt kt' : ι' → ℕ} (hks : ∀ i, ks' i = ks i * m) (hkt : ∀ i, kt' i = kt i * m) (σ : ι ≃ ι')
  (h : ∀ i, ks i = kt (σ i))

/-- A marked point when the holes get new names. -/
def movedEnd : ArcEnd ι ks k → ArcEnd ι' kt k :=
  Sum.map id fun y => ⟨σ y.1, Fin.cast (h y.1) y.2⟩

variable [Fintype ι] [LinearOrder ι] [Fintype ι'] [LinearOrder ι']

/-- **New names for the holes** keep the complex of the cable. -/
theorem nonempty_aboveComplexOp_renameCable (D : ArcDiagram ι ks k)
    (hD : (D.cable m hks).IsDrawable) (T : ArcDiagram ι' kt k) (hT : (T.cable m hkt).IsDrawable)
    (hp : ∀ x, T.pair (movedEnd σ h x) = movedEnd σ h (D.pair x)) (hl : T.loops = D.loops)
    (hc : StepsByOne sh) (Ω : ∀ i, HomologicalComplex (Mat_ (ShiftedDotted R (ks' i))) sh)
    (hΩ : ∀ i, boundedAbove (Ω i))
    (Ω' : ∀ c, HomologicalComplex (Mat_ (ShiftedDotted R (kt' c))) sh)
    (hΩ' : ∀ c, boundedAbove (Ω' c)) (hΩΩ' : ∀ i, HEq (Ω i) (Ω' (σ i))) :
    Nonempty ((T.cable m hkt).aboveComplexOp hT hc Ω' hΩ' ≅
      (D.cable m hks).aboveComplexOp hD hc Ω hΩ) := by
  obtain rfl : ks = fun i => kt (σ i) := funext h
  obtain rfl : ks' = fun i => kt' (σ i) := funext fun i => (hks i).trans (hkt (σ i)).symm
  obtain rfl : Ω = fun i => Ω' (σ i) := funext fun i => eq_of_heq (hΩΩ' i)
  refine nonempty_boundedAboveOperation_reindexHoles σ (T.cable m hkt) hT (D.cable m hks) hD
    (ArcDiagram.ext (fun y => ?_) (congrArg (m * ·) hl.symm)) hc Ω' hΩ'
  obtain ⟨⟨x, t⟩, rfl⟩ := (cableEnd m hks).surjective y
  have key : ∀ (x : ArcEnd ι (fun i => kt (σ i)) k) t,
      reindexEndSymm σ.symm (cableEnd m hks (x, t)) = cableEnd m hkt (movedEnd σ h x, t) := by
    rintro (q | ⟨i, p⟩) t <;> rfl
  change _ = reindexEnd σ.symm ((T.cable m hkt).pair (reindexEndSymm σ.symm _))
  rw [cable_pair_cableEnd, key, cable_pair_cableEnd, hp, ← key, reindexEnd_reindexEndSymm]

end Rename

end ColouredLink

end FurtherTheory
