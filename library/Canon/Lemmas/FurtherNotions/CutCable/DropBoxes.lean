/-
Boxes with identity tangles may be left out of a diagram.
-/
import Canon.Lemmas.BarNatan.JonesWenzl.Coloured.BoxChains

/-!
# Leaving out boxes

When some boxes of a planar diagram have identity tangles in them, the diagram in which their points
are joined straight through the boxes has the same complex.

## Main definitions

* `FurtherNotions.CutCable.Joined`: points that are joined by arcs and ways through these boxes.
* `FurtherNotions.CutCable.moreBoxes`: the points of the diagram with fewer boxes.

## Main results

* `FurtherNotions.CutCable.nonempty_aboveComplexOp_dropBoxes`: boxes with identity tangles may be left
  out.
-/

namespace FurtherNotions.CutCable

open BarNatan BarNatan.ArcDiagram CategoryTheory

section Drop

variable {ι κ κ' : Type} {ks : ι → ℕ} {l : κ → ℕ} {l' : κ' → ℕ} {k : ℕ} {f : κ' → κ}
  (hl : ∀ j, l' j = l (f j))

/-- Two marked points of a diagram with boxes are joined by arcs and by straight ways through the
boxes that are not in the range of `f`. -/
def Joined (f : κ' → κ) (D : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks l) k)
    (x y : ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k) : Prop :=
  ∀ (β : Type) (W : ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k → β), (∀ z, W (D.pair z) = W z) →
    (∀ j ∉ Set.range f, ∀ q, W (cutBox l ks k j q.rev) = W (cutBox l ks k j q)) → W x = W y

variable {D : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks l) k}
  {x y z : ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k}

/-- Two ways after one another. -/
theorem Joined.trans (h : Joined f D x y) (h' : Joined f D y z) : Joined f D x z :=
  fun β W hW hW' => (h β W hW hW').trans (h' β W hW hW')

/-- A way taken backwards. -/
theorem Joined.symm (h : Joined f D x y) : Joined f D y x :=
  fun β W hW hW' => (h β W hW hW').symm

variable (f D x) in
/-- One arc. -/
theorem joined_pair : Joined f D x (D.pair x) :=
  fun _ _ hW _ => (hW x).symm

/-- A marked point of a diagram with fewer boxes. -/
def moreBoxes : ArcEnd (ι ⊕ₗ κ') (cutSizes ks l') k → ArcEnd (ι ⊕ₗ κ) (cutSizes ks l) k
  | Sum.inl q => Sum.inl q
  | Sum.inr ⟨Sum.inl i, p⟩ => Sum.inr ⟨toLex (Sum.inl i), p⟩
  | Sum.inr ⟨Sum.inr j, q⟩ =>
      cutBox l ks k (f j) (Fin.cast (by rw [hl]) (show Fin (l' j + l' j) from q))

/-- The points outside the boxes stay. -/
theorem moreBoxes_cutOld (u : ArcEnd ι ks k) : moreBoxes hl (cutOld l' u) = cutOld l u := by
  rcases u with q | ⟨i, p⟩ <;> rfl

variable [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] [Fintype κ'] [LinearOrder κ']
  {R : Type} [CommRing R]

/-- **Leaving out boxes** with identity tangles. -/
theorem nonempty_aboveComplexOp_dropBoxes (hf : Function.Injective f)
    {D : ArcDiagram (ι ⊕ₗ κ) (cutSizes ks l) k} (hD : D.IsDrawable)
    {A : ArcDiagram (ι ⊕ₗ κ') (cutSizes ks l') k} (hA : A.IsDrawable)
    (hpair : ∀ v, Joined f D (moreBoxes hl v) (moreBoxes hl (A.pair v)))
    (hbox : ∀ j ∉ Set.range f, ∀ q, ∃ v, Joined f D (cutBox l ks k j q) (moreBoxes hl v))
    (hloops : A.loops = D.loops)
    {Ω : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (cutSizes ks l i))) ℤ}
    (hΩ : ∀ i, boundedAbove (Ω i))
    {Ω' : ∀ i, CochainComplex (Mat_ (ShiftedDotted R (cutSizes ks l' i))) ℤ}
    (hΩ' : ∀ i, boundedAbove (Ω' i))
    (h₁ : ∀ i, Ω' (toLex (Sum.inl i)) = Ω (toLex (Sum.inl i)))
    (h₂ : ∀ j, HEq (Ω' (toLex (Sum.inr j))) (Ω (toLex (Sum.inr (f j)))))
    (h₃ : ∀ j ∉ Set.range f, Ω (toLex (Sum.inr j)) =
      diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (l j)))) :
    Nonempty (D.aboveComplexOp hD (Or.inl rfl) Ω hΩ ≅ A.aboveComplexOp hA (Or.inl rfl) Ω' hΩ') := by
  classical
  let g : (ι ⊕ₗ κ') ⊕ₗ {x // x ∉ Set.range f} → ι ⊕ₗ κ := fun
    | Sum.inl (Sum.inl i) => toLex (Sum.inl i)
    | Sum.inl (Sum.inr j) => toLex (Sum.inr (f j))
    | Sum.inr x => toLex (Sum.inr x.1)
  have hg : Function.Bijective g := by
    constructor
    · rintro ((i | j) | x) ((i' | j') | x') h
      · exact congrArg (fun i => toLex (Sum.inl (toLex (Sum.inl i))))
          (Sum.inl_injective (toLex.injective h))
      · exact absurd (toLex.injective h) Sum.inl_ne_inr
      · exact absurd (toLex.injective h) Sum.inl_ne_inr
      · exact absurd (toLex.injective h) Sum.inr_ne_inl
      · exact congrArg (fun i => toLex (Sum.inl (toLex (Sum.inr i))))
          (hf (Sum.inr_injective (toLex.injective h)))
      · exact absurd ⟨j, Sum.inr_injective (toLex.injective h)⟩ x'.2
      · exact absurd (toLex.injective h) Sum.inr_ne_inl
      · exact absurd ⟨j', (Sum.inr_injective (toLex.injective h)).symm⟩ x.2
      · exact congrArg (fun i => toLex (Sum.inr i))
          (Subtype.ext (Sum.inr_injective (toLex.injective h)))
    · rintro (i | j)
      · exact ⟨toLex (Sum.inl (toLex (Sum.inl i))), rfl⟩
      · by_cases hj : j ∈ Set.range f
        · obtain ⟨j, rfl⟩ := hj
          exact ⟨toLex (Sum.inl (toLex (Sum.inr j))), rfl⟩
        · exact ⟨toLex (Sum.inr ⟨j, hj⟩), rfl⟩
  let ks₂ : (ι ⊕ₗ κ') ⊕ₗ {x // x ∉ Set.range f} → ℕ :=
    cutSizes (cutSizes ks l') fun x => l x.1
  have hks : ∀ c, ks₂ c = cutSizes ks l (Equiv.ofBijective g hg c) := by
    rintro ((i | j) | x)
    · rfl
    · exact congrArg (fun a => a + a) (hl j)
    · rfl
  obtain ⟨B, hB, hBpair, hBloops, hop⟩ := exists_renamed (R := R) (Equiv.ofBijective g hg) hks D hD
  let Ω₂ : ∀ c, CochainComplex (Mat_ (ShiftedDotted R (ks₂ c))) ℤ := fun
    | Sum.inl c => Ω' c
    | Sum.inr x => diagramComplex R _ (Smoothing.ofDiagram (TemperleyLiebB.Diagram.id (l x.1)))
  have hΩ₂ : ∀ c, boundedAbove (Ω₂ c) := by
    rintro (c | x)
    · exact hΩ' c
    · exact boundedAbove_diagramComplex R _ _
  obtain ⟨e₁⟩ := hop Ω hΩ Ω₂ hΩ₂ (by
    rintro ((i | j) | x)
    · exact heq_of_eq (h₁ i)
    · exact h₂ j
    · exact heq_of_eq (h₃ x.1 x.2).symm)
  let parts := boxParts (cutSizes ks l') fun x : {x // x ∉ Set.range f} => l x.1
  let inB := (renameEnd (k := k) (Equiv.ofBijective g hg) hks).symm
  have hold : ∀ v, inB (moreBoxes hl v) =
      cutOld (fun x : {x // x ∉ Set.range f} => l x.1) v := fun v => by
    refine (Equiv.symm_apply_eq _).2 ?_
    rcases v with q | ⟨i | j, p⟩ <;> rfl
  have hlift : ∀ v, SubstRel B parts (substIncl (boxLift v)) (Sum.inl (inB (moreBoxes hl v))) := by
    intro v
    rw [hold]
    rcases v with q | ⟨c, p⟩
    · exact (curveSetoid _ _).refl' _
    · exact (substRel_arc (toLex (Sum.inl c)) (E := parts)
        (z := Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), p⟩) (w := Sum.inl p) rfl).trans
        (curveSetoid_apply_seam (substArc_involutive B parts) substSeam_involutive _)
  have hseam : ∀ (x : {x // x ∉ Set.range f}) (q : Fin (l x.1 + l x.1)),
      SubstRel B parts (Sum.inr ⟨toLex (Sum.inr x), Sum.inl q⟩)
        (Sum.inl (inB (cutBox l ks k x.1 q))) := fun x q => by
    have h : inB (cutBox l ks k x.1 q) =
        cutBox (fun x : {x // x ∉ Set.range f} => l x.1) (cutSizes ks l') k x q :=
      (Equiv.symm_apply_eq _).2 rfl
    rw [h]
    exact curveSetoid_apply_seam (substArc_involutive B parts) substSeam_involutive _
  have hrev : ∀ (x : {x // x ∉ Set.range f}) (q : Fin (l x.1 + l x.1)),
      SubstRel B parts (Sum.inl (inB (cutBox l ks k x.1 q.rev)))
        (Sum.inl (inB (cutBox l ks k x.1 q))) := fun x q => by
    have h : SubstRel B parts (Sum.inr ⟨toLex (Sum.inr x), Sum.inl q⟩)
        (Sum.inr ⟨toLex (Sum.inr x), Sum.inl q.rev⟩) :=
      substRel_arc (toLex (Sum.inr x)) (congrArg Sum.inl (ofDiagram_id_pair_eq_rev _ q))
    exact (hseam x q.rev).symm.trans (h.symm.trans (hseam x q))
  have hjoin : ∀ {x y}, Joined f D x y → SubstRel B parts (Sum.inl (inB x)) (Sum.inl (inB y)) :=
    fun {x y} h => Quotient.exact (h _ (fun z => Quotient.mk
      (curveSetoid (substArc_involutive B parts) substSeam_involutive) (Sum.inl (inB z)))
      (fun z => Quotient.sound (by
        have hz : inB (D.pair z) = B.pair (inB z) := by
          refine (Equiv.symm_apply_eq _).2 ?_
          rw [hBpair, Equiv.apply_symm_apply]
        rw [hz]
        exact (curveSetoid _ _).symm' (curveSetoid_apply_arc (substArc_involutive B parts)
          substSeam_involutive (Sum.inl (inB z)))))
      fun j hj q => Quotient.sound (hrev ⟨j, hj⟩ q))
  have hp : ∀ x, A.pair (joinEnd (boxSlot _ _) (boxSlot_sizes (κ := {x // x ∉ Set.range f})) x) =
      joinEnd (boxSlot _ _) (boxSlot_sizes (κ := {x // x ∉ Set.range f}))
        ((B.subst parts).pair x) := by
    refine joinEnd_pair_of_rel fun z => ?_
    obtain ⟨v, rfl⟩ := boxLift_surjective z
    exact ⟨boxLift v, boxLift (A.pair v), Or.inl rfl,
      (hlift v).trans ((hjoin (hpair v)).trans (hlift _).symm), by
        rw [joinEnd_boxLift, joinEnd_boxLift]⟩
  have hl' : A.loops = (B.subst parts).loops := by
    rw [subst_loops_of_rel, hBloops, hloops, Finset.sum_eq_zero fun c _ => by
      rcases c with c | x <;> rfl, Nat.add_zero]
    rintro (c | x) q
    · exact ⟨boxLift (Sum.inr ⟨c, q⟩), (curveSetoid _ _).symm'
        (substRel_arc (toLex (Sum.inl c)) (E := parts)
          (z := Sum.inr ⟨(⟨0, Nat.one_pos⟩ : Fin 1), q⟩) (w := Sum.inl q) rfl)⟩
    · obtain ⟨v, hv⟩ := hbox x.1 x.2 q
      exact ⟨boxLift v, (hseam x q).trans ((hjoin hv).trans (hlift v).symm)⟩
  obtain ⟨e₂⟩ := nonempty_boundedAboveOperation_fillBoxes (R := R) (Or.inl rfl) hB hA hp hl'
    Ω₂ hΩ₂ fun r => rfl
  exact ⟨e₁ ≪≫ e₂⟩

end Drop

end FurtherNotions.CutCable
