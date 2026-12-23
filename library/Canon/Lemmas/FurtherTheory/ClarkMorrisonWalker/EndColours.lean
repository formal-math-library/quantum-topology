/-
The colours that surfaces take at their ends.
-/
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.ComponentGluing
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.SphericalColours

/-!
# Colours at the ends of a surface

The colours of a surface can be reversed on each component.  So a surface with at most one circle of
an end on each component takes all colours at this end, if it has a colouring.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsCylinders.exists_isColouredBy`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open Sum DisorientedSurface PairCancel

variable {S T : DisorientedSmoothing} {Y : DisorientedSurface S T}

/-- The colours of some components can be reversed. -/
theorem DisorientedSurface.exists_reversed (col : Y.Colouring) {ι : Type*} {k : ι → Y.Component}
    (hk : Function.Injective k) (F : ι → Bool) :
    ∃ col' : Y.Colouring, ∀ i r, Y.compOf r = k i → col'.1 r = (col.1 r ^^ F i) := by
  let G := Function.extend k F fun _ => false
  refine ⟨⟨fun r => col.1 r ^^ G (Y.compOf r), fun z => ?_⟩, fun i r hr => ?_⟩
  · show (_ ^^ G _) = !(_ ^^ G _)
    rw [Y.compOf_side, Y.compOf_side, col.2]
    exact Bool.not_xor _ _
  · exact congrArg (col.1 r ^^ ·) ((congrArg G hr).trans (hk.extend_apply F _ i))

/-- A surface with a colouring and at most one circle of an end on each component takes all colours
at this end. -/
theorem DisorientedSurface.exists_isColouredBy (hY : Nonempty Y.Colouring) :
    (∀ {a : S.Circle ⊕ S.Mark × Bool → Bool}, Function.Injective Y.lowerComp →
      (DisorientationNumber.IsColouring fun q => a (inr q)) → ∃ b, Y.IsColouredBy a b) ∧
    ∀ {b : T.Circle ⊕ T.Mark × Bool → Bool}, Function.Injective Y.upperComp →
      (DisorientationNumber.IsColouring fun q => b (inr q)) → ∃ a, Y.IsColouredBy a b := by
  obtain ⟨col⟩ := hY
  have side : ∀ (m : EndMark S T) (f : Bool → Bool), f false = (!f true) → ∀ i,
      (col.1 (Y.regionOf (sidePiece Y.seamOf m true)) ^^ f true) =
        (col.1 (Y.regionOf (sidePiece Y.seamOf m i)) ^^ f i) := fun m f hf i => by
    have : col.1 (Y.regionOf (sidePiece Y.seamOf m false)) = _ := col.2 (Y.seamOf m)
    cases i
    · rw [this, hf, Bool.not_xor_not]
      rfl
    · rfl
  have undo : ∀ x y : Bool, (x ^^ (x ^^ y)) = y := by decide
  constructor
  · intro a h ha
    let F : S.EndCycle → Bool := Quot.lift (Sum.elim
      (fun c => col.1 (Y.regionOf (inl c)) ^^ a (inl c)) fun m =>
        col.1 (Y.regionOf (sidePiece Y.seamOf (inl m) true)) ^^ a (inr (m, true))) (by
      rintro _ _ ⟨x, rfl, rfl⟩
      refine (side _ (fun i => a (inr (_, i))) (ha.1 _) x.2).trans (Eq.trans ?_
        (side _ (fun i => a (inr (_, i))) (ha.1 _) (S.interval x).2).symm)
      exact congrArg₂ _ (congrArg col.1 (Y.regionOf_step _ _ (.inl ⟨x, rfl, rfl⟩))) (ha.2 x))
    obtain ⟨col', h'⟩ := exists_reversed col h F
    refine ⟨Sum.elim (fun c => col'.1 (Y.regionOf (inr (inl c)))) fun q =>
      col'.1 (Y.regionOf (sidePiece Y.seamOf (inr q.1) q.2)), col', ⟨fun c => ?_, fun m i => ?_⟩,
      fun _ => rfl, fun _ _ => rfl⟩
    · exact (h' (Quot.mk _ (inl c)) _ rfl).trans (undo _ _)
    · exact (h' (Quot.mk _ (inr m)) _ (Y.compOf_side _ _)).trans ((congrArg (_ ^^ ·)
        (side _ (fun i => a (inr (m, i))) (ha.1 m) i)).trans (undo _ _))
  · intro b h hb
    let F : T.EndCycle → Bool := Quot.lift (Sum.elim
      (fun c => col.1 (Y.regionOf (inr (inl c))) ^^ b (inl c)) fun m =>
        col.1 (Y.regionOf (sidePiece Y.seamOf (inr m) true)) ^^ b (inr (m, true))) (by
      rintro _ _ ⟨x, rfl, rfl⟩
      refine (side _ (fun i => b (inr (_, i))) (hb.1 _) x.2).trans (Eq.trans ?_
        (side _ (fun i => b (inr (_, i))) (hb.1 _) (T.interval x).2).symm)
      exact congrArg₂ _ (congrArg col.1 (Y.regionOf_step _ _ (.inr ⟨x, rfl, rfl⟩))) (hb.2 x))
    obtain ⟨col', h'⟩ := exists_reversed col h F
    refine ⟨Sum.elim (fun c => col'.1 (Y.regionOf (inl c))) fun q =>
      col'.1 (Y.regionOf (sidePiece Y.seamOf (inl q.1) q.2)), col', ⟨fun _ => rfl, fun _ _ => rfl⟩,
      fun c => ?_, fun m i => ?_⟩
    · exact (h' (Quot.mk _ (inl c)) _ rfl).trans (undo _ _)
    · exact (h' (Quot.mk _ (inr m)) _ (Y.compOf_side _ _)).trans ((congrArg (_ ^^ ·)
        (side _ (fun i => b (inr (m, i))) (hb.1 m) i)).trans (undo _ _))

/-- **Cylinders take all colours at either end.** -/
theorem DisorientedSurface.IsCylinders.exists_isColouredBy (hS : HasPotential S)
    (hT : HasPotential T) (h : Y.IsCylinders) :
    (∀ {a : S.Circle ⊕ S.Mark × Bool → Bool},
      (DisorientationNumber.IsColouring fun q => a (inr q)) → ∃ b, Y.IsColouredBy a b) ∧
    ∀ {b : T.Circle ⊕ T.Mark × Bool → Bool},
      (DisorientationNumber.IsColouring fun q => b (inr q)) → ∃ a, Y.IsColouredBy a b := by
  obtain ⟨h₁, h₂⟩ := DisorientedSurface.exists_isColouredBy
    (h.isSpherical.nonempty_colouring hS hT)
  exact ⟨h₁ (h.bijective h.euler).1.1, h₂ (h.bijective h.euler).2.1⟩

end ClarkMorrisonWalker
