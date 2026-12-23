/-
Spherical surfaces between smoothings with potentials have colourings.
-/
import Canon.Lemmas.ClarkMorrisonWalker.UncolourableSurfaces
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.MarkInduction
import Canon.Lemmas.FurtherTheory.ClarkMorrisonWalker.Spherical

/-!
# Colourings of spherical surfaces

Closed by discs, one of them with a dot on each component, a spherical surface is spheres with one
dot each.  These do not vanish over the Gaussian integers at `ω = i`, while a surface without
colourings does.  So the regions of a spherical surface can be oriented against each other along
all its seams.

## Main results

* `ClarkMorrisonWalker.DisorientedSurface.IsSpherical.nonempty_colouring`.
-/

noncomputable section

namespace ClarkMorrisonWalker

open CategoryTheory Sum DisorientedSurface DottedDiscs PairCancel DisCob

variable {S T : DisorientedSmoothing}

/-- A spherical surface between circles without marks can be closed by discs with dots, one dot on
each component. -/
theorem DisorientedSurface.IsSpherical.exists_isDotted [IsEmpty S.Source]
    [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] {Y : DisorientedSurface S T}
    (hY : Y.IsSpherical) : ∃ (d : S.Circle → ℕ) (e : T.Circle → ℕ),
      (((cups d).comp Y).comp (caps e)).IsDotted ∧ (((cups d).comp Y).comp (caps e)).degree = 0 := by
  classical
  let _ : Fintype S.Circle := Fintype.ofFinite _
  let _ : Fintype T.Circle := Fintype.ofFinite _
  let _ : Fintype Y.Component := Fintype.ofFinite _
  have hs : Function.Surjective (FurtherTheory.ClarkMorrisonWalker.circleComp Y) := fun k => by
    obtain ⟨⟨⟨c | m⟩⟩ | ⟨⟨c | m⟩⟩, rfl⟩ := hY.ends k
    exacts [⟨inl c, rfl⟩, isEmptyElim m, ⟨inr c, rfl⟩, isEmptyElim m]
  choose σ hσ using hs
  let n : S.Circle ⊕ T.Circle → ℕ := fun z => (Finset.univ.filter fun k => σ k = z).card
  let A := cups (S := S) fun c => n (inl c)
  let B := caps (S := T) fun c => n (inr c)
  let Z := (A.comp Y).comp B
  have hA : A.degree = Nat.card S.Circle - 2 * ∑ c, (n (inl c) : ℤ) := by
    show ∑ᶠ _ : S.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ c : S.Circle, (n (inl c) : ℤ) = _
    simp [finsum_eq_sum_of_fintype]
  have hB : B.degree = Nat.card T.Circle - 2 * ∑ c, (n (inr c) : ℤ) := by
    show ∑ᶠ _ : T.Circle, (1 : ℤ) - _ - 2 * ∑ᶠ c : T.Circle, (n (inr c) : ℤ) = _
    simp [finsum_eq_sum_of_fintype]
  have hn : ∑ c, (n (inl c) : ℤ) + ∑ c, (n (inr c) : ℤ) = Nat.card Y.Component := by
    rw [← Fintype.sum_sum_type fun z => (n z : ℤ), ← Nat.cast_sum, Nat.card_eq_fintype_card]
    exact congrArg Nat.cast (Finset.card_eq_sum_card_fiberwise fun _ _ => Finset.mem_univ _).symm
  have hdeg : Z.degree = 0 := by
    have h₁ : Z.degree = A.degree + Y.degree + B.degree :=
      (Discs.degree_comp (.mk (A.comp Y)) (.mk B)).trans
        (congrArg (· + _) (Discs.degree_comp (.mk A) (.mk Y)))
    have h₂ : Y.degree = Y.eulerChar := by
      rw [degree, finsum_eq_zero_of_forall_eq_zero fun r => by rw [hY.dots, Nat.cast_zero],
        mul_zero, sub_zero]
    have h₃ := hY.euler
    rw [DisCob.natCard_endCycle, DisCob.natCard_endCycle] at h₃
    omega
  refine ⟨_, _, ?_, hdeg⟩
  show Z.IsDotted
  let F : Y.Component → Z.Component :=
    Quot.lift (fun r => Z.compOf (Quot.mk _ (inl (Quot.mk _ (inr r))))) (by
      rintro _ _ ⟨z, rfl, rfl⟩
      exact Quot.sound ⟨Quot.mk _ (inl (Quot.mk _ (inr z))), rfl, rfl⟩)
  have low : ∀ c : S.Circle, Z.compOf (Quot.mk _ (inl (Quot.mk _ (inl c)))) =
      F (Y.compOf (Y.regionOf (inl c))) := fun c =>
    congrArg (fun r => Z.compOf (Quot.mk _ (inl r))) (Quot.sound (.inl ⟨c, rfl, rfl⟩))
  have up : ∀ c : T.Circle, Z.compOf (Quot.mk _ (inr c)) =
      F (Y.compOf (Y.regionOf (inr (inl c)))) := fun c =>
    congrArg Z.compOf (Quot.sound (.inl ⟨c, rfl, rfl⟩)).symm
  have hF : Function.Surjective F := by
    refine Quot.ind (Quot.ind ?_)
    rintro (r | c)
    · induction r using Quot.ind with | mk r => ?_
      rcases r with c | r
      exacts [⟨Y.compOf (Y.regionOf (inl c)), (low c).symm⟩, ⟨Y.compOf r, rfl⟩]
    · exact ⟨Y.compOf (Y.regionOf (inr (inl c))), (up c).symm⟩
  intro k
  obtain ⟨k, rfl⟩ := hF k
  have h : n (σ k) ≠ 0 := Finset.card_ne_zero.2 ⟨k, by simp⟩
  have e := hσ k
  rcases hc : σ k with c | c <;> rw [hc] at h e
  · exact ⟨_, (low c).trans (congrArg F e), dots_comp_ne_zero (f := A.comp Y) (g := B)
      (x := inl (Quot.mk _ (inl c))) (dots_comp_ne_zero (f := A) (g := Y) (x := inl c) h)⟩
  · exact ⟨_, (up c).trans (congrArg F e),
      dots_comp_ne_zero (f := A.comp Y) (g := B) (x := inr c) h⟩

/-- Spherical surfaces between circles without marks have colourings. -/
theorem DisorientedSurface.IsSpherical.nonempty_colouring_circles [IsEmpty S.Source]
    [IsEmpty S.Sink] [IsEmpty T.Source] [IsEmpty T.Sink] {Y : DisorientedSurface S T}
    (hY : Y.IsSpherical) : Nonempty Y.Colouring := by
  obtain ⟨d, e, hdot, hdeg⟩ := hY.exists_isDotted
  let Z := ((cups d).comp Y).comp (caps e)
  by_contra hcol
  rw [not_nonempty_iff] at hcol
  have : IsEmpty Z.Colouring := ⟨fun col => hcol.elim
    ⟨fun r => col.1 (Quot.mk _ (inl (Quot.mk _ (inr r)))),
      fun z => col.2 (Quot.mk _ (inl (Quot.mk _ (inr z))))⟩⟩
  exact one_ne_zero (eq_zero_of_smul_closed (hdot.closedWeight_eq_one hdeg) (c := 1)
    (by rw [ofSurface_eq_zero_of_isEmpty_colouring, smul_zero]))

/-- **Spherical surfaces between smoothings with potentials have colourings.** -/
theorem DisorientedSurface.IsSpherical.nonempty_colouring (hS : HasPotential S)
    (hT : HasPotential T) {Y : DisorientedSurface S T} (hY : Y.IsSpherical) :
    Nonempty Y.Colouring := by
  refine induction_marks (P := fun Y => Y.IsSpherical → Nonempty Y.Colouring)
    (fun Y hY => hY.nonempty_colouring_circles) (fun Y x hx h hY => ?_) (fun Y x hx h hY => ?_)
    hS hT Y hY
  · obtain ⟨col⟩ := h (hY.comp (connects_cap x hx) (eulerChar_cap x hx) fun _ => rfl)
    exact ⟨fun r => col.1 (Quot.mk _ (inl r)), fun z => col.2 (Quot.mk _ (inl z))⟩
  · obtain ⟨col⟩ := h (hY.comp_left (connects_cup x hx) (eulerChar_cup x hx) fun _ => rfl)
    exact ⟨fun r => col.1 (Quot.mk _ (inr r)), fun z => col.2 (Quot.mk _ (inr z))⟩

end ClarkMorrisonWalker
