/-
The entry between three thick edges of the difference of two maps of a third move.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdFamily
import Canon.Lemmas.FoamCategories.Reidemeister.ThirdLocal
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.ConeMaps

/-!
# The last entry of a third move

If two maps of a third move have the same entries but for that between the resolutions with three
thick edges, they are equal.  The difference then vanishes after the steps of one cube and on those
of the other, so its entry has a colouring only where the three strands come out in the opposite
order.  Such an entry is a multiple of one map, whatever lies outside the disc, and there are
diagrams in which the strands can also go straight on: there the multiple is seen to be zero.

* `FoamCat.IsReversed`: the pigments come out in the opposite order.
* `FoamCat.eq_zero_of_reversed`: endomorphisms with entries only there are zero.
* `KhovanovStudies.LasagnaBraid.IsThirdDifference.top_eq_zero`: **the last entry vanishes.**

This file contains lemmas and a helper definition only.
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidCorner GlFoam.BraidModel
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep FloerLinks.Locality
open KhovanovStudies.LasagnaBraid

noncomputable section

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Equations

attribute [local simp] crossMap_single crossMap_apply TwoWayCube.switchedDiff_apply
  TwoWayCube.sum_corners TwoWayCube.edge_zero_down TwoWayCube.edge_one_down
  TwoWayCube.edge_two_down TwoWayCube.edge_zero_up TwoWayCube.edge_one_up TwoWayCube.edge_two_up

variable {R : Type} [CommRing R] {S S' : BraidCorner → Type} [∀ x, AddCommGroup (S x)]
  [∀ x, Module R (S x)] [∀ x, AddCommGroup (S' x)] [∀ x, Module R (S' x)] {K : SplitCube R S}
  {L : SplitCube R S'}

/-- A chain map with no entry but that between the tops vanishes after the steps down of the second
cube, and on the steps up of the first. -/
theorem top_equations {d : ∀ x y, S x →ₗ[R] S' y} {u s : Bool}
    (hd : ∀ v, crossMap d (K.switchedDiff ![u, u, s] v) =
      L.switchedDiff ![s, u, u] (crossMap d v))
    (h0 : ∀ x y, (x, y) ≠ (.abc, .abc) → d x y = 0) :
    (bif s then d .abc .abc ∘ₗ K.up (show IsDrop 2 .abc .ab by decide) = 0
      else L.down (show IsDrop 0 .abc .bc by decide) ∘ₗ d .abc .abc = 0) ∧
    (bif u then d .abc .abc ∘ₗ K.up (show IsDrop 0 .abc .bc by decide) = 0 ∧
        d .abc .abc ∘ₗ K.up (show IsDrop 1 .abc .ac by decide) = 0
      else L.down (show IsDrop 1 .abc .ac by decide) ∘ₗ d .abc .abc = 0 ∧
        L.down (show IsDrop 2 .abc .ab by decide) ∘ₗ d .abc .abc = 0) := by
  cases u <;> cases s <;> refine ⟨?_, ?_, ?_⟩ <;> refine LinearMap.ext fun v => ?_
  · simpa [h0] using (congrFun (hd (Pi.single .abc v)) .bc).symm
  · simpa [h0] using (congrFun (hd (Pi.single .abc v)) .ac).symm
  · simpa [h0] using (congrFun (hd (Pi.single .abc v)) .ab).symm
  · simpa [h0] using congrFun (hd (Pi.single .ab v)) .abc
  · simpa [h0] using (congrFun (hd (Pi.single .abc v)) .ac).symm
  · simpa [h0] using (congrFun (hd (Pi.single .abc v)) .ab).symm
  · simpa [h0] using (congrFun (hd (Pi.single .abc v)) .bc).symm
  · simpa [h0] using congrFun (hd (Pi.single .bc v)) .abc
  · simpa [h0] using congrFun (hd (Pi.single .ac v)) .abc
  · simpa [h0] using congrFun (hd (Pi.single .ab v)) .abc
  · simpa [h0] using congrFun (hd (Pi.single .bc v)) .abc
  · simpa [h0] using congrFun (hd (Pi.single .ac v)) .abc

/-- A vector at the top is zero if it goes neither down at the middle crossing nor back. -/
theorem eq_zero_of_topBack (m : SplitMatch K L) {v : S' .abc}
    (h : L.down (show IsDrop 1 .abc .ac by decide) v = 0) (h' : m.topBack v = 0) : v = 0 := by
  have e := m.top_topBack v
  rw [h', map_zero] at e
  simpa [SplitCube.topPart, h] using e.symm

end Equations

section Reversed

variable {C : Type*} {w w' w'' : Fin 13 → C}

/-- The pigments at the rim come out in the opposite order, the first and the last different. -/
def IsReversed (w : Fin 13 → C) : Prop :=
  w 0 ≠ w 2 ∧ w 7 = w 2 ∧ w 8 = w 1 ∧ w 9 = w 0

/-- Agreement on the rim is transitive. -/
theorem SameRim.trans (h : SameRim w w') (h' : SameRim w' w'') : SameRim w w'' := by
  unfold SameRim at *
  simp_all

namespace IsReversed

variable (h : IsReversed w) (hw : Runs true .abc w)
include h hw

/-- Through three thick edges they run in one way. -/
theorem eq (hw' : Runs true .abc w') (hr : SameRim w w') : w = w' := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := hr
  rw [runs_iff.1] at hw hw'
  simp [Crosses, BraidCorner.mask] at hw hw'
  funext n
  fin_cases n <;> simp <;> grind

/-- They are three different pigments. -/
theorem injective : Function.Injective ![w 0, w 1, w 2] := by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  rw [runs_iff.1] at hw
  simp [Crosses, BraidCorner.mask] at hw
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> grind

/-- They do not come out so on the other side if the middle one of its edges is smoothed. -/
theorem not_runs (hr : SameRim w w') : ¬Runs false .ac w' := fun hw' => by
  obtain ⟨h₀, h₁, h₂, h₃⟩ := h
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := hr
  rw [runs_iff.1] at hw
  rw [runs_iff.2] at hw'
  simp [Crosses, BraidCorner.mask] at hw hw'
  grind

end IsReversed

/-- The pigments are reversed where no step sees them. -/
theorem isReversed_of_not_slides {u s : Bool} (hw : Runs true .abc w) (hw' : Runs false .abc w')
    (hr : SameRim w w') (hs : bif s then ¬Slides true 2 w else ¬Slides false 0 w')
    (hu : bif u then ¬Slides true 0 w ∧ ¬Slides true 1 w
      else ¬Slides false 1 w' ∧ ¬Slides false 2 w') : IsReversed w := by
  rw [runs_iff.1] at hw
  rw [runs_iff.2] at hw'
  obtain ⟨r₁, r₂, r₃, r₄, r₅, r₆⟩ := hr
  simp [Crosses, BraidCorner.mask] at hw hw'
  have e : (lowerThree 0 = 0 ∧ lowerThree 1 = 1 ∧ lowerThree 2 = 2) ∧
      upperThree 0 = 1 ∧ upperThree 1 = 2 ∧ upperThree 2 = 3 := by decide
  unfold IsReversed
  cases u <;> cases s <;> simp [Slides, placedStrand, braidThree, e] at hs hu <;> grind

end Reversed

variable {N : ℕ}

section

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- Three different pigments go straight through the mirrored third move with all edges thick. -/
theorem exists_straight {p : Fin 3 → Fin N} (hp : Function.Injective p) :
    ∃ δ : {γ // γ ∈ (crossedPlaced.E.resolution (crossedState .abc)).colourings N},
      ∀ n, cornerStrands (P := crossedPlaced) (l := true) (o := mirrorChoice .abc) (x := .abc) δ n =
        p (strandOf (links.getD n (0, 0)).1) := by
  have table : (∀ t ∈ crossedLinks, strandOf t.2 = strandOf t.1) ∧
      ∀ c : Fin crossedPlaces.length, let l := strandOf ∘ Lattice.innerNode (crossedPlaces.get c)
        l 0 ≠ l 1 ∧ l 2 = l 1 ∧ l 3 = l 0 := by
    refine ⟨?_, ?_⟩ <;> decide +kernel
  obtain ⟨⟨_, δ⟩, rfl, hx⟩ := (fitsJoints_comp (x := .abc) (l := strandOf) (w := p)).2
    ⟨fun t ht => congrArg p (table.1 t ht), fun c => ⟨fun _ => hp.ne (table.2 c).1,
      .inl ⟨congrArg p (table.2 c).2.1, congrArg p (table.2 c).2.2⟩⟩⟩ |>.exists_coloured
        crossedPlaced.uncoloured
  exact ⟨δ, fun n => (strands_eq_joint (P := crossedPlaced) hx n).1.symm.trans
    (congrArg p (pointLabel_intPoint strandOf _))⟩

end

/-- **Three thick edges:** an endomorphism of degree zero vanishes if it has entries only where the
pigments come out in the opposite order. -/
theorem eq_zero_of_reversed
    {g : ∀ (P : Placed) o, PlacedSpace P N true o .abc →ₗ[SymPoly N ℤ] PlacedSpace P N true o .abc}
    (hg : IsGradedPart true true 0 g)
    (h : ∀ (P : Placed) o γ δ, mapEntries (g P o) γ δ ≠ 0 → IsReversed (cornerStrands γ))
    (P : Placed) (o : Fin P.m → Fin 2) : g P o = 0 := by
  classical
  obtain ⟨z, hz⟩ := exists_int_of_diagonal (φ := g crossedPlaced (mirrorChoice .abc))
    (fun γ δ hne => by
      have ho := sameOuterColours_of_mapEntries_ne_zero hg.1 hne
      have hw := strands_eq_of_outside (x := (⟨_, γ⟩ : Coloured N crossedPlaced.E)) (y := ⟨_, δ⟩) ho
      have e := eq_of_strands (x := (⟨_, γ⟩ : Coloured N crossedPlaced.E)) (y := ⟨_, δ⟩) rfl ho
        (IsReversed.eq (h _ _ γ δ hne) (runs_cornerStrands γ) (runs_cornerStrands δ)
          (by simpa [SameRim, cornerStrands] using hw))
      exact eq_of_heq (Sigma.mk.inj e).2)
    fun j v hv => by simpa using hg.mem_part crossedPlaced (mirrorChoice .abc) j v hv
  refine mapEntries_injective fun γ δ => ?_
  rw [mapEntries_zero, Matrix.zero_apply]
  obtain ⟨γ', hγ'⟩ := exists_crossed_copy (cornerStrands γ 0).pos γ
  refine mapEntries_eq_zero_of_copy hg.1 hγ' (fun δ' => by_contra fun hne => hne ?_) δ
  have hp := IsReversed.injective (h _ _ γ' δ' hne) (runs_cornerStrands γ')
  obtain ⟨ε, hε⟩ := exists_straight hp
  have k : mapEntries (g crossedPlaced (mirrorChoice .abc)) ε ε = 0 := by_contra fun hn =>
    absurd (hp ((hε 7).symm.trans ((h _ _ ε ε hn).2.1.trans (hε 2)))) (by decide)
  rw [hz, mapEntries_zsmul, mapEntries_id, Matrix.smul_apply] at k ⊢
  rw [Matrix.one_apply_eq] at k
  by_cases e : γ' = δ'
  · rw [e, Matrix.one_apply_eq, k]
  · rw [Matrix.one_apply_ne e]
    exact zsmul_zero z

section Difference

variable {u s : Bool}
  {d : ∀ (P : Placed) o x y, PlacedSpace P N true o x →ₗ[SymPoly N ℤ] PlacedSpace P N false o y}
  (h : IsThirdDifference true ![u, u, s] ![s, u, u] 2 0 d)
  (h0 : ∀ P o x y, (x, y) ≠ (.abc, .abc) → d P o x y = 0) {P : Placed} {o : Fin P.m → Fin 2}
include h h0

/-- If there is no other entry, the last one has a colouring only where the pigments come out in
the opposite order. -/
theorem isReversed_of_top_ne_zero {γ δ} (hne : mapEntries (d P o .abc .abc) γ δ ≠ 0) :
    IsReversed (cornerStrands γ) := by
  obtain ⟨es, eu⟩ := top_equations (h.comm P o) (h0 P o)
  refine isReversed_of_not_slides (u := u) (s := s) (runs_cornerStrands γ) (runs_cornerStrands δ)
    ((h.terms .abc .abc).keepsRim P o γ δ hne) ?_ ?_
  · cases s
    · exact fun hs => hne (mapEntries_eq_zero_of_down_comp _ es γ hs)
    · exact fun hs => hne (mapEntries_eq_zero_of_comp_up _ es hs δ)
  · cases u
    · exact ⟨fun hs => hne (mapEntries_eq_zero_of_down_comp _ eu.1 γ hs),
        fun hs => hne (mapEntries_eq_zero_of_down_comp _ eu.2 γ hs)⟩
    · exact ⟨fun hs => hne (mapEntries_eq_zero_of_comp_up _ eu.1 hs δ),
        fun hs => hne (mapEntries_eq_zero_of_comp_up _ eu.2 hs δ)⟩

/-- Then it goes nowhere by the middle step down. -/
theorem down_comp_top : (placedCube P N false o).down (show IsDrop 1 .abc .ac by decide) ∘ₗ
    d P o .abc .abc = 0 := by
  refine mapEntries_injective fun γ ε => by_contra fun hne => ?_
  rw [mapEntries_zero, Matrix.zero_apply, mapEntries_comp, Matrix.mul_apply] at hne
  obtain ⟨δ, -, hδ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have h₁ := left_ne_zero_of_mul hδ
  exact IsReversed.not_runs (isReversed_of_top_ne_zero h h0 h₁) (runs_cornerStrands γ)
    (SameRim.trans ((h.terms .abc .abc).keepsRim P o γ δ h₁)
      ((isGradedPart_step _).1.keepsRim P o _ _ (right_ne_zero_of_mul hδ)))
    (runs_cornerStrands ε)

/-- And it does not go back. -/
theorem topBack_comp_top : (placedMatch P N o).topBack ∘ₗ d P o .abc .abc = 0 := by
  have hg := (isGradedPart_of_isShiftedPart hasTerms_placedMatch.1.2
    fun _ => isShiftedPart_placedMatch.1.2).comp
      (isGradedPart_of_mem_part (h.terms .abc .abc) fun P o => h.mem_part P o .abc .abc)
  rw [sub_self, add_zero] at hg
  refine eq_zero_of_reversed hg (fun P o γ δ hne => ?_) P o
  rw [mapEntries_comp, Matrix.mul_apply] at hne
  obtain ⟨ε, -, hε⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  exact isReversed_of_top_ne_zero h h0 (left_ne_zero_of_mul hε)

/-- **The last entry vanishes:** a difference of two maps of a third move that has no entry but that
between the tops is zero. -/
theorem _root_.KhovanovStudies.LasagnaBraid.IsThirdDifference.top_eq_zero :
    d P o .abc .abc = 0 := by
  have h₁ := down_comp_top h h0 (P := P) (o := o)
  have h₂ := topBack_comp_top h h0 (P := P) (o := o)
  generalize placedMatch P N o = m at h₂
  exact LinearMap.ext fun v => eq_zero_of_topBack m (LinearMap.congr_fun h₁ v)
    (LinearMap.congr_fun h₂ v)

end Difference

end FoamCat

end
