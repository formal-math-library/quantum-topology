/-
The identity between the parts of a diagram and of its switched twin at a pair.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Entries
import Canon.Lemmas.FurtherProofs.LasagnaBraid.SameWebs
import Canon.Lemmas.FurtherProofs.LasagnaBraid.Switch.Resolution

/-!
# Twin parts

Where two crossings of opposite signs carry one choice, a diagram and the diagram switched at
them have the same resolutions, degrees, shifts and steps, so the identity of the resolutions is a
map of parts.  Twin maps have twin shape if, up to homotopy, both are monotone at the pair and
keep the ends of the waiting crossing, their web parts are proportional and they have one smoothed
part, through these identities, which is split over the roots.  Twin shapes compose.

* `KhovanovStudies.LasagnaBraid.IsSignedPair`: two crossings of opposite signs.
* `KhovanovStudies.LasagnaBraid.twinPart`: the identity between the parts.
* `KhovanovStudies.LasagnaBraid.HasTwinShape`: twin shapes, with `comp` and `of_isHomotopic`.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D D' D'' : DrawnDiagram}

/-- Two crossings of opposite signs of an uncoloured diagram. -/
structure IsSignedPair (D : DrawnDiagram) (x y : Fin D.numCrossings) : Prop where
  /-- The diagram is uncoloured. -/
  uncoloured : D.IsUncoloured
  /-- The crossings differ. -/
  ne : x ≠ y
  /-- Their signs are opposite. -/
  sign : D.crossingSign x = -D.crossingSign y

variable {x y : Fin D.numCrossings} {x' y' : Fin D'.numCrossings}
  {x'' y'' : Fin D''.numCrossings} {b : ℕ}

/-- At a pair of opposite signs with one choice the switched diagram has the degree of the
diagram. -/
theorem stateDegree_twin (h : IsSignedPair D x y) {r : D.State}
    (hr : r ∈ pairStates D x y b) :
    (switchAt D {x, y}).stateDegree (switchState D {x, y} r) = D.stateDegree r := by
  rw [stateDegree_switchAt, Finset.sum_pair h.ne, hr.1, hr.2, h.sign]
  ring

/-- At such a pair the switched diagram has the shift of the diagram. -/
theorem stateShift_twin (h : IsSignedPair D x y) {r : D.State}
    (hr : r ∈ pairStates D x y b) :
    (switchAt D {x, y}).stateShift N (switchState D {x, y} r) = D.stateShift N r := by
  have hbase : ∀ c : Fin D.numCrossings,
      (switchAt D {x, y}).baseShift N c = D.baseShift N c := fun c => by
    simp only [DrawnDiagram.baseShift]
    rw [(colours_switchAt _ c).1, (colours_switchAt _ c).2]
  have hterm : ∀ c : Fin D.numCrossings,
      (switchAt D {x, y}).crossingSign c *
          ((switchAt D {x, y}).baseShift N c + (switchState D {x, y} r c : ℕ)) =
        D.crossingSign c * (D.baseShift N c + (r c : ℕ)) -
          2 * (if c ∈ ({x, y} : Finset _) then
            D.crossingSign c * (D.baseShift N c + (r c : ℕ)) else 0) := fun c => by
    rw [crossingSign_switchAt, hbase, switchState_apply]
    split_ifs <;> ring
  show ∑ c : Fin D.numCrossings, _ = ∑ c : Fin D.numCrossings, _
  rw [Finset.sum_congr rfl fun c _ => hterm c, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_pair h.ne, hr.1, hr.2, h.sign]
  have e : D.baseShift N x = D.baseShift N y := by
    simp only [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour,
      h.uncoloured _]
  rw [e]
  ring

/-- The resolutions of twins are equal. -/
theorem resolution_twin (r : D.State) :
    (switchAt D {x, y}).resolution (switchState D {x, y} r) = D.resolution r :=
  resolution_switchAt {x, y} r

/-- Between two such states the transitions of the switched diagram are those of the diagram. -/
theorem transition_twin {r r' : D.State} (hr : r ∈ pairStates D x y b)
    (hr' : r' ∈ pairStates D x y b) (v : StateSpace N ℤ (D.resolution r)) :
    (switchAt D {x, y}).transition N ℤ (switchState D {x, y} r) (switchState D {x, y} r')
        (spaceCast (resolution_twin r) v) =
      spaceCast (resolution_twin r') (D.transition N ℤ r r' v) := by
  have hmove : ∀ c : Fin D.numCrossings, D.IsStepAt c r r' ∨ D.IsStepAt c r' r →
      c ∉ ({x, y} : Finset _) := fun c hs hc => by
    have hrc : (r c : ℕ) = r' c := by
      rcases Finset.mem_insert.1 hc with rfl | hc
      · exact hr.1.trans hr'.1.symm
      · obtain rfl := Finset.mem_singleton.1 hc
        exact hr.2.trans hr'.2.symm
    rcases hs with hs | hs <;> have h2 := hs.2 <;>
      by_cases hp : D.IsPositive c <;>
      first
      | (rw [if_pos hp] at h2; omega)
      | (rw [if_neg hp] at h2; omega)
  have hstep : ∀ c : Fin D.numCrossings,
      (switchAt D {x, y}).IsStepAt c (switchState D {x, y} r) (switchState D {x, y} r') ↔
        D.IsStepAt c r r' := fun c => by
    refine (isStepAt_switchAt {x, y} c r r').trans ?_
    by_cases hc : c ∈ ({x, y} : Finset _)
    · rw [if_pos hc]
      exact iff_of_false (fun h => hmove c (.inr h) hc) fun h => hmove c (.inl h) hc
    · rw [if_neg hc]
  have hsign : ∀ c : Fin D.numCrossings,
      (switchAt D {x, y}).stepSign c (switchState D {x, y} r) = D.stepSign c r := fun c => by
    simp only [DrawnDiagram.stepSign]
    rfl
  have hpos : ∀ c : Fin D.numCrossings, D.IsStepAt c r r' →
      ((switchAt D {x, y}).IsPositive c ↔ D.IsPositive c) := fun c hc => by
    exact (isPositive_switchAt {x, y} c).trans
      (iff_of_eq (if_neg (hmove c (.inl hc))))
  exact transition_of_sameCrossings (E := switchAt D {x, y}) (s := switchState D {x, y} r)
    (s' := switchState D {x, y} r') (Equiv.refl (Fin D.numCrossings))
    (resolution_twin r) (resolution_twin r') hstep
    (fun c _ => node_switchAt {x, y} c) hpos hsign v

variable (N) in
/-- **The identity between the parts of twins** at one choice of the pair. -/
def twinPart (h : IsSignedPair D x y) (b : ℕ) :
    PartMap N D (switchAt D {x, y}) (pairStates D x y b)
      (pairStates (switchAt D {x, y}) x y b) 0 :=
  webPart (τ := switchState D {x, y}) (hres := @resolution_twin D x y)
    (fun _ hr => stateDegree_twin h hr) (fun _ hr => stateShift_twin h hr)
    (fun _ hr _ hr' v => transition_twin hr hr' v) fun _ => Iff.rfl

/-- **Twin shape.**  Up to homotopy both maps are monotone at the pair and keep the ends of the
waiting crossing, their parts through the pairs of webs are proportional and their parts through
the smoothed pairs are one up to homotopy, which is split over the rational functions of the
roots. -/
def HasTwinShape (x y : Fin D.numCrossings) (x' y' : Fin D'.numCrossings)
    (F : GradedChainMap N D D' 0)
    (G : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0) : Prop :=
  ∃ (h : IsSignedPair D x y) (h' : IsSignedPair D' x' y') (f : GradedChainMap N D D' 0)
    (g : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0)
    (hf : IsPairMonotone x y x' y' f)
    (hg : IsPairMonotone (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) x y x' y' g),
    FoamKom.IsHomotopic F f ∧ FoamKom.IsHomotopic G g ∧ KeepsEnds y y' f ∧
      KeepsEnds (D := switchAt D {x, y}) (D' := switchAt D' {x', y'}) y y' g ∧
      IsProportional (twinPart N h 1) (twinPart N h' 1) (hf.cut 1) (hg.cut 1) ∧
      PartMap.IsHomotopic ((hf.cut 0).comp (twinPart N h' 0)) ((twinPart N h 0).comp (hg.cut 0)) ∧
      IsSplitPart (hf.cut 0)

/-- Maps homotopic to maps of twin shape have it. -/
theorem HasTwinShape.of_isHomotopic {F K : GradedChainMap N D D' 0}
    {G L : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    (hs : HasTwinShape x y x' y' F G) (hK : FoamKom.IsHomotopic F K)
    (hL : FoamKom.IsHomotopic G L) : HasTwinShape x y x' y' K L := by
  obtain ⟨h, h', f, g, hf, hg, hFf, hGg, hrest⟩ := hs
  exact ⟨h, h', f, g, hf, hg, hK.symm.trans hFf, hL.symm.trans hGg, hrest⟩

/-- **Twin shapes compose.** -/
theorem HasTwinShape.comp {F : GradedChainMap N D D' 0}
    {G : GradedChainMap N (switchAt D {x, y}) (switchAt D' {x', y'}) 0}
    {F' : GradedChainMap N D' D'' 0}
    {G' : GradedChainMap N (switchAt D' {x', y'}) (switchAt D'' {x'', y''}) 0}
    {H : GradedChainMap N D D'' 0}
    {K : GradedChainMap N (switchAt D {x, y}) (switchAt D'' {x'', y''}) 0}
    (hs : HasTwinShape x y x' y' F G) (hs' : HasTwinShape x' y' x'' y'' F' G')
    (hH : FoamKom.IsHomotopic (FoamKom.compose F F') H)
    (hK : FoamKom.IsHomotopic (FoamKom.compose G G') K) : HasTwinShape x y x'' y'' H K := by
  obtain ⟨h, h', f, g, hf, hg, hFf, hGg, hkf, hkg, hp, hu, hsp⟩ := hs
  obtain ⟨_, h'', f', g', hf', hg', hFf', hGg', hkf', hkg', hp', hu', hsp'⟩ := hs'
  refine ⟨h, h'', FoamKom.compose f f', FoamKom.compose g g', hf.comp hf' fun _ => rfl,
    hg.comp hg' fun _ => rfl,
    hH.symm.trans ((hFf.compose_right F').trans (hFf'.compose_left f)),
    hK.symm.trans ((hGg.compose_right G').trans (hGg'.compose_left g)),
    hkf.comp hkf' fun _ => rfl, hkg.comp hkg' fun _ => rfl, ?_, ?_, ?_⟩
  · exact (hp.comp hp').of_eq (fun i => hf.cut_comp hf' (fun _ => rfl) 1 i)
      fun i => hg.cut_comp hg' (fun _ => rfl) 1 i
  · refine .trans (.of_eq fun i => ?_)
      ((hu'.comp_left (hf.cut 0)).trans (.trans (.of_eq fun i => ?_)
        ((hu.comp_right (hg'.cut 0)).trans (.of_eq fun i => ?_)))) <;>
      simp only [PartMap.comp_toFun, hf.cut_comp hf' (k := FoamKom.compose f f') (fun _ => rfl),
        hg.cut_comp hg' (k := FoamKom.compose g g') (fun _ => rfl), LinearMap.comp_assoc]
  · exact (hsp.comp hsp').of_isHomotopic
      (.of_eq fun i => (hf.cut_comp hf' (fun _ => rfl) 0 i).symm)

/-- A smoothed part that is one with a left inverse serves as the last two conditions. -/
theorem isSplitPart_of_isSmoothTwin {E E' : DrawnDiagram} {P : Set D.State} {P' : Set D'.State}
    {Q : Set E.State} {Q' : Set E'.State} {ι : PartMap N D E P Q 0} {ι' : PartMap N D' E' P' Q' 0}
    {u : PartMap N D D' P P' 0} {v : PartMap N E E' Q Q' 0} (h : IsSmoothTwin ι ι' u v) :
    PartMap.IsHomotopic (u.comp ι') (ι.comp v) ∧ IsSplitPart u :=
  ⟨h.1, .of_isLeftInvertible h.2⟩

end KhovanovStudies.LasagnaBraid

end
