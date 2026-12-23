/-
The maps of twin second moves at a pair.
-/
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Outer.Isotopy

/-!
# Twin second moves

A second move that makes a pair of crossings of opposite signs and the move that makes the
switched pair are twins if, both ways, their maps are balanced at the pair, have one component
into and out of the smoothed pair, have components into and out of the pair of webs in one integral
proportion, and are inverse to each other through the smoothed pair.  So at a birth and at a death
the web parts are proportional and the smoothed parts are one split part.

* `KhovanovStudies.LasagnaBraid.IsTwinMove`: twin moves.
* `KhovanovStudies.LasagnaBraid.IsTwinMove.exists_born`, `exists_read`: the parts.
* `KhovanovStudies.LasagnaBraid.IsTwinMove.isSplitPart_born`, `isSplitPart_read`: the split parts.
-/

open GlFoam GlFoam.DrawnDiagram FoamCat FloerLinks FloerLinks.Sweep
open FurtherProofs.LasagnaBraid

noncomputable section

namespace KhovanovStudies.LasagnaBraid

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 800000
-- the chains are products of state spaces, whose instances are slow to unify

variable {N : ℕ} {D E : DrawnDiagram} {x y : Fin D.numCrossings}

/-- **Twin moves.**  The maps `f`, `f'` between a diagram without the pair and `D`, and `g`, `g'`
between it and `D` switched at the pair, are balanced at the pair, have at each choice of the pair
components in one proportion, which is one where it is smoothed, and through the smoothed pair
`f` and `f'` are inverse. -/
structure IsTwinMove (x y : Fin D.numCrossings) (f : GradedChainMap N E D 0)
    (f' : GradedChainMap N D E 0) (g : GradedChainMap N E (switchAt D {x, y}) 0)
    (g' : GradedChainMap N (switchAt D {x, y}) E 0) : Prop where
  /-- The pair has opposite signs. -/
  signed : IsSignedPair D x y
  /-- The map that makes the pair is balanced there. -/
  born : ∀ r s, f.component r s ≠ 0 → pairDegree D x y s = 0
  /-- The map that removes the pair is balanced there. -/
  read : ∀ s r, f'.component s r ≠ 0 → pairDegree D x y s = 0
  /-- So is the twin that makes the pair. -/
  born_twin : ∀ r s, g.component r s ≠ 0 → pairDegree (switchAt D {x, y}) x y s = 0
  /-- So is the twin that removes it. -/
  read_twin : ∀ s r, g'.component s r ≠ 0 → pairDegree (switchAt D {x, y}) x y s = 0
  /-- The components into the parts are in proportion. -/
  into : ∀ b : ℕ, ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ r, ∀ s ∈ pairStates D x y b,
    ∀ v : StateSpace N ℤ (E.resolution r),
      g.component r (switchState D {x, y} s) v =
        z • spaceCast (resolution_twin s) (f.component r s v)
  /-- The components out of the parts are in proportion. -/
  outOf : ∀ b : ℕ, ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ s ∈ pairStates D x y b, ∀ r,
    ∀ v : StateSpace N ℤ (D.resolution s),
      g'.component (switchState D {x, y} s) r (spaceCast (resolution_twin s) v) =
        z • f'.component s r v
  /-- Into the smoothed pair and out of it is the identity. -/
  inverse : ∀ i, (f'.toFun i).comp ((gate D (pairStates D x y 0) i).comp (f.toFun i)) =
    LinearMap.id
  /-- Out of the smoothed pair and into it is the identity there. -/
  inverse_gate : ∀ i, (gate D (pairStates D x y 0) i).comp ((f.toFun i).comp
    ((f'.toFun i).comp (gate D (pairStates D x y 0) i))) = gate D (pairStates D x y 0) i

/-- The switched pair has opposite signs. -/
theorem IsSignedPair.sign_twin (h : IsSignedPair D x y) :
    (switchAt D {x, y}).crossingSign x = -(switchAt D {x, y}).crossingSign y := by
  rw [crossingSign_switchAt, crossingSign_switchAt, if_pos (by simp), if_pos (by simp), h.sign]

/-- The switched crossings differ. -/
theorem IsSignedPair.ne_twin (h : IsSignedPair D x y) :
    (x : Fin (switchAt D {x, y}).numCrossings) ≠ y :=
  h.ne

/-- The identity of all states is the identity. -/
theorem webChain_refl (i : ℤ) :
    webChain (N := N) (S := (Set.univ : Set E.State)) (Equiv.refl E.State) (fun _ => rfl)
      (fun _ _ => rfl) i = LinearMap.id :=
  LinearMap.ext fun z => funext fun s => by
    obtain ⟨s, hs⟩ := s
    exact webChain_apply_of_mem (hdeg := fun _ _ => rfl) z (Set.mem_univ s) hs hs

variable {f : GradedChainMap N E D 0} {f' : GradedChainMap N D E 0}
  {g : GradedChainMap N E (switchAt D {x, y}) 0} {g' : GradedChainMap N (switchAt D {x, y}) E 0}

/-- **The parts of twins that make a pair** are in proportion, one where it is smoothed. -/
theorem IsTwinMove.exists_born (h : IsTwinMove x y f f' g g') (b : ℕ) :
    ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ i,
      z • ((cutBorn h.signed.ne h.born fun _ hr => pairDegree_eq_zero h.signed.sign hr).comp
          (twinPart N h.signed b)).toFun i =
        ((wholePart N E).comp
          (cutBorn (D := switchAt D {x, y}) (b := b) h.signed.ne_twin h.born_twin
            fun _ hr => pairDegree_eq_zero h.signed.sign_twin hr)).toFun i := by
  obtain ⟨z, hz, hc⟩ := h.into b
  refine ⟨z, hz, fun i => ?_⟩
  have key := gate_comp_webPart (E := E) (E' := switchAt D {x, y}) (Equiv.refl E.State)
    (switchState D {x, y}) (hres := fun _ => rfl) (hres' := @resolution_twin D x y)
    (hdeg := fun _ _ => rfl) (hdeg' := fun _ hr => stateDegree_twin h.signed hr)
    (S := Set.univ) (Q := Set.univ) (fun _ => Iff.rfl) (@switchState_mem_iff D x y b) f g z
    (fun r _ s hs v => hc r s hs v) i
  rw [webChain_refl] at key
  simp only [PartMap.comp_toFun, cutBorn, PartMap.cut_toFun, wholePart_toFun, twinPart, webPart,
    LinearMap.comp_id] at key ⊢
  exact key

/-- **The parts of twins that remove a pair** are in proportion, one where it is smoothed. -/
theorem IsTwinMove.exists_read (h : IsTwinMove x y f f' g g') (b : ℕ) :
    ∃ z : ℤ, (b = 0 → z = 1) ∧ ∀ i,
      z • ((cutRead (b := b) h.signed.ne h.read
          fun _ hr => pairDegree_eq_zero h.signed.sign hr).comp (wholePart N E)).toFun i =
        ((twinPart N h.signed b).comp
          (cutRead (D := switchAt D {x, y}) (b := b) h.signed.ne_twin h.read_twin
            fun _ hr => pairDegree_eq_zero h.signed.sign_twin hr)).toFun i := by
  obtain ⟨z, hz, hc⟩ := h.outOf b
  refine ⟨z, hz, fun i => ?_⟩
  have key := gate_comp_webPart (E := switchAt D {x, y}) (E' := E) (switchState D {x, y})
    (Equiv.refl E.State) (hres := @resolution_twin D x y) (hres' := fun _ => rfl)
    (hdeg := fun _ hr => stateDegree_twin h.signed hr) (hdeg' := fun _ _ => rfl)
    (S' := Set.univ) (Q' := Set.univ) (@switchState_mem_iff D x y b) (fun _ => Iff.rfl) f' g' z
    (fun s hs r _ v => hc s hs r v) i
  rw [webChain_refl] at key
  simp only [PartMap.comp_toFun, cutRead, PartMap.cut_toFun, wholePart_toFun, twinPart, webPart,
    LinearMap.id_comp] at key ⊢
  exact key

/-- **The smoothed part of a map that makes a pair is split.** -/
theorem IsTwinMove.isSplitPart_born (h : IsTwinMove x y f f' g g') :
    IsSplitPart (cutBorn (b := 0) h.signed.ne h.born
      fun _ hr => pairDegree_eq_zero h.signed.sign hr) :=
  .of_isLeftInvertible ⟨cutRead (b := 0) h.signed.ne h.read
      fun _ hr => pairDegree_eq_zero h.signed.sign hr,
    .of_eq fun i => LinearMap.ext fun z => by
      have e := LinearMap.congr_fun (h.inverse i) z
      simp only [PartMap.comp_toFun, cutBorn, cutRead, PartMap.cut_toFun, idPart_toFun, gate_univ,
        LinearMap.comp_apply, LinearMap.id_apply, gate_gate] at e ⊢
      exact e⟩

/-- **The smoothed part of a map that removes a pair is split.** -/
theorem IsTwinMove.isSplitPart_read (h : IsTwinMove x y f f' g g') :
    IsSplitPart (cutRead (b := 0) h.signed.ne h.read
      fun _ hr => pairDegree_eq_zero h.signed.sign hr) :=
  .of_isLeftInvertible ⟨cutBorn (b := 0) h.signed.ne h.born
      fun _ hr => pairDegree_eq_zero h.signed.sign hr,
    .of_eq fun i => LinearMap.ext fun z => by
      have e := LinearMap.congr_fun (h.inverse_gate i) z
      simp only [PartMap.comp_toFun, cutBorn, cutRead, PartMap.cut_toFun, idPart_toFun, gate_univ,
        LinearMap.comp_apply, LinearMap.id_apply] at e ⊢
      exact e⟩

end KhovanovStudies.LasagnaBraid

end
