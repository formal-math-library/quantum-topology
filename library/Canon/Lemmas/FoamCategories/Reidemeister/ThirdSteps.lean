/-
The steps of the cubes of a third move are not zero.
-/
import Canon.Lemmas.FloerLinks.Sweep.ComponentMatrices
import Canon.Lemmas.FoamCategories.Reidemeister.JointPigments
import Canon.Lemmas.KhovanovStudies.LasagnaBraid.Passage.PlacedSplit

/-!
# Steps that no integer kills

In the ambient diagram of a third move the three strands close up one by one.  With one pigment on
the middle strand and another one on the two others, every resolution is coloured, and each step
between two resolutions has an entry there.

* `FoamCat.isPigmentChange_joint`: a thick edge between strands that keep their sides.
* `KhovanovStudies.LasagnaBraid.eq_zero_of_step`: **no integer kills a step of the cubes.**
-/

open GlFoam GlFoam.Witness GlFoam.DrawnDiagram GlFoam.BraidModel GlFoam.BraidCorner FoamCat
open FloerLinks FloerLinks.ThirdMove FloerLinks.Sweep

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D : DrawnDiagram} {r r' : D.State} {c : Fin D.numCrossings}

/-- **A thick edge between strands that keep their sides** adds the pigment of the right one. -/
theorem FoamCat.isPigmentChange_joint (hD : D.IsUncoloured) (hne : ∀ d, d ≠ c → r' d = r d)
    (hc : (r' c : ℕ) = r c + 1) {v : ℝ × ℝ → Fin N} (h₀ : v (D.node c 0) ≠ v (D.node c 1))
    (h₂ : v (D.node c 2) = v (D.node c 1)) (h₃ : v (D.node c 3) = v (D.node c 0)) :
    D.IsPigmentChange (v (D.node c 1)) (D.pieceThickness r) (D.pieceThickness r')
      (jointPigments r v) (jointPigments r' v) := by
  have hle := choice_le_one hD r' c
  have hr : (r c : ℕ) = 0 := by omega
  have hr' : (r' c : ℕ) = 1 := by omega
  have off : ∀ x, (∀ k, x ≠ .inr (c, k)) → jointPigments r' v x = jointPigments r v x →
      ∀ i, (if i ∈ jointPigments r' v x then (1 : ℤ) else 0) =
        (if i ∈ jointPigments r v x then 1 else 0) +
          if v (D.node c 1) = i then (D.pieceThickness r' x : ℤ) - D.pieceThickness r x else 0 :=
    fun x hx e i => by
      have : D.pieceThickness r' x = D.pieceThickness r x :=
        D.pieceThickness_congr fun d k h => hne d fun hd => hx k (hd ▸ h)
      rw [this, e, sub_self, ite_self, add_zero]
  rintro (e | ⟨d, k⟩) i
  · exact off _ (fun k => Sum.inl_ne_inr) rfl i
  by_cases hd : d = c
  · subst hd
    rw [pieceThickness_smooth hD hr, pieceThickness_crossing hD hr']
    simp only [jointPigments, pieceJoints, Sum.elim_inr, hr, hr', if_true, one_ne_zero, if_false]
    by_cases hi : v (D.node d 1) = i
    · subst hi
      fin_cases k <;> simp [h₀.symm, h₂, h₃]
    · fin_cases k <;> simp [hi, Ne.symm hi, h₂, h₃]
  · refine off _ (fun k h => hd (Prod.mk.inj (Sum.inr.inj h)).1) ?_ i
    simp only [jointPigments, pieceJoints, Sum.elim_inr, hne d hd]

namespace KhovanovStudies.LasagnaBraid

attribute [local instance 5000] QuickDecide.existsFin QuickDecide.forallBool QuickDecide.forallFin

/-- An integer that kills a map with an entry that is not zero is zero. -/
theorem eq_zero_of_smul_eq_zero
    {φ : StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D.resolution r')} {γ γ'}
    (h : mapEntries φ γ γ' ≠ 0) {z : ℤ} (hz : ∀ p, z • φ p = 0) : z = 0 := by
  have e := congrFun (congrFun (congrArg mapEntries (LinearMap.ext hz : z • φ = 0)) γ) γ'
  rw [mapEntries_zsmul, Matrix.smul_apply, mapEntries_zero, Matrix.zero_apply, zsmul_eq_mul,
    mul_eq_zero, or_iff_left h] at e
  exact_mod_cast e

/-- **Two pigments fit all resolutions of the ambient diagram**, each strand keeping its own. -/
theorem exists_fitsJoints_ambient (hN : 2 ≤ N) : ∃ v : ℝ × ℝ → Fin N,
    (∀ r : ambient.State, FitsJoints r v) ∧ ∀ c, v (ambient.node c 0) ≠ v (ambient.node c 1) ∧
      v (ambient.node c 2) = v (ambient.node c 1) ∧
        v (ambient.node c 3) = v (ambient.node c 0) := by
  classical
  let a : Fin N := ⟨0, by omega⟩
  let b : Fin N := ⟨1, by omega⟩
  have hab : a ≠ b := by simp [a, b]
  let v : ℝ × ℝ → Fin N := fun x => if x.1 = 4 ∨ x.1 = 24 then b else a
  have hv : ∀ z : ℤ × ℤ, v (intPoint z) = if z.1 ∈ [4, 24] then b else a := fun z => by
    have h : ((intPoint z).1 = 4 ∨ (intPoint z).1 = 24) ↔ z.1 ∈ [4, 24] := by
      simp only [intPoint, List.mem_cons, List.not_mem_nil, or_false]
      norm_cast
    simp only [v, h]
  have hn : ∀ (c : Fin ambient.numCrossings) k, v (ambient.node c k) =
      if (Lattice.innerNode (allPlaces.get c) k).1 ∈ [4, 24] then b else a := fun c k => by
    rw [Lattice.node_diagram, hv]
  have node : ∀ c : Fin allPlaces.length,
      ((Lattice.innerNode (allPlaces.get c) 0).1 ∈ [4, 24] ↔
        (Lattice.innerNode (allPlaces.get c) 1).1 ∉ [4, 24]) ∧
      ((Lattice.innerNode (allPlaces.get c) 2).1 ∈ [4, 24] ↔
        (Lattice.innerNode (allPlaces.get c) 1).1 ∈ [4, 24]) ∧
      ((Lattice.innerNode (allPlaces.get c) 3).1 ∈ [4, 24] ↔
        (Lattice.innerNode (allPlaces.get c) 0).1 ∈ [4, 24]) := by
    decide +kernel
  have side : ∀ c, v (ambient.node c 0) ≠ v (ambient.node c 1) ∧
      v (ambient.node c 2) = v (ambient.node c 1) ∧
        v (ambient.node c 3) = v (ambient.node c 0) := fun c => by
    obtain ⟨h₀, h₂, h₃⟩ := node c
    rw [hn, hn, hn, hn]
    refine ⟨?_, if_congr h₂ rfl rfl, if_congr h₃ rfl rfl⟩
    by_cases h : (Lattice.innerNode (allPlaces.get c) 1).1 ∈ [4, 24]
    · rw [if_neg fun k => h₀.1 k h, if_pos h]
      exact hab
    · rw [if_pos (h₀.2 h), if_neg h]
      exact hab.symm
  refine ⟨v, fun r => ⟨fun e he => ?_, fun c _ => (side c).1, fun c => .inl (side c).2⟩, side⟩
  have plain : ∀ e : Fin (Lattice.segments allPlaces links).length,
      (∃ x, Lattice.strandIndex allPlaces links x = e) ∨
        ((Lattice.seg allPlaces links e).2.1 ∈ [4, 24] ↔
          (Lattice.seg allPlaces links e).1.1 ∈ [4, 24]) := by
    decide +kernel
  rcases plain e with ⟨⟨c, l⟩, hx⟩ | h
  · have := he c
    change Lattice.strandIndex allPlaces links (c, decide ((c : ℕ) < 4)) ≠ e ∧
      Lattice.strandIndex allPlaces links (c, !decide ((c : ℕ) < 4)) ≠ e at this
    cases l <;> cases hc : decide ((c : ℕ) < 4) <;> simp_all
  · exact (hv _).trans ((if_congr h rfl rfl).trans (hv _).symm)

/-- **No integer kills a membrane of the ambient diagram.** -/
theorem eq_zero_of_ambient (hN : 2 ≤ N) {r r' : ambient.State} {c : Fin ambient.numCrossings}
    (hne : ∀ d, d ≠ c → r' d = r d) (hc : (r' c : ℕ) = r c + 1) (z : ℤ) :
    ((∀ p, z • riseMap N hne hc p = 0) → z = 0) ∧ ((∀ p, z • fallMap N hne hc p = 0) → z = 0) := by
  classical
  have hD : ambient.IsUncoloured := fun _ => rfl
  obtain ⟨v, hv, hs⟩ := exists_fitsJoints_ambient hN
  obtain ⟨⟨s, γ⟩, e, hx⟩ := (hv r).exists_coloured hD
  obtain rfl : s = r := e
  obtain ⟨⟨s', γ'⟩, e, hy⟩ := (hv r').exists_coloured hD
  obtain rfl : s' = r' := e
  have hle := choice_le_one hD s' c
  have h₁ : (s' c : ℕ) = 1 := by omega
  have h₀ : (s c : ℕ) = 0 := by omega
  have ha := isPigmentChange_joint hD hne hc (hs c).1 (hs c).2.1 (hs c).2.2
  rw [← hx, ← hy] at ha
  have ht : ambient.pieceThickness s' (.inr (c, 4)) ≠ ambient.pieceThickness s (.inr (c, 4)) := by
    simp [pieceThickness_smooth hD h₀, pieceThickness_crossing hD h₁]
  have k := (Finset.mem_filter.1 γ.2).2
  have k' := (Finset.mem_filter.1 γ'.2).2
  refine ⟨eq_zero_of_smul_eq_zero (γ := γ) (γ' := γ') ?_,
    eq_zero_of_smul_eq_zero (γ := γ') (γ' := γ) ?_⟩
  · rw [riseMap, mapEntries_foamMap]
    exact colourMatrix_membrane_ne_zero _ ht k k' ha
  · rw [fallMap, mapEntries_foamMap]
    exact colourMatrix_membrane_ne_zero _ ht.symm k' k ha.symm

/-- **No integer kills a step of the cubes** in all placed diagrams. -/
theorem eq_zero_of_step (hN : 2 ≤ N) (l : Bool) {i : Fin 3} {x y : BraidCorner} (h : IsDrop i x y)
    (z : ℤ) : ((∀ (P : Placed) o p, z • (placedCube P N l o).down h p = 0) → z = 0) ∧
      ((∀ (P : Placed) o p, z • (placedCube P N l o).up h p = 0) → z = 0) := by
  have f := fall_drop standardPlaced.uncoloured standardPlaced.split (braidThree l)
    (standardPlaced.isPositive_three l) (fun _ => 0) h
  obtain ⟨up, down⟩ := eq_zero_of_ambient hN f.1 f.2 z
  refine ⟨fun hz => down fun p => ?_, fun hz => up fun p => hz standardPlaced (fun _ => 0) p⟩
  have e := hz standardPlaced (fun _ => 0) p
  rw [placedCube_down, cubeMap_eq_fallMap] at e
  exact e

end KhovanovStudies.LasagnaBraid
