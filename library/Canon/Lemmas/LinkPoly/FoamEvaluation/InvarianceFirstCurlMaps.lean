/-
The natural maps at the curl of a diagram.
-/
import Canon.Lemmas.LinkPoly.FoamEvaluation.CancellationDiagram
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstColours
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstCycle
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondParallelNatural

/-!
# The maps at the curl of a diagram

Over the choices at the crossings other than that of a curl, the steps round the circle with dots
and the membranes at the curl are maps between the state spaces of the diagram pulled straight, of
the smoothed and of the thick curl.  Their matrices are the entries of a curl, they shift the
degrees by known amounts and they commute with the parts of the differentials at those crossings.

* `GlFoam.DrawnDiagram.CurlStraightening.cupMap`,
  `GlFoam.DrawnDiagram.CurlStraightening.capMap`: the maps round the circle.
* `GlFoam.DrawnDiagram.CurlStraightening.exists_curlMaps`: all of them.
-/

namespace GlFoam

set_option maxSynthPendingDepth 3

namespace DrawnDiagram

namespace CurlStraightening

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool} {N : ℕ}
  (S : CurlStraightening E D' c l) (hD' : ∀ e, D'.colour e = 1) {r : E.State} {R : D'.State}
  (h : S.Agrees r R 0) (hc : D'.arcEnd (c, !l) = (c, l))

variable (N) in
/-- **Putting the circle in**, with `j` dots on the membrane. -/
noncomputable def cupMap (j : ℕ) :
    StateSpace N ℤ (E.resolution r) →ₗ[SymPoly N ℤ] StateSpace N ℤ (D'.resolution R) :=
  ((S.isCycleStep_loop hD' h hc l).slab (dotPower j)).map (E.isDualWeb_resolution N r)
    (D'.isDualWeb_resolution N R)

variable (N) in
/-- **Taking the circle out**, with `j` dots on the membrane. -/
noncomputable def capMap (j : ℕ) :
    StateSpace N ℤ (D'.resolution R) →ₗ[SymPoly N ℤ] StateSpace N ℤ (E.resolution r) :=
  ((S.isCycleStep_loop hD' h hc l).symm.slab (dotPower j)).map (D'.isDualWeb_resolution N R)
    (E.isDualWeb_resolution N r)

variable {p : ℕ} (hE : ∀ e, E.colour e = 1) (e : Fin p ⊕ Fin 1 ≃ Fin D'.numCrossings)
  (eE : Fin p ⊕ Fin 0 ≃ Fin E.numCrossings)
  (he : ∀ b, e (.inl b) = (S.crossing (eE (.inl b))).1) (hec : e (.inr 0) = c)

include he hec

/-- Choices at the other crossings agree with those of the diagram pulled straight. -/
theorem agrees_splitState (o : Fin p → Fin 2) (a : Fin 1 → Fin 2) :
    S.Agrees (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o, a)) (a 0) := by
  refine ⟨fun d => ?_, ?_⟩
  · obtain ⟨b | b, rfl⟩ := eE.surjective d
    · rw [← he, val_splitState, val_splitState]
      rfl
    · exact b.elim0
  · rw [← hec, val_splitState]
    rfl

omit he in
/-- The smoothed and the thick curl differ at the curl alone, by one. -/
theorem splitState_curl (o : Fin p → Fin 2) :
    (∀ d, d ≠ c → splitState hD' e (o, fun _ => 1) d = splitState hD' e (o, fun _ => 0) d) ∧
      (splitState hD' e (o, fun _ => 1) c : ℕ) = splitState hD' e (o, fun _ => 0) c + 1 := by
  refine ⟨fun d hd => Fin.ext ?_, ?_⟩
  · obtain ⟨b | b, rfl⟩ := e.surjective d
    · rw [val_splitState, val_splitState]
      rfl
    · exact absurd (by rw [Subsingleton.elim b 0, hec]) hd
  · rw [← hec, val_splitState, val_splitState]
    rfl

include hc

variable (N) in
open Classical in
/-- **The maps at a curl.**  Over the choices at the other crossings there are maps as of a curl,
those at the curl itself being the membranes up and down. -/
theorem exists_curlMaps :
    ∃ m : CurlMaps N
        (X := fun o : Fin p → Fin 2 => E.resolution (splitState hE eE (o, Fin.elim0)))
        (Y := fun o => D'.resolution (splitState hD' e (o, fun _ => 0)))
        (Z := fun o => D'.resolution (splitState hD' e (o, fun _ => 1)))
        (fun o o' => splitTransition hE eE N ℤ (o, Fin.elim0) (o', Fin.elim0))
        (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 0) (o', fun _ => 0))
        (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 1) (o', fun _ => 1)),
      (∀ o, m.up o = riseMap N (splitState_curl hD' e hec o).1
          (splitState_curl hD' e hec o).2) ∧
        ∀ o, m.down o = fallMap N (splitState_curl hD' e hec o).1
          (splitState_curl hD' e hec o).2 := by
  have A₀ : ∀ o, S.Agrees (splitState hE eE (o, Fin.elim0))
      (splitState hD' e (o, fun _ => 0)) 0 :=
    fun o => S.agrees_splitState hD' hE e eE he hec o fun _ => 0
  choose T hcup hcap hup hdown using fun o => S.exists_curlEntries (N := N) hc hD' (A₀ o)
    (splitState_curl hD' e hec o).1 (splitState_curl hD' e hec o).2
    (S.isCycleStep_loop hD' (A₀ o) hc l)
  have hsign : ∀ b, D'.IsPositive (e (.inl b)) ↔ E.IsPositive (eE (.inl b)) := fun b => by
    rw [he, S.positive_iff]
  have hsign' : ∀ b, E.IsPositive (eE (.inl b)) ↔ D'.IsPositive (e (.inl b)) :=
    fun b => (hsign b).symm
  have hne : ∀ b, c ≠ e (.inl b) := fun b h => by
    rw [← hec] at h
    exact Sum.inr_ne_inl (e.injective h)
  let m : CurlMaps N
      (X := fun o : Fin p → Fin 2 => E.resolution (splitState hE eE (o, Fin.elim0)))
      (Y := fun o => D'.resolution (splitState hD' e (o, fun _ => 0)))
      (Z := fun o => D'.resolution (splitState hD' e (o, fun _ => 1)))
      (fun o o' => splitTransition hE eE N ℤ (o, Fin.elim0) (o', Fin.elim0))
      (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 0) (o', fun _ => 0))
      (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 1) (o', fun _ => 1)) :=
    { entries := T
      cup := fun j o => S.cupMap N hD' (A₀ o) hc j
      cap := fun j o => S.capMap N hD' (A₀ o) hc j
      up := fun o => riseMap N (splitState_curl hD' e hec o).1 (splitState_curl hD' e hec o).2
      down := fun o => fallMap N (splitState_curl hD' e hec o).1 (splitState_curl hD' e hec o).2
      block_cup := fun j o => by
        rw [hcup o j]
        exact SlabFoam.hasColourBlock_map _ _ _
      block_cap := fun j o => by
        rw [hcap o j]
        exact SlabFoam.hasColourBlock_map _ _ _
      block_up := fun o => by
        rw [hup o, riseMap, ← SlabFoam.map_toSlab (D'.isDualWeb_resolution N _)
          (D'.isDualWeb_resolution N _)]
        exact SlabFoam.hasColourBlock_map _ _ _
      block_down := fun o => by
        rw [hdown o, fallMap, ← SlabFoam.map_toSlab (D'.isDualWeb_resolution N _)
          (D'.isDualWeb_resolution N _)]
        exact SlabFoam.hasColourBlock_map _ _ _
      shift_cup := fun j => by
        refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
          (S.hasWeightDegree_loop (A₀ o) hD' hc (S.isCycleStep_loop hD' (A₀ o) hc l) j).1 hx, ?_⟩
        refine comp_splitTransition hE eE hD' e hsign _ fun o o' b h h' x => ?_
        revert h'
        rw [he b]
        exact fun h' => S.foamMap_stepFoam_loop hD' (A₀ o) hc (A₀ o') h h' _ _ _ _ _ l x
      shift_cap := fun j => by
        refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
          (S.hasWeightDegree_loop (A₀ o) hD' hc (S.isCycleStep_loop hD' (A₀ o) hc l) j).2 hx, ?_⟩
        refine comp_splitTransition hD' e hE eE hsign' _ fun o o' b h h' x => ?_
        revert h
        rw [he b]
        exact fun h => S.foamMap_stepFoam_loop_symm hD' (A₀ o) hc (A₀ o') h' h _ _ _ _ _ l x
      shift_up := ⟨fun o i x hx => riseMap_mem_part _ _ hx,
        comp_splitTransition hD' e hD' e (fun _ => Iff.rfl) _ fun o o' b h h' x =>
          foamMap_stepFoam_riseMap (hne b) _ _ (splitState_curl hD' e hec o').1
            (splitState_curl hD' e hec o').2 h' h x⟩
      shift_down := ⟨fun o i x hx => fallMap_mem_part _ _ hx,
        comp_splitTransition hD' e hD' e (fun _ => Iff.rfl) _ fun o o' b h h' x =>
          foamMap_stepFoam_fallMap (hne b) _ _ (splitState_curl hD' e hec o').1
            (splitState_curl hD' e hec o').2 h h' x⟩ }
  exact ⟨m, fun _ => rfl, fun _ => rfl⟩

end CurlStraightening

end DrawnDiagram

end GlFoam
