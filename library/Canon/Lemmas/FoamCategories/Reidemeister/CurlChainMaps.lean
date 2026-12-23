/-
The chain maps at a curl.
-/
import Canon.Lemmas.FoamCategories.Reidemeister.CurlCircle
import Canon.Lemmas.FoamCategories.Reidemeister.CurlDottedMaps
import Canon.Lemmas.FoamCategories.Reidemeister.FamilyGradedMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceFirstMove
import Canon.Lemmas.LinkPoly.FoamEvaluation.InvarianceSecondAntiSquares

/-!
# The chain maps at a curl

A diagram with a curl and the one with the curl pulled straight have chain maps that are inverse up
to homotopy, both keeping the two degrees.  A positive curl is made by the plain cup and removed by
minus the dotted cap; a negative one is removed by the plain cap and made by minus the dotted cup.
The minus is the sign of the circle of a curl.

* `FoamCat.splitSign_eq_one`: no sign where the outer crossings are numbered first.
* `FoamCat.chainComponent_single`, `FoamCat.chainComponent_single_eq_zero`: the components of a
  map between one local choice of each side.
* `FoamCat.CurlStraightening.exists_curlEntries_strand`: the entries, with the strand's pigment.
* `FoamCat.CurlStraightening.exists_curlMaps_circle`: the maps of a curl, of circle minus one.
* `FoamCat.CurlStraightening.exists_isHomotopyInverse_positive`,
  `FoamCat.CurlStraightening.exists_isHomotopyInverse_negative`: the chain maps.
-/

open GlFoam GlFoam.DrawnDiagram GlFoam.StateFamily

namespace FoamCat

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

section Split

variable {p q q' : ℕ} {D : DrawnDiagram} (hD : ∀ x, D.colour x = 1)
  (e : Fin p ⊕ Fin q ≃ Fin D.numCrossings) {D' : DrawnDiagram} (hD' : ∀ x, D'.colour x = 1)
  (e' : Fin p ⊕ Fin q' ≃ Fin D'.numCrossings) {N : ℕ}

/-- Where the outer crossings are numbered first the correcting sign is one. -/
theorem splitSign_eq_one (h : ∀ x, (e x : ℕ) = finSumFinEquiv x)
    (x : (Fin p → Fin 2) × (Fin q → Fin 2)) : splitSign hD e x = 1 := by
  have hz : splitInversions hD e x = 0 := by
    refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => if_neg fun hab => ?_
    obtain ⟨a, rfl⟩ := e.surjective a
    obtain ⟨b, rfl⟩ := e.surjective b
    simp only [Equiv.symm_apply_apply, Fin.lt_def, h] at hab
    omega
  simp [splitSign, hz]

variable {a : Fin q → Fin 2} {b : Fin q' → Fin 2}
  (φ : ∀ o, StateSpace N ℤ (D.resolution (splitState hD e (o, a))) →ₗ[SymPoly N ℤ]
    StateSpace N ℤ (D'.resolution (splitState hD' e' (o, b))))
  (h : ∀ x, (e x : ℕ) = finSumFinEquiv x) (h' : ∀ x, (e' x : ℕ) = finSumFinEquiv x)
include h h'

/-- The component of such a map between its two local choices is the map. -/
theorem chainComponent_single (o : Fin p → Fin 2) :
    chainComponent hD e hD' e'
        (fun o => (LinearMap.single (SymPoly N ℤ)
          (fun l => StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))) b).comp
            ((φ o).comp (LinearMap.proj a)))
        (splitState hD e (o, a)) (splitState hD' e' (o, b)) = φ o := by
  refine LinearMap.ext fun x => ?_
  rw [chainComponent_apply, splitSign_eq_one hD e h, splitSign_eq_one hD' e' h', mul_one, one_smul]
  simp

omit h h' in
/-- Between other states it has no component. -/
theorem chainComponent_single_eq_zero {o o' : Fin p → Fin 2} {l : Fin q → Fin 2}
    {l' : Fin q' → Fin 2} (hne : ¬ (o' = o ∧ l = a ∧ l' = b)) :
    chainComponent hD e hD' e'
        (fun o => (LinearMap.single (SymPoly N ℤ)
          (fun l => StateSpace N ℤ (D'.resolution (splitState hD' e' (o, l)))) b).comp
            ((φ o).comp (LinearMap.proj a)))
        (splitState hD e (o, l)) (splitState hD' e' (o', l')) = 0 := by
  by_cases ho : o' = o
  · subst ho
    refine LinearMap.ext fun x => ?_
    rw [chainComponent_apply]
    by_cases hl : l' = b
    · subst hl
      have hla : a ≠ l := fun e => hne ⟨rfl, e.symm, rfl⟩
      simp [hla]
    · simp [hl]
  · exact chainComponent_eq_zero hD e hD' e' ho l l'

end Split

namespace CurlStraightening

section Entries

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l left : Bool} {N : ℕ}
  (S : GlFoam.DrawnDiagram.CurlStraightening E D' c l) {r : E.State} {R₀ R₁ : D'.State}

open Classical in
/-- The entries of a curl, with the pigment of the strand read off the piece that it comes by. -/
theorem exists_curlEntries_strand (hc : D'.arcEnd (c, !l) = (c, l)) (hD : ∀ e, D'.colour e = 1)
    (hR₀ : S.Agrees r R₀ 0) (hne : ∀ d, d ≠ c → R₁ d = R₀ d) (h01 : (R₁ c : ℕ) = R₀ c + 1)
    (h0 : IsCycleStep (E.resolution r) (D'.resolution R₀) 1 (D'.loopCycle c l) left) :
    ∃ T : GlFoam.CurlEntries N {γ // γ ∈ (E.resolution r).colourings N}
        {γ // γ ∈ (D'.resolution R₀).colourings N} {γ // γ ∈ (D'.resolution R₁).colourings N},
      (∀ p, D'.pieceColour R₀ (T.join p).1 (.inr (c, bigonEntry !l)) = {T.strand p.1}) ∧
      (∀ j, T.cup j = colourBlock (SlabFoam.colourMatrix N (h0.slab (dotPower j)))) ∧
      (∀ j, T.cap j = colourBlock (SlabFoam.colourMatrix N (h0.symm.slab (dotPower j)))) ∧
      T.up = colourBlock (SlabFoam.colourMatrix N
        (FoamBetween.membrane (D'.isSquareStep_resolution hne h01)).toSlab) ∧
      T.down = colourBlock (SlabFoam.colourMatrix N
        (FoamBetween.membrane (D'.isSquareStep_resolution_symm hne h01)).toSlab) := by
  obtain ⟨ej, hej⟩ := S.exists_join (N := N) hR₀ hD hc
  set join := (((colouringsEquiv E N r).prodCongr (Equiv.refl (Fin N))).trans ej).trans
    (colouringsEquiv D' N R₀).symm
  have join_eq : ∀ p, D'.pieceColour R₀ (join p).1 =
      S.curlColour (E.pieceColour r p.1.1) p.2 := fun p =>
    (congrArg Subtype.val ((colouringsEquiv D' N R₀).apply_symm_apply
      (ej ((colouringsEquiv E N r p.1), p.2)))).trans (hej _)
  obtain ⟨x₀, hx₀⟩ := S.exists_piece R₀ hR₀.2 (.inr (c, bigonEntry !l))
    (by rw [(pieceThickness_exit_entry hD R₀ c !l).2]; exact one_ne_zero) (through_notMem c l)
  have hstr : ∀ γ : {γ // γ ∈ (E.resolution r).colourings N},
      ∃ s, E.pieceColour r γ.1 x₀ = {s} := fun γ => Finset.card_eq_one.1 <|
    ((colouringsEquiv E N r γ).2.card x₀).trans (by
      rw [← S.thickness_piece hD r R₀ hR₀.1 hR₀.2 x₀, hx₀,
        (pieceThickness_exit_entry hD R₀ c !l).2])
  choose strand hstrand using hstr
  have hends : ∀ p, D'.pieceColour R₀ (join p).1 (.inr (c, bigonEntry l)) = {p.2} ∧
      D'.pieceColour R₀ (join p).1 (.inr (c, bigonEntry !l)) = {strand p.1} := fun p => by
    rw [join_eq]
    refine ⟨S.curlColour_mem _ _ (by simp [bigonSide]), ?_⟩
    rw [← hx₀, S.curlColour_piece, hstrand]
  obtain ⟨T, hj, hs, hT⟩ := exists_curlEntries_of_circle hD hne hR₀.2 h01
    (E.hasIntegralSplitting_resolution N r) h0 (S.netFlow_loop_top hR₀ hD hc h0) join
    (fun g p b => by
      rw [S.isPigmentStep_loop_iff hR₀ hD hc, ← join_eq (g, b)]
      exact ⟨fun e => join.injective (Subtype.ext (D'.pieceColour_injective e)),
        fun e => e ▸ rfl⟩)
    strand hends fun _ h => h.isStraightAt_curl hD hc (by rw [h01, hR₀.2])
  exact ⟨T, fun p => by rw [hj, hs]; exact (hends p).2, hT⟩

end Entries

variable {E D' : DrawnDiagram} {c : Fin D'.numCrossings} {l : Bool}
  (S : GlFoam.DrawnDiagram.CurlStraightening E D' c l) {p : ℕ} (hE : ∀ x, E.colour x = 1)
  (hD' : ∀ x, D'.colour x = 1) (eE : Fin p ⊕ Fin 0 ≃ Fin E.numCrossings)
  (e : Fin p ⊕ Fin 1 ≃ Fin D'.numCrossings)
  (he : ∀ b, e (.inl b) = (S.crossing (eE (.inl b))).1) (hec : e (.inr 0) = c)
  (hc : D'.arcEnd (c, !l) = (c, l)) {N : ℕ}
include hc

open Classical in
/-- **The maps of a curl with the circle minus one.** -/
theorem exists_curlMaps_circle (hN : 1 ≤ N) :
    ∃ m : GlFoam.CurlMaps N
        (X := fun o : Fin p → Fin 2 => E.resolution (splitState hE eE (o, Fin.elim0)))
        (Y := fun o => D'.resolution (splitState hD' e (o, fun _ => 0)))
        (Z := fun o => D'.resolution (splitState hD' e (o, fun _ => 1)))
        (fun o o' => splitTransition hE eE N ℤ (o, Fin.elim0) (o', Fin.elim0))
        (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 0) (o', fun _ => 0))
        (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 1) (o', fun _ => 1)),
      (∀ o, m.up o = riseMap N (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).1 (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).2) ∧
      (∀ o, m.down o = fallMap N (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).1 (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).2) ∧
      (∀ j o, m.cup j o =
        S.cupMap N hD' (S.agrees_splitState hD' hE e eE he hec o fun _ => 0) hc j) ∧
      (∀ j o, m.cap j o =
        S.capMap N hD' (S.agrees_splitState hD' hE e eE he hec o fun _ => 0) hc j) ∧
      (∀ o x, m.circle o x = -x) ∧
      (∀ o p, D'.pieceColour (splitState hD' e (o, fun _ => 0)) ((m.entries o).join p).1
        (.inr (c, bigonEntry !l)) = {(m.entries o).strand p.1}) ∧
      (∀ j o, (m.entries o).cup j = colourBlock (SlabFoam.colourMatrix N
        ((S.isCycleStep_loop hD' (S.agrees_splitState hD' hE e eE he hec o fun _ => 0) hc l).slab
          (dotPower j)))) ∧
      ∀ j o, (m.entries o).cap j = colourBlock (SlabFoam.colourMatrix N
        ((S.isCycleStep_loop hD' (S.agrees_splitState hD' hE e eE he hec o fun _ => 0) hc
          l).symm.slab (dotPower j))) := by
  obtain ⟨m₀, hup₀, hdown₀⟩ := S.exists_curlMaps N hD' hc hE e eE he hec
  have A₀ : ∀ o, S.Agrees (splitState hE eE (o, Fin.elim0))
      (splitState hD' e (o, fun _ => 0)) 0 :=
    fun o => S.agrees_splitState hD' hE e eE he hec o fun _ => 0
  choose T hstrand hcup hcap hup hdown using fun o =>
    FoamCat.CurlStraightening.exists_curlEntries_strand (N := N) S hc hD' (A₀ o)
    (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).1 (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).2
    (S.isCycleStep_loop hD' (A₀ o) hc l)
  let m : GlFoam.CurlMaps N
      (X := fun o : Fin p → Fin 2 => E.resolution (splitState hE eE (o, Fin.elim0)))
      (Y := fun o => D'.resolution (splitState hD' e (o, fun _ => 0)))
      (Z := fun o => D'.resolution (splitState hD' e (o, fun _ => 1)))
      (fun o o' => splitTransition hE eE N ℤ (o, Fin.elim0) (o', Fin.elim0))
      (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 0) (o', fun _ => 0))
      (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 1) (o', fun _ => 1)) :=
    { entries := T
      cup := fun j o => S.cupMap N hD' (A₀ o) hc j
      cap := fun j o => S.capMap N hD' (A₀ o) hc j
      up := m₀.up
      down := m₀.down
      block_cup := fun j o => by
        rw [hcup o j]
        exact SlabFoam.hasColourBlock_map _ _ _
      block_cap := fun j o => by
        rw [hcap o j]
        exact SlabFoam.hasColourBlock_map _ _ _
      block_up := fun o => by
        rw [hup o, hup₀ o, riseMap, ← SlabFoam.map_toSlab (D'.isDualWeb_resolution N _)
          (D'.isDualWeb_resolution N _)]
        exact SlabFoam.hasColourBlock_map _ _ _
      block_down := fun o => by
        rw [hdown o, hdown₀ o, fallMap, ← SlabFoam.map_toSlab (D'.isDualWeb_resolution N _)
          (D'.isDualWeb_resolution N _)]
        exact SlabFoam.hasColourBlock_map _ _ _
      shift_cup := fun j => by
        refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
          (S.hasWeightDegree_loop (A₀ o) hD' hc (S.isCycleStep_loop hD' (A₀ o) hc l) j).1 hx, ?_⟩
        refine comp_splitTransition hE eE hD' e (fun b => by rw [he, S.positive_iff]) _
          fun o o' b h h' x => ?_
        revert h'
        rw [he b]
        exact fun h' => S.foamMap_stepFoam_loop hD' (A₀ o) hc (A₀ o') h h' _ _ _ _ _ l x
      shift_cap := fun j => by
        refine ⟨fun o i x hx => SlabFoam.map_mem_part _ _
          (S.hasWeightDegree_loop (A₀ o) hD' hc (S.isCycleStep_loop hD' (A₀ o) hc l) j).2 hx, ?_⟩
        refine comp_splitTransition hD' e hE eE (fun b => by rw [he, S.positive_iff]) _
          fun o o' b h h' x => ?_
        revert h
        rw [he b]
        exact fun h => S.foamMap_stepFoam_loop_symm hD' (A₀ o) hc (A₀ o') h' h _ _ _ _ _ l x
      shift_up := m₀.shift_up
      shift_down := m₀.shift_down }
  exact ⟨m, hup₀, hdown₀, fun _ _ => rfl, fun _ _ => rfl, fun o x =>
    LinearMap.congr_fun (FoamCat.CurlStraightening.capMap_comp_cupMap S (A₀ o) hD' hc hN) x,
    hstrand, fun j o => hcup o j, fun j o => hcap o j⟩

variable (hN : 2 ≤ N) (heE : ∀ x, (eE x : ℕ) = finSumFinEquiv x)
  (heD : ∀ x, (e x : ℕ) = finSumFinEquiv x)
  (m : GlFoam.CurlMaps N
    (X := fun o : Fin p → Fin 2 => E.resolution (splitState hE eE (o, Fin.elim0)))
    (Y := fun o => D'.resolution (splitState hD' e (o, fun _ => 0)))
    (Z := fun o => D'.resolution (splitState hD' e (o, fun _ => 1)))
    (fun o o' => splitTransition hE eE N ℤ (o, Fin.elim0) (o', Fin.elim0))
    (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 0) (o', fun _ => 0))
    (fun o o' => splitTransition hD' e N ℤ (o, fun _ => 1) (o', fun _ => 1)))
  (hcirc : ∀ o x, m.circle o x = -x)
include he hec hN heE heD hcirc

-- the families of local complexes are large terms to unify
set_option maxHeartbeats 1000000 in
omit hc in
/-- **The chain maps at a positive curl**: the plain cup makes it, minus the dotted cap removes
it. -/
theorem exists_isHomotopyInverse_positive (hp : D'.IsPositive c)
    (hdown : ∀ o, m.down o =
      fallMap N (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).1 (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).2) :
    ∃ (F : GradedChainMap N E D' 0) (G : GradedChainMap N D' E 0), F.IsHomotopyInverse G ∧
      (∀ o, F.component (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o, fun _ => 0)) =
        m.cup 0 o) ∧
      (∀ o o' v, ¬ (o' = o ∧ v = 0) →
        F.component (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o', fun _ => v)) = 0) ∧
      (∀ o, G.component (splitState hD' e (o, fun _ => 0)) (splitState hE eE (o, Fin.elim0)) =
        -CurlMaps.dottedCap m o) ∧
      ∀ o o' v, ¬ (o' = o ∧ v = 0) →
        G.component (splitState hD' e (o, fun _ => v)) (splitState hE eE (o', Fin.elim0)) = 0 := by
  classical
  subst hec
  have hF := isNaturalComplex_localFamily (N := N) (k := ℤ) hD' e (D'.isComplex N ℤ)
  have hF' := isNaturalComplex_localFamily (N := N) (k := ℤ) hE eE (E.isComplex N ℤ)
  have hall : ∀ a : Fin 1 → Fin 2, a = (fun _ => 1) ∨ a = fun _ => 0 := by decide
  have hne : (fun _ : Fin 1 => (1 : Fin 2)) ≠ fun _ => 0 := by decide
  have hs₀ := fun o => S.stateShift_eq hE hD' eE e he rfl N o 0
  have hs₁ := fun o => S.stateShift_eq hE hD' eE e he rfl N o 1
  have hd₀ := GlFoam.DrawnDiagram.CurlStraightening.deg_eq hD' e rfl N 0
  have hd₁ := GlFoam.DrawnDiagram.CurlStraightening.deg_eq hD' e rfl N 1
  have hdE := GlFoam.DrawnDiagram.CurlStraightening.deg_elim0 hE eE N
  simp only [crossingSign, if_pos hp, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    at hs₀ hs₁ hd₀ hd₁
  obtain ⟨s, hs, hsd, hsum⟩ := CurlMaps.exists_homotopy_down m hN
  set ε := outerSign (0 : Fin 1) fun _ => (1 : Fin 2)
  have hd : ∀ o v, (localFamily hD' e N ℤ).diff o v = Pi.single (fun _ => 0)
      (ε • m.down o (v fun _ => 1)) := fun o v =>
    hF.diff_two hne hall (by rw [hd₀, hd₁]; norm_num) (fun o x => by
      have hst : D'.IsStepAt (e (.inr 0)) (splitState hD' e (o, fun _ => 1))
          (splitState hD' e (o, fun _ => 0)) :=
        ⟨fun d hd => ((GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e rfl o).1 d hd).symm,
          by rw [if_pos hp]; exact (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e rfl o).2⟩
      refine (localFamily_diff_apply hD' e N ℤ hst x).trans ?_
      rw [hdown o, stepFoam, dif_pos hp]
      rfl) o v
  have hε : ε * ε = 1 := outerSign_mul_self _ _
  have hi := isNaturalMap_of_isShiftedFamily hE eE hD' e (n := 0)
    (by rw [hd₀, hdE]; norm_num) (d := -((N : ℤ) - 1))
    (fun o => by rw [hs₀]; ring) ((m.shift_cup 0).cast (by ring))
  have hr := isNaturalMap_of_isShiftedFamily hD' e hE eE (n := 0)
    (by rw [hd₀, hdE]; norm_num) (d := (N : ℤ) - 1)
    (fun o => by rw [hs₀]; ring) (IsShiftedFamily.neg (CurlMaps.shift_dottedCap m hN))
  have hu := (isNaturalMap_of_isShiftedFamily hD' e hD' e (n := -1)
    (by rw [hd₀, hd₁]; norm_num) (d := -1)
    (fun o => by rw [hs₀, hs₁]; ring) hs).zsmul (-ε)
  refine (exists_isHomotopyInverse_component hE eE hD' e
    (fun b => by rw [he, S.positive_iff]) hi (fun o v => ?_) hr (fun o v => ?_)
    (u := fun _ => 0) ⟨fun _ => IsHomogeneousMap.zero, fun _ _ _ => by simp⟩
    (fun o v => ?_) hu fun o v => ?_).elim fun F hF₀ => ?_
  · rw [hF'.diff_eq_zero, map_zero, hd]
    simp [hne]
  · rw [hF'.diff_eq_zero, hd]
    simp [CurlMaps.dottedCap_down m hN]
  · funext z
    rw [Subsingleton.elim z Fin.elim0]
    simp [CurlMaps.dottedCap_cup m (by omega : 1 ≤ N), hcirc]
  · have key := hsum o (v fun _ => 0)
    rw [hcirc, map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at key
    funext z
    rcases hall z with rfl | rfl
    · simp [hd, hne, hsd, smul_smul, hε]
    · simp [hd, hne.symm, smul_smul, hε]
      rw [key]
      abel
  · obtain ⟨G, hFG, hFc, hGc⟩ := hF₀
    exact ⟨F, G, hFG,
      fun o => by rw [hFc, chainComponent_single hE eE hD' e _ heE heD],
      fun o o' v hv => by
        rw [hFc]
        exact chainComponent_single_eq_zero hE eE hD' e _ fun h =>
          hv ⟨h.1, congrFun h.2.2 0⟩,
      fun o => by rw [hGc, chainComponent_single hD' e hE eE _ heD heE],
      fun o o' v hv => by
        rw [hGc]
        exact chainComponent_single_eq_zero hD' e hE eE _ fun h =>
          hv ⟨h.1, congrFun h.2.1 0⟩⟩

-- the families of local complexes are large terms to unify
set_option maxHeartbeats 1000000 in
omit hc in
/-- **The chain maps at a negative curl**: minus the dotted cup makes it, the plain cap removes
it. -/
theorem exists_isHomotopyInverse_negative (hp : ¬ D'.IsPositive c)
    (hup : ∀ o, m.up o =
      riseMap N (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).1 (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e hec o).2) :
    ∃ (F : GradedChainMap N E D' 0) (G : GradedChainMap N D' E 0), F.IsHomotopyInverse G ∧
      (∀ o, F.component (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o, fun _ => 0)) =
        -CurlMaps.dottedCup m o) ∧
      (∀ o o' v, ¬ (o' = o ∧ v = 0) →
        F.component (splitState hE eE (o, Fin.elim0)) (splitState hD' e (o', fun _ => v)) = 0) ∧
      (∀ o, G.component (splitState hD' e (o, fun _ => 0)) (splitState hE eE (o, Fin.elim0)) =
        m.cap 0 o) ∧
      ∀ o o' v, ¬ (o' = o ∧ v = 0) →
        G.component (splitState hD' e (o, fun _ => v)) (splitState hE eE (o', Fin.elim0)) = 0 := by
  classical
  subst hec
  have hF := isNaturalComplex_localFamily (N := N) (k := ℤ) hD' e (D'.isComplex N ℤ)
  have hF' := isNaturalComplex_localFamily (N := N) (k := ℤ) hE eE (E.isComplex N ℤ)
  have hall : ∀ a : Fin 1 → Fin 2, a = (fun _ => 0) ∨ a = fun _ => 1 := by decide
  have hne : (fun _ : Fin 1 => (0 : Fin 2)) ≠ fun _ => 1 := by decide
  have hs₀ := fun o => S.stateShift_eq hE hD' eE e he rfl N o 0
  have hs₁ := fun o => S.stateShift_eq hE hD' eE e he rfl N o 1
  have hd₀ := GlFoam.DrawnDiagram.CurlStraightening.deg_eq hD' e rfl N 0
  have hd₁ := GlFoam.DrawnDiagram.CurlStraightening.deg_eq hD' e rfl N 1
  have hdE := GlFoam.DrawnDiagram.CurlStraightening.deg_elim0 hE eE N
  simp only [crossingSign, if_neg hp, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one]
    at hs₀ hs₁ hd₀ hd₁
  obtain ⟨s, hs, hus, hsum⟩ := CurlMaps.exists_homotopy_up m hN
  set ε := outerSign (0 : Fin 1) fun _ => (0 : Fin 2)
  have hd : ∀ o v, (localFamily hD' e N ℤ).diff o v = Pi.single (fun _ => 1)
      (ε • m.up o (v fun _ => 0)) := fun o v =>
    hF.diff_two hne hall (by rw [hd₀, hd₁]; norm_num) (fun o x => by
      have hst : D'.IsStepAt (e (.inr 0)) (splitState hD' e (o, fun _ => 0))
          (splitState hD' e (o, fun _ => 1)) :=
        ⟨(GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e rfl o).1,
          by rw [if_neg hp]; exact (GlFoam.DrawnDiagram.CurlStraightening.splitState_curl hD' e rfl o).2⟩
      refine (localFamily_diff_apply hD' e N ℤ hst x).trans ?_
      rw [hup o, stepFoam, dif_neg hp]
      rfl) o v
  have hε : ε * ε = 1 := outerSign_mul_self _ _
  have hi := isNaturalMap_of_isShiftedFamily hE eE hD' e (n := 0)
    (by rw [hd₀, hdE]; norm_num) (d := (N : ℤ) - 1)
    (fun o => by rw [hs₀]; ring) (IsShiftedFamily.neg (CurlMaps.shift_dottedCup m hN))
  have hr := isNaturalMap_of_isShiftedFamily hD' e hE eE (n := 0)
    (by rw [hd₀, hdE]; norm_num) (d := -((N : ℤ) - 1))
    (fun o => by rw [hs₀]; ring) ((m.shift_cap 0).cast (by ring))
  have hu := (isNaturalMap_of_isShiftedFamily hD' e hD' e (n := -1)
    (by rw [hd₀, hd₁]; norm_num) (d := -1)
    (fun o => by rw [hs₀, hs₁]; ring) hs).zsmul (-ε)
  refine (exists_isHomotopyInverse_component hE eE hD' e
    (fun b => by rw [he, S.positive_iff]) hi (fun o v => ?_) hr (fun o v => ?_)
    (u := fun _ => 0) ⟨fun _ => IsHomogeneousMap.zero, fun _ _ _ => by simp⟩
    (fun o v => ?_) hu fun o v => ?_).elim fun F hF₀ => ?_
  · rw [hF'.diff_eq_zero, map_zero, hd]
    simp [CurlMaps.up_dottedCup m hN]
  · rw [hF'.diff_eq_zero, hd]
    simp [hne]
  · funext z
    rw [Subsingleton.elim z Fin.elim0]
    simp [CurlMaps.cap_dottedCup m (by omega : 1 ≤ N), hcirc]
  · have key := hsum o (v fun _ => 0)
    rw [hcirc, map_neg, ← sub_eq_add_neg, sub_eq_iff_eq_add] at key
    funext z
    rcases hall z with rfl | rfl
    · simp [hd, hne, smul_smul, hε]
      rw [key]
      abel
    · simp [hd, hne.symm, hus, smul_smul, hε]
  · obtain ⟨G, hFG, hFc, hGc⟩ := hF₀
    exact ⟨F, G, hFG,
      fun o => by rw [hFc, chainComponent_single hE eE hD' e _ heE heD],
      fun o o' v hv => by
        rw [hFc]
        exact chainComponent_single_eq_zero hE eE hD' e _ fun h =>
          hv ⟨h.1, congrFun h.2.2 0⟩,
      fun o => by rw [hGc, chainComponent_single hD' e hE eE _ heD heE],
      fun o o' v hv => by
        rw [hGc]
        exact chainComponent_single_eq_zero hD' e hE eE _ fun h =>
          hv ⟨h.1, congrFun h.2.1 0⟩⟩

end CurlStraightening

end FoamCat
