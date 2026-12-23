/-
The maps of flat steps.
-/
import Canon.Lemmas.FloerLinks.FlatMap.Webs
import Canon.Lemmas.FoamCategories.Lasagna.LocalPieces
import Canon.Lemmas.FoamCategories.Lasagna.PolygonSlab
import Canon.Lemmas.FoamCategories.Lasagna.DiamondSteps
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComplexAssembly
import Canon.Lemmas.LinkPoly.FoamEvaluation.StepNaturality
import Canon.Lemmas.LinkPoly.FoamEvaluation.PieceWebSplitting
import Canon.Lemmas.LinkPoly.FoamEvaluation.ComponentHomotopy

/-!
# The maps of flat steps

In every resolution the membrane in the polygon of a flat step, with walls over all that lies
outside the disc, commutes with the steps of the complex at the crossings, which are round other
cycles.  So it gives a chain map of the degree of one membrane, and this is the flat map of the
piece in the disc.  Births, deaths and saddles in any diagram are of this kind.

* `FloerLinks.IsFlatStep.foamMap_stepFoam_comm`: it commutes with the steps at the crossings.
* `FloerLinks.IsFlatStep.exists_isFlatMap`: the flat map.
-/

namespace FloerLinks

open GlFoam FoamCat GlFoam.DrawnDiagram

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {n : ℕ} [NeZero n] {D D' : DrawnDiagram} {U : Set (ℝ × ℝ)} {P : Fin n → ℝ × ℝ}
  {C : ℝ × ℝ} {N : ℕ}

/-- A segment of a resolution with both ends in the disc has thickness one. -/
theorem thickness_of_inner (hU : Convex ℝ U) (hint : (interior U).Nonempty)
    (hDu : D.IsUncoloured) (hD : FitsDisc D U D.numCrossings) (r : D.State)
    (i : Fin (D.resolution r).numEdges) (ht : (D.resolution r).tail i ∈ U)
    (hh : (D.resolution r).head i ∈ U) : (D.resolution r).thickness i = 1 := by
  have hne := D.pieceThickness_pieceAt r i
  change D.pieceTail (D.pieceAt r i) ∈ U at ht
  change D.pieceHead (D.pieceAt r i) ∈ U at hh
  show D.pieceThickness r (D.pieceAt r i) = 1
  generalize D.pieceAt r i = x at *
  rcases x with e | ⟨c, k⟩
  · simp [DrawnDiagram.pieceThickness, D.isPlain_of_present r hne, hDu e]
  · obtain ⟨hend, -⟩ := piece_mem_interior c k
    have hout := fun {x : ℝ × ℝ} (hx : x ∈ interior (convexHull ℝ (corners D c))) =>
      notMem_of_mem_interior hU hint (hD.2.2.1 c c.isLt) hx
    exact absurd (hend.imp (fun q => hout q ht) fun q => hout q hh) (by simp)

namespace IsFlatStep

variable (h : IsFlatStep D D' U P C)
include h

/-- At corresponding crossings the squares are the same. -/
theorem squareCycle_eq (c : Fin D.numCrossings) :
    D'.squareCycle (Fin.cast h.card.symm c) = D.squareCycle c := by
  classical
  unfold DrawnDiagram.squareCycle
  rw [← (h.node_eq c).1]
  exact if_congr (h.node_eq c).2.symm rfl rfl

/-- The same choices as a state of the second diagram. -/
noncomputable def state (r : D.State) : D'.State := fun c =>
  ⟨(r (Fin.cast h.card c) : ℕ), by
    have := (r (Fin.cast h.card c)).isLt
    simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, h.agree.2.2.2.1 _,
      h.agree.2.2.2.2.1 _] at this ⊢
    exact this⟩

/-- It has the same choices. -/
theorem sameOuter_state (r : D.State) : SameOuter D D' D.numCrossings r (h.state r) := by
  intro c c' hc _
  show (r c : ℕ) = r (Fin.cast h.card c')
  rw [show Fin.cast h.card c' = c from Fin.ext hc.symm]

/-- It is the only one. -/
theorem sameOuter_iff (r : D.State) (s : D'.State) :
    SameOuter D D' D.numCrossings r s ↔ h.state r = s := by
  refine ⟨fun hrs => funext fun c => Fin.ext ?_, fun e => e ▸ h.sameOuter_state r⟩
  exact hrs (Fin.cast h.card c) c rfl (Fin.cast h.card c).isLt

/-- Every state of the second diagram has the choices of one of the first. -/
theorem state_surjective : Function.Surjective h.state := fun s => by
  refine ⟨fun c => ⟨(s (Fin.cast h.card.symm c) : ℕ), ?_⟩, funext fun c => Fin.ext rfl⟩
  have := (s (Fin.cast h.card.symm c)).isLt
  simp only [DrawnDiagram.leftColour, DrawnDiagram.rightColour, h.agree.2.2.2.1 _,
    h.agree.2.2.2.2.1 _] at this ⊢
  exact this

/-- States with the same choices are equal. -/
theorem state_injective : Function.Injective h.state := fun r t e => funext fun c => Fin.ext (by
  simpa [state] using congrArg (fun s : D'.State => (s (Fin.cast h.card.symm c) : ℕ)) e)

/-- Steps at corresponding crossings correspond. -/
theorem isStepAt_state (c : Fin D.numCrossings) (r t : D.State) :
    D'.IsStepAt (Fin.cast h.card.symm c) (h.state r) (h.state t) ↔ D.IsStepAt c r t := by
  classical
  unfold DrawnDiagram.IsStepAt
  refine and_congr ⟨fun H d hd => ?_, fun H d hd => ?_⟩ ?_
  · have e := H (Fin.cast h.card.symm d) fun e => hd (Fin.cast_injective _ e)
    exact Fin.ext (congrArg Fin.val e :)
  · exact Fin.ext (congrArg Fin.val (H (Fin.cast h.card d) fun e => hd (Fin.ext (by
      simpa using congrArg Fin.val e))) :)
  · by_cases hp : D.IsPositive c
    · rw [if_pos hp, if_pos ((h.node_eq c).2.1 hp)]
      rfl
    · rw [if_neg hp, if_neg (mt (h.node_eq c).2.2 hp)]
      rfl

/-- The signs of steps correspond. -/
theorem stepSign_state (c : Fin D.numCrossings) (r : D.State) :
    D'.stepSign (Fin.cast h.card.symm c) (h.state r) = D.stepSign c r := by
  unfold DrawnDiagram.stepSign
  refine congrArg (fun z : ℤ => ((z.negOnePow : ℤˣ) : ℤ)) ?_
  refine Finset.sum_equiv (finCongr h.card) (fun d => ?_) fun d _ => ?_
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, finCongr_apply]
    exact ⟨fun hd => hd, fun hd => hd⟩
  · rfl

/-- The homological degrees and the powers of `q` agree. -/
theorem stateDegree_state (r : D.State) :
    D'.stateDegree (h.state r) = D.stateDegree r ∧
      D'.stateShift N (h.state r) = D.stateShift N r := by
  have hs : ∀ c, D'.crossingSign (Fin.cast h.card.symm c) = D.crossingSign c := fun c => by
    unfold DrawnDiagram.crossingSign
    by_cases hp : D.IsPositive c
    · rw [if_pos hp, if_pos ((h.node_eq c).2.1 hp)]
    · rw [if_neg hp, if_neg (mt (h.node_eq c).2.2 hp)]
  have hb : ∀ c, D'.baseShift N (Fin.cast h.card.symm c) = D.baseShift N c := fun c => by
    simp [DrawnDiagram.baseShift, DrawnDiagram.leftColour, DrawnDiagram.rightColour,
      h.agree.2.2.2.1 _, h.agree.2.2.2.2.1 _]
  constructor
  · unfold DrawnDiagram.stateDegree
    rw [← (finCongr h.card.symm).sum_comp]
    exact congrArg Neg.neg (Finset.sum_congr rfl fun c _ => by
      rw [finCongr_apply, hs]; rfl)
  · unfold DrawnDiagram.stateShift
    rw [← (finCongr h.card.symm).sum_comp]
    exact Finset.sum_congr rfl fun c _ => by rw [finCongr_apply, hs, hb]; rfl

/-- The foam of the step in one resolution. -/
noncomputable abbrev stepBetween (r : D.State) :
    FoamBetween (D.resolution r) (D'.resolution (h.state r)) :=
  FoamBetween.polygonStep (h.isPolygonStep (h.sameOuter_state r)) 1

/-- **The step commutes with the steps at the crossings.** -/
theorem foamMap_stepFoam_comm {c : Fin D.numCrossings} {r t : D.State} (u : D.IsStepAt c r t)
    (x : StateSpace N ℤ (D.resolution r)) :
    StateSpace.foamMap N ℤ (D'.stepFoam ((h.isStepAt_state c r t).2 u))
        (StateSpace.foamMap N ℤ (h.stepBetween r) x) =
      StateSpace.foamMap N ℤ (h.stepBetween t) (StateSpace.foamMap N ℤ (D.stepFoam u) x) := by
  set u' := (h.isStepAt_state c r t).2 u
  obtain ⟨_, h₀⟩ := h.exists_isCycleStep (h.sameOuter_state r)
  obtain ⟨_, h₁⟩ := h.exists_isCycleStep (h.sameOuter_state t)
  obtain ⟨hsq, -⟩ := D.exists_isSquareStep_stepFoam u
  obtain ⟨_, k₀⟩ := hsq.exists_isCycleStep
  obtain ⟨hsq', -⟩ := D'.exists_isSquareStep_stepFoam u'
  obtain ⟨_, k₁⟩ := hsq'.exists_isCycleStep
  have eQ := D'.hasExits_squareCycle (Fin.cast h.card.symm c)
    (D'.isThinning_pieceThickness (h.state r)) (D'.isThinning_pieceThickness (h.state t))
  have m₁ := D'.map_squareCycle u' k₁ (D'.isDualWeb_resolution N _) (D'.isDualWeb_resolution N _)
  have hPQ : ∀ i (j : Fin 8), 4 ≤ j → P i ≠ D.node c j := fun i j _ e =>
    Set.eq_empty_iff_forall_notMem.1 (h.disc.2.2.1.2.2.1 c c.isLt) _
      ⟨D.node_mem_hull c j, e ▸ h.corner_mem i⟩
  have key : ∀ (Q : Fin 4 → ℝ × ℝ) (_ : Q = D.squareCycle c) (b : Bool)
      (k : IsCycleStep (D'.resolution (h.state r)) (D'.resolution (h.state t)) 1 Q b)
      (_ : HasExits (D'.resolution (h.state r)) (D'.resolution (h.state t)) Q),
      ((k.slab 1).map (D'.isDualWeb_resolution N _) (D'.isDualWeb_resolution N _)).comp
          ((h₀.slab 1).map (D.isDualWeb_resolution N r) (D'.isDualWeb_resolution N _)) =
        ((h₁.slab 1).map (D.isDualWeb_resolution N t) (D'.isDualWeb_resolution N _)).comp
          ((k₀.slab 1).map (D.isDualWeb_resolution N r) (D.isDualWeb_resolution N t)) := by
    rintro _ rfl b k e
    exact h₀.map_comm h₁ k₀ k 1 1 (ne_squareCycle hPQ) (h.hasExits (h.sameOuter_state r)) e
      _ _ _ _
  have := LinearMap.congr_fun (key _ (h.squareCycle_eq c) _ k₁ eQ) x
  rw [m₁, map_squareCycle u k₀, ← foamMap_polygonStep (h.isPolygonStep (h.sameOuter_state r)) h₀ 1
      (h.hasExits (h.sameOuter_state r)),
    ← foamMap_polygonStep (h.isPolygonStep (h.sameOuter_state t)) h₁ 1
      (h.hasExits (h.sameOuter_state t))] at this
  exact this

/-- The step moves the parts by the degree of its membrane. -/
theorem foamMap_stepBetween_mem_part {d : ℤ}
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1)))) (r : D.State) {j : ℤ}
    {x : StateSpace N ℤ (D.resolution r)} (hx : x ∈ StateSpace.part N ℤ (D.resolution r) j) :
    StateSpace.foamMap N ℤ (h.stepBetween r) x ∈
      StateSpace.part N ℤ (D'.resolution (h.state r)) (j + d) := by
  obtain ⟨_, h₀⟩ := h.exists_isCycleStep (h.sameOuter_state r)
  rw [foamMap_polygonStep (h.isPolygonStep (h.sameOuter_state r)) h₀ 1
    (h.hasExits (h.sameOuter_state r)) (D.isDualWeb_resolution N r) (D'.isDualWeb_resolution N _)]
  refine h₀.map_mem_part _ _ (e := 0) (MvPolynomial.isHomogeneous_one _ _) ?_ hx
  rw [hd]
  simp only [h.netFlow_side r (h.corner_mem _)]
  push_cast
  ring

/-- The resolutions are clear of the disc outside. -/
theorem isClearOutside_both (r : D.State) :
    IsClearOutside U (D.resolution r) ∧ IsClearOutside U (D'.resolution (h.state r)) := by
  obtain ⟨hU, hint, hD, hD', -, -⟩ := h.disc
  exact ⟨isClearOutside_resolution hU hint hD (hasClearSegments_of_strictConvex h.agree.1 hD) r,
    isClearOutside_resolution hU hint hD' (hasClearSegments_of_strictConvex h.agree.1 hD') _⟩

/-- All resolutions have the same segments inside. -/
theorem innerSegments_eq (r t : D.State) :
    innerSegments U (D.resolution r) = innerSegments U (D.resolution t) ∧
      innerSegments U (D'.resolution (h.state r)) = innerSegments U (D'.resolution (h.state t)) := by
  obtain ⟨hU, hint, hD, hD', hDu, hDu'⟩ := h.disc
  have hself : ∀ E : DrawnDiagram, SameInside E E U E.numCrossings E.numCrossings := fun E =>
    ⟨rfl, rfl, fun c c' hc _ => absurd c.isLt (not_lt.2 hc)⟩
  exact ⟨innerSegments_resolution_congr hU hint hDu hDu (hself D) hD hD r t
      fun i => by simp [innerState],
    innerSegments_resolution_congr hU hint hDu' hDu' (hself D') hD' hD' _ _
      fun i => by simp [innerState]⟩

/-- The foam of the step has the shape of the polygon. -/
theorem isPolygonShaped_stepBetween (r : D.State) : IsPolygonShaped (h.stepBetween r) P C 1 :=
  isPolygonShaped_polygonStep _ _

/-- Its piece in the disc is the same in all resolutions. -/
theorem localPieces_stepBetween_eq (r t : D.State) :
    localPieces U (h.stepBetween r) = localPieces U (h.stepBetween t) :=
  (h.isPolygonShaped_stepBetween r).localPieces_congr (h.isPolygonShaped_stepBetween t) h.disc.1
    (h.isClearOutside_both r).1 (h.isClearOutside_both r).2 (h.isClearOutside_both t).1
    (h.isClearOutside_both t).2 (h.innerSegments_eq r t).1 (h.innerSegments_eq r t).2

/-- It is walls outside. -/
theorem isWallsOutside_stepBetween (r : D.State) : IsWallsOutside U (h.stepBetween r) :=
  (h.isPolygonShaped_stepBetween r).isWallsOutside h.disc.1
    (fun j => interior_subset (h.corner_mem j)) h.centre_mem (h.isClearOutside_both r).1
    (h.isClearOutside_both r).2 (outerSegments_resolution_congr h.agree r _ (h.sameOuter_state r))

/-- The piece has thickness one. -/
theorem thickness_localPieces_stepBetween (r : D.State) :
    ∀ p ∈ localPieces U (h.stepBetween r), p.2 = 1 := by
  obtain ⟨hU, hint, hD, hD', hDu, hDu'⟩ := h.disc
  rintro p ⟨t, q, hall, -, hp⟩
  obtain ⟨φ, hφ⟩ := (h.isPolygonShaped_stepBetween r).exists_numbering
  obtain ⟨t, rfl⟩ := φ.surjective t
  rw [hp, (hφ t).2]
  rw [(hφ t).1] at hall
  rcases polygonTriangle_cases (D.resolution r) (D'.resolution (h.state r)) t with
    ⟨⟨e, j⟩, rfl⟩ | ⟨⟨e, j⟩, rfl⟩ | ⟨j, rfl⟩
  · rw [polygonVertex_lower] at hall
    obtain ⟨he₁, he₂⟩ := (fan_dichotomy hU ((h.isClearOutside_both r).1 e) (Or.inr ⟨rfl, rfl⟩)
      0 (1 / 2) j).1.1 hall
    rw [polygonLabel_lower]
    exact thickness_of_inner hU hint hDu hD r e he₁ he₂
  · rw [polygonVertex_upper] at hall
    obtain ⟨he₁, he₂⟩ := (fan_dichotomy hU ((h.isClearOutside_both r).2 e) (Or.inl ⟨rfl, rfl⟩)
      1 (1 / 2) j).1.1 hall
    rw [polygonLabel_upper]
    exact thickness_of_inner hU hint hDu' hD' _ e he₁ he₂
  · rw [polygonLabel_membrane]

set_option maxHeartbeats 800000 in
/-- **The map of a flat step.**  It is made of one piece, of thickness one and without dots. -/
theorem exists_isFlatMap {d : ℤ}
    (hd : 2 * d = -2 * ((N : ℤ) - 1) + ∑ i, legWeight N 1 (edgeFlow D (P (i - 1)) (P i))
      (edgeFlow D (P i) (P (i + 1)))) :
    ∃ (T : LocalTerm N) (F : GradedChainMap N D D' d), IsFlatMap U T F ∧
      ∀ r, F.component r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r) := by
  classical
  let f : ∀ r r', StateSpace N ℤ (D.resolution r) →ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution r') := fun r r' =>
    if e : h.state r = r' then e ▸ StateSpace.foamMap N ℤ (h.stepBetween r) else 0
  have f_state : ∀ r, f r (h.state r) = StateSpace.foamMap N ℤ (h.stepBetween r) := fun r =>
    dif_pos rfl
  have f_zero : ∀ r r', h.state r ≠ r' → f r r' = 0 := fun r r' e => dif_neg e
  have support : ∀ r r', f r r' ≠ 0 → D'.stateDegree r' = D.stateDegree r := fun r r' hne => by
    obtain rfl : h.state r = r' := by_contra fun e => hne (f_zero r r' e)
    exact (h.stateDegree_state (N := N) r).1
  have comm : ∀ r t x, D'.transition N ℤ (h.state r) (h.state t)
      (StateSpace.foamMap N ℤ (h.stepBetween r) x) =
      StateSpace.foamMap N ℤ (h.stepBetween t) (D.transition N ℤ r t x) := fun r t x => by
    simp only [DrawnDiagram.transition, LinearMap.sum_apply, map_sum]
    rw [← (finCongr h.card.symm).sum_comp]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [finCongr_apply]
    by_cases u : D.IsStepAt c r t
    · rw [dif_pos u, dif_pos ((h.isStepAt_state c r t).2 u), h.stepSign_state, LinearMap.smul_apply,
        LinearMap.smul_apply, h.foamMap_stepFoam_comm u x, map_zsmul]
    · rw [dif_neg u, dif_neg (mt (h.isStepAt_state c r t).1 u), LinearMap.zero_apply,
        LinearMap.zero_apply, map_zero]
  have f_comm : ∀ r r'', D'.stateDegree r'' = D.stateDegree r + 1 → ∀ x,
      ∑ r', D'.transition N ℤ r' r'' (f r r' x) = ∑ r', f r' r'' (D.transition N ℤ r r' x) := by
    intro r r'' _ x
    obtain ⟨t, rfl⟩ := h.state_surjective r''
    rw [Finset.sum_eq_single (h.state r) (fun b _ hb => by simp [f_zero r b (Ne.symm hb)])
        (by simp), Finset.sum_eq_single t
        (fun b _ hb => by simp [f_zero b _ (h.state_injective.ne hb)]) (by simp), f_state, f_state]
    exact comm r t x
  let F : GradedChainMap N D D' d :=
    { toFun := fun i => componentMap f i i
      comm := fun i i' => by
        by_cases hi : i' = i + 1
        · subst hi
          exact LinearMap.ext fun x =>
            (componentMap_differential f support f_comm i _ rfl x).symm
        · rw [D'.differential_eq_zero N ℤ hi, D.differential_eq_zero N ℤ hi, LinearMap.zero_comp,
            LinearMap.comp_zero]
      shifts := fun i j x hx r' _ => by
        rw [componentMap_apply]
        refine Submodule.sum_mem _ fun r _ => ?_
        by_cases e : h.state r.1 = r'.1
        · obtain ⟨r', hr'⟩ := r'
          obtain rfl := e
          rw [f_state]
          have := h.foamMap_stepBetween_mem_part hd r.1 (hx r (Set.mem_univ _))
          show _ ∈ StateSpace.part N ℤ (D'.resolution (h.state r.1))
            (j + d - D'.stateShift N (h.state r.1))
          rwa [(h.stateDegree_state (N := N) r.1).2, show j + d - D.stateShift N r.1 =
            j - D.stateShift N r.1 + d by ring]
        · rw [f_zero _ _ e, LinearMap.zero_apply]
          exact zero_mem _ }
  have hF : ∀ r r', F.component r r' = f r r' := fun r r' => by
    unfold GradedChainMap.component
    split_ifs with hdeg
    · refine LinearMap.ext fun a => ?_
      simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.coe_single]
      show componentMap f _ _ _ _ = _
      rw [componentMap_apply,
        Finset.sum_eq_single (⟨r, rfl⟩ : {s : D.State // D.stateDegree s = D.stateDegree r})
          (fun b _ hb => by simp [hb]) (by simp), Pi.single_eq_same]
    · by_contra hne
      exact hdeg (support r r' (Ne.symm hne))
  let r₀ : D.State := fun _ => 0
  let T : LocalTerm N := (1, localPieces U (h.stepBetween r₀), [])
  refine ⟨T, F, ⟨D.numCrossings, h.agree, rfl, h.card, rfl, rfl,
    h.thickness_localPieces_stepBetween r₀, fun r r' => ⟨fun hne => ?_, fun hrs => ?_⟩⟩,
    fun r => (hF r _).trans (f_state r)⟩
  · rw [hF, f_zero r r' fun e => hne ((h.sameOuter_iff r r').2 e)]
  · obtain rfl := (h.sameOuter_iff r r').1 hrs
    exact ⟨h.stepBetween r, isRealizedBy_of_localPieces T rfl (h.localPieces_stepBetween_eq r₀ r)
      (h.isWallsOutside_stepBetween r) (isUndecorated_polygonStep _), (hF r _).trans (f_state r)⟩

end IsFlatStep

end FloerLinks
