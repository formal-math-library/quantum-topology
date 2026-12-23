/-
The map of an isotopy from isomorphisms of the state spaces of matched resolutions.
-/
import Canon.FoamCategories.Lasagna.MoveMaps
import Canon.Lemmas.LinkPoly.FoamEvaluation.CodeMatchComplex

/-!
# Isotopy maps of matched diagrams

If the crossings and arcs of two uncoloured diagrams correspond and trace foams of an isotopy give
isomorphisms of the state spaces of corresponding resolutions that keep the degrees and commute
with the steps, the isotopy has a map.

* `FloerLinks.SmallMove.exists_isTracingMap_of_codeMatch`: the map.
* `FloerLinks.SmallMove.exists_isTracingMap_of_codeMatch_isHomotopyInverse`: it is invertible.
* `FloerLinks.SmallMove.exists_isTracingMap_of_matches`: the same for two diagrams that are
  both matched with a third.
-/

noncomputable section

open GlFoam FoamCat

namespace FloerLinks.SmallMove

set_option maxSynthPendingDepth 3
set_option synthInstance.maxHeartbeats 200000

variable {N : ℕ} {D D' : DrawnDiagram}

/-- The sign of a choice of matched diagrams is that of renumbering the crossings. -/
theorem stateSign_eq_renumberSign (m : DrawnDiagram.CodeMatch D D') (r : D.State) :
    m.stateSign r = renumberSign m.crossing r := by
  classical
  unfold DrawnDiagram.CodeMatch.stateSign renumberSign
  congr 3
  rw [DrawnDiagram.CodeMatch.inversionSum, ← Fintype.sum_prod_type', Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  push_cast
  rfl

/-- A chain map by isomorphisms that keep the degrees has a homotopy inverse. -/
theorem exists_isHomotopyInverse_of_linearEquiv (F : GradedChainMap N D D' 0)
    (e : ∀ i, D.Chain N ℤ i ≃ₗ[SymPoly N ℤ] D'.Chain N ℤ i)
    (he : ∀ i, F.toFun i = (e i).toLinearMap)
    (hpart : ∀ i j, (D.chainPart N ℤ i j).map ((e i).toLinearMap.restrictScalars ℤ) =
      D'.chainPart N ℤ i j) :
    ∃ G : GradedChainMap N D' D 0, F.IsHomotopyInverse G := by
  refine ⟨{ toFun := fun i => (e i).symm.toLinearMap
            comm := fun i i' => LinearMap.ext fun y => (e i').injective ?_
            shifts := fun i j y hy => ?_ },
    ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ => zero_mem _, fun i => by simp [he]⟩,
    ⟨fun _ _ => 0, fun _ _ _ => rfl, fun _ _ _ _ _ => zero_mem _, fun i => by simp [he]⟩⟩
  · have h := LinearMap.congr_fun (F.comm i i') ((e i).symm y)
    simp only [he, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply] at h ⊢
    exact h.symm
  · rw [← hpart i j] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    rw [add_zero]
    exact (LinearEquiv.symm_apply_apply (e i) x).symm ▸ hx

/-- **Matched diagrams.**  Trace foams of an isotopy that carries `D` onto `D'`, one on every
resolution, with isomorphisms as maps, form the map of the isotopy if they commute with the steps
and keep the degrees; it is an isomorphism of complexes. -/
theorem exists_isTracingMap_of_codeMatch_isHomotopyInverse (m : DrawnDiagram.CodeMatch D D')
    (hD : D.IsUncoloured) (hD' : D'.IsUncoloured) (ψ : PlaneIsotopy) (hcarry : CarriesDiagram D D' ψ m.crossing)
    (φ : ∀ r : D.State, StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution (m.stateEquiv hD hD' r)))
    (htrace : ∀ r, ∃ W : FoamBetween (D.resolution r) (D'.resolution (m.stateEquiv hD hD' r)),
      IsTraceFoam ψ W ∧ StateSpace.foamMap N ℤ W = (φ r).toLinearMap)
    (hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (h : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ (D'.stepFoam ((m.isStepAt_iff hD hD' c r r').2 h))).comp
          (φ r).toLinearMap =
        (φ r').toLinearMap.comp (StateSpace.foamMap N ℤ (D.stepFoam h)))
    (hpart : ∀ r j, (StateSpace.part N ℤ (D.resolution r) j).map
      ((φ r).toLinearMap.restrictScalars ℤ) =
        StateSpace.part N ℤ (D'.resolution (m.stateEquiv hD hD' r)) j) :
    ∃ (F : GradedChainMap N D D' 0) (G : GradedChainMap N D' D 0),
      IsTracingMap ψ m.crossing F ∧ F.IsHomotopyInverse G := by
  classical
  let e := fun i => m.chainEquiv hD hD' φ i
  let F : GradedChainMap N D D' 0 :=
    { toFun := fun i => (e i).toLinearMap
      comm := fun i i' => LinearMap.ext fun x =>
        m.differential_chainEquiv hD hD' hstep i i' x
      shifts := fun i j x hx => by
        rw [add_zero, ← m.map_chainPart hD hD' (φ := φ) hpart i j]
        exact Submodule.mem_map_of_mem hx }
  obtain ⟨G, hG⟩ := exists_isHomotopyInverse_of_linearEquiv F e (fun _ => rfl)
    fun i j => m.map_chainPart hD hD' (φ := φ) hpart i j
  refine ⟨F, G, ⟨hD, hD', hcarry, fun r r' => ⟨fun ⟨c, hc⟩ => ?_, fun h => ?_⟩⟩, hG⟩
  · unfold GradedChainMap.component
    split_ifs with hdeg
    · refine LinearMap.ext fun x => ?_
      obtain ⟨s, hs⟩ := (m.degreeEquiv hD hD' (D.stateDegree r)).surjective ⟨r', hdeg⟩
      have h1 : r' = m.stateEquiv hD hD' s.1 := (congrArg Subtype.val hs).symm
      subst h1
      simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
        LinearMap.zero_apply]
      refine (m.chainEquiv_apply hD hD' φ _ _ s).trans ?_
      rw [Pi.single_eq_of_ne, map_zero, smul_zero]
      intro hsr
      refine hc ?_
      rw [show s.1 = r from congrArg Subtype.val hsr]
      exact (m.val_stateEquiv hD hD' r c).symm
    · rfl
  · obtain rfl : r' = m.stateEquiv hD hD' r := funext fun c' => by
      obtain ⟨c, rfl⟩ := m.crossing.surjective c'
      exact Fin.ext ((h c).symm.trans (m.val_stateEquiv hD hD' r c).symm)
    obtain ⟨W, hW, hWφ⟩ := htrace r
    refine ⟨W, hW, ?_⟩
    rw [GradedChainMap.component, dif_pos (m.stateDegree_eq hD hD' r),
      ← stateSign_eq_renumberSign, hWφ]
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.comp_apply, LinearMap.coe_proj, Function.eval, LinearMap.coe_single,
      LinearMap.smul_apply]
    refine (m.chainEquiv_apply hD hD' φ _ _ ⟨r, rfl⟩).trans ?_
    rw [Pi.single_eq_same]
    rfl

/-- The map of matched diagrams. -/
theorem exists_isTracingMap_of_codeMatch (m : DrawnDiagram.CodeMatch D D') (hD : D.IsUncoloured)
    (hD' : D'.IsUncoloured) (ψ : PlaneIsotopy) (hcarry : CarriesDiagram D D' ψ m.crossing)
    (φ : ∀ r : D.State, StateSpace N ℤ (D.resolution r) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D'.resolution (m.stateEquiv hD hD' r)))
    (htrace : ∀ r, ∃ W : FoamBetween (D.resolution r) (D'.resolution (m.stateEquiv hD hD' r)),
      IsTraceFoam ψ W ∧ StateSpace.foamMap N ℤ W = (φ r).toLinearMap)
    (hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (h : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ (D'.stepFoam ((m.isStepAt_iff hD hD' c r r').2 h))).comp
          (φ r).toLinearMap =
        (φ r').toLinearMap.comp (StateSpace.foamMap N ℤ (D.stepFoam h)))
    (hpart : ∀ r j, (StateSpace.part N ℤ (D.resolution r) j).map
      ((φ r).toLinearMap.restrictScalars ℤ) =
        StateSpace.part N ℤ (D'.resolution (m.stateEquiv hD hD' r)) j) :
    ∃ F : GradedChainMap N D D' 0, IsTracingMap ψ m.crossing F :=
  let ⟨F, _, hF, _⟩ := exists_isTracingMap_of_codeMatch_isHomotopyInverse m hD hD' ψ hcarry φ
    htrace hstep hpart
  ⟨F, hF⟩

/-- An isomorphism of state spaces read between equal choices. -/
def castEquiv {E E' : DrawnDiagram} {a x : E.State} {b y : E'.State} (hx : a = x) (hy : b = y)
    (f : StateSpace N ℤ (E.resolution a) ≃ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution b)) :
    StateSpace N ℤ (E.resolution x) ≃ₗ[SymPoly N ℤ] StateSpace N ℤ (E'.resolution y) := by
  subst hx hy
  exact f

/-- **Two diagrams matched with a third.**  The same for diagrams `D₁`, `D₂` both matched with
`D`, foams and isomorphisms being indexed by the choices of `D`. -/
theorem exists_isTracingMap_of_matches {D₁ D₂ : DrawnDiagram}
    (m₁ : DrawnDiagram.CodeMatch D D₁) (m₂ : DrawnDiagram.CodeMatch D D₂)
    (m : DrawnDiagram.CodeMatch D₁ D₂) (hm : ∀ c, m.crossing (m₁.crossing c) = m₂.crossing c)
    (hD : D.IsUncoloured) (hD₁ : D₁.IsUncoloured) (hD₂ : D₂.IsUncoloured) (ψ : PlaneIsotopy)
    (hcarry : CarriesDiagram D₁ D₂ ψ m.crossing)
    (φ : ∀ r : D.State, StateSpace N ℤ (D₁.resolution (m₁.stateEquiv hD hD₁ r)) ≃ₗ[SymPoly N ℤ]
      StateSpace N ℤ (D₂.resolution (m₂.stateEquiv hD hD₂ r)))
    (htrace : ∀ r, ∃ W : FoamBetween (D₁.resolution (m₁.stateEquiv hD hD₁ r))
      (D₂.resolution (m₂.stateEquiv hD hD₂ r)),
      IsTraceFoam ψ W ∧ StateSpace.foamMap N ℤ W = (φ r).toLinearMap)
    (hstep : ∀ (c : Fin D.numCrossings) (r r' : D.State) (h : D.IsStepAt c r r'),
      (StateSpace.foamMap N ℤ (D₂.stepFoam ((m₂.isStepAt_iff hD hD₂ c r r').2 h))).comp
          (φ r).toLinearMap =
        (φ r').toLinearMap.comp
          (StateSpace.foamMap N ℤ (D₁.stepFoam ((m₁.isStepAt_iff hD hD₁ c r r').2 h))))
    (hpart : ∀ r j, (StateSpace.part N ℤ (D₁.resolution (m₁.stateEquiv hD hD₁ r)) j).map
      ((φ r).toLinearMap.restrictScalars ℤ) =
        StateSpace.part N ℤ (D₂.resolution (m₂.stateEquiv hD hD₂ r)) j) :
    ∃ F : GradedChainMap N D₁ D₂ 0, IsTracingMap ψ m.crossing F := by
  classical
  have hstate : ∀ r, m.stateEquiv hD₁ hD₂ (m₁.stateEquiv hD hD₁ r) = m₂.stateEquiv hD hD₂ r :=
    fun r => funext fun c' => by
      obtain ⟨c, rfl⟩ := m₂.crossing.surjective c'
      refine Fin.ext ?_
      rw [m₂.val_stateEquiv hD hD₂, ← hm, m.val_stateEquiv hD₁ hD₂, m₁.val_stateEquiv hD hD₁]
  let base : D₁.State → D.State := (m₁.stateEquiv hD hD₁).symm
  have e₁ : ∀ a, m₁.stateEquiv hD hD₁ (base a) = a := (m₁.stateEquiv hD hD₁).apply_symm_apply
  have e₂ : ∀ a, m₂.stateEquiv hD hD₂ (base a) = m.stateEquiv hD₁ hD₂ a := fun a => by
    rw [← hstate, e₁]
  refine exists_isTracingMap_of_codeMatch m hD₁ hD₂ ψ hcarry
    (fun a => castEquiv (e₁ a) (e₂ a) (φ (base a))) (fun a => ?_)
    (fun c₁ a a' h => ?_) fun a j => ?_
  · suffices key : ∀ (r : D.State) (x : D₁.State) (y : D₂.State)
        (hx : m₁.stateEquiv hD hD₁ r = x) (hy : m₂.stateEquiv hD hD₂ r = y),
        ∃ W : FoamBetween (D₁.resolution x) (D₂.resolution y), IsTraceFoam ψ W ∧
          StateSpace.foamMap N ℤ W =
            (castEquiv hx hy (φ r)).toLinearMap from
      key _ _ _ (e₁ a) (e₂ a)
    intro r x y hx hy
    subst hx hy
    exact htrace r
  · suffices key : ∀ (c : Fin D.numCrossings) (c₁ : Fin D₁.numCrossings)
        (c₂ : Fin D₂.numCrossings), m₁.crossing c = c₁ → m₂.crossing c = c₂ →
        ∀ (r r' : D.State) (x x' : D₁.State) (y y' : D₂.State)
          (hx : m₁.stateEquiv hD hD₁ r = x) (hx' : m₁.stateEquiv hD hD₁ r' = x')
          (hy : m₂.stateEquiv hD hD₂ r = y) (hy' : m₂.stateEquiv hD hD₂ r' = y')
          (h₁ : D₁.IsStepAt c₁ x x') (h₂ : D₂.IsStepAt c₂ y y'),
          (StateSpace.foamMap N ℤ (D₂.stepFoam h₂)).comp
              (castEquiv hx hy (φ r)).toLinearMap =
            (castEquiv hx' hy' (φ r')).toLinearMap.comp
              (StateSpace.foamMap N ℤ (D₁.stepFoam h₁)) by
      obtain ⟨c, rfl⟩ := m₁.crossing.surjective c₁
      exact key c _ _ rfl (hm c).symm _ _ _ _ _ _ (e₁ a) (e₁ a') (e₂ a) (e₂ a') _ _
    intro c c₁ c₂ hc₁ hc₂ r r' x x' y y' hx hx' hy hy' h₁ h₂
    subst hc₁ hc₂ hx hx' hy hy'
    exact hstep c r r' ((m₁.isStepAt_iff hD hD₁ c r r').1 h₁)
  · suffices key : ∀ (r : D.State) (x : D₁.State) (y : D₂.State)
        (hx : m₁.stateEquiv hD hD₁ r = x) (hy : m₂.stateEquiv hD hD₂ r = y),
        (StateSpace.part N ℤ (D₁.resolution x) j).map
            ((castEquiv hx hy (φ r)).toLinearMap.restrictScalars ℤ) =
          StateSpace.part N ℤ (D₂.resolution y) j from key _ _ _ (e₁ a) (e₂ a)
    intro r x y hx hy
    subst hx hy
    exact hpart r j

end FloerLinks.SmallMove
